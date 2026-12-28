-- SPDX-License-Identifier: Apache-2.0
import Lower

namespace Dual

def le (b : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [:n] do
    v := 256*v + (b[off+n-1-j]?.getD 0).toNat
  return v

def u16 (b : ByteArray) (off : Nat) := le b off 2
def u32 (b : ByteArray) (off : Nat) := le b off 4
def u64 (b : ByteArray) (off : Nat) := le b off 8

def hasBytes (b : ByteArray) (off : Nat) (s : String) : Bool :=
  (b.extract off (off+s.utf8ByteSize)).data == s.toUTF8.data

def cstrLen (b : ByteArray) (off limit : Nat) : Result Nat := do
  ensure (off < limit && limit ≤ b.size) "string range"
  for j in [off:limit] do
    if b[j]? == some 0 then return j-off
  throw "unterminated image string"

def machine (win : Bool) := if win then 132 else 18

def machines (win : Bool) (x a : ByteArray) :=
  u16 x (machine win) == (if win then 0x8664 else 62) &&
  u16 a (machine win) == (if win then 0xaa64 else 183)

def strictPair (win : Bool) (x a : ByteArray) : Bool :=
  let k := machine win
  machines win x a && x.size == a.size && x.size.all
    (fun j _ => j == k || j == k+1 || x[j]? == a[j]?)

theorem image_identity {win : Bool} {x a : ByteArray} (h : strictPair win x a = true) :
    machines win x a = true ∧ x.size = a.size ∧
    ∀ j < x.size, j ≠ machine win → j ≠ machine win+1 → x[j]? = a[j]? := by
  simp only [strictPair,Bool.and_eq_true,beq_iff_eq,Nat.all_eq_finRange_all,
    List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro j hj h1 h2
  have mem : (⟨j,hj⟩ : Fin x.size) ∈ List.finRange x.size := by
    exact List.mem_iff_getElem.mpr ⟨j,by simpa using hj,by simp⟩
  simpa [h1,h2] using h.2 _ mem

def elfNames (shared : Bool) :=
  "\x00.text\x00.rodata\x00.data\x00.bss\x00" ++
    (if shared then ".dynstr\x00.dynsym\x00.hash\x00.dynamic\x00" else "") ++ ".shstrtab\x00"

theorem elf_names_size (shared : Bool) :
    (elfNames shared).utf8ByteSize = if shared then 67 else 36 := by
  cases shared <;> decide +kernel

def elfSection (b : ByteArray) (index name kind flags base pos size align : Nat)
    (link := 0) (entry := 0) :=
  let h := u64 b 40 + 64*index
  u32 b h == name && u32 b (h+4) == kind && u64 b (h+8) == flags &&
  u64 b (h+16) == (if flags == 0 then 0 else base+pos) && u64 b (h+24) == pos &&
  u64 b (h+32) == size && u32 b (h+40) == link && u32 b (h+44) == (if kind == 11 then 1 else 0) &&
  u64 b (h+48) == align && u64 b (h+56) == entry

def elfNamesMatch (b : ByteArray) (shared : Bool) (pos : Nat) :=
  let names := elfNames shared
  let n := names.utf8ByteSize
  let last := if shared then 9 else 5
  u64 b 40 == roundUp (pos+n) 8 && hasBytes b pos names &&
    elfSection b last (n-10) 3 0 0 pos n 1 && elfSection b 0 0 0 0 0 0 0 0

theorem elf_names_exact {b shared pos} (h : elfNamesMatch b shared pos = true) :
    let n := (elfNames shared).utf8ByteSize
    let hdr := u64 b 40 + 64 * (if shared then 9 else 5)
    u64 b 40 = roundUp (pos+n) 8 ∧ (b.extract pos (pos+n)).data = (elfNames shared).toUTF8.data ∧
      u64 b (hdr+24) = pos ∧ u64 b (hdr+32) = n ∧ u64 b (hdr+48) = 1 := by
  simp only [elfNamesMatch,Bool.and_eq_true,beq_iff_eq,hasBytes] at h
  obtain ⟨⟨⟨offset,bytes⟩,header⟩,_⟩ := h
  simp only [elfSection,Bool.and_eq_true,beq_iff_eq] at header
  exact ⟨offset,bytes,header.1.1.1.1.1.2,header.1.1.1.1.2,header.1.2⟩

private def elfLayout (m : Module) (b : ByteArray) : Result Config := do
  let np := if m.shared then 6 else 5
  let ns := if m.shared then 10 else 6
  let kind := u16 b 16
  let base := if kind == 3 then 0 else 0x400000
  let sh := u64 b 40
  ensure (b.size ≥ 65536 && le b 0 8 == 0x010102464c457f && u32 b 20 == 1 &&
    (kind == 3 || (kind == 2 && !m.shared)) && u64 b 24 == (if m.shared then 0 else base+65536) &&
    u64 b 32 == 64 && u16 b 52 == 64 && u16 b 54 == 56 && u16 b 56 == np &&
    u16 b 58 == 64 && u16 b 60 == ns && u16 b 62 == ns-1 && sh+64*ns == b.size) "ELF header"
  let mut prev := 0
  for j in [:4] do
    let h := 64+56*j
    let pos := u64 b (h+8)
    let files := u64 b (h+32)
    let mem := u64 b (h+40)
    ensure (u32 b h == 1 && u32 b (h+4) == #[4,5,4,6][j]?.getD 0 && pos == roundUp prev 65536 &&
      u64 b (h+16) == base+pos && u64 b (h+24) == base+pos && files > 0 && files ≤ mem &&
      (j == 3 || mem == files) && pos+files ≤ sh && u64 b (h+48) == 65536 &&
      (j != 0 || files == 64+56*np)) "ELF load segment"
    prev := pos+files
  let stack := 64+56*(np-1)
  ensure (u32 b stack == 0x6474e551 && u32 b (stack+4) == 6) "ELF stack"
  let extent := u64 b 152
  ensure (elfSection b 1 1 1 6 base 65536 extent 4 && extent % 4 == 0) "ELF .text mismatch"
  for j in [2:ns] do
    ensure (u64 b (sh+64*j+8) &&& 4 == 0) "additional executable section"
  let mut nameLen := 0
  if m.shared then
    let dyn := u64 b 240
    ensure (u32 b 288 == 2 && u32 b 292 == 6 && u64 b 296 == dyn && u64 b 304 == dyn &&
      u64 b 320 == 128 && u64 b 328 == 128 && u64 b (dyn+96) == 12 && u64 b (dyn+104) == 65536 &&
      u64 b (dyn+80) == 14 && u64 b (dyn+48) == 10 && u64 b (dyn+16) == 5) "ELF dynamic table"
    let str := u64 b (dyn+24)
    let pos := str+u64 b (dyn+88)
    let len ← cstrLen b pos (str+u64 b (dyn+56))
    ensure (len > 6 && hasBytes b pos "lib" && hasBytes b (pos+len-3) ".so") "invalid SONAME"
    nameLen := len-6
  return ⟨kind == 3,nameLen,extent⟩

-- The fourth load ends at the file offset where the section names begin.
def elfConfig (m : Module) (b : ByteArray) : Result Config :=
  if elfNamesMatch b m.shared (u64 b 240 + u64 b 264) then elfLayout m b
  else .error "ELF section names"

def peConfig (m : Module) (b : ByteArray) : Result Config := do
  let coff := u32 b 60 + 4
  let o := coff+20
  let s := o + u16 b (coff+16)
  ensure (b.size ≥ 4096 && b.size % 4096 == 0 && hasBytes b 0 "MZ" && coff == 132 &&
    u32 b (coff-4) == 0x4550 && u16 b (coff+2) == 4 && s == 392 && u16 b o == 0x20b &&
    u16 b (coff+18) == (if m.shared then 0x2022 else 0x22) && u32 b (o+16) == (if m.shared then 0 else 4096) &&
    u32 b (o+20) == 4096 && u64 b (o+24) == 0x140000000 && u32 b (o+32) == 4096 &&
    u32 b (o+36) == 4096 && u32 b (o+56) == b.size && u32 b (o+60) == 4096 && u32 b (o+108) == 16)
    "PE32+ header"
  let mut pos := 4096
  for j in [:4] do
    let t := s+40*j
    let n := u32 b (t+8)
    let raw := u32 b (t+16)
    let name := #[".text",".rdata",".data",".reloc"][j]?.getD ""
    ensure (hasBytes b t (name ++ "\x00") && u32 b (t+36) ==
        #[0x60000020,0x40000040,0xc0000040,0x42000040][j]?.getD 0 &&
      n > 0 && u32 b (t+12) == pos && u32 b (t+20) == pos &&
      raw == roundUp (if j == 2 then n-u32 b (o+12) else n) 4096 &&
      pos+raw ≤ b.size) "PE section range"
    if j == 0 then
      ensure (u32 b (o+4) == raw && n % 4 == 0) "PE text size"
      for k in [pos+n:pos+raw] do ensure (b[k]? == some 0) "nonzero PE text padding"
    pos := pos + roundUp n 4096
  ensure (pos == b.size) "PE file size"
  let mut nameLen := 0
  for j in [:16] do
    let d := o+112+8*j
    let r := u32 b d
    let n := u32 b (d+4)
    if n == 0 then
      ensure (r == 0 && j != 5) "empty PE directory"
      continue
    let sectionId ← match j with
      | 0 | 1 => pure 1 | 5 => pure 3 | 12 => pure 2 | _ => throw "unexpected PE directory"
    let sect := s+40*sectionId
    let lo := u32 b (sect+12)
    ensure (r ≥ lo && r+n ≤ lo+u32 b (sect+8) && r+n ≤ b.size &&
      (j != 5 || (lo == r && u32 b (sect+8) == n))) "PE directory range"
    if j == 0 then
      let off := u32 b (r+12)
      let len ← cstrLen b off (r+n)
      ensure (m.shared && off ≥ r+40 && len > 4 && hasBytes b (off+len-4) ".dll") "PE export name"
      nameLen := len-4
  return ⟨m.shared,nameLen,u32 b (s+8)⟩

-- Section sizes may exclude file padding. Cross-check the actual load
-- address and the file offset before using a common contiguous slice.
def textRange (m : Module) (b : ByteArray) (cfg : Config) : Prop :=
  0 < cfg.extent ∧ m.page + cfg.extent ≤ b.size ∧ cfg.extent % 4 = 0 ∧
  if m.win then
    u16 b 152 = 0x20b ∧ 152 + u16 b 148 = 392 ∧ hasBytes b 392 ".text\x00" = true ∧
    u32 b 400 = cfg.extent ∧ u32 b 404 = m.page ∧ u32 b 412 = m.page ∧
    u32 b 428 = 0x60000020 ∧ cfg.extent ≤ u32 b 408 ∧ m.page + u32 b 408 ≤ b.size
  else
    let base := if cfg.biased then 0 else 0x400000
    let t := u64 b 40 + 64
    u64 b 32 = 64 ∧ u16 b 54 = 56 ∧ u32 b 120 = 1 ∧ u32 b 124 = 5 ∧
    u64 b 128 = m.page ∧ u64 b 136 = base + m.page ∧ u64 b 152 = cfg.extent ∧
    u64 b 160 = cfg.extent ∧ u64 b (t+8) = 6 ∧ u64 b (t+16) = base+m.page ∧
    u64 b (t+24) = m.page ∧ u64 b (t+32) = cfg.extent ∧
    (m.shared = true → u64 b (u64 b 240+96) = 12 ∧ u64 b (u64 b 240+104) = m.page)

instance (m b cfg) : Decidable (textRange m b cfg) := by
  unfold textRange
  infer_instance

def readText (m : Module) (b : ByteArray) : Result Config :=
  match (if m.win then peConfig m b else elfConfig m b) with
  | .error e => .error e
  | .ok cfg => if textRange m b cfg then .ok cfg else .error "unmapped text range"

theorem elf_read_names {m : Module} {b cfg} (elf : m.win = false) (h : readText m b = .ok cfg) :
    elfNamesMatch b m.shared (u64 b 240 + u64 b 264) = true := by
  by_cases names : elfNamesMatch b m.shared (u64 b 240 + u64 b 264) = true
  · exact names
  · simp [readText,elf,elfConfig,names] at h

def mappedText (m : Module) (b : ByteArray) (cfg : Config) :=
  b.extract m.page (m.page+cfg.extent)

theorem read_text_sound {m b cfg} (h : readText m b = .ok cfg) :
    textRange m b cfg ∧ (mappedText m b cfg).size = cfg.extent ∧
    (mappedText m b cfg).data.toList = (b.data.toList.drop m.page).take cfg.extent := by
  have bound : textRange m b cfg := by
    unfold readText at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h; assumption
  have bytes : (mappedText m b cfg).data.toList = (b.data.toList.drop m.page).take cfg.extent := by
    simp [mappedText,ByteArray.extract,ByteArray.copySlice,ByteArray.empty,ByteArray.emptyWithCapacity,
      Nat.add_sub_cancel_left,Array.toList_extract,List.extract]
  refine ⟨bound,?_,bytes⟩
  have len := congrArg List.length bytes
  simp only [Array.length_toList,List.length_take,List.length_drop] at len
  have hi : m.page + cfg.extent ≤ b.data.size := bound.2.1
  change (mappedText m b cfg).data.size = _
  omega

def peRelocations (m : Module) (l : Link) (b : ByteArray) : Result Unit := do
  let mut slots := #[]
  for g in m.globals do
    for fix in g.fixes do slots := slots.push ((l.sym g.id).pc+fix.off)
  let reloc := roundUp l.bssEnd 4096
  let stop := reloc + u32 b 308
  ensure (u32 b 304 == reloc && stop ≤ b.size) "relocation directory"
  let sorted := slots.qsort (· < ·)
  let mut pos := reloc
  let mut j := 0
  for _ in [:slots.size+1] do
    if pos == stop then break
    let page := u32 b pos
    let len := u32 b (pos+4)
    ensure (page%4096 == 0 && len ≥ 8 && len%4 == 0 && pos+len ≤ stop) "relocation block"
    if sorted.isEmpty then ensure (page == 0 && len == 8) "empty relocation block"
    else ensure (len > 8) "missing DIR64 relocation"
    for k in [4:len/2] do
      let x := u16 b (pos+2*k)
      if x == 0 && k+1 == len/2 then continue
      ensure (x/4096 == 10 && sorted[j]? == some (page+x%4096)) "invalid DIR64 slot"
      j := j+1
    pos := pos+len
  ensure (j == sorted.size && pos == stop) "missing PE relocation"

def peExports (m : Module) (l : Link) (b : ByteArray) : Result Unit := do
  let symbols := m.exports.qsort (fun x y => m.name x < m.name y)
  let n := symbols.size
  if n == 0 then return
  let d := l.edata
  let addr := d+40
  let names := addr+4*n
  let ord := names+4*n
  ensure (u32 b (d+12) == ord+2*n && u32 b (d+16) == 1 && u32 b (d+20) == n &&
    u32 b (d+24) == n && u32 b (d+28) == addr && u32 b (d+32) == names && u32 b (d+36) == ord)
    "PE export table"
  for id in symbols, j in [:n] do
    ensure (u32 b (addr+4*j) == (l.sym id).pc && u16 b (ord+2*j) == j &&
      hasBytes b (u32 b (names+4*j)) (m.name id ++ "\x00")) "PE export"

def peImport (m : Module) (b : ByteArray) (e : External) (d iat lookup hint : Nat) :=
  u32 b d == lookup && u64 b (d+4) == 0 && u32 b (d+12) == lookup+16 && u32 b (d+16) == iat &&
    u64 b lookup == hint && u64 b (lookup+8) == 0 && u64 b iat == hint && u64 b (iat+8) == 0 &&
    hasBytes b (lookup+16) (m.name e.contract ++ "\x00") && u16 b hint == 0 &&
    hasBytes b (hint+2) (m.name e.id ++ "\x00")

theorem pe_import_exact {m b e d iat lookup hint} (h : peImport m b e d iat lookup hint = true) :
    u64 b lookup = hint ∧ u64 b iat = hint ∧
    hasBytes b (u32 b (d+12)) (m.name e.contract ++ "\x00") = true ∧
    hasBytes b (hint+2) (m.name e.id ++ "\x00") = true := by
  simp only [peImport,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,dll⟩,_⟩,lt⟩,_⟩,atIat⟩,_⟩,name⟩,_⟩,symbol⟩ := h
  rw [dll]
  exact ⟨lt,atIat,name,symbol⟩

def elfSections (m : Module) (cfg : Config) (l : Link) (b : ByteArray) : Result Unit := do
  let base := if cfg.biased then 0 else 0x400000
  let strings := l.fixups+16*m.relocs
  let roEnd := if m.shared then strings else l.roEnd
  let data := m.rwStart l.dataStart
  let bss := roundUp l.dataEnd m.bssAlign
  ensure (elfSection b 2 7 1 2 base l.ro (roEnd-l.ro) (m.rAlign cfg) &&
    elfSection b 3 15 1 3 base data (l.dataEnd-data) m.rwAlign &&
    elfSection b 4 21 8 3 base bss (l.bssEnd-bss) m.bssAlign) "ELF section layout"
  if m.shared then
    let count := m.exports.size+1
    let len := m.exports.foldl (fun n id => n+(m.name id).utf8ByteSize+1) (cfg.nameLen+8)
    let table := roundUp (strings+len) 8
    ensure (u64 b (l.dataStart+56) == len &&
      elfSection b 5 26 3 2 base strings len 1 &&
      elfSection b 6 34 11 2 base table (24*count) 8 5 24 &&
      elfSection b 7 42 5 2 base (table+24*count) (12+4*count) 4 6 4 &&
      elfSection b 8 48 6 3 base l.dataStart 128 8 5 16) "ELF shared sections"

def dataChecks (m : Module) (cfg : Config) (l : Link) (b : ByteArray) : Result Unit := do
  if m.win then
    ensure (u32 b 444 == l.ro && u32 b 440 == l.roEnd-l.ro && u32 b 484 == l.dataStart &&
      u32 b 480 == l.bssEnd-l.dataStart && u32 b 164 == l.bssEnd-l.dataEnd) "PE data layout"
    peRelocations m l b
    peExports m l b
    let imports := m.externs.filter (fun e => m.imported e.id)
    let exports := m.exports
    let expSize := if exports.isEmpty then 0 else 40+10*exports.size+cfg.nameLen+5+
      exports.foldl (fun n id => n+(m.name id).utf8ByteSize+1) 0
    for (j,r,n) in [(0,l.edata,expSize),(1,l.idata,l.importEnd-l.idata),(12,l.dataStart,16*imports.size)] do
      ensure (u32 b (264+8*j) == (if n == 0 then 0 else r) && u32 b (268+8*j) == n) "PE directory size"
    if !imports.isEmpty then
      let last := l.idata+20*imports.size
      ensure (le b last 20 == 0) "PE import terminator"
      let mut pos := last+20
      for e in imports, j in [:imports.size] do
        let lookup := roundUp pos 8
        let hint := roundUp (lookup+16+(m.name e.contract).utf8ByteSize+1) 2
        let iat := (l.sym e.id).pc
        pos := hint+(m.name e.id).utf8ByteSize+3
        ensure (pos ≤ l.importEnd && iat == l.dataStart+16*j &&
          peImport m b e (l.idata+20*j) iat lookup hint) "PE import"
      ensure (pos == l.importEnd) "PE import extent"
  else
    ensure (u64 b 184 == l.ro && u64 b 208 == l.roEnd-l.ro && u64 b 240 == l.dataStart &&
      u64 b 264 == l.dataEnd-l.dataStart && u64 b 272 == l.bssEnd-l.dataStart) "ELF data layout"
    elfSections m cfg l b
    if m.shared then
      let d := l.dataStart
      let str := l.fixups+16*m.relocs
      let table := roundUp (str+u64 b (d+56)) 8
      ensure (u64 b (d+24) == str && u64 b (d+40) == table && u64 b (d+8) == table+24*(m.exports.size+1))
        "ELF symbol table"
      for id in m.exports, j in [:m.exports.size] do
        let p := table+24*(j+1)
        ensure (u64 b (p+8) == (l.sym id).pc && u64 b (p+16) == (l.sym id).len &&
          hasBytes b (str+u32 b p) (m.name id ++ "\x00")) "ELF export"
  let mut j := 0
  for g in m.globals do
    let p := (l.sym g.id).pc
    let mut init := g.init
    for fix in g.fixes do
      let t := ((l.sym fix.sym).pc + fix.addend)%2^64
      if cfg.biased && !m.win then
        ensure (u64 b (l.fixups+16*j) == p+fix.off && u64 b (l.fixups+16*j+8) == t) "ELF fixup"
      else
        let addr := (if m.win then 0x140000000 else 0x400000)+t
        for k in [:8] do
          if h : fix.off+k < init.size then init := init.set (fix.off+k) (byteAt addr k) h
      j := j+1
    if !init.isEmpty then ensure ((b.extract p (p+init.size)).data == init.data) "global initializer"
end Dual
