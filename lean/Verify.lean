-- SPDX-License-Identifier: Apache-2.0
import LinuxSim
import BankProof
import LowerWire
import LayoutProof

namespace Dual

def mismatch (who : String) (c : Certificate) (expected actual : ByteArray) (text : Bool) : String := Id.run do
  let mut pos := min expected.size actual.size
  for j in [:pos] do
    if expected[j]? != actual[j]? then
      pos := j
      break
  let showByte := fun (b : ByteArray) => (b[pos]?.map fun v => hex 2 v.toNat).getD "EOF"
  let mut loc := ""
  if text then
    let pc := c.m.page + pos
    for s in c.out.sites do
      if s.pc ≤ pc && pc < s.pc+s.group.size then
        loc := s!"group {s.group.location}, RVA {hex 16 pc}, "
        break
  else
    let mut line := 1
    for j in [:pos] do
      if expected[j]? == some 10 then line := line+1
    loc := s!"line {line}, "
  return s!"{who} mismatch at {loc}byte {pos}, expected {showByte expected}, got {showByte actual}"

-- An expected DCC1 module determines a unique canonical lowering stream, including
-- the count, spelling, every ABI row and the address of every packet.
def parseLower (c : Certificate) (input : String) : Result Unit :=
  let expected := printLower c.m c.out
  match readLower input with
  | .error err => .error err
  | .ok bs =>
    if expected = input then
      if bs.data = c.out.text.data then .ok () else .error "packet stream mismatch"
    else .error (mismatch "lowering" c expected.toUTF8 input.toUTF8 false)

theorem parseLower_sound {c : Certificate} {input : String} (h : parseLower c input = .ok ()) :
    printLower c.m c.out = input ∧ readLower input = .ok c.out.text := by
  unfold parseLower at h
  dsimp only at h
  repeat' first | split at h | contradiction
  rename_i bs hr hp he
  have eq : bs = c.out.text := by
    cases bs
    cases e : c.out.text
    rw [e] at he
    exact congrArg ByteArray.mk he
  exact ⟨hp,hr.trans (congrArg Except.ok eq)⟩

def checkCertificate (cert : Certificate) (dump : String) (x a : ByteArray) : Result Unit := do
  let m := cert.m
  let cfg := cert.cfg
  let out := cert.out
  if !(controlCheck m out) then throw (controlError m out)
  if !(siteCheck out) then throw "invalid group layout"
  if !(rangeCheck m out.link) then throw "overlapping global ranges"
  parseLower cert dump
  let bs := out.text
  let tx := mappedText m x cfg
  let ta := mappedText m a cfg
  if bs.data != tx.data then throw (mismatch "amd64" cert bs tx true)
  if bs.data != ta.data then throw (mismatch "arm64" cert bs ta true)
  ensure (strictPair m.win x a) "invalid machine pair or difference outside machine field"
  dataChecks m cfg out.link x
  if !(leafAudit cert) then throw "frameless execution mismatch"
  if !(templateCheck cert) then throw "resolved site template mismatch"
  if !(liveCheck out) then throw "live register overwritten by incidental packet instruction"

theorem certificate_sound {c : Certificate} {dump : String} {x a : ByteArray}
    (h : checkCertificate c dump x a = .ok ()) :
    (printLower c.m c.out = dump ∧ readLower dump = .ok c.out.text) ∧
    (mappedText c.m x c.cfg).data = c.out.text.data ∧
    (mappedText c.m a c.cfg).data = c.out.text.data ∧
    controlCheck c.m c.out = true ∧ siteCheck c.out = true ∧ rangeCheck c.m c.out.link = true ∧
    strictPair c.m.win x a = true ∧ dataChecks c.m c.cfg c.out.link x = .ok () ∧
    leafAudit c = true ∧ templateCheck c = true ∧ liveCheck c.out = true := by
  unfold checkCertificate at h
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExcept.throw,throwThe] at h
  repeat' first | split at h | contradiction
  rename_i hc hs hr _ _ hd hx ha _ _ hp _ _ hdata hleaf htemplate hlive
  simp [ensure] at hp
  simp at hx ha hc hs hr hleaf htemplate hlive
  exact ⟨parseLower_sound hd,hx.symm,ha.symm,hc,hs,hr,hp,hdata,hleaf,htemplate,hlive⟩

def verify (ir dump : String) (x a : ByteArray) : Result Certificate := do
  let m ← parseIR ir
  check m
  let cfg ← readText m x
  let other ← readText m a
  ensure (decide (cfg = other)) "image configuration mismatch"
  let out ← lower m cfg
  let cert := Certificate.mk m cfg out
  checkCertificate cert dump x a
  return cert

theorem verify_sound {ir dump : String} {x a : ByteArray} {c : Certificate}
    (h : verify ir dump x a = .ok c) : Artifact ir dump x a c := by
  unfold verify at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' first | split at h | contradiction
  cases h
  rename_i _ m hi _ _ hcheck _ cfg hcfg _ other hother _ _ heq _ out hout _ _ hcert
  have eq : cfg = other := by simpa [ensure] using heq
  subst other
  obtain ⟨hd,hx,ha,rest⟩ := certificate_sound hcert
  exact ⟨hi,check_sound hcheck,hout,hd,⟨hcfg,hx⟩,⟨hother,ha⟩,rest⟩

theorem verified_control {ir dump x a c} (h : verify ir dump x a = .ok c) {s : Site}
    (hs : s ∈ c.out.sites) :
    ∃ obs, projectX s.pc (raw s.code) = some obs ∧ projectA s.pc (raw s.code) = some obs ∧
      declared c.m (normalizedFunctions c.m) c.out.link s obs = true := by
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := verify_sound h
  exact no_dispatch hc hs

theorem verified_leaf {ir dump x a c} (h : verify ir dump x a = .ok c) (win : c.m.win = true)
    {f : Func} (member : f ∈ c.m.funcs) (leaf : frameless f = true) (isa : ISA) :
    let e := leafExecution c isa
    let q := (leafInitial e f).ir
    let ns := leafSchedule isa f
    ∃ (t : Point) (value : Option W),
      Steps e.program e.world ns.length q t.ir ∧
      Run e.machine (entrySteps e f + ns.sum) (initialCPU e f) t.cpu ∧
      t.ir.status = .returned value ∧ t.cpu.pc = e.retPC ∧
      (∀ v, value = some v → t.cpu.reg 0 = v) ∧ t.ir.trace = t.cpu.trace := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := verify_sound h
  exact leaf_run hl win member leaf isa


def imageMachine (a : ISA) (env : Kernel) (d : Model) (image : ByteArray) :=
  a.machine env (loadROM (d.base+d.link.start) (mappedText d.cert.m image d.cert.cfg).data.toList)

theorem textMatches.machine {b : ByteArray} {d : Model} (matchText : textMatches b d.cert)
    (a : ISA) (env : Kernel) : imageMachine a env d b = d.machine a env := by
  rw [imageMachine,matchText.2]; rfl

theorem accepted_execution_X {ir dump x a} {d : Model} (h : verify ir dump x a = .ok d.cert)
    (env : Kernel) {view q u s n} (rel : SimRelX d q s view) (ok : Along .amd64 env view d q n)
    (steps : Steps d.program d.world n q u) :
    ∃ k t, Run (imageMachine .amd64 env d x) k s t ∧ SimRelX d u t view ∧ view.events t.trace = u.trace := by
  have art := verify_sound h
  obtain ⟨k,t,r,z,_⟩ := run_view art.checked rel ok steps
  rw [textMatches.machine (d := d) art.2.2.2.2.1]
  exact ⟨k,t,r,z,z.data.trace⟩

theorem accepted_execution_A {ir dump x a} {d : Model} (h : verify ir dump x a = .ok d.cert)
    (env : Kernel) {view q u s n} (rel : SimRelA d q s view) (ok : Along .arm64 env view d q n)
    (steps : Steps d.program d.world n q u) :
    ∃ k t, Run (imageMachine .arm64 env d a) k s t ∧ SimRelA d u t view ∧ view.events t.trace = u.trace := by
  have art := verify_sound h
  obtain ⟨k,t,r,z,_⟩ := run_view art.checked rel ok steps
  rw [textMatches.machine (d := d) art.2.2.2.2.2.1]
  exact ⟨k,t,r,z,z.data.trace⟩

theorem accepted_observations {ir dump x a} {d : Model} (h : verify ir dump x a = .ok d.cert)
    {q u sx sa n code ex ea vx va} (rx : SimRelX d q sx vx) (ra : SimRelA d q sa va)
    (ox : Along .amd64 ex vx d q n) (oa : Along .arm64 ea va d q n)
    (steps : Steps d.program d.world n q u) (exit : u.status = .halted code)
    (nx : NoExitReturn .amd64 ex) (na : NoExitReturn .arm64 ea) :
    ∃ j k tx ta, Run (imageMachine .amd64 ex d x) j sx tx ∧ Run (imageMachine .arm64 ea d a) k sa ta ∧
      imageMachine .amd64 ex d x tx = none ∧ imageMachine .arm64 ea d a ta = none ∧
      vx.events tx.trace = va.events ta.trace ∧ va.events ta.trace = u.trace ∧
      ExitAt .amd64 d.rom tx code ∧ ExitAt .arm64 d.rom ta code := by
  have art := verify_sound h
  rw [textMatches.machine (d := d) art.2.2.2.2.1,textMatches.machine (d := d) art.2.2.2.2.2.1]
  exact paired_observations art.checked rx ra ox oa steps exit nx na

theorem accepted_pair {ir dump x a} {d : Model} (h : verify ir dump x a = .ok d.cert)
    {q u sx sa n code} (rx : SimRelX d q sx) (ra : SimRelA d q sa) (ok : Within d q n)
    (steps : Steps d.program d.world n q u) (exit : u.status = .halted code)
    {ex ea} (nx : NoExitReturn .amd64 ex) (na : NoExitReturn .arm64 ea) :
    ∃ j k tx ta, Run (imageMachine .amd64 ex d x) j sx tx ∧ Run (imageMachine .arm64 ea d a) k sa ta ∧
      imageMachine .amd64 ex d x tx = none ∧ imageMachine .arm64 ea d a ta = none ∧
      tx.trace = ta.trace ∧ ta.trace = u.trace ∧ ExitAt .amd64 d.rom tx code ∧ ExitAt .arm64 d.rom ta code := by
  have art := verify_sound h
  rw [textMatches.machine (d := d) art.2.2.2.2.1,textMatches.machine (d := d) art.2.2.2.2.2.1]
  exact paired_result art.checked rx ra ok steps exit nx na

theorem accepted_lower_roundtrip {ir dump x a c} (h : verify ir dump x a = .ok c) :
    readLower (printLower c.m c.out) = .ok c.out.text := by
  have parsed := (verify_sound h).2.2.2.1
  rw [parsed.1]; exact parsed.2

namespace Interproc

theorem accepted_execution_X {ir dump x a} {d : ModuleModel} (h : verify ir dump x a = .ok d.cert)
    {env view c q last u s n} (rel : Related .amd64 d c q s view)
    (path : Path .amd64 env view d n c q last u) :
    ∃ k t, Run (imageMachine .amd64 env (c.model d) x) k s t ∧
      Related .amd64 d last u t view ∧ view.events t.trace = u.trace := by
  have art := verify_sound h
  rw [textMatches.machine (d := c.model d) art.2.2.2.2.1]
  exact run_sim_X art.checked rel path

theorem accepted_execution_A {ir dump x a} {d : ModuleModel} (h : verify ir dump x a = .ok d.cert)
    {env view c q last u s n} (rel : Related .arm64 d c q s view)
    (path : Path .arm64 env view d n c q last u) :
    ∃ k t, Run (imageMachine .arm64 env (c.model d) a) k s t ∧
      Related .arm64 d last u t view ∧ view.events t.trace = u.trace := by
  have art := verify_sound h
  rw [textMatches.machine (d := c.model d) art.2.2.2.2.2.1]
  exact run_sim_A art.checked rel path

theorem verified_linux_run {ir dump x arm} {a : ISA} {d : ModuleModel}
    (accepted : verify ir dump x arm = .ok d.cert)
    {env view w q u t s n argc pairs result}
    (linux : d.cert.m.win = false) (exe : d.cert.m.shared = false)
    (pc : s.pc = d.base + d.cert.m.page)
    (ok : Startup.EntryOK a s d.base d.cert.out.link (Startup.target d.cert.m) d.cert.m.relocs
      (Startup.crt d.cert.m) d.cert.cfg.biased argc pairs)
    (root : ReadyRoot a env view d s argc pairs t)
    (support : Normalization.Supports d.cert w d.world q n)
    (start : Normalization.Aligned d.cert.m q t) (source : IR.Typed d.cert.m q)
    (steps : Steps d.cert.m w n q u) (ret : u.status = .returned (some result))
    (nr : NoExitReturn a env) :
    let image := if a.arm then arm else x
    let rom := loadROM (d.base+d.cert.out.link.start) (mappedText d.cert.m image d.cert.cfg).data.toList
    ∃ k z, 0 < k ∧ Run (a.machine env rom) k s z ∧ a.machine env rom z = none ∧
      view.events z.trace = u.trace ∧ ExitAt a rom z result := by
  have art := verify_sound accepted
  have matchText : textMatches (if a.arm then arm else x) d.cert := by
    cases a
    · exact art.2.2.2.2.1
    · exact art.2.2.2.2.2.1
  dsimp only
  rw [matchText.2]
  exact linux_run art.checked linux exe pc ok root support start source steps ret nr

end Interproc

end Dual
