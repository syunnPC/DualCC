-- SPDX-License-Identifier: Apache-2.0
import Wire

namespace Dual.J

def Ordinary (c : Char) := c ≠ '[' ∧ c ≠ ']' ∧ c ≠ ','

-- Token validity is local to an individual identifier, numeral or literal.
-- Brackets, separators, nesting and record framing are proved separately.
structure Token (j : J) : Prop where
  nonempty : j.render.isEmpty = false
  chars : ∀ c ∈ j.render.toList, Ordinary c
  literal : atom j.render = .ok j

inductive Canonical : J → Prop where
  | scalar {j} : Token j → Canonical j
  | array {xs} : (∀ x ∈ xs, Canonical x) → Canonical (.arr xs)

theorem append_chars (s t : String) : (s ++ t).toList = s.toList ++ t.toList := rfl

theorem scan_token (cs : List Char) (ok : ∀ c ∈ cs, Ordinary c)
    (stk : List (List J)) (row : List J) (buf : String) :
    cs.foldlM feed ⟨stk,row,buf⟩ = .ok ⟨stk,row,buf ++ String.mk cs⟩ := by
  induction cs generalizing buf with
  | nil => simp; rfl
  | cons c cs ih =>
    obtain ⟨a,b,d⟩ := ok c (by simp)
    have next : feed ⟨stk,row,buf⟩ c = .ok ⟨stk,row,buf.push c⟩ := by
      simp [feed,a,b,d]; rfl
    rw [List.foldlM_cons,next]
    change cs.foldlM feed ⟨stk,row,buf.push c⟩ = _
    rw [ih (fun x hx => ok x (by simp [hx]))]
    congr 2
    apply String.ext
    change (buf.toList ++ [c]) ++ cs = buf.toList ++ c::cs
    simp

def Scans (j : J) :=
  ∀ stk row, ∃ mid, j.render.toList.foldlM feed ⟨stk,row,""⟩ = .ok mid ∧
    feed mid ',' = .ok ⟨stk,j::row,""⟩ ∧
    feed mid ']' = feed ⟨stk,j::row,""⟩ ']'

theorem Token.scans {j} (h : Token j) : Scans j := by
  intro stk row
  refine ⟨⟨stk,row,j.render⟩,?_,?_,?_⟩
  · rw [scan_token _ h.chars]; simp
  · simp only [feed,h.nonempty,h.literal,bind,Except.bind,pure,Except.pure]; rfl
  · simp only [feed,h.nonempty,h.literal,bind,Except.bind,pure,Except.pure]; rfl

theorem scan_body (xs : List J) (ok : ∀ j ∈ xs, Scans j) (stk : List (List J)) (row : List J) :
    ((String.intercalate "," (xs.map render)).toList ++ [']']).foldlM feed ⟨stk,row,""⟩ =
      feed ⟨stk,xs.reverse ++ row,""⟩ ']' := by
  induction xs generalizing row with
  | nil => change [']'].foldlM feed _ = _; simp
  | cons j js ih =>
    obtain ⟨mid,rd,comma,close⟩ := ok j (by simp) stk row
    cases js with
    | nil =>
      change (j.render.toList ++ [']']).foldlM feed _ = _
      rw [List.foldlM_append,rd]
      simp only [List.foldlM_cons,List.foldlM_nil,bind_pure]; exact close
    | cons k ks =>
      rw [List.map_cons,List.map_cons,intercalate_more,append_chars,append_chars,
        List.append_assoc,List.append_assoc,List.foldlM_append,rd]
      change (','::_).foldlM feed mid = _
      rw [List.foldlM_cons,comma,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (fun y hy => ok y (by simp [hy])) (j::row)

theorem scan_array (xs : List J) (ok : ∀ j ∈ xs, Scans j) (stk : List (List J)) (row : List J) :
    (render (.arr xs)).toList.foldlM feed ⟨stk,row,""⟩ = .ok ⟨stk,.arr xs::row,""⟩ := by
  rw [render,append_chars,append_chars,List.append_assoc]
  change ('['::_).foldlM feed _ = _
  rw [List.foldlM_cons]
  change ((_ : List Char) ++ [']']).foldlM feed ⟨row::stk,[],""⟩ = _
  rw [scan_body _ ok,List.append_nil]
  simp [feed]; rfl

theorem Canonical.scans {j : J} (h : Canonical j) : Scans j := by
  induction h with
  | scalar tok => exact tok.scans
  | @array xs _ ih => exact fun stk row => ⟨_,scan_array xs ih stk row,rfl,rfl⟩

theorem canonical_array {xs : List J} (h : ∀ j ∈ xs, Canonical j) :
    parseCanonical (render (.arr xs)) = .ok (.arr xs) := by
  have scanned : scan (render (.arr xs)) = .ok (.arr xs) := by
    rw [scan,scan_array xs (fun j hj => (h j hj).scans) [] []]
    rfl
  simp [parseCanonical,scanned]

end Dual.J

namespace Dual

def CanonicalRow (j : J) :=
  (∀ c ∈ j.render.toList, c ≠ '\n') ∧ ∃ xs, j = .arr xs ∧ ∀ v ∈ xs, v.Canonical

theorem read_record (cs : List Char) (plain : ∀ c ∈ cs, c ≠ '\n')
    (tail : List Char) (buf : String) (acc : List String) :
    readLines (cs ++ '\n'::tail) buf acc =
      readLines tail "" ((buf ++ String.mk cs)::acc) := by
  induction cs generalizing buf with
  | nil => simp [readLines]
  | cons c cs ih =>
    have ne := plain c (by simp)
    rw [List.cons_append,readLines,if_neg (by simpa using ne),ih (fun x hx => plain x (by simp [hx]))]
    have eq : buf.push c ++ String.mk cs = buf ++ String.mk (c::cs) := by
      apply String.ext
      change (buf.toList ++ [c]) ++ cs = buf.toList ++ c::cs
      simp
    rw [eq]

theorem print_cons (j : J) (rows : List J) :
    printIR (j::rows) = j.render ++ "\n" ++ printIR rows := by
  have aux (xs : List String) (s t : String) :
      xs.foldl (· ++ ·) (s ++ t) = s ++ xs.foldl (· ++ ·) t := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,String.append_assoc,ih]
  simp only [printIR,String.join,List.map_cons,List.foldl_cons,String.empty_append]
  simpa using aux (rows.map fun x => x.render ++ "\n") (j.render ++ "\n") ""

theorem read_records (rows : List J) (canonical : ∀ j ∈ rows, CanonicalRow j) (acc : List String) :
    readLines (printIR rows).toList "" acc = .ok (acc.reverse ++ rows.map J.render) := by
  induction rows generalizing acc with
  | nil => rw [List.map_nil,List.append_nil]; rfl
  | cons j rows ih =>
    rw [print_cons,J.append_chars,J.append_chars,List.append_assoc]
    change readLines (j.render.toList ++ '\n'::(printIR rows).toList) "" acc = _
    rw [read_record _ (canonical j (by simp)).1,ih (fun k hk => canonical k (by simp [hk]))]
    simp [String.toList]

theorem canonical_records (rows : List J) (canonical : ∀ j ∈ rows, CanonicalRow j) :
    (rows.map J.render).mapM J.parseCanonical = .ok rows := by
  induction rows with
  | nil => rfl
  | cons j rows ih =>
    obtain ⟨_,xs,rfl,ok⟩ := canonical j (by simp)
    rw [List.map_cons,List.mapM_cons,J.canonical_array ok,ih (fun k hk => canonical k (by simp [hk]))]
    rfl

theorem parse_ir_roundtrip {rows : List J} (canonical : ∀ j ∈ rows, CanonicalRow j) :
    parseIR (printIR rows) = decodeIR rows := by
  rw [parseIR,read_records rows canonical,List.reverse_nil,List.nil_append]
  change ((rows.map J.render).mapM J.parseCanonical).bind decodeIR = _
  rw [canonical_records rows canonical]; rfl

theorem canonical_ir_roundtrip {rows : List J} {m : Module} (canonical : ∀ j ∈ rows, CanonicalRow j)
    (decoded : decodeIR rows = .ok m) : parseIR (printIR rows) = .ok m :=
  (parse_ir_roundtrip canonical).trans decoded

end Dual

namespace Dual

theorem digit_roundtrip {n : Nat} (h : n < 16) :
    nibble (Nat.digitChar n) = .ok n := by
  have all : ∀ i : Fin 16, (nibble (Nat.digitChar i.val)).toOption = some i.val := by decide
  have ok := all ⟨n,h⟩
  change (nibble (Nat.digitChar n)).toOption = some n at ok
  cases eq : nibble (Nat.digitChar n) with
  | error e => rw [eq] at ok; contradiction
  | ok v => rw [eq] at ok; exact congrArg Except.ok (Option.some.inj ok)

theorem read_pairs_append (bs : List UInt8) (acc : ByteArray) :
    readPairs (bs.flatMap byteDigits) acc = .ok ⟨acc.data ++ bs.toArray⟩ := by
  induction bs generalizing acc with
  | nil => cases acc; simp [readPairs]
  | cons x xs ih =>
    have bound : x.toNat < 256 := x.toNat_lt
    have eq : (x.toNat/16*16+x.toNat%16).toUInt8 = x := by
      rw [show x.toNat/16*16+x.toNat%16 = x.toNat by omega]
      simp
    simp only [List.flatMap_cons,byteDigits,List.cons_append,List.nil_append,readPairs,
      digit_roundtrip (show x.toNat/16 < 16 by omega),
      digit_roundtrip (show x.toNat%16 < 16 by omega),bind,Except.bind,eq,ih]
    simp [ByteArray.push,← Array.append_assoc]

theorem hex_bytes_roundtrip (bs : List UInt8) : unhex (hexBytes bs) = .ok ⟨bs.toArray⟩ := by
  rw [unhex,hexBytes]; change readPairs (bs.flatMap byteDigits) _ = _
  rw [read_pairs_append]
  simp [ByteArray.empty,ByteArray.emptyWithCapacity]

end Dual
