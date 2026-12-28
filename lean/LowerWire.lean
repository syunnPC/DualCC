-- SPDX-License-Identifier: Apache-2.0
import WireRoundtrip
import Lower

namespace Dual

def PacketFields (p : Packet) (line : String) (pc : Nat) :=
  ∃ rva, line.splitOn "\"" = ["[","packet",",",rva,",",p.family,",",hexBytes p.bytes,"]"] ∧
    number rva = .ok pc

theorem packet_roundtrip {p : Packet} {line : String} {pc stop : Nat}
    (fields : PacketFields p line pc) (fits : pc+p.size ≤ stop) :
    readPacket line pc stop = .ok ⟨p.bytes.toArray⟩ := by
  obtain ⟨rva,split,num⟩ := fields
  have size : (ByteArray.mk p.bytes.toArray).size = p.size := by
    simp only [ByteArray.size, List.size_toArray,(packet_size p).1]
  simp only [readPacket,split,num,hex_bytes_roundtrip,beq_self_eq_true,size,fits,decide_true,
    Bool.and_true,bind,Except.bind,pure,Except.pure,ensure,if_true]
  cases p <;> rfl

-- Control rows carry no bytes. The ordered packet list determines the
-- recovered text independently of the header and group metadata.
inductive LowerRows : LowerCursor → List String → Code → Prop where
  | done {c : LowerCursor} (ended : c.stage = 4) : LowerRows c [""] []
  | control {c d : LowerCursor} {line lines ps} (more : c.stage ≠ 4) (full : c.stop ≤ c.pc)
      (metadata : lowerControl c line = .ok d) (tail : LowerRows d lines ps) :
      LowerRows c (line::lines) ps
  | packet {c : LowerCursor} {line lines p ps} (more : c.stage ≠ 4)
      (fields : PacketFields p line c.pc) (fits : c.pc+p.size ≤ c.stop)
      (tail : LowerRows {c with pc := c.pc+p.size, count := c.count+1} lines ps) :
      LowerRows c (line::lines) (p::ps)

theorem LowerRows.read {c lines ps} (ok : LowerRows c lines ps) (acc : ByteArray) :
    readTail lines c acc = .ok (ps.foldl appendPacket acc) := by
  induction ok generalizing acc with
  | done ended => rw [readTail,ended]; rfl
  | control more full metadata _ ih =>
    simp only [readTail,beq_iff_eq,more,if_false,Nat.not_lt_of_ge full,metadata]
    exact ih acc
  | @packet c line lines p ps more fields fits tail ih =>
    have pos := (packet_size p).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pos
    have lt : c.pc < c.stop := by omega
    have size : (ByteArray.mk p.bytes.toArray).size = p.size := by
      simp only [ByteArray.size,List.size_toArray,(packet_size p).1]
    simp only [readTail,beq_iff_eq,more,if_false,lt,if_true,packet_roundtrip fields fits,
      size,List.foldl_cons]
    exact ih _

theorem Output.packet_text (o : Output) :
    (o.sites.toList.flatMap Site.code).foldl appendPacket ByteArray.empty = o.text := by
  rw [Output.text,← Array.foldl_toList]
  change _ = o.sites.toList.foldl _ ByteArray.empty
  generalize o.sites.toList = ss
  generalize ByteArray.empty = acc
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih => rw [List.flatMap_cons,List.foldl_append,List.foldl_cons,ih]

structure LowerGrammar (m : Module) (o : Output) : Prop where
  records : ∃ head lines, (printLower m o).splitOn "\n" = head::lines ∧
    lowerHeader head = .ok o.link.start ∧
    LowerRows {pc := o.link.start, stop := o.link.start} lines (o.sites.toList.flatMap Site.code)

theorem parse_lower_roundtrip {m o} (grammar : LowerGrammar m o) :
    readLower (printLower m o) = .ok o.text := by
  obtain ⟨head,lines,split,h,rows⟩ := grammar.records
  simp only [readLower,split,h,bind,Except.bind,rows.read,Output.packet_text]

end Dual
