-- SPDX-License-Identifier: Apache-2.0
import Verify

def main (args : List String) : IO UInt32 := do
  let [ir,dump,x,a] := args | do
    IO.eprintln "usage: verify IR.jsonl LOWER.jsonl AMD64 ARM64"
    return (2 : UInt32)
  try
    let i ← IO.FS.readBinFile ir
    let d ← IO.FS.readBinFile dump
    let some input := String.fromUTF8? i | throw (IO.userError "invalid IR UTF-8")
    let some records := String.fromUTF8? d | throw (IO.userError "invalid lowering UTF-8")
    match Dual.verify input records (← IO.FS.readBinFile x) (← IO.FS.readBinFile a) with
    | .error e => IO.eprintln e; return (1 : UInt32)
    | .ok c =>
      IO.println s!"verified {x} and {a}, {c.m.funcs.size} functions, {c.out.sites.size} groups, {c.cfg.extent} text bytes"
      return (0 : UInt32)
  catch e =>
    IO.eprintln (toString e)
    return (2 : UInt32)
