-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Shell.lean: how the programs start, read and write files, and end. Not proved. -/
namespace KL.Shell
open System

/-- A fault of the other side's files: the program ends in 1. Other errors end in 3. -/
def refuse {α : Type} (why : String) : IO α := throw (.userError ("NO: " ++ why))
def wrong {α : Type} (why : String) : IO α := throw (.userError why)
/-- Only plain files are read, up to a size; a file of the other side that is too large is a no. -/
def read (file : String) (theirs := false) (most := if theirs then 2 ^ 30 else 2 ^ 36) : IO ByteArray := do
  let .ok m ← (FilePath.mk file).metadata.toBaseIO | wrong s!"{file}: no such file"
  unless m.type == .file do wrong s!"{file}: not a plain file"
  if most < m.byteSize.toNat then (if theirs then refuse else wrong) s!"{file} has over {most} bytes"
  IO.FS.readBinFile file
def text (file : String) (theirs := false) : IO String := do
  let some s := String.fromUTF8? (← read file theirs (if theirs then 2 ^ 26 else 2 ^ 30)) | (if theirs then refuse else wrong) s!"{file} isn't text"
  pure s
def lines (file : String) (theirs := false) : IO (List String) := do pure (((← text file theirs).splitOn "\n").filter (!·.all Char.isWhitespace))
def fresh (file : String) : IO Unit := do
  if ← (FilePath.mk file).symlinkMetadata.toBaseIO >>= (pure ·.isOk) then wrong s!"{file} is there already, and isn't overwritten"
  unless ← (((FilePath.mk file).parent.filter (·.toString ≠ "")).getD ".").isDir do wrong s!"{file}: no such folder"
/-- Whole or not at all, and over no other file. -/
def write (file : String) (a : ByteArray) : IO Unit := do
  let part := s!"{file}.{← IO.Process.getPID}.part"
  let h ← IO.FS.Handle.mk part .writeNew
  try h.write a; h.flush; IO.FS.hardLink part file finally IO.FS.removeFile part
/-- Names are printed, and may not spell lines. -/
def plain (words : List String) : IO Unit := if words.any (·.toList.any fun c => c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat < 160 ∨ c.toNat / 2 = 0x1014) then wrong "a word has a control character" else pure ()
/-- KEY=VALUE words. Each key is one of these, and comes once. -/
def keyed (keys : List String) (words : List String) : IO (List (String × String)) := do
  plain words
  let l := words.map fun s => let l := s.splitOn "="; (l.headD "", "=".intercalate l.tail)
  for (k, v) in l do
    unless k ∈ keys do wrong s!"{k}= isn't an option here"
    if v = "" ∨ 1 < (l.map (·.1)).count k then wrong s!"{k}= is empty or comes twice"
  pure l

def proc (file : String) : IO (List String) := do pure ((← IO.FS.readFile file <|> pure "").split (fun c => c.isWhitespace ∨ c = ':') |>.toList.map (·.toString) |>.filter (· ≠ ""))
def after (l : List String) (k : String) : Option String := (l.dropWhile (· ≠ k))[1]?
/-- The processors that this program may use, if the system tells. -/
def processors : IO (Option Nat) := do
  let some l := after (← proc "/proc/self/status") "Cpus_allowed_list" | return none
  let n := ((l.splitOn ",").map fun r => match (r.splitOn "-").map (·.toNat?.getD 0) with | [a, b] => b + 1 - a | _ => 1).sum
  pure (some (match (← proc "/sys/fs/cgroup/cpu.max").map (·.toNat?) with | [some q, some p] => min n (q / p + 1) | _ => n))
def spent (pid : UInt32) : IO String := do pure (toString (((← proc s!"/proc/{pid}/stat").drop 13).take 2))
/-- A closed pipe doesn't change how the program ends. -/
def last (l : String) : IO Unit := (do IO.println l; (← IO.getStdout).flush) <|> pure ()
/-- Waits for the end, and ends a child that has used no processor for ten minutes. -/
partial def watch {c} (child : IO.Process.Child c) (seen : String) (still pause : Nat) : IO (Option UInt32) := do
  if let some code ← child.tryWait then return some code
  IO.sleep pause.toUInt32
  let now ← spent child.pid; let still := if now = seen ∧ now ≠ "[]" then still + pause else 0
  if 600000 < still then child.kill; discard child.wait; return none
  watch child now still (min 200 (pause + 5))
partial def relay (h : IO.FS.Handle) (stop : IO Unit) (all : Bool) : IO Unit := do
  let l ← h.getLine <|> pure "?\n"
  if l.isEmpty then return
  if all ∨ ¬ ["PANIC", "INTERNAL PANIC", "Stack overflow", "backtrace", "Error: ", "libc++abi", "\n"].any (fun p : String => l.startsWith p) then IO.eprint l <|> pure ()
  if l.startsWith "INTERNAL PANIC" then stop
  relay h stop all
/-- The program runs in a second process with deep stacks, and whatever ends it is told in one line. It ends in 0, 1 or 2 only if the program does. -/
def launch (program : FilePath) (args : List String) : IO UInt32 := do
  let memory := ((after (← proc "/proc/meminfo") "MemTotal").bind (·.toNat?)).getD 32000000
  let unset (k : String) (v : Option String) : IO (String × Option String) := do pure (k, (← IO.getEnv k) <|> v)
  let env := #[("KL_INNER", some "watched"), ("LEAN_BACKTRACE", some "0"), ("LEAN_ABORT_ON_PANIC", none), ← unset "LEAN_STACK_SIZE_KB" (toString (min 16000000 (memory / 8 * 7))),
    ← unset "LEAN_NUM_THREADS" ((← processors).map toString), ← unset "MIMALLOC_PURGE_DELAY" "1000", ← unset "MIMALLOC_ARENA_RESERVE" "64GiB"]
  let child ← IO.Process.spawn { cmd := program.toString, args := args.toArray, env, stdin := .piped, stderr := .piped }
  let errors ← IO.asTask (prio := .dedicated) (relay child.stderr child.kill ("-v" ∈ args))
  let code ← watch child "" 0 1
  discard (IO.wait errors)
  if let some c := code then if 40 ≤ c ∧ c ≤ 45 then return c - 40
  last s!"NO ANSWER: the check {code.elim "stood still and was ended" (s!"ended early (code {·}), most often for want of memory or under ulimit -v")}"; return 3
def start (run : List String → IO UInt32) (args : List String) : IO UInt32 := do
  if (← IO.getEnv "KL_INNER").isSome then
    if (← IO.getEnv "KL_INNER") = some "watched" ∧ (← IO.getEnv "LEAN_NUM_THREADS") ≠ some "0" then discard <| IO.asTask (prio := .dedicated) do discard (← IO.getStdin).getLine; (IO.Process.forceExit 9 : IO Unit)
    let code ← try plain args *> run args catch e => let s := toString e; if s.startsWith "NO: " then last s; pure 1 else last s!"NO ANSWER: {s}"; pure 3
    let code ← (do (← IO.getStdout).flush; pure code) <|> pure 3
    if (← IO.getEnv "KL_INNER") = some "watched" then IO.Process.forceExit (40 + code.toUInt8) else return code
  launch (← IO.appPath) args
end KL.Shell
