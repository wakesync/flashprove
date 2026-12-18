-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalServe.lean: a network under a spec, on requests. -/
import KL.EvalRunBlocks
import KL.EvalShow
import KL.DslCheck
import KL.DslFits
import KL.EvalRequireSame
namespace KL.Eval
open Dsl
variable {S : Scheme} (N : Network S) (spec : Spec)
/-- All that makes a member but the ranges. -/
def Network.fits : Bool := spec.families.any fun family => (N.seek family).found ≠ [] ∧ (family.requires ++ spec.requires).all Cost.shaped ∧ spec.Affords family N.written
theorem Network.fits_iff : N.fits spec ↔ ∃ family ∈ spec.families, N.Instantiates family ∧ Require.Meets N.written spec family := by
  simp only [fits, List.any_eq_true, decide_eq_true_eq, seek_iff, Require.meets_iff_shaped]
theorem Network.fits_ok (h : N.fits spec) : ∃ family ∈ spec.families, N.Instantiates family ∧ Require.Meets N.written spec family := (N.fits_iff spec).1 h
def Network.serving [Serial S] (texts : List (List ℕ)) : Run := N.runOn spec.depth (texts.map (N.pass spec.depth))

/-! ## Reading and printing (untrusted) -/
open Lean (Json toJson)
def Network.misfit : String := "; ".intercalate <| spec.families.map fun family => let o := N.seek family
  if o.found ≠ [] then "a require line" else o.miss.elim "" fun x => s!"{".".intercalate (x.place.map (·.2))}: {x.wanted.brief.take 200} is due, not {x.found.brief.take 200}"
def Request.read (line : String) : Except String Request := do
  let j ← Json.parse line; let seed := (← j.getObjValAs? String "seed").toList.map "0123456789abcdef".toList.idxOf
  need (seed.length = 64 ∧ ∀ x ∈ seed, x < 16) "a seed has 32 bytes"
  pure ⟨← field {} j "prompt", ← field {} j "reply", Nat.ofDigits 256 ((List.range 32).map fun i => 16 * seed[2 * i]! + seed[2 * i + 1]!), ← field {} j "temperature", none, none, false⟩
/-- The line of ./fp eval --gaps: levels are printed as the bounds that they give. -/
def Answer.line (x : Answer) (R : Run) (B : ConstraintSet) (r : Request) (bits : List (String × Bool)) : String := let m := r.reply.length
  let bound (step most : ℕ) (level : Option (Option ℕ)) := toJson (level.map (·.elim most (min most <| · * step)))
  let score := B.rules.head?.map fun D => [bound (m + D.padding) (m * D.clip) x.sum, bound (1 + m / D.outlier_interval) m x.outliers, toJson x.ends.toNat]
  let logits := String.join ((List.range m).map fun j => let row := R.logits (r.prompt ++ r.reply.take j); toString ((List.range R.vocab).map row))
  (Json.mkObj [("score", toJson score), ("bits", toJson (bits.map fun y => (y.1, y.2.toNat))), ("gaps", toJson ((List.range m).map x.gaps)),
    ("logits", hexOf (Run.Blake2b.Spec.blake2b #[] logits.toUTF8.data 16).toList)]).compress
/-- Texts, and folders of the files that they name. A judge's model is such a file, with the tag of its digest ahead. -/
def readSpec (paths : List String) : IO (Except String (Spec × (String → Spec))) := do
  let folders ← paths.filterM fun path : String => System.FilePath.isDir path
  let data ← folders.flatMapM fun folder : String => do (← System.FilePath.readDir folder).toList.filterMapM fun x => (String.fromUTF8? <$> IO.FS.readBinFile x.path) <|> pure none
  let texts ← (paths.filter (· ∉ folders)).mapM fun path : String => IO.FS.readFile path
  let files := readFiles data; let read (texts : List String) (more : List Constraints := []) : Except String Spec := do let spec ← readWritten texts; spec.check files; pure ({ spec with blocks := spec.blocks ++ more }.resolved files)
  pure do
    let spec ← read texts
    let judges ← spec.judges.mapM fun (_, x) => match files.lookup x.model with | some (.atom (.text file)) => (x.model, ·) <$> read [(file.drop tag.length).toString] [{ start_token := x.start_token.elim (.word "any") (.int ·), items := [], flag := none, reveal := [] }] | _ => throw s!"no file 0x{x.model}"
    pure (spec, fun digest => (judges.lookup digest).getD { families := [] })
end KL.Eval
