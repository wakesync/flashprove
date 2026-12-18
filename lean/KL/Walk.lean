-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Walk.lean: from a spec to the line-up that proves it, or the first thing that isn't offered. -/
import KL.DslWalkClass
import KL.DslWalkOffers
import KL.DslWalkFloats
import KL.DslWalkTen
import KL.TenBare
import KL.SaysFixWords
namespace KL.Dsl
open Walk KL.Ends
/-- A key's line-up without plans, widths and the cut of the vocabulary. -/
def _root_.KL.Ends.Lineup.bare : Lineup → Lineup | .ten S | .every ⟨S, _⟩ .. => .ten S.bare | U => U.stripped
def apart (U V : Lineup) : String := let words (x : Lineup) := ((Parse.put x).replace ";" " ").splitOn " "; let a := words U; let b := words V; let n := (a.zip b).findIdx fun q => q.1 ≠ q.2
  let near (l : List String) := (" ".intercalate ((l.drop (n - 2)).take 6)).take 300
  s!"from word {n} of the line-up its rules have «{near a}», and the spec gives «{near b}»"
namespace Spec
variable (spec : Spec)
/-- **The walk** reads the text alone, with its files put in. -/
def walk : Except String Lineup := match spec.families with
  | [] => Walk.refuse "model" "there is none"
  | [model] => if model.scheme = .real then Walk.refuse "numerics" "real describes a source and isn't proved" else if model.scheme = .bf16 ∨ spec.folded then do
      Walk.need (model.requires ++ spec.requires = []) "require" "is offered with range_check = commit_proof, int_hybrid and int_general"
      if spec.folded then .ten <$> model.ten else model.floats
    else spec.framed
  | _ => spec.framed
/-- On the spec as written: variants share one frame. -/
def paired : Except String Unit := spec.families.forM (·.paired)
/-- With numbers in the rules, keys also ask this. -/
def keyed : Except String Unit := if ¬spec.folded then pure () else spec.families.forM fun model => do
  Walk.need ((model.valuesOf "Attention" []).all fun x => !(x.field "q_spectral_bound").isWord "none") "Attention.q_spectral_bound" "none is offered in toys alone"
  Walk.need (!model.value.parts.any (·.isNode "bit_curve")) "bit_curve" "is offered in toys alone"
  Walk.need (model.depth ≤ 254 ∧ 1024 ≤ model.context) "model" "offered: up to 254 layers, and a context from 1024"
/-- What planner and cards take beyond that. No theorem reads it. -/
def carded : Except String Unit := spec.keyed *> spec.families.forM fun model => if spec.floating then model.gathered.cards.forM fun q => Walk.need q.1 q.2.1 q.2.2 else if ¬spec.folded then
    (model.valuesOf "Mamba2" []).forM fun x => match x.field "heads", x.field "groups" with | .int a, .int b => Walk.need (a / b ∈ [2, 4, 8, 16]) "Mamba2.heads" "offered: 2, 4, 8 or 16 a group" | _, _ => pure () else
  [("model", "vocab", 32, 2 ^ 18), ("model", "d_model", 256, 5632), ("Attention", "heads", 2, 254), ("Attention", "kv_heads", 2, 254), ("MoE", "experts", 8, 1024)].forM fun (name, key, step, most) =>
    (if name = "model" then [model.field key] else model.valuesOf name [key]).forM fun x => discard (Walk.size s!"{name}.{key}" x step most step)
/-- **The rules of a key are the walk's**, but for plans, widths of tables and the cut of the vocabulary, and its requests lie within the context. -/
def derives (T : Klv.Papers) (L : Bridge.Setup) (fixes : Says.Fix.Fixes) : Except String Unit := do
  let U ← spec.walk; let rows := Says.rows T L
  let same : Bool := L.lineup.bare.bytes = U.bytes ∧ fixes.idle
  Walk.need same "key" (if same then "" else apart L.lineup.bare U)
  Walk.need (T.terms.upTo rows ≤ spec.context) "key" s!"{rows} rows pass the context"
  spec.offered
  Walk.need (spec.folded → T.terms.start.isSome) "start_token" "any isn't offered beside range_check = keygen; offered: a token"
  spec.keyed
  Walk.need (U matches .menu .. → spec.serves rows) "key" s!"a length of {rows} isn't offered, or no line require activations has its weights"
variable {spec}
theorem walk_ok {U} (h : spec.walk = .ok U) : (∃ model, spec.families = [model] ∧ model.requires ++ spec.requires = [] ∧
    ((spec.folded ∧ ∃ S, model.ten = .ok S ∧ U = .ten S) ∨ model.scheme = .bf16 ∧ model.floats = .ok U)) ∨ spec.framed = .ok U := by
  unfold walk at h; split at h; · cases h
  swap; · exact .inr h
  split at h; · cases h
  split at h; swap; · exact .inr h
  rename_i e _ k; obtain ⟨_, a, h⟩ := bind_ok h; refine .inl ⟨_, e, of_decide_eq_true (need_ok a), ?_⟩
  split at h; swap; · exact .inr ⟨k.resolve_right ‹_›, h⟩
  refine .inl ⟨‹_›, ?_⟩; revert h; cases Model.ten _ <;> rintro ⟨⟩; exact ⟨_, rfl, rfl⟩
theorem derives_ok {T L fixes} (h : spec.derives T L fixes = .ok ()) : ∃ U, spec.walk = .ok U ∧ L.lineup.bare.core = U.core ∧ fixes.idle ∧ T.terms.upTo (Says.rows T L) ≤ spec.context ∧ spec.offered = .ok () := by
  obtain ⟨U, a, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, c, h⟩ := bind_ok h; obtain ⟨_, d, -⟩ := bind_ok h; have b := of_decide_eq_true (need_ok b)
  exact ⟨U, a, Lineup.bytes_inj b.1, b.2, of_decide_eq_true (need_ok c), d⟩
theorem derives_start {T L fixes} (h : spec.derives T L fixes = .ok ()) (f : spec.folded) : T.terms.start.isSome := by
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, a, -⟩ := bind_ok h; exact of_decide_eq_true (need_ok a) f
end Spec
end KL.Dsl
