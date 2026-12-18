-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.OnceStamp
import Proofs.Keyed.FromHeld
import Proofs.Keyed.Once
import Proofs.Keyed.Reframed
import Proofs.Plans.Once

/-! Both commit proofs of a protocol against a kernel's, under the indexers' keys. -/

noncomputable section
namespace Proofs.Under
open Statements Proofs.Keyed KL.Paths HashCore.F128

open Lean Elab Tactic Meta in
/-- Leaves an equation between unfoldings to the kernel. -/
scoped elab "by_kernel" : tactic => liftMetaFinishingTactic fun goal => do
  let some (_, left, _) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "not an equation"
  goal.assign (← mkEqRefl left)

abbrev modelPart (S : KL.Spun p128) := (S.model.scheme.dress S.model.schemeLayout).salted
abbrev modelLink (S : KL.Spun p128) : FlashProve.Compiler.LinkProof ℕ := ⟨S.model.schemeLayout.linkLabel, S.model.scheme.rounds S.model.schemeLayout true⟩
abbrev guardPart (S : KL.Spun p128) := (S.indexScheme.dress S.guardLayout).salted
abbrev guardLink (S : KL.Spun p128) : FlashProve.Compiler.LinkProof ℕ := ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩
abbrev keyOf (has : Bool → Bool) (made : KL.Stamps) (g : Bool) : IndexKey := if has g then .of ((made g).tag, (made g).sealed) else {}

/-- The page's indexers make the keys of the kernel's, which fit. -/
structure Sides (P : HolographicProtocol) (S : KL.Spun p128) (h : Hash) (made : KL.Stamps) : Prop where
  model : P.weights.Stamped false (modelPart S) (modelLink S) h (S.keysOf made).1 (S.directOf made false) (made false).word (made false).tree
  guard : P.safeguard.Stamped true (guardPart S) (guardLink S) h (S.keysOf made).2 (S.directOf made true) (made true).word (made true).tree
  keys : P.commitKeys h = (keyOf S.hasIndex made false, keyOf S.hasIndex made true)
  points : ∀ g, S.hasIndex g → (made g).tag.1.drop 32 = ((made g).sealed.drop 32).take 32
  string : P.randomString = S.index.pieces

variable {P : HolographicProtocol} {S : KL.Spun p128} {h made}

theorem Sides.pasting (k : Sides P S h made) (frames n frame) : Pasting P (pasting (S.outer frames n frame S.bareKinds id) S.hasIndex made) h := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, k.model, k.guard, fun c l => ?_⟩
  simp only [Keyed.pasting, Outer.paste, Src.evaluate_bind, Src.evaluate_pure, P.drawString_eq, k.string, k.keys]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  dsimp only [KL.Guarded.outer]
  cases (S.keysOf made).2 <;> rfl

theorem Sides.matches {x} (k : Sides P (S.named x) h made) : let D := P.direct (P.commitKeys h); let U := S.named (x.stamped (S.tagsOf made))
    (D.weights.Matches false (modelPart U) ∧ D.weights.LinkMatches false (modelLink U)) ∧ D.safeguard.Matches true (guardPart U) ∧ D.safeguard.LinkMatches true (guardLink U) := by
  have e := KL.Spun.heldAt (S := S) x 0 [] (fun _ => []) made
  have a := congrArg (·.1) e; have b := congrArg (·.2.1) e; have c := congrArg (·.2.2.1) e; have d := congrArg (·.2.2.2) e
  have one := direct_matches k.model
  have two := direct_matches k.guard
  exact ⟨⟨(congrArg (Encoding.Matches _ _) a).mp one.1, (congrArg (Encoding.LinkMatches _ _) c).mp one.2⟩,
    (congrArg (Encoding.Matches _ _) (Option.some.inj b)).mp two.1, (congrArg (Encoding.LinkMatches _ _) d).mp two.2⟩

theorem Sides.pointed (k : Sides P S h made) {C : CommitmentFormat} {g} (has : C.index.isSome → S.hasIndex g) (bound) :
    Plans.Pointed C (bound ++ S.tagsOf made g) ((bif g then (P.commitKeys h).2 else (P.commitKeys h).1).sample.take 32) := fun a => by
  have e : (bif g then (P.commitKeys h).2 else (P.commitKeys h).1) = .of ((made g).tag, (made g).sealed) := by
    rw [k.keys]; cases g <;> exact if_pos (has a)
  have long := (made g).tag.2
  rw [e, KL.Guarded.tagsOf, if_pos (has a), List.length_append, long, show bound.length + 64 - 32 = bound.length + 32 by omega, ← List.drop_drop, List.drop_left,
    k.points g (has a), Top.entries_eq]
  rfl

/-- A format under other frames. -/
abbrev reformat (F : CommitmentFormat) (frame proofFrame new : Bytes) : CommitmentFormat := { F with label := frame, proofLabel := proofFrame, index := F.index.map fun _ => new }

theorem reformat_eq (F : CommitmentFormat) (frame proofFrame new) :
    ({ F.encoding with label := frame, proofLabel := proofFrame, index := F.encoding.index.map ({ · with label := new }) } : Encoding F.Secret) = (reformat F frame proofFrame new).encoding := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, index⟩ := F
  cases index <;> rfl

open Proofs.Iop in
theorem sides_of {frames F F'} (formed : S.FormedOnce) (w : Side F S frames false (modelPart S) (modelLink S)) (g : Side F' S frames true (guardPart S) (guardLink S))
    (ew : P.weights.indexer = F.encoding.indexer ∧ ∀ {a b c d}, F.encoding.Stamped false (modelPart S) (modelLink S) h a b c d → P.weights.Stamped false (modelPart S) (modelLink S) h a b c d)
    (eg : P.safeguard.indexer = F'.encoding.indexer ∧ ∀ {a b c d}, F'.encoding.Stamped true (guardPart S) (guardLink S) h a b c d → P.safeguard.Stamped true (guardPart S) (guardLink S) h a b c d)
    (string : P.randomString = S.index.pieces) : Sides P S h ((S.makeOnce frames).evaluate h) := by
  have one g : (S.makeOnce frames).evaluate h g = (S.makeOne frames g).evaluate h := by
    cases g <;> simp only [KL.Guarded.makeOnce, Src.evaluate_bind, Src.evaluate_pure, cond]
  have key {F g Secret} {part : FlashProve.Compiler.Committed ℕ Secret} {link} (B : Side F S frames g part link) : (F.encoding.indexer.evaluate h).key = keyOf S.hasIndex ((S.makeOnce frames).evaluate h) g := by
    rw [← DeterministicAlgorithm.evaluate_toSrc, B.indexer_src, Src.evaluate_bind, Src.evaluate_pure, keyOf, one]; split <;> rfl
  refine ⟨ew.2 (w.stamped formed ⟨rfl, rfl⟩ h), eg.2 (g.stamped formed ⟨rfl, rfl⟩ h), by rw [HolographicProtocol.commitKeys, ew.1, eg.1, key w, key g], fun s has => ?_, string⟩
  have taken := ((formed.1 s has).honest (frames s) h).2.1
  rw [← KL.Guarded.made_eq has] at taken
  simp only [KL.System.unsealsOnce, FlashProve.Compiler.Check.at_bind, FlashProve.Compiler.Check.at_guard, FlashProve.Compiler.Check.at_liftM, Option.bind_some, Proofs.Compiler.ite_bind,
    Option.ite_none_right_eq_some] at taken
  exact taken.2.2.1.1

open Proofs.Iop in
/-- Formats that are a kernel's, under any names and frames. -/
theorem sides_named (yes : S.passes) (pt : S.pt = KL.Word.point) (formed : S.FormedOnce) (x : KL.Names S.Mode) (frames : Bool → Bytes) {F F' : CommitmentFormat} {c c' a a'}
    (e : F = Before.formatOf S.model 0 c (fun _ => S.onceData) a) (e' : F' = Before.formatOf S.safe S.index.spare c' (S.feed · S.guardData) a') :
    Side (reformat F x.frame x.bound (frames false)) (S.named x) frames false (modelPart (S.named x)) (modelLink (S.named x)) ∧
      Side (reformat F' x.guardFrame x.guardBound (frames true)) (S.named x) frames true (guardPart (S.named x)) (guardLink (S.named x)) := by
  subst e e'
  exact ⟨side_model (S := S.named x) (c := c) (KL.Pair.passes_named _ _ yes) pt (KL.Spun.formedOnceNamed x formed) (by simp only [reformat, Before.formatOf, Option.map_map]; rfl),
    side_safe (S := S.named x) (c := c') (KL.Pair.passes_named _ _ yes) pt (KL.Spun.formedOnceNamed x formed) (by simp only [reformat, Before.formatOf, Option.map_map]; rfl)⟩

end Proofs.Under
