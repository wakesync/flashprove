-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceText.lean: the served model and its judges in one game, under all keys. After KL/FinalKeyedText. -/
import KL.FinalOnceJudgeAny
import KL.FinalKeyedText
namespace KL
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
namespace AnyFiles
open Counted
variable {N O V I : Type} [DecidableEq N] {more more' : Bytes → List HashCore.Dig} (sub : ∀ x, more x ⊆ more' x)
include sub
omit [DecidableEq N] in
theorem narrower {H} : HashCore.Game.Good (places more') H → HashCore.Game.Good (places more) H := (Final.Keyed.Brought.fewer fun x => List.append_subset.2 ⟨List.subset_append_left .., List.Subset.trans (sub x) (List.subset_append_right ..)⟩).2
/-- A game may watch more places. -/
theorem Roster.wider {M : I → Member N O V} {round total fine Known} (R : Roster M round total fine more Known) : Roster M round total fine more' Known :=
  have wide {d x} (m : d ∈ HashCore.Game.places (places more) x) : d ∈ HashCore.Game.places (places more') x := by
    simp only [HashCore.Game.places, places, List.mem_append] at m ⊢; exact m.imp_right (.imp_right (sub x ·))
  have n {H} := @narrower _ _ sub H
  { R with
    early := fun i σ k e L H g => R.early i σ k e L H (n g), sides := fun i j σ b l L g => R.sides i j σ b l L (n g), points := fun i j σ b L g => R.points i j σ b L (n g), tops := fun i j σ L g => R.tops i j σ L (n g)
    keys := fun i k m => let q := R.keys i k m; ⟨q.1, fun r => wide (q.2.1 r), q.2.2.1, fun r d L H g => q.2.2.2 r d L H (n g)⟩, parts := fun i j L g => R.parts i j L (n g)
    onceKeys := fun i b k m => let q := R.onceKeys i b k m; ⟨q.1, fun σ l r e => wide (q.2.1 σ l r e), q.2.2.1, fun r d L H g => q.2.2.2 r d L H (n g)⟩, onceParts := fun i j b s L g => R.onceParts i j b s L (n g) }
omit sub in
theorem Member.Brief.hold {m : Member ℕ O V} {n k c} (B : m.Brief n k c) (cs files) : Few (holdBy (m.onceKey false) (m.onceKey true) m.pieces m.model m.guard m.link m.link' cs files) (n + 2 * k + 9) Any := by
  obtain ⟨a, b, l, x, y, z, u, v, le⟩ := B
  refine Counted.step (few_key _) (fun _ _ => Counted.step (few_key _) (fun _ _ => Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => ?_) (by omega)) (by omega)) (by omega)
  refine Counted.step (a := 35 + 2 * a + l + k + Nat.clog 2 m.model.copies) (P := Any) (Counted.step (few_held x.1 u.1 y.1 ..) (fun _ p => Counted.mono (p ..) (fun _ _ => trivial) (by omega)) (by omega)) (fun _ _ => ?_) (by omega)
  exact Counted.step (a := 35 + 2 * b + l + k + Nat.clog 2 m.guard.copies) (P := Any) (Counted.step (few_held x.2 u.2 y.2 ..) (fun _ p => Counted.mono (p ..) (fun _ _ => trivial) (by omega)) (by omega)) (fun _ _ => done trivial) (by omega)
end AnyFiles
namespace Final
/-- The seals of both one-time programs, and both one-time proofs with their links under the keys. -/
def PickedJudge.holdUnder (picked : PickedJudge) (ids : Commitment × Commitment) (seals : Guarded.Seals) (files : ProofFiles × LinkFiles) : Check Unit := let P := picked.protocols; let S := picked.kernel
  S.takeOnce picked.onceFrame false (seals false) >>= fun _ => S.takeOnce picked.onceFrame true (seals true) >>= fun _ => liftM (drawString P.randomString) >>= fun string =>
  Paths.Once.whole P.model P.modelLink (S.onceKey false (seals false)) string ids.1 files.1.weights files.2.1 files.1.names >>= fun _ =>
  Paths.Once.whole picked.safeguardPart P.safeguardLink (S.onceKey true (seals true)) string ids.2 files.1.safeguardWeights files.2.2 files.1.safeguardNames >>= fun _ => pure ()
/-- The check of klv judge with hold= under all seals. -/
def PickedJudge.onceHold (picked : PickedJudge) (ids : Commitment × Commitment) (seals : Guarded.Seals) (files : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm Bool :=
  do pure ((← picked.onceTie) && (← (picked.holdUnder ids seals files).run.underRule endRule).isSome)
instance someTagged : Inhabited Tag := ⟨⟨.replicate 64 0, List.length_replicate⟩⟩
namespace Once
variable (judges : ℕ)
/-- As without keys, but all proofs bring tags and seals. Readings name neither. -/
def bitCheckOfTheText : BitCheck (ToldAhead judges) where
  ClientFiles := (bitCheckOfAnyFiles.ClientFiles ⊕ Fin judges × Σ picked : BringsJudge, picked.1.outer.Proof) ⊕ (Fin judges × BringsJudge) × Guarded.Seals × ProofFiles × LinkFiles
  Shared := (bitCheckOfAnyFiles.Shared ⊕ Fin judges × Σ picked : BringsJudge, picked.1.outer.Proof) ⊕ Fin judges × PickedJudge
  Evidence := List Bytes
  Reading := (Final.bitCheckOfTheText judges).Reading
  shared := .map (.map bitCheckOfAnyFiles.shared fun (j, files) => (j, ⟨files.1, files.1.1.onceBitCheck.shared files.2⟩)) (fun x => (x.1.1, x.1.2.1))
  slot := Sum.elim (bitCheckWithJudge.slot ∘ .map id (·.2)) fun _ => 0
  check told prompt output
    | .inl (.inl files) => bitCheckOfAnyFiles.check (told.1, told.2.safeguard) prompt output files
    | .inl (.inr (j, files)) => bitCheckWithJudge.check (told.1, told.2.safeguard, told.2.judge j) prompt output (.inr files)
    | .inr ((j, picked), files) => picked.1.onceHold (told.2.judge j) files.1 files.2
  read told
    | .inl (.inl shared), evidence => do pure (Option.map (fun r => .inl (.inl ⟨r.1.1, r.2⟩)) ∘ (← bitCheckOfAnyFiles.read (told.1, told.2.safeguard) shared evidence))
    | .inl (.inr (j, shared)), evidence => do
      pure (Option.map (.inl ∘ .map (fun r => ⟨r.1.1, r.2⟩) (j, ·)) ∘ (← bitCheckWithJudge.read (told.1, told.2.safeguard, told.2.judge j) (.inr shared) evidence))
    | .inr which, _ => pure fun _ => some (.inr which)
variable {judges} in
/-- The answers without tags and seals. -/
def unsealed (answers : Answers (bitCheckOfTheText judges)) : Answers (Final.bitCheckOfTheText judges) := answers.map fun ((prompt, output, files, evidence), seen) =>
  ((prompt, output, files.map (.map (fun π => ⟨π.1.1, π.2.1.1, π.2.2.2⟩) fun (j, π) => (j, π.1.1, (), π.2.2.2)) (fun ((j, picked), files) => ((j, picked.1), files.2)), evidence), seen)

namespace Brought
open Final.Proof Counted AnyFiles Guarded
open Keyed.Brought (more tagF tagV)
theorem vouchedAt (q : Seat (Stool ⊕ BringsJudge)) : ((taggedBy (programs' · |>.1) q.1).tagged (either q.1.1).1.batch.length).Vouched (1 / 2 ^ 128) perCheck :=
  have k := Keyed.Brought.programs (either_placed · |>.toSeated) programs_eq q.1.1; tagV (k.1.onceTagged _) _ (k.2.1.onceTagged _)
theorem formedAt (i) : (programs' i).1.FormedOnce := by have := formedOnce either_placed i; cases i <;> exact this
theorem leafy (q) : Leafy (member either programs' q).protocol := by
  have k := Keyed.Brought.programs (either_placed · |>.toSeated) programs_eq q.1.1
  have r := Guarded.Vouched.regular (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) ((programs' q.1.1).2, q.2.1) (vouchedAt q)
  have a := r.model.rounds; have b := (r.safeguard _ rfl).rounds
  have one g direct (old : ∀ s o, Rounds.RegularTrees (direct s o)) s o : (roundsBy (((taggedBy (programs' · |>.1) q.1).tagged (either q.1.1).1.batch.length).halfAt g) (stamps either programs' q g) direct s o).RegularTrees := by
    cases e : stamps either programs' q g; · exact old s o
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨has, -⟩ := Option.ite_none_right_eq_some.1 e
    show Rounds.RegularTrees (ite ..); split; swap; · trivial
    unfold System.onceRounds; split; swap; · trivial
    intro found
    obtain ⟨-, v, e, c, -⟩ := Programs.FormedOnce.calm (S := ((taggedBy (programs' · |>.1) q.1).tagged (either q.1.1).1.batch.length).halfAt g s) (by have := (formedAt q.1.1).1 g has; cases g <;> exact this) _ (Iop.isSecond o) _
    dsimp only; rw [e]; exact (c.regular (bound := ⊤) (errors := []) (System.low _ _ _) nofun).trees
  refine ⟨⟨⟨(a false).1, (a false).2.1, one false _ (a false).trees.2.2⟩, by rintro _ ⟨⟩; exact ⟨(b false).1, (b false).2.1, one true _ (b false).trees.2.2⟩, fun s o x y => ?_⟩, (a true).trees, by rintro _ ⟨⟩; exact (b true).trees⟩
  show Rounds.RegularTrees (Option.elim (Keyed.Brought.stamp either (q.1.1, q.2)) _ _)
  cases Keyed.Brought.stamp either (q.1.1, q.2); · exact ((r.online o).2 ..).trees
  show Rounds.RegularTrees (ite ..); split; swap; · trivial
  obtain ⟨-, v, e, c, w⟩ := (tagF (k.1.onceTagged ((programs' q.1.1).1.tagsBy q.1.2)) (either q.1.1).1.batch.length).calm _ (Iop.isSecond o) _
  exact e ▸ (c.regular' (bound := ⊤) (errors := []) (fun j => (Pair.work_le _ _ j).1.trans (by omega)) w nofun).trees
theorem holding (x : BringsJudge) (z y) : let M := member either programs' ((.inr x, z), y)
    ∀ σ a d y, (M.tied σ false a d y → (M.extract a).isSome) ∧ (M.tied σ true a d y → (M.extract' a).isSome) := by
  have v := vouchedAt ((.inr x, z), y)
  refine fun σ a d _ => ⟨fun t => ?_, fun t => ?_⟩
  · exact Option.isSome_iff_exists.2 ⟨⟨_, clip_clip _ _, (t ⟨_, Guarded.itself ..⟩).1⟩, dif_pos _⟩
  · have blind := v.blind _ (clip_clip _ _ : clip _ (Guarded.loaded (Guarded.half (fun q : Seat _ => (taggedBy (programs' · |>.1) q.1).tagged (either q.1.1).1.batch.length) ((.inr x, z), y) σ true) ((a.headD []).take 32) ((a.headD []).drop 32) a.tail) = _)
    exact Option.isSome_iff_exists.2 ⟨⟨_, clip_clip _ _, blind.1.2 (t ⟨_, Guarded.itself ..⟩).1.1⟩, dif_pos _⟩
theorem hold_few (q c files) : let M := member either programs' q; Few (holdBy (M.onceKey false) (M.onceKey true) M.pieces M.model M.guard M.link M.link' c files) Proof.asked Any := by
  have k := Keyed.Brought.programs (either_placed · |>.toSeated) programs_eq q.1.1
  have B := sealedOnce_brief (A := fun q : Seat _ => (taggedBy (programs' · |>.1) q.1).tagged (either q.1.1).1.batch.length) (m := fun q => ((programs' q.1.1).2, q.2.1)) (wide := fun q => Final.Proof.wide (either q.1.1))
    (z := fun _ => some ⟨[], [], []⟩) (Knows := fun _ _ => True) (y := stamps either programs') (Sees := Sees either) (i := q) (vouchedAt q).passes (fun _ _ => tagF (k.1.onceTagged _) _) rfl fun b t e => by
      obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨h, -⟩ := Option.ite_none_right_eq_some.1 e
      have := (formedAt q.1.1).1 b h; cases b <;> exact this
  exact few_le (B.hold c files) (by have : ((taggedBy (programs' · |>.1) q.1).tagged (either q.1.1).1.batch.length).calls ≤ 2 ^ 48 := k.2.2; unfold Proof.asked; omega)
/-- The check of a judge's one-time files is the member's. -/
theorem holdAt (x : BringsJudge) (t y) (n : x.1.batch.length = 128 ∧ ∀ b, (Tie.halfAt x.1.schedules b).bound.length = 192) (h c files) : let M := member either programs' ((.inr x, t), y)
    Check.at h (x.1.holdUnder c t files) = Check.at h (holdBy (M.onceKey false) (M.onceKey true) M.pieces M.model M.guard M.link M.link' c files) := by
  have e : stamps either programs' ((.inr x, t), y) = x.1.kernel.stampBy x.1.onceFrame t := funext fun b => if_pos ⟨n.2 b, n.1⟩
  obtain ⟨P, a, a', -⟩ := model_at (S := fun _ : Unit => x.1.kernel) (m := fun _ => ()) (wide := fun _ => Final.Proof.wide (either (.inr x))) (front := x.1.batch.length) (frame := fun _ => x.1.indexFrame) (frames := fun _ => x.1.onceFrame) h () t y.1 y.2 (G := x.2.2.1)
  obtain ⟨Q, b, b', -⟩ := guard_at (S := fun _ : Unit => x.1.kernel) (m := fun _ => ()) (wide := fun _ => Final.Proof.wide (either (.inr x))) (front := x.1.batch.length) (frame := fun _ => x.1.indexFrame) (frames := fun _ => x.1.onceFrame) h () t y.1 y.2 (G := x.2.2.1)
  intro M
  let N := underAll (fun _ : Unit => (x.1.kernel : Guarded p128)) (fun _ => ()) (fun _ => Final.Proof.wide (either (.inr x))) x.1.batch.length (fun _ => x.1.indexFrame) (fun _ => x.1.onceFrame) (((), t), y)
  have same : holdBy (M.onceKey false) (M.onceKey true) M.pieces M.model M.guard M.link M.link' c files = N.takes (some false) >>= fun _ => N.takes (some true) >>= fun _ => liftM (drawString x.1.kernel.index.pieces) >>= fun s =>
      Paths.Once.whole N.model N.link (heldBy N.model N.link (N.onceKey false)) s c.1 files.1.weights files.2.1 files.1.names >>= fun _ =>
      Paths.Once.whole N.guard N.link' (heldBy N.guard N.link' (N.onceKey true)) s c.2 files.1.safeguardWeights files.2.2 files.1.safeguardNames >>= fun _ => pure () := by
    unfold M N member underAll sealedOnce Guarded.stamped; simp only [e]; rfl
  rw [same, PickedJudge.holdUnder]
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some]
  erw [a, b, a', b']
  cases Check.at h (N.takes (some false)); · rfl
  cases Check.at h (N.takes (some true)); · by_cases P <;> simp [*]
  by_cases P <;> by_cases Q <;> simp only [*, if_true, if_false, Option.bind_some, Option.bind_none] <;> first | rfl | simp
theorem summedUp {q n j a : ℕ} (few : a ≤ 2 ^ 49) : (0 + 1 : ℕ) * (q * up (1 / 2 ^ 128) + n * ((138 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)))) + setupError +
    collisionErrorAt (10 + 43 + 2 * j) (q + n * a) + 1 / 2 ^ 250 ≤ Keyed.errorForTheText j q n := by
  have u : (138 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)) ≤ 1 / 2 ^ 119 :=
    le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono (show (138 / 2 ^ 128 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) : ℚ≥0) ≤ 1 / 2 ^ 119 by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]))
  have b : collisionErrorAt (10 + 43 + 2 * j) (q + n * a) ≤ (4 + j) * collisionError (q + n * 2 ^ 49) := by
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_cast; rw [show max 5 5 + 11 = 16 from rfl]; omega
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_right (add_le_add (le_of_eq (by simp [up, div_eq_mul_inv]) : _ ≤ (q / 2 ^ 128 : ℝ≥0∞)) (mul_le_mul_right u _)) _) le_rfl) b) le_rfl).trans ?_
  unfold Keyed.errorForTheText Keyed.errorForAnyFiles; simp only [div_eq_mul_inv]
  exact le_of_eq (by push_cast; ring)
end Brought
end Once
end Final
end
end KL
