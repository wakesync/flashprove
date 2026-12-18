-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSetsSound.lean: statements 1 to 3 for several kits of rooms on one commitment to the weights, in one game with one extractor. -/
import KL.SetsFrame
import KL.SetsAmong
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- One kit has one model. -/
theorem oneModel_alone {kinds : Fin 1 → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) : OneModel (last := 0) sets :=
  ⟨⟨fun | 0 => rfl, fun | 0 => fun _ => rfl, fun | 0, 0 => fun w => ⟨w, rfl⟩⟩, fun | 0 => rfl⟩
variable {sets}
/-- So have kits under one frame whose statements fix no part, short of a collision, if they have one function. -/
theorem oneModel_ofUnfixed (frame : ∀ kit, ((sets kit).files 0).schedules.model.frame = ((sets 0).files 0).schedules.model.frame)
    (noCollision : let text kit := let files := (sets kit).files 0; reading files.schedules files.layout false; ∀ kit, hexDigest (text 0) = hexDigest (text kit) → text 0 = text kit)
    (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (function : ∀ kit, Same sets kit 0) : OneModel sets := ⟨oneFrame_ofUnfixed frame noCollision free, function⟩
theorem Weights.ext {a b : Weights sets} {kit} (e : a.1 kit = b.1 kit) : a = b :=
  Subtype.ext (funext fun i => Subtype.ext ((a.2 i).trans ((a.2 kit).symm.trans ((congrArg (·.1) e).trans ((b.2 kit).trans (b.2 i).symm)))))
theorem Proof.found {c log} {w : Weights sets} : extractor sets c log = some w ↔ (sets 0).extractor c log = some (w.1 0) := by
  refine ⟨fun m => ?_, fun m => (congrArg (Option.bind · _) m).trans ((dif_pos ⟨w, rfl⟩).trans (congrArg some (Weights.ext (Exists.choose_spec (p := fun v : Weights sets => v.1 0 = w.1 0) _))))⟩
  obtain ⟨x, a, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨k, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m
  exact a.trans (congrArg some k.choose_spec.symm)
theorem Proof.back (files : PublicFiles) (U : ServiceTypes) (c log) {proof} (w : files.Weights) (m : w.1 ∈ (Guarded.weightsOf (Klv.pairOf files.schedules files.layout) U proof c log).map (·.1)) : files.extractor c log = some w := by
  obtain ⟨w, k⟩ := w; obtain ⟨_, u, e⟩ := Option.map_eq_some_iff.1 m
  obtain ⟨x, a, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 u; cases e
  exact Option.bind_eq_some_iff.2 ⟨x, a, dif_pos k⟩
/-- Where all kits have one function, naming it says nothing. -/
theorem validAs_iff (function : ∀ kit, Same sets kit 0) (meant) : TakesAs sets meant = Takes sets ∧ ValidAs sets meant = ValidOutput sets ∧ verifyAs sets meant = verify sets := by
  have k kit : Same sets kit meant := (function kit).trans (function meant).symm
  have t : TakesAs sets meant = Takes sets := by funext p o; simp only [TakesAs, Takes, k, true_and]
  exact ⟨t, by funext w p o; simp only [ValidAs, ValidOutput, k, t, forall_const], by funext c p o π; exact if_pos (k _)⟩
section
variable (one : OneFrame sets)
include one
/-- The weights of any kit are weights of all. -/
theorem spread (kit) (weights : (sets kit).Weights) : ∃ all : Weights sets, all.1 kit = weights := by
  choose v e using fun j => one.format kit j weights
  exact ⟨⟨v, fun j => (e j).trans (e 0).symm⟩, Subtype.ext (e kit)⟩
theorem Proof.moves {i j c log} (w : Weights sets) (m : (sets i).extractor c log = some (w.1 i)) : (sets j).extractor c log = some (w.1 j) := by
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  have k := vectors one i j U f c log
  exact back ((sets j).setup 0) U c log _ (k.symm.trans (((Final.Proof.extracted ((sets i).setup 0) U c log).1 _ m).trans (congrArg some ((w.2 i).trans (w.2 j).symm))))
theorem Proof.validAs {w : Weights sets} {i k p o} (same : Same sets i k) (v : (sets i).ValidOutput (w.1 i) p o) : ValidAs sets k w p o :=
  ⟨v.1.elim fun r fit => ⟨i, r, same, fit⟩, fun j r e fit => ((agree one w i j (same.trans e.symm)).2.2 p o ⟨r, fit⟩ v).2 r fit⟩
theorem Proof.lifts {i c log w} (m : (sets i).extractor c log = some w) : ∃ all, extractor sets c log = some all ∧ all.1 i = w := by
  obtain ⟨all, rfl⟩ := spread one i w; exact ⟨all, found.2 (moves one all m), rfl⟩
/-- **One frame, several functions.** Each kit extracts the same weights, and all rooms read the same tensors. Rooms of kits with one function have the same next tokens and logits, and one relation on the requests that they take. -/
theorem kitsShare (kit) : (∀ commitment log, (sets kit).extractor commitment log = (extractor sets commitment log).map (·.1 kit)) ∧ ∀ (weights : Weights sets) room, let own := (weights.1 kit).at room
    (∀ other room', own.tensors = ((weights.1 other).at room').tensors) ∧ ∀ meant, Same sets kit meant → let first := (weights.1 meant).at 0
    (((sets kit).setup room).nextToken own = (sets meant).nextToken (weights.1 meant) ∧ own.function.map (·.logits own.tensors) = first.function.map (·.logits first.tensors)) ∧
    ∀ prompt output, ((sets kit).setup room).ValidOutput own prompt output ↔ ((sets kit).setup room).WellFormed prompt output ∧ ValidAs sets meant weights prompt output :=
  ⟨fun _ _ => Option.ext fun _ => ⟨fun m => Option.map_eq_some_iff.2 (Proof.lifts one m), fun m => let ⟨w, a, e⟩ := Option.map_eq_some_iff.1 m; e ▸ Proof.moves one w (Proof.found.1 a)⟩,
    fun w r => ⟨fun j s => (Proof.tensors one kit j r s _).trans (congrArg (fun x => ((sets j).files s).layout.at .weight x x) ((w.2 kit).trans (w.2 j).symm)), fun k e =>
      ⟨⟨(Rooms.roomsAgree _ _ r).1.trans (Proof.agree one w kit k e).1, (Proof.agree one w kit k e).2.1 r 0⟩, fun _ _ => ⟨fun v => ⟨v.1, Proof.validAs one e (Rooms.Proof.valid v)⟩, fun v => v.2.2 kit r e v.1⟩⟩⟩⟩
end
variable (one : OneModel sets)
include one
theorem Proof.valid {w : Weights sets} {i p o} (v : (sets i).ValidOutput (w.1 i) p o) : ValidOutput sets w p o := (validAs_iff one.function i).2.1 ▸ validAs one.1 rfl v
/-- **The kit doesn't change what is said.** Each kit extracts the same weights, and all rooms have one function and one relation on the requests that they take. -/
theorem kitsAgree (kit) : (∀ commitment log, (sets kit).extractor commitment log = (extractor sets commitment log).map (·.1 kit)) ∧ ∀ (weights : Weights sets) room, let own := (weights.1 kit).at room; let first := (weights.1 0).at 0
    (((sets kit).setup room).nextToken own = nextToken sets weights ∧ own.function.map (·.logits own.tensors) = first.function.map (·.logits first.tensors)) ∧
    ∀ prompt output, ((sets kit).setup room).ValidOutput own prompt output ↔ ((sets kit).setup room).WellFormed prompt output ∧ ValidOutput sets weights prompt output :=
  ⟨(kitsShare one.1 kit).1, fun w r => (validAs_iff one.function 0).2.1 ▸ ((kitsShare one.1 kit).2 w r).2 0 (one.function kit)⟩
omit one in
noncomputable def Proof.some (kit) : (sets kit).Proof := (⟨0, (Final.Proof.facts _).2.1.some⟩, CodeToy.Argument.noFiles, none, none)
omit one in
noncomputable def Proof.idle (kit) : (sets kit).Prover := ⟨.done (fun _ => 0, fun _ => []), fun _ _ _ _ => .done (Proof.some kit)⟩
omit one in
theorem Proof.le (q) : Rooms.soundnessError q ≤ soundnessError last q := le_mul_of_one_le_left' le_add_self
omit one in
theorem Proof.sum (q) : ∑ _ : Fin (last + 1), Rooms.soundnessError q = soundnessError last q := by simp [soundnessError]
/-- **1.** The prover picks kit, room, places and links with its proof. -/
theorem soundness (prover : Prover sets) :
    SoundForWith (system sets prover) (extractor sets) (ValidOutput sets) (soundnessError last) ∧ BindsWith (system sets prover) (extractor sets) (soundnessError last) :=
  ⟨funext (Proof.sum (last := last)) ▸ Among.sound (B := system sets prover) (A := fun j => (sets j).system (Proof.idle j)) (·.1) (Among.move Proof.some) (fun _ _ _ π => by rw [Among.move_self]; rfl)
      (fun _ _ _ _ _ _ m v => let ⟨all, m', e⟩ := Proof.lifts one m; ⟨all, m', Proof.valid one (e ▸ v)⟩) fun j => (Rooms.soundness (sets j) _).1,
    fun a b c d e f g => (Among.binds (B := system sets prover) (A := (sets 0).system (Proof.idle 0)) (·.1 0) id (fun _ _ => rfl) (fun _ _ _ => Proof.found.2) (Rooms.soundness (sets 0) _).2 a b c d e f g).trans (Proof.le _)⟩
end KL.Final.Sets
