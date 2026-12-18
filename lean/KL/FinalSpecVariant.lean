-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpecVariant.lean: short and long bf16 open one commitment to one network. -/
import KL.FinalSpecRows
import KL.ReadVariant
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
open Dsl (Inputs)
theorem Proof.walked {T L text} {x : Inputs} (tie : x.Ties T L text) {Z b e} : (∀ n, L.lineup = .exact Z b e n → x.read.walk = .ok (.exact Z (b * e) 1 0)) ∧ ∀ n P, L.lineup = .far Z b e n P → ∃ Q, x.read.walk = .ok (.far Z (b * e) 1 0 Q) := by
  obtain ⟨V, a, k, -⟩ := Dsl.Spec.derives_ok (Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec)
  have form : (∃ F : Dsl.Floats, V = F.lineup) ∨ V matches .ten _ | .menu .. := by
    obtain ⟨_, -, -, ⟨-, _, -, rfl⟩ | ⟨-, u⟩⟩ | u := Dsl.Spec.walk_ok a
    exacts [.inr rfl, let ⟨F, _, e⟩ := Dsl.Model.floats_ok u; .inl ⟨F, e⟩, by obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok u; exact .inr rfl]
  refine ⟨fun n U => ?_, fun n P U => ?_⟩ <;> rw [U] at k <;> rw [a] <;> (obtain ⟨F, rfl⟩ | y := form; swap; · revert k y; cases V <;> simp [Lineup.bare, Lineup.stripped, Lineup.core]) <;>
    unfold Dsl.Floats.lineup at k ⊢ <;> rcases l : F.long with _ | _ <;> rcases m : F.mix with _ | K <;>
    simp only [l, m, Option.elim, if_true, if_false, Bool.false_eq_true, Lineup.bare, Lineup.stripped, Lineup.core, reduceCtorEq, Lineup.exact.injEq, Lineup.far.injEq] at k ⊢
  · rw [k.1, k.2.1]
  all_goals exact ⟨_, by rw [k.1, k.2.1]⟩
/-- **Two variants, one network.** A short and a long key under one commit text of the weights read one network off them, up to the context and the rule for scores, short of a collision. -/
theorem twoVariantsOneNetwork [Intake] {short long : Setup} {pin texts text tokens text'} (read : short.Read pin texts (some text) tokens) {inputs inputs' : Inputs}
    (tie : inputs.Ties short.schedules short.layout text) (tie' : inputs'.Ties long.schedules long.layout text') (sameFrame : short.schedules.model.frame = long.schedules.model.frame)
    (noCollision : let a := reading short.schedules short.layout false; let b := reading long.schedules long.layout false; hexDigest a = hexDigest b → a = b)
    (kinds : ¬short.layout.lineup.afar ∧ long.layout.lineup.afar) (weights : short.Weights) :
    ∃ network, inputs.read.opened weights.tensors = some (.bf16 network) ∧ inputs'.read.opened weights.tensors = some (.bf16 (Eval.Bf16.variant network inputs'.read.context .rounded_scores)) := by
  have oneFrame : short.layout.lineup.framed.core = long.layout.lineup.framed.core := (Cards.format_read (noCollision (tied_eq (Proof.tie short) (Proof.tie long) false sameFrame))).2.1; clear sameFrame noCollision
  obtain ⟨Z, b, e, ⟨n, U⟩, n', P, V⟩ : ∃ Z b e, (∃ n, short.layout.lineup = .exact Z b e n) ∧ ∃ n P, long.layout.lineup = .far Z b e n P := by
    revert oneFrame; revert kinds; generalize short.layout.lineup = U, long.layout.lineup = V
    intro x y; cases V <;> cases U <;> first | (cases x.2; done) | exact absurd rfl x.1 | (cases y; done) | (cases y; exact ⟨_, _, _, ⟨_, rfl⟩, _, _, rfl⟩)
  obtain ⟨_, far⟩ := (Proof.walked tie').2 _ _ V
  obtain ⟨⟨_, n₀, F⟩, -⟩ := weights.plain.2.2.1; obtain ⟨Q, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n₀)
  replace m : Q ∈ pair short.schedules short.layout := List.mem_of_getElem? m
  have fits := (of_decide_eq_true (Proof.suits read fun _ _ y => by rw [U] at y; cases y)).2.2
  have cards : (unshared short.schedules short.layout).cards = 8 := by unfold unshared; rw [U]; rfl
  simp only [pair, pairAt, Bridge.Setup.members] at m; rw [U] at m fits; cases List.mem_singleton.1 m
  obtain ⟨-, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits
  exact Dsl.Spec.opened_variant ((Proof.walked tie).1 _ U) far (by rfl) (by show _ * b * e * 32 = _; rw [cards]; ring) F formed
end KL.Final
