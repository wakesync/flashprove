-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalMemberVariant

/-! One vector of weights runs as a member in short bf16 and as its long variant. -/

namespace KL.Final
open KL.Klv KL.Bridge KL.Ends Eval Eval.Bf16
theorem Proof.variantOfText [KL.Final.Intake] {short : Setup} {pin texts text tokens} (read : short.Read pin texts (some text) tokens) {inputs : Dsl.Inputs}
    (tie : inputs.Ties short.schedules short.layout text) (made : Formed short.schedules short.layout ∧ pairBlank short.schedules short.layout = [])
    {long : Dsl.Spec} {s t} (wa : inputs.read.walk = .ok s) (wb : long.walk = .ok t) (pairs : ¬s.afar ∧ t.afar ∧ s.framed.bytes = t.framed.bytes) (N) (member : IsMember inputs.read (.bf16 N)) :
    ∃ weights : short.Weights, Eval.Runs inputs.read weights.tensors (.bf16 N) ∧ Eval.Runs long weights.tensors (.bf16 (variant N long.context .rounded_scores)) := by
  obtain ⟨_, e₀, k, -⟩ := Dsl.Spec.derives_ok (Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec)
  cases wa.symm.trans e₀; clear e₀
  have core := Lineup.bytes_inj pairs.2.2
  obtain ⟨Z, m, e', n, Q, rfl⟩ : ∃ Z m e n P, t = .far Z m e n P := by cases t <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases pairs.2.1
  obtain ⟨n', rfl⟩ : ∃ n', s = .exact Z m e' n' := by cases s <;> first | exact absurd rfl pairs.1 | (cases core; done) | (cases core; exact ⟨_, rfl⟩)
  obtain ⟨b, e, j, U⟩ : ∃ b e j, short.layout.lineup = .exact Z b e j := by
    revert k; generalize short.layout.lineup = U; intro k
    cases U <;> first | (cases k; done) | (cases k; exact ⟨_, _, _, rfl⟩)
  have floats {s : Dsl.Spec} {V} (a : s.walk = .ok V) (k : ¬V matches .ten _ | .menu ..) : ∃ model G, s.families = [model] ∧ Dsl.Model.Fitting model G ∧ V = G.lineup := by
    obtain ⟨model, one, -, ⟨-, _, -, rfl⟩ | ⟨-, u⟩⟩ | u := Dsl.Spec.walk_ok a
    exacts [absurd rfl k, let ⟨G, f⟩ := Dsl.Model.floats_ok u; ⟨model, G, one, f⟩, by obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok u; exact absurd rfl k]
  have near := (Proof.walked tie).1 _ U
  cases wa.symm.trans near
  obtain ⟨P', far⟩ : ∃ P', long.walk = .ok (.far Z (b * e) 1 0 P') := by
    obtain ⟨_, G, -, -, g⟩ := floats wb nofun
    unfold Dsl.Floats.lineup at g; split at g
    · obtain ⟨-, -, -, rfl, -⟩ := Lineup.far.inj g; exact ⟨_, wb⟩
    · cases x : G.mix <;> rw [x] at g <;> cases g
  obtain ⟨model, G, one, fit, g⟩ := floats near nofun; obtain ⟨_, G', one', fit', g'⟩ := floats far nofun
  have l' : G'.long := by by_contra c; rw [Dsl.Floats.lineup, if_neg c] at g'; cases x : G'.mix <;> rw [x] at g' <;> cases g'
  have z' : Z = G'.Z := by rw [Dsl.Floats.lineup, if_pos l'] at g'; exact (Lineup.far.inj g').1
  have l : ¬G.long := fun c => by rw [Dsl.Floats.lineup, if_pos c] at g; cases g
  have x : G.mix = none := by rw [Dsl.Floats.lineup, if_neg l] at g; cases x : G.mix; exacts [rfl, by rw [x] at g; cases g]
  obtain ⟨rfl, v, -⟩ : Z = G.Z ∧ b * e = G.vocab / 256 ∧ True := by rw [Dsl.Floats.lineup, if_neg l, x] at g; simpa using g
  obtain ⟨E, ls⟩ := N; obtain ⟨_, u, inst, -, bounds⟩ := member; cases List.mem_singleton.1 (one ▸ u)
  obtain ⟨K, s, p⟩ := Eval.Bf16.placed fit inst rfl (show InBounds _ G.Z.width G.latent by rw [← fit.sized.2.2.1, ← fit.sized.2.2.2]; exact bounds)
  have fits := (of_decide_eq_true (Proof.suits read fun _ _ y => by rw [U] at y; cases y)).2.2
  have cards : (unshared short.schedules short.layout).cards = 8 := by unfold unshared; rw [U]; rfl
  rw [U] at fits; obtain ⟨-, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits
  obtain ⟨X, j, z, words⟩ : ∃ X ∈ framing short.schedules short.layout, X.Z = G.Z ∧ X.ends.vocabulary = 8 * (b * e) * 1 * 32 := ⟨_, by rw [framing, U]; rfl, rfl, by show _ * b * e * 32 = _; rw [cards]; ring⟩
  have voc : X.ends.vocabulary = G.vocab := by have := (Eval.Bf16.facts fit).2.2.1.2.1; omega
  obtain ⟨y, -⟩ := pair_blank _ _ made.2 0 Lineup.length_members.1
  obtain ⟨P, first⟩ : ∃ P, P ∈ (pair short.schedules short.layout)[0]? := ⟨_, List.getElem?_eq_getElem Lineup.length_members.1⟩
  obtain ⟨r, sets, h⟩ := Bridge.framed made.2 (fun b => z ▸ (Eval.Bf16.lone ((plain_rows fit).2 (z ▸ b))).1) j
  obtain ⟨is, h⟩ := h P (List.mem_of_getElem? first); obtain ⟨w, ⟨small, f⟩, shows⟩ := h (p.fits.lawful z)
  have room : Cards.memberFaults short.schedules short.layout = [] := List.isEmpty_iff.1 tie.holds
  rw [Cards.memberFaults, if_neg (by rw [U]; nofun)] at room
  obtain ⟨y, zero, -, agree⟩ := pair_onto _ _ made.1 room y first small f
  have within : withinAxes (short.layout.laid.getD 0 []) P.branch.once (setsOf short.schedules short.layout) :=
    (List.getElem?_eq_some_iff.1 first).2 ▸ (of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 (List.flatten_eq_nil_iff.1 room _ (List.mem_mapIdx.2 ⟨0, Lineup.length_members.1, rfl⟩))).1)).1.1
  let W := Proof.loose short y.1 (unfixed_ofRead read _)
  have F : X.Format W.tensors := by
    obtain ⟨c, m, f⟩ := (Proof.inFormat W).1.1
    rw [show short.layout.branch W.1 = 0 from zero, List.getElem?_map, show (pair short.schedules short.layout)[0]? = _ from first] at m; cases m; exact is ▸ f
  replace shows := shows W.tensors (Shapes.same (Shapes.of_lie within) agree)
  have o := Eval.Bf16.opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (n := 0) (P := P') (w := W.tensors) z words
  refine ⟨W, ⟨.bf16 (Eval.Bf16.read X false W.tensors), by rw [Dsl.Spec.opened, near]; exact congrArg (Option.map _) o.1, Bool.eq_false_iff.2 l ▸ p.runs fit z voc F r (z ▸ formed) shows (sets ▸ .refl _) x⟩,
    .bf16 (Eval.Bf16.read X true W.tensors), by rw [Dsl.Spec.opened, far]; exact congrArg (Option.map _) o.2.2, ?_⟩
  rw [Eval.Bf16.told fit' one', Dsl.Floats.context, if_pos l', ← z', ← z]
  exact ((p.all fit z voc F r (z ▸ formed) shows (sets ▸ .refl _)).read (far := true) p.seated (z ▸ p.deep) (fun _ _ => trivial) (fun _ => z ▸ z' ▸ (Eval.Bf16.facts fit').2.2.2.1.1 l') fun i hi => (p.layers i (z ▸ hi)).2.2.2.1 (x ▸ rfl)).symm
end KL.Final
