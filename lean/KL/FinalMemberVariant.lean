-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalMemberVariant.lean: one commitment serves a member in short and long bf16. -/
import KL.FinalMember
import KL.FinalSpecVariant
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends Eval Eval.Bf16
theorem Proof.bothVariants [Intake] {short long : Setup} {pin texts text tokens text'} (read : short.Read pin texts (some text) tokens) {inputs inputs' : Dsl.Inputs}
    (tie : inputs.Ties short.schedules short.layout text) (tie' : inputs'.Ties long.schedules long.layout text') (made : Formed short.schedules short.layout ∧ pairBlank short.schedules short.layout = [])
    (oneFrame : short.layout.lineup.framed.core = long.layout.lineup.framed.core) (kinds : ¬short.layout.lineup.afar ∧ long.layout.lineup.afar) (N) (member : IsMember inputs.read (.bf16 N)) :
    ∃ weights : short.Weights, Eval.Runs inputs.read weights.tensors (.bf16 N) ∧ Eval.Runs inputs'.read weights.tensors (.bf16 (variant N inputs'.read.context .rounded_scores)) := by
  obtain ⟨Z, b, e, ⟨n, U⟩, n', Q, V⟩ : ∃ Z b e, (∃ n, short.layout.lineup = .exact Z b e n) ∧ ∃ n P, long.layout.lineup = .far Z b e n P := by
    revert oneFrame; revert kinds; generalize short.layout.lineup = U, long.layout.lineup = V
    intro x y; cases V <;> cases U <;> first | (cases x.2; done) | exact absurd rfl x.1 | (cases y; done) | (cases y; exact ⟨_, _, _, ⟨_, rfl⟩, _, _, rfl⟩)
  have floats {s : Dsl.Spec} {V} (a : s.walk = .ok V) (k : ¬V matches .ten _ | .menu ..) : ∃ model G, s.families = [model] ∧ Dsl.Model.Fitting model G ∧ V = G.lineup := by
    obtain ⟨model, one, -, ⟨-, _, -, rfl⟩ | ⟨-, u⟩⟩ | u := Dsl.Spec.walk_ok a
    exacts [absurd rfl k, let ⟨G, f⟩ := Dsl.Model.floats_ok u; ⟨model, G, one, f⟩, by obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok u; exact absurd rfl k]
  have near := (Proof.walked tie).1 _ U; obtain ⟨P', far⟩ := (Proof.walked tie').2 _ _ V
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
/-- For a lone short key. -/
theorem bothVariantsAreCommitted [Intake] {short long : Setup} (provider : Provider short) {pin texts text tokens text'} (read : short.Read pin texts (some text) tokens) {inputs inputs' : Dsl.Inputs}
    (tie : inputs.Ties short.schedules short.layout text) (tie' : inputs'.Ties long.schedules long.layout text') (sameFrame : short.schedules.model.frame = long.schedules.model.frame)
    (noCollision : let a := reading short.schedules short.layout false; let b := reading long.schedules long.layout false; hexDigest a = hexDigest b → a = b)
    (lengths : ¬short.layout.lineup.afar ∧ long.layout.lineup.afar) (network) (member : IsMember inputs.read (.bf16 network)) :
    ∃ weights : short.Weights, Eval.Runs inputs.read weights.tensors (.bf16 network) ∧ Eval.Runs inputs'.read weights.tensors (.bf16 (variant network inputs'.read.context .rounded_scores)) :=
  Proof.bothVariants read tie tie' (Proof.formed provider.accepted) (Cards.format_read (noCollision (tied_eq (Proof.tie _) (Proof.tie long) false sameFrame))).2.1 lengths network member
/-- **One commitment for both variants.** Each member of the short variant has weights that run as it does under a short key, and as its long variant under a long key with the same commit text, short of a collision. -/
theorem Rooms.bothVariantsAreCommitted [Intake] {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) {long : Setup} {pin texts text tokens text'} (read : (rooms.setup 0).Read pin texts (some text) tokens) {inputs inputs' : Dsl.Inputs}
    (tie : inputs.Ties (rooms.setup 0).schedules (rooms.setup 0).layout text) (tie' : inputs'.Ties long.schedules long.layout text') (sameFrame : (rooms.setup 0).schedules.model.frame = long.schedules.model.frame)
    (noCollision : let a := reading (rooms.setup 0).schedules (rooms.setup 0).layout false; let b := reading long.schedules long.layout false; hexDigest a = hexDigest b → a = b)
    (lengths : ¬(rooms.setup 0).layout.lineup.afar ∧ long.layout.lineup.afar) (network) (member : IsMember inputs.read (.bf16 network)) :
    ∃ weights : (rooms.setup 0).Weights, Eval.Runs inputs.read weights.tensors (.bf16 network) ∧ Eval.Runs inputs'.read weights.tensors (.bf16 (variant network inputs'.read.context .rounded_scores)) :=
  let ⟨sum, each⟩ := Rooms.Proof.sizes staff.accepted
  Final.Proof.bothVariants read tie tie' (Rooms.Proof.formedAt _ (Bool.eq_false_iff.2 sum ▸ (each 0).2)) (Cards.format_read (noCollision (tied_eq (Final.Proof.tie _) (Final.Proof.tie long) false sameFrame))).2.1 lengths network member
end KL.Final
