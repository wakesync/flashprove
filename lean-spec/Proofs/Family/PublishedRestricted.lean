-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Stated.PublishedRestricted

/-! The theorems on restricted provers. -/
noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
open Proofs Statements Proofs.Family Proofs.Pair KL.Final
theorem Proofs.partly (files) (n : Published) [x : n.Expands] {φ : ∀ {claim} (P : ExplicitProtocol claim), Set (HonestProvers P.iop × P.iop.Provability) → Prop}
    (k : ∀ [Intake] (pp : Given) b u d marks, Core.Chosen pp.description (n.built files).closed.V ∧ marks = n.family.restricted → flashProveExtendedProverCheck pp.description d marks = some b → b.batches ≤ 2 ^ 15 → φ (bareOf pp none pp.parameters.lengths b u) (Twins.restricted pp d marks))
    (m : n ∈ Published.restricted) : φ ((publishedProtocols files).protocol n) (restrictedProvers files n).pairs := by
  have cast {claim claim'} {X : ExplicitProtocol claim} {X' : ExplicitProtocol claim'} {J'} (a : claim = claim') (b : X ≍ X') (k : φ X' J') : φ X {y | ∃ x ∈ J', y ≍ x} := by
    subst a; cases b; simpa using k
  letI : Aux := ⟨files⟩
  let c := realized.closed n; have p := (n.kind.2 m).shown (n.built files)
  rw [show (restrictedProvers files n).pairs = {y | ∃ z ∈ c.marked n.family.restricted, y ≍ z} from Set.ext fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨x, h⟩⟩]
  refine cast (realized.claim n).1 ?_ (@k (Closed.intake fun _ => c) (Closed.before (fun _ => c) 0) _ n.claim.commitments _ _ ⟨Closed.chosen (fun _ => c) 0, rfl⟩ (Closed.hasBoundPartly (fun _ => c) 0 p.1 p.2) (realized.claim n).2)
  rw [show (publishedProtocols files).protocol n = _ from realized.protocol n, decide_eq_false (not_not.2 m)]; generalize n.claim.commitments = u, (realized.claim n).1 = e; generalize n.claim = x at e; subst e
  rw [Closed.explicit_eq (fun _ => c) 0]; rfl
theorem Proofs.opened (files) (n : Published) [n.Expands] (i) (m : n.family.restricted i.1) : Existence.Open (n.built files).closed.V i := by
  have r : n ∈ Published.restricted := by_contra fun r => by simp [n.kind.1 r] at m
  have e := (n.built files).suite.variant_eq i
  refine ⟨(congrArg (·.further) e).trans ?_, (congrArg (·.schedules.part.door.lets True) e).trans (KL.Door.opened_lets.2 trivial)⟩
  cases List.mem_singleton.1 r; rfl
/-- Narrow batches are provable, and at some weights all batches are narrow. -/
theorem Proofs.narrowed (files) (n : Published) [x : n.Expands] (m : n ∈ Published.restricted) : let R := restrictedProvers files n
    (∃ H Provable, (H, Provable) ∈ R.pairs ∧ ∀ x p l, R.Narrow x p l → Provable x p l) ∧ ∃ w, ∀ g p l, R.Narrow (w, g) p l := by
  have o := opened files n; have some : ∃ i : Fin ((n.built files).closed.V.last + 1), n.family.restricted i := by cases List.mem_singleton.1 m; exact ⟨(4 : Fin 8), rfl⟩
  refine (partly files n (φ := fun P R => let N := narrowOn (n.built files).closed.V P.iop; (∃ H Provable, (H, Provable) ∈ R ∧ ∀ x p l, N x p l → Provable x p l) ∧ ∃ w, ∀ g p l, N (w, g) p l) ?_ m).imp
    (.imp fun _ => .imp fun _ => .imp_right fun k _ _ _ y => k _ _ _ y.2) (.imp fun _ k _ _ _ => ⟨x, k _ _ _⟩)
  generalize (n.built files).closed.V = V at o some ⊢
  rintro _ pp b u d _ ⟨h, rfl⟩ k few
  obtain ⟨planned, -⟩ := Extra.Long.gives h.is k
  have := Formats.faithful_of_planned (.inr planned); have weights := (Core.says_of pp.passes h.is).committable
  obtain ⟨y, quiet⟩ := (Existence.partial_exist V.full_outputsAgree V.full_verdictsAgree weights planned).1
  obtain ⟨T, all⟩ := Existence.narrow_exist V.full_outputsAgree V.full_verdictsAgree weights planned
  obtain ⟨q, -⟩ := Front.served V 0; obtain ⟨i, marked⟩ := some
  refine (Extra.Long.at_chosen h d _ (φ := fun I X => let N := narrowOn V I.iop; ((·.under pp.separators) '' X .univ N).Nonempty ∧ ∃ w, ∀ g p l, N (w, g) p l)
    ⟨⟨_, _, ⟨T, fun _ => ⟨0, q⟩, fun _ => [], rfl, fun y _ s => (all y s).imp_right fun k p l a => k p l ⟨a.1, fun is => ?_⟩⟩, rfl⟩, y.1, fun g p l => ⟨_, _, .rfl, .rfl, ?_⟩⟩).imp_left
    fun ⟨H, k⟩ => ⟨H, _, ⟨_, k, rfl⟩, fun _ _ _ a _ => a⟩
  swap
  · obtain ⟨_, ⟨_, _, ⟨⟩, ⟨⟩, c⟩, rfl⟩ := a.2 is; exact ⟨o _ is, c⟩
  · exact KL.Bridge.narrow_hushed _ _ ((Sites.hushed_set V p.1 (V.weightsEquiv y.1)).2 ((Sites.hushed_set V i (V.weightsEquiv y.1)).1 (quiet i marked))) ..
theorem Proofs.sameVerifier {files log i} {n n' : Published} (e : n.rooms.2 (.ofNat _ i) = n'.rooms.2 (.ofNat _ i)) (le : i ≤ n.rooms.1 ∧ i ≤ n'.rooms.1) :
    explicitVerifier files n log i = explicitVerifier files n' log i := by
  funext _ _ _ _ _; simp only [explicitVerifier, Readable.verifierOf, e, le]
def Proofs.Spared {claim} (P : ExplicitProtocol claim) (R : Set (HonestProvers P.iop × P.iop.Provability)) : Prop := ∃ shapes, P.FormsBatches shapes ∧ ∀ i < shapes.variants,
  ∃ j < shapes.variants, shapes.longest j = shapes.longest i ∧ ∀ H Provable, (H, Provable) ∈ R → ∀ x p requests, P.iop.indexOf p = j → Provable x p requests
theorem Bridged.restrictedProversAreCompleteAndHide [∀ n : Published, n.Expands] : delta% Stated.restrictedProversAreCompleteAndHide := fun files n m =>
  let ⟨a, _, _, d⟩ := partly files n (φ := Twins.Batches) (fun pp _ u _ _ _ k few => Twins.batches pp _ _ u k few) m
  ⟨a, partly files n (φ := Spared) (fun pp _ _ _ marks _ k few => ⟨_, formsAt pp .., fun i lt => by
    suffices ∃ j < pp.shapes.variants, ¬marks j ∧ pp.shapes.longest j = pp.shapes.longest i from
      this.imp fun _ => .imp_right fun ⟨no, e⟩ => ⟨e, by rintro _ _ ⟨_, -, rfl⟩ _ _ _ rfl; exact (absurd · no)⟩
    by_cases u : marks i; exacts [(Proved.extendedProversExist (extended pp _ k)).2.1 i lt u, ⟨i, lt, u, rfl⟩]⟩) m,
  by cases List.mem_singleton.1 m; exact ⟨.bf1616K128KTotals, by simp [Published.restricted], rfl, fun _ i (lt : i < 4) =>
    sameVerifier (congrArg (Sets.Bf1616K128K.rooms.get · |>.2) (Fin.ext (show i % 4 = i % 8 by omega))) (show i ≤ 3 ∧ i ≤ 7 by omega)⟩, d⟩
theorem Bridged.restrictedBoundEnforcingProversAreCompleteAndHide [∀ n : Published, n.Expands] : delta% Stated.restrictedBoundEnforcingProversAreCompleteAndHide := fun files n =>
  partly files n (φ := Twins.Enforces) fun pp _ u _ _ _ k few => Twins.enforces pp _ _ u k few
