-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Bridge.Compiler
import Proofs.Bridge.Names
import Proofs.Bridge.Middle.Compare
import Proofs.Bridge.Stated.Compare
import Proofs.Stated.PublishedGamesTwinsCompare
/-! The comparisons with earlier notions: both forms say the same. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge.Compare
theorem binds_iff {S Q V : Type} {commit : S → Q → DeterministicAlgorithm Commitment} {value : S → V} {E ε} :
    Surface.BindsToValues commit value E ε ↔ BindingToValues commit value E ε :=
  ⟨fun h a b A => h a b ⟨A.State, A.committer, A.prover⟩, fun h a b A => h a b ⟨A.State, A.firstStage, A.secondStage⟩⟩
theorem prob_event {α : Type} (p : RandomizedAlgorithm α) (U : Set α) : Prob p U = Prob ((· ∈ U) <$> p) {won | won} :=
  MeasureTheory.lintegral_congr fun h => by rw [RandomizedAlgorithm.run_map, PMF.toOuterMeasure_map_apply]; rfl
section
variable {R Key Proof} {A : IndexedArgument R Key Proof}
theorem indexBinding_iff {X ε} : A.IsIndexBinding X ε ↔ A.Binding X ε := by
  refine ⟨fun h a b St c p hc hp => le_of_eq_of_le ?_ (h a b ⟨St, fun _ => ⟨c, hc⟩, fun s => ⟨p s, hp s⟩⟩), fun h a b B =>
    le_of_eq_of_le ?_ (h a b _ (B.firstStage ()).1 (fun s => (B.secondStage s).1) (B.firstStage ()).2 fun s => (B.secondStage s).2)⟩
  · rw [prob_event]; simp only [map_bind, map_pure]; rfl
  · symm; rw [prob_event]; simp only [map_bind, map_pure]; rfl
theorem indexPrivate_iff {S ζ} : A.IsIndexPrivate S ζ ↔ A.Private S ζ := Iff.rfl
theorem commitAndProve_iff {X S α ε ζ} : Surface.IsCommitAndProve A X S α ε ζ ↔ IsCommitAndProve A X S α ε ζ :=
  and_congr_right' (and_congr indexBinding_iff indexPrivate_iff)
end
variable {P : HolographicProtocol}
attribute [local irreducible] drawSalts withWorkFallback in
theorem proveAlone_eq (H : HonestProvers P) (j) : (H.slim j).proveAlone₁ = H.proveAlone := rfl
attribute [local irreducible] drawSalts withWorkFallback in
theorem commitAndProve_eq (H : HonestProvers P) (j V) : (H.slim j).commitAndProve₁ V = P.commitAndProve V H := by
  unfold Surface.HolographicIOP.Provers.commitAndProve₁ HolographicProtocol.commitAndProve
  congr 1
  funext (C, C') (p, r) ((k, s), o)
  dsimp only; rw [checkAll_eq]; congr! 4
theorem checkAll_fun : Surface.HolographicIOP.checkAll₁ P.slim = fun C C' r π o => P.checkAll C C' r (oldProof π) o := by
  funext C C' r π o; exact checkAll_eq ..

def Commits (P : Surface.ExplicitProtocol) (N : ℕ) : Prop :=
    ∃ E E', Surface.BindsToValues (P.iop.commit P.iop.weights) id E bindingError ∧
      Surface.BindsToValues (P.iop.commit P.iop.safeguard) id E' bindingError ∧
    let index : Commitment × Commitment → Trace → Option P.iop.Secrets
      | (C, C'), tr => do pure (← E C tr, ← E' C' tr)
    ∃ simulator, ∀ H ∈ P.provers,
      Surface.IsCommitAndProve (H.commitAndProve P.IsValid)
        { index, witness _ _ _ _ _ := () } simulator 0 knowledgeError
        (singleRequestError N)
def Commits₀ {claim} (P : ExplicitProtocol claim) (N : ℕ) : Prop :=
    ∃ E E', BindingToValues P.iop.commit id E bindingError ∧
      BindingToValues P.iop.commitSafeguard id E' bindingError ∧
    let index : Commitment × Commitment → Trace → Option P.iop.Secrets
      | (C, C'), tr => do pure (← E C tr, ← E' C' tr)
    ∃ simulator, ∀ x ∈ P.provers,
      IsCommitAndProve (P.iop.commitAndProve P.IsValid x.provers)
        { index, witness _ _ _ _ _ := () } simulator 0 knowledgeError
        (singleRequestError N)
theorem commits_iff {claim} (P : ExplicitProtocol claim) {s N N₀} (e : s = claim.spec) (n : N₀ = N) : Commits P.slim N ↔ Commits₀ P N₀ := by
  subst e n
  refine exists₂_congr fun E E' => and_congr binds_iff (and_congr binds_iff ⟨fun ⟨S, h⟩ => ⟨Recast.simulator Surface.aloneProofs.symm S, fun x m => ?_⟩, fun ⟨S, h⟩ => ⟨Recast.simulator Surface.aloneProofs S, ?_⟩⟩)
  · have := h _ ⟨x, m, rfl⟩
    rw [Surface.commitAndProve_new] at this
    have := Recast.commitAndProve Surface.aloneProofs.symm this
    rw [Recast.argument_back] at this
    exact commitAndProve_iff.1 (commitAndProve_eq x.provers x.join P.IsValid ▸ this :)
  · rintro _ ⟨x, m, rfl⟩
    rw [Surface.commitAndProve_new]
    exact Recast.commitAndProve _ (commitAndProve_iff.2 ((commitAndProve_eq x.provers x.join P.IsValid).symm ▸ h x m :))
theorem new_commits : Surface.New.publishedArgumentsMeetOlderNotion ↔ Stated.publishedArgumentsMeetOlderNotion :=
  ⟨fun h files n => by obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto n; exact (commits_iff _ n.spec_eq n.batches_eq).1 (h files n),
    fun h files n => (commits_iff _ n.spec_eq n.batches_eq).2 (h files n.old)⟩

/-- What the theorem says of one argument system of the first version. -/
def First {claim} (P : ExplicitProtocol claim) (N : ℕ) (x : JoiningProvers P.iop) (nextToken : P.iop.Weights → List Token → Option Token) (layout : ℕ → List Token → List Token → P.iop.BatchLayout) (score : ℕ) (g : P.iop.Safeguard) : Prop :=
    let s := claim.spec
    let S := (x.provers.slim x.join).firstVersion₁ P.IsValid nextToken layout score g
    let IsEmpty {Layout}
        (π : (Layout × IndexKey × ProofStrings) × ℕ × Bytes) :=
      let ((_, sent), rest) := π
      sent = ({}, ProofStrings.empty) ∧ rest = (0, [])
    (∀ w x y, P.iop.WellFormed (0 :: x) y → ∀ r,
      ProofRequest.Carries ⟨x, y, score, 0⟩ r → ∀ j < y.length,
      S.nextToken w (x ++ y.take j) =
        some (sampledToken (KL.Eval.eval s (P.model w)) r.seed r.temperature
          (r.prompt ++ r.reply.take j))) ∧
    (let ε t := knowledgeError t 0
    FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S ε ∧
      ∀ hash C x y π, IsEmpty π →
        (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    let InScope (_ : P.iop.Weights) x y := P.iop.WellFormed (0 :: x) y ∧
      ∃ r, ProofRequest.Carries ⟨x, y, score, 0⟩ r ∧
        ∀ B ∈ s.blocks, ∀ label (D : KL.Eval.Scored),
          (label, D.written) ∈ B.items → D.Permits r
    let Generated w x y := InScope w x y ∧ S.IsModelOutput w x y
    let Refused w : List Token × List Token → Prop
      | (x, y) => ¬ Generated w x y
    FlashProve0160.CompleteOn S InScope 0 ∧
    FlashProve0160.HandsOutNoProof S Refused IsEmpty ∧
    FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
    let ζ := singleRequestError N
    let bits w x y := sInf {n | P.IsValid (w, g) ⟨x, y, score, n⟩}
    let Any (_ : List Token × List Token) := True
    let told w : List Token × List Token → Option ℕ
      | (x, y) => if Generated w x y then some (bits w x y) else none
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S Any told ζ ∧
    ((∀ w w' x y, Generated w x y → Generated w' x y →
        bits w x y = bits w' x y) →
      FlashProve0160.ZeroKnowledgeOn S InScope ζ)
def Firsts (P : Surface.ExplicitProtocol) (N : ℕ) : Prop :=
    let s := P.spec
    ∃ nextToken, ∀ H ∈ P.provers, ∃ layout,
    ∀ score, 7 ∣ score → (∃ x r, P.IsValid x r ∧ r.score = score) → ∀ g,
    let S := H.firstVersion P.IsValid nextToken layout score g
    let IsEmpty π := ∃ p, π = P.iop.noProof p
    (∀ w x y, P.iop.WellFormed x y → ∀ r,
      ProofRequest.Carries ⟨x, y, score, 0⟩ r → ∀ j < y.length,
      S.nextToken w (x ++ y.take j) =
        some (sampledToken (KL.Eval.eval s (P.model w)) r.seed r.temperature
          (r.prompt ++ r.reply.take j))) ∧
    (let ε t := knowledgeError t 0
    FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S ε ∧
      ∀ hash C x y π, IsEmpty π →
        (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    let InScope (_ : P.iop.Weights) x y := P.iop.WellFormed x y ∧
      ∃ r, ProofRequest.Carries ⟨x, y, score, 0⟩ r ∧
        ∀ B ∈ s.blocks, ∀ label (D : KL.Eval.Scored),
          (label, D.written) ∈ B.items → D.Permits r
    let Generated w x y := InScope w x y ∧ S.IsModelOutput w x y
    let Refused w : List Token × List Token → Prop
      | (x, y) => ¬ Generated w x y
    FlashProve0160.CompleteOn S InScope 0 ∧
    FlashProve0160.HandsOutNoProof S Refused IsEmpty ∧
    FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
    let ζ := singleRequestError N
    let bits w x y := sInf {n | P.IsValid (w, g) ⟨x, y, score, n⟩}
    let Any (_ : List Token × List Token) := True
    let told w : List Token × List Token → Option ℕ
      | (x, y) => if Generated w x y then some (bits w x y) else none
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S Any told ζ ∧
    ((∀ w w' x y, Generated w x y → Generated w' x y →
        bits w x y = bits w' x y) →
      FlashProve0160.ZeroKnowledgeOn S InScope ζ)
/-- The rows of First, for any system. -/
def Rows (S : FlashProve0160.ArgumentSystem) (IsEmpty : S.Proof → Prop) (ε : ℕ → ℝ≥0∞) (InScope : S.Weights → List Token → List Token → Prop) (Refused : S.Weights → List Token × List Token → Prop) (told : S.Weights → List Token × List Token → Option ℕ) (ζ : ℕ → ℕ → ℝ≥0∞) (a b : Prop) : Prop :=
    a ∧ (FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧ FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧ FlashProve0160.SoundAndBinding S ε ∧
      ∀ hash C x y π, IsEmpty π → (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    FlashProve0160.CompleteOn S InScope 0 ∧ FlashProve0160.HandsOutNoProof S Refused IsEmpty ∧ FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S (fun _ => True) told ζ ∧ (b → FlashProve0160.ZeroKnowledgeOn S InScope ζ)
open FlashProve0160.Recast in
theorem rows_new {S Y} (e : S.Proof ≃ Y) {N N' ε D U told ζ a b} (k : ∀ π, N π ↔ N' (e π)) (h : Rows S N ε D U told ζ a b) : Rows (system e) N' ε D U told ζ a b :=
  let ⟨a, ⟨b, c, d, f⟩, g, i, j, l, m⟩ := h
  ⟨a, ⟨sound e b, binding e c, binding e d, fun h C x y π u => f h C x y _ ((k _).2 (by rwa [Equiv.apply_symm_apply]))⟩, complete e g, noProof e (fun π => (k π).1) i, budget e j, hidesWhere e l, fun u => hidesOn e (m u)⟩
open FlashProve0160.Recast in
theorem rows_iff {S : FlashProve0160.ArgumentSystem} {Y} (e : S.Proof ≃ Y) {N : S.Proof → Prop} {N' : Y → Prop} {ε D U told ζ a b} {p v} (hp : p = (system e).prove) (hv : v = (system e).verify) (k : ∀ π, N π ↔ N' (e π)) :
    Rows { S with Proof := Y, prove := p, verify := v } N' ε D U told ζ a b ↔ Rows S N ε D U told ζ a b := by
  subst hp hv
  exact ⟨fun h => by
    have := rows_new (S := system e) e.symm (N' := N) (fun π => by rw [k, Equiv.apply_symm_apply]) h
    have k {p v} (hp : p = S.prove) (hv : v = S.verify) (h : Rows { S with prove := p, verify := v } N ε D U told ζ a b) : Rows S N ε D U told ζ a b := by subst hp hv; exact h
    exact k (by funext w ρ x y; simp only [Functor.map_map, Equiv.symm_apply_apply, id_map']) (by funext C x y π; exact congrArg _ (e.symm_apply_apply π)) this, rows_new e k⟩
theorem firsts_iff {claim} (P : ExplicitProtocol claim) {s N N₀} (e : s = claim.spec) (n : N₀ = N) : Firsts P.slim N ↔
    ∃ nextToken : P.iop.Weights → List Token → Option Token, ∀ x ∈ P.provers, ∃ layout, ∀ score, 7 ∣ score → (∃ y r, P.IsValid y r ∧ r.score = score) → ∀ g, First P N₀ x nextToken layout score g := by
  subst e n
  refine exists_congr fun n => Iff.trans ⟨fun h x m => h _ ⟨x, m, rfl⟩, by rintro h _ ⟨x, m, rfl⟩; exact h x m⟩ (forall₂_congr fun x _ => exists_congr fun l => forall₄_congr fun c _ _ g => ?_)
  refine rows_iff (S := (x.provers.slim x.join).firstVersion₁ P.IsValid n l c g) Surface.firstProofs (Surface.firstVersion_new (x.provers.slim x.join) P.IsValid n l c g).1 (Surface.firstVersion_new (x.provers.slim x.join) P.IsValid n l c g).2 fun ((p, k, π), b, o) => ⟨?_, fun ⟨q, e⟩ => ?_⟩
  · rintro ⟨⟨⟩, ⟨⟩⟩; exact ⟨p, rfl⟩
  · cases Surface.firstProofs.symm_apply_apply _ ▸ congrArg Surface.firstProofs.symm e; exact ⟨rfl, rfl⟩
attribute [local irreducible] drawSalts withWorkFallback in
/-- The earlier statement is First at the next token and the layouts that the earlier types carry. -/
theorem stated_iff : Stated.publishedExactScoresMeetFirstNotion ↔ ∀ files (n : Published), let P := (publishedProtocols files).protocol n
    ∀ score, 7 ∣ score → (∃ y r, P.IsValid y r ∧ r.score = score) → ∀ g, ∀ x ∈ P.provers,
      First P n.claim.bound.batches x P.iop.nextToken (fun c a b => x.provers.alone (c :: a, b)) score g := by
  refine forall₂_congr fun files n => forall₄_congr fun score _ _ g => forall₂_congr fun x _ => ?_
  unfold First Surface.HolographicIOP.Provers.firstVersion₁; rw [checkAll_fun]; rfl
end Statements.Bridge.Compare
