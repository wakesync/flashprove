-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Middle.Enforcing
import Statements.Surface.Code.Slim
import Proofs.Earlier.Page.PublishedGamesSlots
import Proofs.Bridge.Batches
import Proofs.Bridge.Names
/-! The page's provers that enforce a bound or open slots are those that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
variable {P : HolographicProtocol}
theorem checkWithoutMessages_eq (C C' x π) : P.slim.checkWithoutMessages₁ C C' x π = P.checkWithoutMessages C C' x (oldProof π) := by
  unfold Surface.HolographicIOP.checkWithoutMessages₁; rw [checkBatch_eq]; rfl
theorem disclosing_eq : Surface.DisclosedStep.disclosing (P := P.slim) = DisclosedStep.disclosing (P := P) := by
  funext step more; rcases step with _ | ⟨_, _⟩ <;> rfl
theorem openedPass_iff {x hash keys published steps} : P.slim.OpenedPass₁ x hash keys published steps ↔ P.OpenedPass x hash (oldKeys keys) published steps := by
  refine and_congr disclosedPass_iff (forall₅_congr fun p _ opened strings _ => forall₂_congr fun openings _ => (List.forall₂_iff_zip.trans (and_congr_right' ?_)).symm)
  simp only [checkWithoutMessages_eq]
  exact ⟨fun k _ _ _ u => k u, fun k _ _ u => k _ _ _ u⟩
theorem left_eq {α β γ : Type} (l : List ((α ⊕ β) × γ)) : leftEntries l = l.filterMap fun (y, answer) => y.getLeft?.map (·, answer) := by
  induction l with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_ | _, _⟩ <;> rw [leftEntries, ih] <;> rfl
theorem left_map {α β γ δ : Type} (f : γ → δ) (l : List ((α ⊕ β) × γ)) :
    (l.filterMap fun (y, answer) => y.getLeft?.map (·, f answer)) = (leftEntries l).map (Prod.map id f) := by
  induction l with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_ | _, _⟩ <;> rw [leftEntries] <;> [exact congrArg _ ih; exact ih]
theorem instructionsPass_iff {b : Surface.ProofBound} {x hash keys published l} :
    P.slim.InstructionsPass₁ b x hash keys published l ↔ P.InstructionsPass b.chosen x hash (oldKeys keys) published l := by
  unfold Surface.HolographicIOP.InstructionsPass₁ HolographicProtocol.InstructionsPass
  have e := left_map (Option.map fun x : StepAnswer × Bytes => x.1.strings) l
  dsimp only at e ⊢
  erw [e]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [List.getElem?_map, Option.map_eq_some_iff, admits_eq, ← List.map_take, List.filter_map, List.map_map]
    constructor
    · rintro k i step _ ⟨⟨_, a⟩, m, ⟨⟩⟩
      simpa [Function.comp_def] using k i _ a m
    · intro k i step a m
      simpa [Function.comp_def] using k i step _ ⟨_, m, rfl⟩
  · refine forall₄_congr fun i _ a _ => ?_
    simp only [List.getElem?_map, Option.map_map, Option.map_eq_some_iff]
    exact ⟨fun ⟨_, _, m, e⟩ => ⟨_, m, e⟩, fun ⟨(_, _), m, e⟩ => ⟨_, _, m, e⟩⟩
  · refine (disclosedPass_iff (P := { P with Allows := fun _ _ => True })).trans (iff_of_eq ?_)
    congr 3
    funext ⟨y, a⟩
    rcases y with (_ | ⟨_, _⟩) | ⟨_, _, _, _⟩ <;> rcases a with _ | ⟨_, _⟩ <;> rfl
section
variable (IsValid) (H : HonestProvers P) (j) (b : Surface.ProofBound) (t : ℕ) (secrets : Set P.Secrets)
theorem enforcing_prove (keys) : (P.slim.boundEnforcingProver₁ IsValid (H.slim j) b t).prove keys = (P.boundEnforcingProver IsValid H b.chosen secrets t).prove (oldKeys keys) := by
  funext ⟨named, memory, log⟩ y u
  unfold Surface.HolographicIOP.boundEnforcingProver₁ HolographicProtocol.boundEnforcingProver
  rcases y with step | ⟨i, _, slot, _⟩
  · dsimp only
    rw [batchProver_prove IsValid IsValid H j _ ⟨1, 1⟩ secrets, admits_eq]
    rcases step with _ | ⟨_, _⟩ <;> rfl
  · dsimp only
    rcases log[i]?.join with _ | ⟨_, _, _⟩ <;> rfl
theorem enforcing_admits (x : secrets) (named) : (P.slim.boundEnforcingProver₁ IsValid (H.slim j) b t).Admits (x.1, named) = (P.boundEnforcingProver IsValid H b.chosen secrets t).Admits (x, named) := by
  funext earlier y u
  unfold Surface.HolographicIOP.boundEnforcingProver₁ HolographicProtocol.boundEnforcingProver
  dsimp only
  rw [batchProver_admits IsValid H j _ secrets x]
  rcases y with (_ | ⟨_, _⟩) | ⟨_, _, _, _⟩ <;> rfl
theorem enforcing_on : (P.slim.boundEnforcingProver₁ IsValid (H.slim j) b t).onSecrets (Prod.map (Subtype.val : secrets → _) id) = (P.boundEnforcingProver IsValid H b.chosen secrets t).pull oldKeys := by
  unfold Surface.StatefulProver.onSecrets StatefulProver.pull
  congr 1
  · exact funext (enforcing_prove IsValid H j b t secrets)
  · exact funext fun (x, named) => enforcing_admits IsValid H j b t secrets x named
/-- The earlier prover, with any function for the bits of a slot. -/
def openingWith (β : P.BatchLayout → P.Secrets → List (List Token × List Token) → ℕ → ℕ) (b : ChosenProofBound) (secrets : Set P.Secrets) (t : ℕ) :
    StatefulProver P.Keys Publication (BatchInstruction P ⊕ ℕ × P.BatchLayout × ℕ × ℕ) (Option (StepAnswer × Bytes)) :=
  let Z := P.boundEnforcingProver IsValid H b secrets t
  { P.slotOpeningProver IsValid H b secrets t with
    Admits := fun (x, named) earlier y u =>
      let instructions := earlier.filterMap Sum.getLeft?
      match y with
      | .inl instruction => Z.Admits (x, named) instructions instruction u
      | .inr (n, p, slot, bits) => ∃ name, (instructions.filterMap Sum.getLeft?)[n]? = some (some (p, name)) ∧ Z.Admits (x, named) [] (.inl (some (p, name))) u ∧
        slot < P.maxBatchSize p ∧ bits = β p x.val ((named name).map fun r => (r.score :: r.prompt, r.output)) slot }
theorem openingWith_eq (b) : openingWith IsValid H (fun p x => P.bitsAt p x.weights x.safeguard) b secrets t = P.slotOpeningProver IsValid H b secrets t := rfl
theorem opening_on (β) : (P.slim.slotOpeningProver₁ IsValid β (H.slim j) b t).onSecrets (Prod.map (Subtype.val : secrets → _) id) =
    (openingWith IsValid H β b.chosen secrets t).pull oldKeys := by
  unfold Surface.StatefulProver.onSecrets StatefulProver.pull
  congr 1
  · funext keys s y u
    unfold Surface.HolographicIOP.slotOpeningProver₁ openingWith HolographicProtocol.slotOpeningProver
    dsimp only
    rw [← enforcing_prove IsValid H j b t secrets]
    rcases y with _ | ⟨_, _, _, _⟩ <;> rfl
  · funext (x, named) earlier y u
    unfold Surface.HolographicIOP.slotOpeningProver₁ openingWith HolographicProtocol.slotOpeningProver
    dsimp only [Prod.map, id]
    rw [enforcing_admits IsValid H j b t secrets x]
    rcases y with _ | ⟨_, _, _, _⟩ <;> rfl
end

/-- A prover of the page that is one of the proofs' on all secrets. -/
structure Alike {K K₀ A X Y : Type} (Z : Surface.StatefulProver K A X Y) (Z₀ : StatefulProver K₀ A X Y) (f : K → K₀) where
  e : Z₀.Secrets → Z.Secrets
  s : Z.Secrets → Z₀.Secrets
  es : ∀ x, e (s x) = x
  on : Z.onSecrets e = Z₀.pull f
namespace Alike
variable {K K₀ A X Y : Type} {Z : Surface.StatefulProver K A X Y} {Z₀ : StatefulProver K₀ A X Y} {f : K → K₀} (a : Alike Z Z₀ f) {g : K₀ → K} {index : DeterministicAlgorithm K} {index₀}
theorem runs (h k x) : Z.possibleRuns h k (a.e x) = Z₀.possibleRuns h (f k) x := by
  have c {Z Z' : Surface.StatefulProver K A X Y} (e : Z = Z') (x x') (u : x ≍ x') : Z.possibleRuns h k x = Z'.possibleRuns h k x' := by subst e; cases u; rfl
  rw [← possibleRuns_pull, ← runs_onSecrets]; exact c a.on _ _ .rfl
theorem runs' (h k x) : Z.possibleRuns h k x = Z₀.possibleRuns h (f k) (a.s x) := by rw [← a.runs, a.es]
include a
theorem bound {m n} (h : Z₀.QueryBound m n) : Z.QueryBound m n := by
  have := queryBound_pull Z₀ f h; rw [← a.on] at this
  exact ⟨fun k x => a.es x ▸ this.1 k (a.s x), this.2⟩
theorem hidesIn (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {ε} (h : Z₀.IsZeroKnowledge index₀ S N (upTo64 ε)) : Z.IsZeroKnowledge index (S.pull f) (Surface.errorUpTo N ε) :=
  zk_ofSecrets a.s a.es (a.on ▸ upTo_in gf i h)
theorem hidesAll (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {ε} (h : ∀ N, Z₀.IsZeroKnowledge index₀ S N (upTo64 ε)) : Z.IsZeroKnowledge index (S.pull f) (Surface.errorUpTo ⊤ ε) :=
  zk_ofSecrets a.s a.es (a.on ▸ upTo_all gf i h)
theorem hidesOut (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {M : ℕ∞} {ε} (h : Z.IsZeroKnowledge index S (Surface.errorUpTo M ε)) (le : N ≤ M) :
    Z₀.IsZeroKnowledge index₀ (S.pull g) N (upTo64 ε) := upTo_out gf i (a.on ▸ zk_onSecrets h) le
end Alike
section
variable (IsValid) (H : HonestProvers P) (j) (b : Surface.ProofBound) (t : ℕ)
def enforcingAlike : Alike (P.slim.boundEnforcingProver₁ IsValid (H.slim j) b t) (P.boundEnforcingProver IsValid H b.chosen .univ t) oldKeys :=
  ⟨_, fun x => (⟨x.1, trivial⟩, x.2), fun _ => rfl, enforcing_on ..⟩
def openingWithAlike (β) : Alike (P.slim.slotOpeningProver₁ IsValid β (H.slim j) b t) (openingWith IsValid H β b.chosen .univ t) oldKeys :=
  ⟨Prod.map Subtype.val id, fun x => (⟨x.1, trivial⟩, x.2), fun _ => rfl, opening_on ..⟩
def openingAlike : Alike (P.slim.slotOpeningProver₁ IsValid (fun p x => P.bitsAt p x.weights x.safeguard) (H.slim j) b t) (P.slotOpeningProver IsValid H b.chosen .univ t) oldKeys :=
  openingWithAlike IsValid H j b t _
def slotsAlike : Alike ((P.slim.batchProver₁ IsValid (H.slim j) b).openingSlots id Surface.DisclosedStep.disclosing)
    ((P.batchProver IsValid H b.chosen .univ).openingSlots id DisclosedStep.disclosing) oldKeys :=
  ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, by
    rw [← openingSlots_pull, disclosing_eq]
    have := batchProver_on IsValid H j b .univ
    exact congrArg (fun Z : {Z : Surface.StatefulProver P.slim.Keys Publication (DisclosedStep P) StepAnswer // Z.Witness = List ProofRequest} => Z.1.openingSlots Z.2.mp DisclosedStep.disclosing)
      (Subtype.ext this : (⟨_, rfl⟩ : {Z : Surface.StatefulProver P.slim.Keys Publication (DisclosedStep P) StepAnswer // Z.Witness = List ProofRequest}) = ⟨_, rfl⟩)⟩
def restrictedAlike (Q : P.Provability) : Alike ((P.slim.boundEnforcingProver₁ IsValid (H.slim j) b t).restrictedTo fun x earlier y _ => ∀ p n, Sum.inl (some (p, n)) ∈ y :: earlier → Q x.1 p (x.2 n))
    ((P.boundEnforcingProver IsValid H b.chosen .univ t).restrictedTo fun x earlier y _ => ∀ p n, Sum.inl (some (p, n)) ∈ y :: earlier → Q x.1.1 p (x.2 n)) oldKeys :=
  ⟨Prod.map Subtype.val id, fun x => (⟨x.1, trivial⟩, x.2), fun _ => rfl, by
    unfold Surface.StatefulProver.onSecrets StatefulProver.pull Surface.StatefulProver.restrictedTo StatefulProver.restrictedTo
    dsimp only
    congr 1
    · exact funext (enforcing_prove IsValid H j b t .univ)
    · funext (x, named) earlier y u
      exact congrArg (· ∧ _) (congrFun (congrFun (congrFun (enforcing_admits IsValid H j b t .univ x named) earlier) y) u)⟩
end
theorem made (h) : oldKeys (P.slim.generateKeys.evaluate h) ∈ P.generateKeys.evaluate h := (keys_mem generateKeys_eq).2 rfl
theorem Alike.bound' {K K₀ A X Y : Type} {Z : Surface.StatefulProver K A X Y} {Z₀ : StatefulProver K₀ A X Y} {f : K → K₀} (a : Alike Z Z₀ f) {m n} (h : Z.QueryBound m n) : (Z₀.pull f).QueryBound m n :=
  a.on ▸ ⟨fun k x => h.1 k _, h.2⟩
theorem valid_eq {claim} (P : ExplicitProtocol claim) {s} (e : s = claim.spec) : P.slim.IsValid = P.IsValid := by subst e; rfl
theorem scored_eq {claim} (P : ExplicitProtocol claim) {s} (e : s = claim.spec) : P.slim.IsCorrectlyScored = P.IsCorrectlyScored := by subst e; rfl
end Statements.Bridge
