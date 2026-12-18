-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideServe.lean: the files of bonds and twins beside a service pass their checks. -/
import KL.RideSpun
set_option autoImplicit false
noncomputable section
open VerifiableInference
namespace FlashProve.Compiler.Ride
variable {N Secrets Randomness W S V : Type}
/-- A rider's files with the published files of the stack that it shares: the first ID, the client's files and the report. -/
def Rider.filed (R : Rider N Secrets Randomness) (c : Commitment) (f : ProofFiles) (m : Made) : Commitment × ProofFiles × Bytes := let g := (m.2.getD · [])
  bif R.front then (m.1, ⟨g 0, g 1, g 2, g 3, f.safeguardCommitment, f.safeguardWeights, f.safeguardNames⟩, g 4) else (c, ⟨f.weights, f.names, g 2, g 3, m.1, g 0, g 1⟩, g 4)
def shownBy (both : Release N × Release N) : ProofFiles := ⟨both.1.weightsFile, both.1.namesFile 1, [], [], both.2.commitment, both.2.weightsFile, both.2.namesFile 1⟩
theorem Rider.make_eq {P : Protocol W S V} (R : Rider P.Name Secrets Randomness) {c : P.Committers} {q : P.Prover} {h x r o s both} (out : R.Outcome = P.Outcome)
    (form : P.slots = 1 ∧ P.safeguard.isSome ∧ P.model.publicFiles = [] ∧ P.configuration = R.configuration ∧ P.label = R.label ∧ q.copy = 1 ∧ q.free = zeros)
    (seat : let a := q.seat 0; R.seat x o = { a with prompt := [], output := [] } ∧ R.head = P.prompts.head a.prompt ∧ R.text = wordBytes (P.prompts.text a.prompt) ++ wordBytes a.output)
    (tries : ∀ a b, R.tries x r o s a b ≍ q.attempts ((drawString P.randomString).evaluate h) (R.order a b).1 (R.order a b).2)
    (same : (P.release c).evaluate h = R.order ((R.part.salted.release (R.pick s) (R.root x o)).evaluate h) (R.shared both)) :
    R.filed both.1.commitment (shownBy both) ((R.make x r o s (R.shared both)).evaluate h) = (P.commitment h c, (P.prove c q fun _ => zeros).evaluate h 0) := by
  obtain ⟨a, b, d, e, f, g, i⟩ := form
  rw [← KL.release_commitments.1]
  cases R; cases out; obtain ⟨seat, u, v⟩ := seat; dsimp only at u v; subst u v; replace tries a b := eq_of_heq (tries a b)
  simp only [Rider.make, Protocol.prove, Protocol.writeBatch, Protocol.seals, sealing, Committed.fileHashes, a, b, d, e, f, g, i, seat, tries, same, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil,
    evaluate_bind, evaluate_pure, levels_one, neighbours, top, if_true, List.append_nil, List.flatten_nil, List.append_assoc]
  unfold Rider.stated
  rename Bool => front; cases front <;> simp only [List.append_assoc, Rider.filed, Rider.order, Rider.shared, shownBy, cond, List.getD_cons_zero, List.getD_cons_succ, List.getLastD_cons, List.getLastD_nil, List.headD_cons] <;> rfl
theorem release_at {P : Protocol W S V} {G} (has : P.safeguard = some G) (c : P.Committers) (h) : let s := (drawString P.randomString).evaluate h
    (P.release c).evaluate h = ((P.model.release s c.model).evaluate h, (G.release s (c.safeguard G has)).evaluate h) := by
  simp only [Protocol.release, Iop.Proof.pelim_of_some has, evaluate_bind, evaluate_pure]
theorem release_low [DecidableEq N] {part : Committed N S} (p : part.Prover) {σ σ' : Salts} (k : ∀ n < 4, ∀ i, σ (n, i) = σ' (n, i)) (s) : part.salted.release s (p.salted σ) = part.salted.release s (p.salted σ') := by
  have two (b : Bool) := k (2 + b.toNat) (by cases b <;> decide)
  unfold Committed.release Committed.sealLeaf Committed.Prover.salted Attempts.salted
  simp only [k 0 (by decide), k 1 (by decide), two]
end FlashProve.Compiler.Ride
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ride
variable {p : ℕ} [Big p]
namespace Spun
variable (S : Spun p) (H : PairPlans)
abbrev Committers := (S.strings.offline (T := S.honestKinds H S.bareKinds id)).Committers
/-- The commitment to the first or the second stack, at a string and a table of salts. -/
def stack (c : S.Committers H) (second : Bool) (s : List Bytes) (σ : Salts) : DeterministicOracleAlgorithm (Release ℕ) :=
  bif second then (S.indexScheme.dress S.spun.safeguard).salted.release s (((c.safeguard _ rfl).dress _).salted σ) else (S.model.scheme.dress S.spun.model).salted.release s ((c.model.dress _).salted σ)
/-- Both one-time proofs are accepted, and hand on these copies with true indices. -/
def Hands (W : S.Witnesses) (c : S.Committers H) (x : S.Secrets) (r : S.Both H) : Prop := ∀ s, ∀ next : _ → _ → _ → _ → Prop,
  (∀ a b u v, (S.at s).copies H (W.load s x) r = a ++ b → (S.at s).Indexed H (W.load s x) r u v → next a (u, []) b (v, [])) →
  S.model.scheme.Accepts s c.model 1 fun a u => S.indexScheme.Accepts s (c.safeguard _ rfl) 1 (next a u)
open Guarded in
theorem handed {W : S.Witnesses} {V c x drawn mode requests} (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (total : Valid.Meets S H W V) (valid : V x) (admits : W.admits mode requests) (k : S.Hands H W c x drawn) (tape)
    (property : System.Outcome p → Prop) (hp : ∀ out, (S.at []).Served H (W.at [] x) mode (W.load [] x) tape (System.texts requests) out → property out) :
    (S.strings.at (T := S.honestKinds H S.bareKinds id) mode).AcceptsBatch ⟨c.model, c.safeguard⟩ ((S.workers H W S.bareKinds id id).prover mode x drawn tape (System.texts requests)) property := by
  have hd := Valid.branch_lt S H W plans total x.1
  have more {A : Type} {u : Iop.Scheme ℕ A} {s q n n'} (a : u.Accepts s q 1 n) (b : ∀ x y, n x y → n' x y) : u.Accepts s q 1 n' :=
    ⟨a.1, a.2.1, fun z t e => ⟨(a.2.2 z t e).1, Iop.Proof.Found.accepts_more (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, b _ _ h.2.2.2.2⟩) _ (a.2.2 z t e).2⟩⟩
  refine fun string _ => more (k string (fun a u b v => ∀ later : Bool, ((S.at string).proofBatch mode (Iop.isSecond [0, later.toUInt8]) u.1 v.1).Accepts (¬later) (fun _ => property)
    ((S.at string).attemptBoth H (W.at string x) false mode (W.load string x) drawn tape (System.texts requests) u.1 v.1 later) (a ++ b)) fun a b u v e ab later => ?_) fun _ _ h => ⟨nofun, by rintro _ ⟨⟩; exact more h fun _ _ h later => ⟨rfl, h later⟩⟩
  rw [← e]
  have := (one string).2
  obtain ⟨fin, e, done, last, -⟩ := final_of yes plans later hd
  obtain ⟨c, -, words⟩ := both_core (S := S.at string) (H := H) (W := W.at string x) (x := W.load string x) (drawn := drawn) (texts := System.texts requests) (rand := tapeLeaf tape) (mode := mode) yes later ab
  have none := (((of_decide_eq_true plans).2.2.2.2.2.2 _ hd).2 later).1
  have drop {σ} {K A : Prop} (h : S.hoped (H.plan true later (W.model.branch x.1)) σ → K) (a : K → A) : ¬later ∧ ¬K ∨ A := by
    by_cases k : K
    exacts [.inr (a k), .inl ⟨fun s => k (h fun d hd => absurd (none s ▸ hd) List.not_mem_nil), k⟩]
  replace hp out (k : (S.at string).Served H (W.at string x) mode (W.load string x) tape (System.texts requests) out) := hp out (by rw [Guarded.Served, Valid.entry_at S H W plans total] at k; exact k)
  cases later <;> exact Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) (both_visible (S := S.at string) yes)))
    (c.accepts ((one string).1.1.2 mode) e done (last ▸ (Pair.ran yes _).2.1) words
      ((ends_at (S := S.at string) yes plans (one string).1 hd tape _ (total.2.2.2 string x mode requests valid (.inl admits)) ab).mono fun z σ ρ h => drop h fun k => ⟨k.1, hp _ k.2⟩))
end Spun
namespace Ridden
variable {Secrets Both : Type} (D : Ridden p Secrets Both)
/-- B's client takes the files, and its bit check finds the verdict 0 at the one slot. -/
def Passes (h : Hash) (y : Commitment × ProofFiles × Bytes) : Prop := let P := D.B.firstAt D.H D.mode
  Check.at h (P.checkClient false y.1 D.text.1 D.text.2 y.2.1) = some () ∧ (y.2.1.weights.head? = some 0 ∧ y.2.1.safeguardWeights.head? = some 0 ∧ number ((y.2.1.client.drop 1).take 4) = 0) ∧
  Check.at h (P.bitCheck (y.1, y.2.1.safeguardCommitment) { y.2.1 with client := [] } [y.2.2]) = some [(0, 0)]
end Ridden
namespace Spun
variable {S : Spun p} {H : PairPlans} {W : S.Witnesses} (first : S.Mode) {ι : Type} {D : ι → Ridden p S.Secrets (S.Both H)}
variable (W) in
/-- B has one slot, the service's string or none, and its stacks are the root and the service's. -/
structure Sits (D : Ridden p S.Secrets (S.Both H)) : Prop where
  form : D.B.slots = 1 ∧ (∀ second, D.B.toils second 32) ∧ D.B.index.pieces = D.rider.pick S.index.pieces
  both : ∀ x r d, ∃ c, D.B.Hands D.H (D.W x) c (D.mix x) (D.join r d) ∧ ∀ s σ, D.B.stack D.H c (!D.front) (D.rider.pick s) σ = D.rider.part.salted.release (D.rider.pick s) ((D.rider.committer x d).salted σ) ∧
    D.B.stack D.H c D.front (D.rider.pick s) σ = S.stack H ((S.workers H W S.bareKinds id id).committers x r) D.front s σ
end Spun
end KL
