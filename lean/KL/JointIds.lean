-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointIds.lean: the IDs of masters; troupes, roots and bonds have the form that a permutation of IDs asks. -/
import KL.JointFrom
import KL.JointFleet
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Joint
variable {p : ℕ} [Big p] {σ : Digest → Digest} {h h' : Hash}
theorem other {N X} {P : Committed N X} (link guard : Bool) (e : P.label = (bif link then bif guard then "link2" else "link" else bif guard then "safeguard" else "weights") ∧ P.sampleLabel = bif guard then "sample2" else "sample") : Other P := by
  unfold Other; rw [e.1, e.2]; clear e; revert link guard; decide
namespace Stamp
variable (t : Stamp p) (guard : Bool) {N : ℕ}
def part : Committed ℕ Unit := let f := t.form guard
  ⟨t.frame, [], [], bif guard then "safeguard" else "weights", (0, f.1), (0, f.1), 1, 0, 0, Unit, fun _ _ _ _ => ([], []), f.2.1, t.frame, 0, 0, 32 * t.rows, fun _ _ _ _ => ([], []), fun _ _ => .reject, fun _ _ _ => true⟩
/-- **The ID of a master**, from its form, rows, tail and salts. -/
def id (pieces : List Bytes) (rows : List Bytes → List ℕ → ZMod p) (μ : Master (Slot p N)) : DeterministicOracleAlgorithm Commitment := do
  let s ← drawString pieces
  (filled (t.part guard)).salted.commit [] () ((t.word μ.1 (rows s), t.answer μ.1 (rows s)), μ.onto default)
theorem id_turned (k : Turned σ h h') (pieces rows) (μ : Master (Slot p N)) : (t.id guard pieces rows μ).evaluate h' = σ ((t.id guard pieces rows μ).evaluate h) := by
  simp only [id, evaluate_bind, k.string]
  exact k.commit (P := (filled (t.part guard)).salted) ⟨nofun, nofun, rfl, rfl⟩ (other false guard ⟨rfl, rfl⟩) ..
theorem id_asks (small : t.n ≤ 2 ^ 35) (pieces rows) (μ : Master (Slot p N)) : (t.id guard pieces rows μ).asExperimentStep.QueryBound (pieces.length + 2 ^ 41) :=
  FewAlg.queryBound (Q := Any) (Counted.step (few_strings _) (fun _ _ => few_le (few_commit (filled (t.part guard)).salted (small_salted small) rfl (Nat.zero_le _) ..) (show 41 * t.n + 46 + 0 ≤ _ by omega)) (Nat.le_add_right ..))
end Stamp
theorem Troupe.shaped {I} {C : Troupe p I} {L first blank trees budget V a b z o n} (good : ((C.node L first blank trees budget).narrow V a).Good b z o n) : Shaped ((C.node L first blank trees budget).narrow V a) :=
  ⟨⟨good.form.draws.1, good.draw, good.form.draws.2⟩, fun m x r => have e := good.even m x r
    ⟨⟨⟨⟨⟨nofun, nofun, rfl, rfl⟩, other false false ⟨rfl, rfl⟩, e.1⟩, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, other false true ⟨rfl, rfl⟩, e.2.1 _ _⟩, fun t l => ⟨rfl, rfl, rfl, fun s a b c => ⟨e.2.2 t l s a b c, rfl⟩⟩⟩, fun j y => have e := good.evenLater m x r j y
      ⟨⟨⟨⟨nofun, nofun, rfl, rfl⟩, other true false ⟨rfl, rfl⟩, fun s a b c => (e.1 s a b c).1⟩, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, other true true ⟨rfl, rfl⟩, fun s a b c => (e.1 s a b c).2⟩, fun t l => ⟨rfl, rfl, rfl, fun s a b c => ⟨e.2 t l s a b c, rfl⟩⟩⟩⟩⟩
theorem Troupe.laid {I} {C : Troupe p I} {N L K first blank trees batches} (link) {V a b z m o n} (good : ((C.lives N L K first blank trees batches link).narrow V a).Good b z m o n) : let A := (C.lives N L K first blank trees batches link).narrow V a
    (∀ c, Other (A.part c)) ∧ ∀ m x r t l, Laid (A.honest.strategy m x r t l) := by
  have even m x (r : _ × Salts) (t : _ × Salts) l s u v c y := (Aside.salted (fun _ => []) (Aside.salted y ((good.turn m x r.1 t.1 l).2 s u v c).1).1).2
  refine ⟨fun c => other link c (by cases link <;> cases c <;> exact ⟨rfl, rfl⟩), ?_⟩
  cases link <;> exact fun m x r t l => ⟨rfl, rfl, rfl, fun s u v c => ⟨even m x r t l s u v c _, rfl⟩⟩
theorem Ridden.formed {X Y} {D : Ridden p X Y} {Shared certs tails ε moves asks} (f : D.Each Shared certs tails ε moves asks) : (∀ blank, Alone (D.stock blank)) ∧ ∀ some, Ties (D.bond some) :=
  ⟨fun blank => alone (Ridden.stockGood f blank) (other false (!D.front) (show (bif D.front then "weights" else "safeguard") = _ ∧ (bif D.front then "sample" else "sample2") = _ by cases D.front <;> exact ⟨rfl, rfl⟩)), fun _ => ⟨rfl, fun z t s a b c => let ⟨_, f⟩ := f z.1
    ⟨((D.B.at (D.rider.pick s)).both_follows D.H ((D.W z.1).at _ (D.mix z.1)) f.passes.1 D.mode _ _ t _ a.1 b.1 c).even, rfl⟩⟩⟩
namespace Fleet
variable (F : Fleet p)
def id (x : F.Secrets) (μ : Fin F.k → Master (Slot p F.size)) (j : Fin F.k) := let o := F.owner j; let C := F.C o.1; (C.stamp o.2).id o.2 C.S.index.pieces (C.rows o.2 (x o.1)) (μ j)
def Named (id : Fin F.k → Commitment) (y : Fin F.m → Commitment × List ProofFiles) : Prop := ∀ i, (y i).1 = id (F.base i false) ∧ (y i).2.map (·.safeguardCommitment) = [id (F.base i true)]
variable {F} (ready : F.Ready) (blank : F.Secrets) {x : F.Secrets} (k : F.Tied x)
include ready
theorem id_asks (μ j) : (F.id x μ j).asExperimentStep.QueryBound (2 ^ 49) := by
  have s := ready.steady (F.owner j).1; have yes := Guarded.sides s.1.1.one.base.1.passes
  refine qb_mono _ (Stamp.id_asks _ _ (by cases (F.owner j).2; exacts [(System.sizes _ yes.1).1, (System.sizes _ yes.2).1]) ..) ?_
  have : (F.C (F.owner j).1).S.index.pieces.length ≤ 2 ^ 48 := (Index.length_pieces _).trans_le ((Nat.le_add_left ..).trans s.2.2.1)
  omega
include k
theorem made_id (e μ r) : let y := (((F.sites blank).life e).made ((F.carry blank e).2.1 (x _)) (μ ∘ F.base (F.split e).1) r).evaluate h
    y.2.1.commitment = (F.id x μ (F.base (F.split e).1 false)).evaluate h ∧ y.2.2.commitment = (F.id x μ (F.base (F.split e).1 true)).evaluate h := by
  have one c z : let A := (F.sites blank).life e; let s := (drawString A.pieces).evaluate h; let ν := μ (F.base (F.split e).1 c)
      (((filled (A.part c)).salted.release s ((A.prover c ((F.carry blank e).2.1 (x _)) ν.1 r.1 s).salted (ν.onto z))).evaluate h).commitment = (F.id x μ (F.base (F.split e).1 c)).evaluate h := by
    obtain ⟨a, b, d⟩ := ready.alike (F.split e).1 c
    have form := Troupe.lives_form (F.C (F.split e).1) F.size (F.L (F.split e).1) (F.K _) (F.first _) (blank _) (2 ^ 26) (F.budget (F.split e).1).batches ((F.split e).2.1 != 0) c
    have word := (Troupe.lives_word (L := F.L (F.split e).1) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) (F.budget (F.split e).1).batches (ready.steady (F.split e).1).1.1 ((F.split e).2.1 != 0) c).2 (x _)
    simp only [id, a, ← b, ← funext (k _ c)]; simp only [Stamp.id, evaluate_bind]
    refine (Committed.release_commitment ..).trans (commit_same form.1.1 form.1.2 ⟨rfl, rfl⟩ ((congrArg₂ Prod.mk (word ..).1 (word ..).2).trans ?_) ..)
    cases c; exacts [rfl, by rw [← d rfl, ← form.2.1.1]; rfl]
  simp only [Life.made, evaluate_bind, evaluate_pure]
  exact ⟨one false _, one true _⟩
variable {X V a V' a'} {more : _ → RandomizedOracleAlgorithm X} (μ : Fin F.k → Master (Slot p F.size))
theorem service_named : ∀ y ∈ ((serviceFrom ((F.sites blank).narrow V a V' a') more x μ).run h).support, F.Named (fun j => (F.id x μ j).evaluate h) y.2.1.1 := fun y m i => by
  obtain ⟨s, m', v⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run v
  obtain ⟨r, u, v⟩ := mem_bind (Star.mem_each m' i); obtain ⟨z, w, v⟩ := mem_map_run v
  let L := lived blank ready x (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) (fun _ _ _ => True) fun _ _ _ => _root_.id
  obtain ⟨e, rfl, zero⟩ : ∃ e, (F.split e).1 = i ∧ (F.sites blank).number e = 0 := ⟨_, (F.find i 0).2, L.counts i 0 (Nat.zero_le _)⟩
  have each := (L.each e).2.2 h
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (each.1.1 ▸ u)
  rw [run_step, PMF.mem_support_pure_iff] at w
  dsimp only; rw [v, w]; erw [((each.2 μ r).1 zero).1]
  exact (made_id ready blank k e μ r).imp_right (congrArg ([·]))
omit blank
theorem program_named {V a V' a'} {more : _ → RandomizedOracleAlgorithm X} (first) : ∀ y ∈ ((programFrom ((F.sites x).narrow V a V' a') first more μ).run h).support, F.Named (fun j => (F.id x μ j).evaluate h) y.2.1.1 := fun y m i => by
  obtain ⟨s, m', v⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run v
  obtain ⟨r, -, v⟩ := mem_bind (Star.mem_each m' (F.find i 0).1); obtain ⟨z, w, v⟩ := mem_map_run v
  rw [run_step, PMF.mem_support_pure_iff] at w
  have := made_id (h := h) ready x k (F.find i 0).1 μ r
  rw [← (Troupe.lives_form _ _ _ _ _ _ _ _ _ false).2.1.2] at this
  replace : z.2.1.commitment = _ ∧ z.2.2.commitment = _ := w ▸ this
  rw [(F.find i 0).2] at this
  exact ⟨(congrArg (·.2.2.1.commitment) v).trans this.1, congrArg ([·]) ((congrArg (·.2.2.2.commitment) v).trans this.2)⟩
end Fleet
end KL
