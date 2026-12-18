-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftServed
import Proofs.Pair.Steps

/-! Two providers side by side, as the two components of a system. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Core.At Proofs.Steps Proofs.Serves Proofs.Prover Proofs.Pair.Steps Proofs.Extra.Lift.Deployed
attribute [local irreducible] drawSalts withWorkFallback

section
variable {KA KB PA PB XA XB Pf : Type} (A : StatefulProver KA PA XA Pf) (B : StatefulProver KB PB XB Pf) (u : A.Witness) (v : B.Witness) (most : ℕ)
/-- Both start, and each step is one of theirs. -/
def both : StatefulProver (KA × KB) (PA × PB) (XA ⊕ XB) Pf where
  Secrets := A.Secrets × B.Secrets
  Witness := Unit
  State := A.State × B.State
  start k x := A.start k.1 x.1 >>= fun a => B.start k.2 x.2 >>= fun b => pure ((a.1, b.1), a.2, b.2)
  prove k s y _ := y.elim (fun y => A.prove k.1 s.1 y u >>= fun r => pure (r.1, r.2, s.2)) fun y => B.prove k.2 s.2 y v >>= fun r => pure (r.1, s.1, r.2)
  Admits x l y _ := l.countP (·.isLeft == y.isLeft) < most ∧ y.elim (A.Admits x.1 [] · u) (B.Admits x.2 [] · v)
def bothIndex (a : DeterministicAlgorithm (Option KA)) (b : DeterministicAlgorithm (Option KB)) : DeterministicAlgorithm (Option (KA × KB)) :=
  a >>= fun x => b >>= fun y => pure (x.bind fun x => y.map (x, ·))
theorem bothIndex_iff {a : DeterministicAlgorithm (Option KA)} {b : DeterministicAlgorithm (Option KB)} {h k} : (bothIndex a b).evaluate h = some k ↔ a.evaluate h = some k.1 ∧ b.evaluate h = some k.2 := by
  simp only [bothIndex, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  cases a.evaluate h <;> cases b.evaluate h <;> simp [Prod.ext_iff]
end

section
variable {D : Type} (I : KeyedIOP D) (V : Tensors → Tensors → ProofRequest → Prop) (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) (own : Set I.iop.Secrets)
abbrev lone := I.oldProvider (IsModel := ⊤) (AreConstraints := ⊤) (IsValid := fun _ : Unit => V) () (pure true) H join own
abbrev loneIndex : DeterministicAlgorithm (Option I.iop.Keys) := (I.oldCompiled (IsModel := ⊤) (AreConstraints := ⊤) (IsValid := fun _ : Unit => V) () (pure true)).index
abbrev Shown := ((Commitment × Bytes) × Bytes) × (Commitment × Bytes) × Bytes
def shown (c : Commitment × ProofStrings) : Shown := (I.iop.weights.split c.1 c.2.weights.commitString, I.iop.safeguard.split c.2.safeguardCommitment c.2.safeguard.commitString)
def toProof (π : StepAnswer) : RequestProof := ⟨π.1.weights.copy, π.1.safeguard.copy, π.1.batch, (π.2.headD default).1, (π.2.headD default).2⟩
variable {I} in
def up (t : H.Memory) : I.iop.Secrets × H.Tape × Salts × CommitOutput × CommitOutput := (t.1, t.2.1.1, fun x : ℕ × ℕ × ℕ => t.2.1.2 (4 + x.1, x.2), t.2.2.2.1)
variable {I H} in
def First (t : H.Memory) : Prop := t.2.2.1 = none ∧ t.2.2.2.2 = publishedStrings none t.2.2.2.1
theorem plain_keys (h) : (loneIndex I V).evaluate h = some (keysAt I.iop h) := by
  change (I.iop.makeKeys >>= _).evaluate h = _
  simp only [HolographicProtocol.makeKeys, DeterministicAlgorithm.evaluate_bind, evaluate_workRuled, DeterministicAlgorithm.evaluate_pure]
  rfl
variable {I V H join own}
theorem plain_start (joins : Joins H join) (keys x h) : ((lone I V H join own).stateful.start keys x).run h = ((H.startBatchProver x.1).run h).map fun b => (shown I b.1, up H b.2) := by
  obtain ⟨⟨w, g⟩, held⟩ := x
  simp only [PreprocessingArgument.Provider.stateful, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  refine (joins.commits (w := w) (g := g) h _ fun _ _ _ _ _ _ => rfl).trans ?_
  simp only [HonestProvers.oneDraw, HonestProvers.provider, HonestProvers.startBatchProver, RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, PMF.map_bind, PMF.bind_bind, PMF.pure_map, RandomizedAlgorithm.run_pure, id]
  simp only [HonestProvers.commitOutputs, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  rfl
theorem first_of {x f h b} (m : b ∈ ((H.startBatchProver x f).run h).support) : First b.2 ∧ b.2.2.2.2.2 = b.1.2 := by
  iterate 3 obtain ⟨_, -, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m; exact ⟨⟨rfl, rfl⟩, rfl⟩
/-- A batch with one request. -/
def batch (bound : ChosenProofBound) (keys : I.iop.Keys) (t : H.Memory) (p : I.iop.BatchLayout) (r : ProofRequest) : RandomizedAlgorithm StepAnswer := (·.1) <$> (I.batchProver V H bound .univ).prove keys t (some (p, [(0, r)])) [r]
theorem batch_eq (bound keys) (t : H.Memory) (p r) : (I.batchProver V H bound .univ).prove keys t (some (p, [(0, r)])) [r] = batch (V := V) bound keys t p r >>= fun a => pure (a, t) := by
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := t
  simp only [batch, KeyedIOP.batchProver, map_bind, map_pure, bind_assoc, pure_bind]
theorem plain_prove (bound h) {t : H.Memory} (first : First t) (p r) : (lone I V H join own).stateful.prove (keysAt I.iop h) (up H t) (p, r) () =
    batch (V := V) bound (keysAt I.iop h) t p r >>= fun a => pure (toProof a, up H t) := by
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := t
  obtain ⟨⟨⟩, e⟩ := first
  dsimp only at e; subst e
  simp only [batch, PreprocessingArgument.Provider.stateful, KeyedIOP.oldProvider, KeyedIOP.batchProver, up, map_bind, map_pure, bind_assoc, pure_bind]
  rfl
end

theorem start_law {P} {H : HonestProvers P} {α h} {draw : PMF α} (x) (f : α → α → H.Tape × Salts → H.Tape × Salts)
    (law : (draw.bind fun a => draw.bind fun b => (salted H.sampleTape 32 h).map (f a b)) = salted H.sampleTape 32 h) :
    (draw.bind fun a => draw.bind fun b => (H.startBatchProver x (f a b)).run h) = (H.startBatchProver x).run h := by
  have e f : (H.startBatchProver x f).run h = ((salted H.sampleTape 32 h).map f).map fun t =>
      let o := (H.commitOutputs x t.1 none t.2 t.2).evaluate (ruledHash h); ((o.1.commitment, publishedStrings none o), x, t, none, o, publishedStrings none o) := by
    simp only [HonestProvers.startBatchProver, salted, RandomizedAlgorithm.run_bind, run_ruled, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.map_bind, PMF.map_comp]; rfl
  simp only [e, PMF.map_id, ← PMF.map_bind, law]

variable {z : KeyedSystem} [Unique (Fin z.batchProvers)] [Unique (Fin z.judges)] (H : z.Provers)
abbrev Part (z : KeyedSystem) := Fin z.batchProvers ⊕ Fin z.judges
abbrev provider (c : Part z) (join own) := (lone (z.component c).translated (z.component c).IsValid (H.provers c) join own).stateful
abbrev pair (join own join' own') (N : ℕ) := both (provider H (.inl default) join own) (provider H (.inr default) join' own') () () N
variable (z) in
abbrev pairIndex := bothIndex (loneIndex (z.component (.inl default)).translated (z.component (.inl default)).IsValid) (loneIndex (z.component (.inr default)).translated (z.component (.inr default)).IsValid)
def alone (c : Part z) (y : (z.iop c).BatchLayout × ProofRequest) : Σ i, DisclosedStep (z.iop i) := ⟨c, some (y.1, [(0, y.2)])⟩
variable (z) in
def layer : Macro (Published z) (Σ i, DisclosedStep (z.iop i)) StepAnswer (Shown × Shown) ((z.iop (.inl default)).BatchLayout × ProofRequest ⊕ (z.iop (.inr default)).BatchLayout × ProofRequest) RequestProof :=
  ⟨fun k => (shown (z.component (.inl default)).translated (k.1 (.inl default)), shown (z.component (.inr default)).translated (k.1 (.inr default))), fun y => [y.elim (alone _) (alone _)], fun _ _ π => toProof (π.headD (.empty, []))⟩
def spread (k : (z.iop (.inl default)).Keys × (z.iop (.inr default)).Keys) : Keys z := Sum.rec (uniqueElim k.1) (uniqueElim k.2)
def witness (y : Σ i, DisclosedStep (z.iop i)) : List ProofRequest := y.2.elim [] (·.2.map (·.2))
/-- The components start as if alone. -/
def Apart (y : z.Secrets) : Prop := ∀ h (β : Type) (F : _ → _ → PMF β), (((H.draw >>= started H y).run h).bind fun g => F (g (.inl default)) (g (.inr default))) =
  (((H.provers (.inl default)).startBatchProver (y.own _)).run h).bind fun a => (((H.provers (.inr default)).startBatchProver (y.own _)).run h).bind (F a)

variable {H} {Fits : ∀ i, (z.iop i).Provability}
theorem spread_at (h) : spread (keysAt (z.iop (.inl default)) h, keysAt (z.iop (.inr default)) h) = fun i => keysAt (z.iop i) h :=
  funext fun | .inl i => by cases Unique.eq_default i; exact uniqueElim_default (α := fun i => (z.iop (.inl i)).Keys) _ | .inr i => by cases Unique.eq_default i; exact uniqueElim_default (α := fun i => (z.iop (.inr i)).Keys) _

theorem pair_acts {join own join' own' N} (joins : Joins (H.provers (.inl default)) join) (joins' : Joins (H.provers (.inr default)) join') (x : (pair H join own join' own' N).Secrets)
    (y : z.Secrets) (same : y.own (.inl default) = x.1.1 ∧ y.own (.inr default) = x.2.1) (apart : Apart H y) (k h) :
    Acts (Z := eager H {y} Fits) (Z' := pair H join own join' own' N) (layer z) witness x ⟨y, rfl⟩ (fun i => keysAt (z.iop i) h) (keysAt _ h, keysAt _ h) k h := by
  refine acts_of (fun s t => s = (up _ (t.2 (.inl default)), up _ (t.2 (.inr default))) ∧ ∀ c, First (t.2 c)) (fun β f g e => ?_) ?_
  · simp only [pair, provider, both, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, plain_start joins, plain_start joins', PMF.bind_map, ← same.1, ← same.2, Function.comp_def]
    refine (apart h β fun a b => f (shown (z.component (.inl default)).translated a.1, shown (z.component (.inr default)).translated b.1) (up _ a.2, up _ b.2)).symm.trans ?_
    simp only [eager, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun a => bind_congr_support fun s m => ?_)
    have firsts c : First (s c).2 := by
      obtain ⟨_, u, m⟩ := mem_bind.1 m
      obtain ⟨_, v, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      obtain i | j := c; exacts [(first_of (Sites.mem_inOrder u i)).1, (first_of (Sites.mem_inOrder v j)).1]
    have k u := e _ (((s · |>.1), u), (s · |>.2)) ⟨rfl, firsts⟩
    simp only [← k, layer, PMF.bind_const]
  rintro l (⟨p, r⟩ | ⟨p, r⟩) ⟨⟩ _ t - ⟨rfl, firsts⟩ β f g e <;>
    simp only [pair, provider, both, Sum.elim_inl, Sum.elim_inr, layer, Macro.make, runAll, alone, witness, eager, Option.elim_some, List.map_cons, List.map_nil, batch_eq,
      RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.update_eq_self] <;>
    erw [plain_prove (z.component _).bound h (firsts _), RandomizedAlgorithm.run_bind, PMF.bind_bind] <;>
    exact congrArg _ (funext fun a => (PMF.pure_bind ..).trans (e _ _ _ ⟨rfl, firsts⟩))

theorem pair_fair {join own join' own' N} (x : (pair H join own join' own' N).Secrets) (y : z.Secrets) (same : y.own (.inl default) = x.1.1 ∧ y.own (.inr default) = x.2.1)
    (free : ∀ c i, ¬ (z.component c).isRestricted i) {k} (room : ∀ c, N ≤ (z.component c).bound.batches) :
    Fair (Z := eager H {y} Fits) (Z' := pair H join own join' own' N) (layer z) witness x ⟨y, rfl⟩ k 1 := fun l w _ _ a => by
  have one (c) (l' : List (Σ i, DisclosedStep (z.iop i))) (short : l'.countP (·.1.isLeft == c.isLeft) < N) (p r) (serves : (z.iop c).WellFormed (0 :: r.prompt) r.output ∧ (z.iop c).Admitted p [⟨r.prompt, r.output, 0⟩])
      (valid : (z.component c).IsValid ((z.component c).translated.weights (y.own c).1) ((z.component c).translated.safeguard (y.own c).2) r) : (eager H {y} Fits).Admits ⟨y, rfl⟩ l' (alone c (p, r)) [r] := by
    refine ⟨⟨((List.rtakeWhile_suffix ..).length_le.trans (List.length_filterMap_eq_countP.trans_le (List.countP_mono_left fun y _ k => by
      dsimp only at k; split at k; exacts [by simp [‹_ = (alone c _).1›, alone], nomatch k]))).trans_lt (short.trans_le (room c)), nofun, ?_⟩, fun _ _ k => absurd k (free _ _)⟩
    rintro _ _ ⟨⟩
    exact ⟨serves.2, List.forall_mem_singleton.2 ((if_pos serves.1).mpr valid), fun _ _ m => by cases List.mem_singleton.1 m; exact ⟨rfl, serves.1⟩⟩
  have short : (l.flatMap (layer z).pass).countP (·.1.isLeft == w.isLeft) < N := by
    refine lt_of_eq_of_lt ?_ a.1
    rw [show l.flatMap (layer z).pass = l.map (Sum.elim (alone _) (alone _)) from by simp only [layer, List.map_eq_flatMap], List.countP_map]
    exact List.countP_congr fun | .inl _, _ | .inr _, _ => .rfl
  obtain ⟨p, r⟩ | ⟨p, r⟩ := w
  · exact ⟨le_rfl, one _ _ short p r a.2.1 (same.1 ▸ a.2.2), trivial⟩
  · exact ⟨le_rfl, one _ _ short p r a.2.1 (same.2 ▸ a.2.2), trivial⟩

theorem pair_hides {join own join' own' N S c t} {ε : ℕ → ℕ → ℝ≥0∞} (joins : Joins (H.provers (.inl default)) join) (joins' : Joins (H.provers (.inr default)) join') (free : ∀ c i, ¬ (z.component c).isRestricted i)
    (room : ∀ c, N ≤ (z.component c).bound.batches) (keys : ∀ h, z.index.evaluate h = some fun i => keysAt (z.iop i) h)
    (each : ∀ x : (pair H join own join' own' N).Secrets, ∃ y : z.Secrets, (y.own (.inl default) = x.1.1 ∧ y.own (.inr default) = x.2.1) ∧ Apart H y ∧ HidesAfter (eager H {y} Fits) S c z.index t fun n m _ => ε n m) :
    HidesAfter (pair H join own join' own' N) (Macro.simulator (fun _ : Unit => layer z) (fun _ => S) fun k => ⟨(), spread k⟩) c (pairIndex z) t fun n m _ => ε n m := by
  choose y same apart hides using each
  have read {h k} (m : (pairIndex z).evaluate h = some k) : k = (keysAt _ h, keysAt _ h) :=
    have m := bothIndex_iff.1 m; Prod.ext (Option.some.inj (m.1.symm.trans (plain_keys ..))) (Option.some.inj (m.2.symm.trans (plain_keys ..)))
  refine hides_macro (m := 1) (Z := fun x _ => eager H {y x} Fits) (index := fun _ => z.index) (ε := fun n m _ => ε n m) (Nat.mul_one _).le (fun h k m => ?_)
    fun _ k _ x j _ => ⟨⟨y x, rfl⟩, witness, pair_fair x _ (same x) free room, fun h m => ?_⟩ <;> cases read m
  · exact ⟨(keys h).trans (congrArg some (spread_at h).symm), hides⟩
  · dsimp only; rw [spread_at]; exact pair_acts joins joins' x _ (same x) (apart x) j h

end Proofs.Pair
