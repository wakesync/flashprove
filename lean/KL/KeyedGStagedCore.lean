-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGStagedCore.lean: the games of KL/KeyedGStagedNotion against those of KL/KeyedNotion, for any argument. Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedGStagedNotion
import KL.KeyedCore
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type} {R : Relation Key Model Safeguards Request Shown} {A : Argument lam Key Model Safeguards Request} {E : Extractor A} {D : Type} {N : CommitmentNames A D} {β δ ε : ℕ → ℕ → ℝ≥0∞}
open Proof
namespace Naming
variable {C α γ : Type}
/-- Run an algorithm, then go on. -/
def after : OracleAlgorithm lam α → (α → Naming lam C γ) → Naming lam C γ
  | .pure a, g => g a
  | .query q k, g => .query q fun r => after (k r) g
  | .sample n k, g => .sample n fun r => after (k r) g
theorem Bound.more : ∀ {P : Naming lam C α} {t n} (a), P.Bound t n → P.Bound (t + a) n
  | .pure _, _, _, _, _ => by simp [Bound]
  | .query _ _, 0, _, _, h => by simp [Bound] at h
  | .query _ k, t + 1, _, a, h => by rw [Nat.add_right_comm]; simp only [Bound] at h ⊢; exact fun r => Bound.more a (h r)
  | .sample _ k, t, _, a, h => by simp only [Bound] at h ⊢; exact fun r => Bound.more a (h r)
  | .name _ _, _, 0, _, h => by simp [Bound] at h
  | .name _ k, t, n + 1, a, h => by simp only [Bound] at h ⊢; exact Bound.more a h
theorem after_bound {g : α → Naming lam C γ} {b n} (rest : ∀ x, (g x).Bound b n) : ∀ {c : OracleAlgorithm lam α} {a}, c.QueryBound a → (after c g).Bound (b + a) n
  | .pure _, _, _ => (rest _).more _
  | .query _ _, 0, h => h.elim
  | .query _ k, a + 1, h => by rw [← Nat.add_assoc]; simp only [after, Bound]; exact fun r => after_bound rest (h r)
  | .sample _ k, a, h => by simp only [after, Bound]; exact fun r => after_bound rest (by cases a <;> exact h r)
theorem after_run (g : α → Naming lam C γ) : ∀ (c : OracleAlgorithm lam α) (tr), (after c g).run tr = c.withTrace.bind fun o => (g o.1).run (tr ++ o.2)
  | .pure _, _ => by simp only [after, OracleAlgorithm.withTrace, pure_bind, List.append_nil]
  | .query _ k, _ => by simp only [after, run, after_run g, OracleAlgorithm.withTrace, OracleAlgorithm.bind, bind_assoc, List.append_assoc, List.singleton_append]
  | .sample _ k, _ => by simp only [after, run, after_run g, OracleAlgorithm.withTrace, OracleAlgorithm.bind]
theorem last_run (c : OracleAlgorithm lam α) (g : α → γ) (tr) : (after c fun a => (.pure (g a) : Naming lam C γ)).run tr = c.bind fun a => .pure (g a, []) := by
  induction c generalizing tr <;> simp only [after, run, OracleAlgorithm.bind, *]
/-- Output, namings and last trace of a run from the empty trace. -/
def full : Naming lam C α → OracleAlgorithm lam (α × List (C × Trace lam) × Trace lam)
  | .pure a => .pure (a, [], [])
  | .query q k => .query q fun r => (k r).full.bind fun o => .pure (o.1, o.2.1.map fun x => (x.1, (q, r) :: x.2), (q, r) :: o.2.2)
  | .sample n k => .sample n fun r => (k r).full
  | .name c k => k.full.bind fun o => .pure (o.1, (c, []) :: o.2.1, o.2.2)
def shift (tr : Trace lam) (named : List (C × Trace lam)) : List (C × Trace lam) := named.map fun x => (x.1, tr ++ x.2)
theorem run_eq (P : Naming lam C α) (tr) : P.run tr = P.full.bind fun o => .pure (o.1, shift tr o.2.1) := by
  induction P generalizing tr <;> simp [run, full, shift, OracleAlgorithm.bind, bind_assoc, Function.comp_def, *]
/-- Without the namings. -/
def plain : Naming lam C α → OracleAlgorithm lam α
  | .pure a => .pure a
  | .query q k => .query q fun r => (k r).plain
  | .sample n k => .sample n fun r => (k r).plain
  | .name _ k => k.plain
theorem plain_trace (P : Naming lam C α) : P.plain.withTrace = P.full.bind fun o => .pure (o.1, o.2.2) := by
  induction P <;> simp [plain, full, OracleAlgorithm.withTrace, OracleAlgorithm.bind, bind_assoc, *]
theorem plain_bound : ∀ {P : Naming lam C α} {t n}, P.Bound t n → P.plain.QueryBound t
  | .pure _, _, _, _ => by simp [plain, OracleAlgorithm.QueryBound]
  | .query _ _, 0, _, h => by simp [Bound] at h
  | .query _ k, t + 1, _, h => by simp only [Bound] at h; exact fun r => plain_bound (h r)
  | .sample _ k, t, _, h => by simp only [Bound] at h; cases t <;> exact fun r => plain_bound (h r)
  | .name _ _, _, 0, h => by simp [Bound] at h
  | .name _ k, t, n + 1, h => by simp only [Bound] at h; exact plain_bound (P := k) h
def map (g : α → γ) : Naming lam C α → Naming lam C γ
  | .pure a => .pure (g a)
  | .query q k => .query q fun r => (k r).map g
  | .sample n k => .sample n fun r => (k r).map g
  | .name c k => .name c (k.map g)
theorem map_run (g : α → γ) (P : Naming lam C α) (tr) : (P.map g).run tr = (P.run tr).bind fun o => .pure (g o.1, o.2) := by
  induction P generalizing tr <;> simp only [map, run, OracleAlgorithm.bind, bind_assoc, *]
theorem map_bound (g : α → γ) : ∀ {P : Naming lam C α} {t n}, P.Bound t n → (P.map g).Bound t n
  | .pure _, _, _, _ => by simp [map, Bound]
  | .query _ _, 0, _, h => by simp [Bound] at h
  | .query _ k, t + 1, _, h => by simp only [map, Bound] at h ⊢; exact fun r => map_bound g (h r)
  | .sample _ k, t, _, h => by simp only [map, Bound] at h ⊢; exact fun r => map_bound g (h r)
  | .name _ _, _, 0, h => by simp [Bound] at h
  | .name _ k, t, n + 1, h => by simp only [map, Bound] at h ⊢; exact map_bound g h
/-- At the end some commitments are named once more. -/
def again (names : α → List C) : Naming lam C α → Naming lam C Unit
  | .pure a => (names a).foldr .name (.pure ())
  | .query q k => .query q fun r => (k r).again names
  | .sample n k => .sample n fun r => (k r).again names
  | .name c k => .name c (k.again names)
theorem all_run (l : List C) (tr) : (l.foldr .name (.pure ()) : Naming lam C Unit).run tr = .pure ((), l.map (·, tr)) := by
  induction l <;> simp only [List.foldr, run, pure_bind, List.map, *]
theorem again_run (names : α → List C) (P : Naming lam C α) (tr) : (P.again names).run tr = P.full.bind fun o => .pure ((), shift tr o.2.1 ++ (names o.1).map (·, tr ++ o.2.2)) := by
  induction P generalizing tr <;> simp [again, all_run, run, full, shift, OracleAlgorithm.bind, bind_assoc, Function.comp_def, *]
theorem all_bound (t) : ∀ (l : List C) {n}, l.length ≤ n → (l.foldr .name (.pure ()) : Naming lam C Unit).Bound t n
  | [], _, _ => by simp [Bound]
  | _ :: l, n + 1, h => by simp only [List.foldr, Bound]; exact all_bound t l (Nat.le_of_succ_le_succ h)
theorem again_bound {names : α → List C} {m} (few : ∀ a, (names a).length ≤ m) : ∀ {P : Naming lam C α} {t n}, P.Bound t n → (P.again names).Bound t (n + m)
  | .pure _, _, _, _ => all_bound _ _ ((few _).trans le_add_self)
  | .query _ _, 0, _, h => by simp [Bound] at h
  | .query _ k, t + 1, _, h => by simp only [again, Bound] at h ⊢; exact fun r => again_bound few (h r)
  | .sample _ k, t, _, h => by simp only [again, Bound] at h ⊢; exact fun r => again_bound few (h r)
  | .name _ _, _, 0, h => by simp [Bound] at h
  | .name _ k, t, n + 1, h => by rw [Nat.add_right_comm]; simp only [again, Bound] at h ⊢; exact again_bound few h
end Naming
namespace Proof.Staged
variable {α α' α'' : Type}
/-- Experiments are compared after the indexer. -/
theorem after_index {f} {a : A.Keys → Trace lam → OracleAlgorithm lam α} {b : A.Keys → Trace lam → OracleAlgorithm lam α'} {c : A.Keys → Trace lam → OracleAlgorithm lam α''} {U : α → Prop} {V : α' → Prop} {W : α'' → Prop}
    (le : ∀ keys first, prob ((a keys first).run f) {o | U o} ≤ prob ((b keys first).run f) {o | V o} + prob ((c keys first).run f) {o | W o}) :
    PrCoins f (A.withKeysAndTrace a) {out | ∃ o ∈ out, U o} ≤ PrCoins f (A.withKeysAndTrace b) {out | ∃ o ∈ out, V o} + PrCoins f (A.withKeysAndTrace c) {out | ∃ o ∈ out, W o} := by
  simp only [PrCoins, Argument.withKeysAndTrace, run_bind, prob_bind, ← expect_add]
  refine expect_mono _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (some keys, first) => ?_
  have k {γ} (x : OracleAlgorithm lam γ) (Q : γ → Prop) : prob ((x.bind fun out => .pure (some out)).run f) {out | ∃ o ∈ out, Q o} = prob (x.run f) {o | Q o} := (PrCoins_map ..).trans (by simp [PrCoins])
  simpa only [k] using le keys first
theorem after_index_le {a : A.Keys → Trace lam → OracleAlgorithm lam α} {b : A.Keys → Trace lam → OracleAlgorithm lam α'} {U : α → Prop} {V : α' → Prop}
    (le : ∀ f keys first, prob ((a keys first).run f) {o | U o} ≤ prob ((b keys first).run f) {o | V o}) :
    Pr (A.withKeysAndTrace a) (fun _ => {out | ∃ o ∈ out, U o}) ≤ Pr (A.withKeysAndTrace b) fun _ => {out | ∃ o ∈ out, V o} :=
  MeasureTheory.lintegral_mono fun f => (after_index (c := a) (W := fun _ => False) fun keys first => (le f keys first).trans le_self_add).trans (by simp [PrCoins, prob])
theorem ind {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p → q) : (if p then (1 : ℝ≥0∞) else 0) ≤ if q then 1 else 0 := by
  split; · rw [if_pos (h ‹_›)]
  exact zero_le
theorem ind_one {p : Prop} {_ : Decidable p} : (if p then (1 : ℝ≥0∞) else 0) ≤ 1 := by split <;> simp
theorem most (p : PMF α) {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : expect p F ≤ 1 := (expect_mono _ h).trans (expect_const ..).le
variable (E N) in
/-- What is extracted from these commitments at this trace is extracted at all namings of their names. -/
def Agree (keys : A.Keys) (named : List (D × Trace lam)) (names : List D) (tr : Trace lam) : Prop := ∀ name ∈ names, ∀ tr', (name, tr') ∈ named → ∀ c c',
  (N.model c' = name → N.model c = name → E.model keys.1.1 c' tr' = E.model keys.1.1 c tr) ∧ (N.safeguards c' = name → N.safeguards c = name → E.safeguards keys.1.2 c' tr' = E.safeguards keys.1.2 c tr)
theorem Agree.model {keys named names tr c x} (k : Agree E N keys named names tr) (m : N.model c ∈ names) (e : E.model keys.1.1 c tr = some x) : FixesModel E N keys named (N.model c) x :=
  fun c' _ same h => ((k _ m _ h c c').1 same rfl).trans e
theorem Agree.safeguards {keys named names tr c x} (k : Agree E N keys named names tr) (m : N.safeguards c ∈ names) (e : E.safeguards keys.1.2 c tr = some x) : FixesSafeguards E N keys named (N.safeguards c) x :=
  fun c' _ same h => ((k _ m _ h c c').2 same rfl).trans e
/-- **A staged cheat is a plain one at the last trace, or two extractions differ.** -/
theorem staged_of {T Answer : Type} {judge' Wrong'} (k : CheatsAtMost A E (Answer := T) judge' Wrong' β) (steady : Steady E N δ) (cm cm' : Answer → A.Commitment) (answer : Answer → T) {names : Answer → List D} {m} (few : ∀ x, (names x).length ≤ m)
    {judge} (judged : ∀ keys x, judge keys x = judge' keys (cm x) (cm' x) (answer x)) {Wrong : A.Keys → List (D × Trace lam) → Answer → Prop}
    (wrong : ∀ keys named x tr, Agree E N keys named (names x) tr → Wrong keys named x → Wrong' (E.model keys.1.1 (cm x) tr) (E.safeguards keys.1.2 (cm' x) tr) (answer x)) :
    CheatsInStagesAtMost A judge Wrong fun t n => β t 0 + δ t (n + m) := by
  obtain rfl := funext₂ judged
  intro t n P bound
  refine le_trans ?_ (add_le_add (k t 0 T (fun keys => (P keys).plain.bind fun x => .pure (cm x, cm' x, answer x)) .pure (fun _ => queryBound_map _ _ _ (Naming.plain_bound (bound _))) fun _ => trivial)
    (steady t (n + m) (fun keys => (P keys).again names) fun _ => Naming.again_bound few (bound _)))
  refine le_trans (MeasureTheory.lintegral_mono fun f => after_index fun keys first => ?_) (MeasureTheory.lintegral_add_left (measurable_prob_run _ _) _).le
  simp only [Naming.again_run]
  simp only [Naming.run_eq, withTrace_map, Naming.plain_trace, bind_eq, pure_eq, bind_assoc, pure_bind, run_bind, prob_bind, ← expect_add, OracleAlgorithm.run, prob_pure, Set.mem_ofPred_eq]
  refine expect_mono _ fun o => ?_
  by_cases same : Agree E N keys (Naming.shift first o.2.1) (names o.1) (first ++ o.2.2)
  · exact le_add_right (expect_mono _ fun _ => ind (And.imp_right (wrong _ _ _ _ same)))
  · unfold Agree at same; push Not at same; obtain ⟨d, a, tr, b, c, c', no⟩ := same
    refine le_add_left ((most _ fun _ => ind_one).trans (if_pos ⟨trivial, d, tr, first ++ o.2.2, c', c, List.mem_append_left _ b, List.mem_append_right _ (List.mem_map_of_mem a), ?_⟩).ge)
    exact (imp_iff_not_or.1 no).imp_left fun h => by push Not at h; exact h
/-- **A plain cheat is a staged one** that tells these names at once. -/
theorem plain_of {T Answer : Type} {judge} {Wrong : A.Keys → List (D × Trace lam) → Answer → Prop} {n} (k : CheatsInStagesAtMost A judge Wrong ε) (names : A.Commitment → A.Commitment → List D) (few : ∀ a b, (names a b).length = n) (answer : A.Commitment → A.Commitment → T → Answer)
    {judge'} (judged : ∀ keys cm cm' x, judge' keys cm cm' x = judge keys (answer cm cm' x)) {Wrong' : _ → _ → T → Prop} (wrong : ∀ keys cm cm' x tr, Wrong' (E.model keys.1.1 cm tr) (E.safeguards keys.1.2 cm' tr) x → Wrong keys ((names cm cm').map (·, tr)) (answer cm cm' x)) :
    CheatsAtMost A E judge' Wrong' fun a b => ε (a + b) n := by
  obtain rfl : judge' = _ := funext₃ fun a b c => funext (judged a b c)
  intro a b St committer prover hC hP
  have bound {P : Naming lam D Answer} (h : P.Bound b 0) : ∀ l : List D, (l.foldr Naming.name P).Bound b l.length := fun l => by induction l <;> simpa only [List.foldr, List.length, Naming.Bound]
  have runs (P : Naming lam D Answer) (tr) : ∀ l : List D, (l.foldr Naming.name P).run tr = (P.run tr).bind fun o => .pure (o.1, l.map (·, tr) ++ o.2) := fun l => by
    induction l with
    | nil => exact (bind_pure_right _).symm
    | cons c l ih => simp only [List.foldr, Naming.run, ih, bind_assoc, pure_bind, List.map, List.cons_append]
  refine le_trans (after_index_le fun f keys first => ?_) (k (a + b) n (fun keys => .after (committer keys) fun c => (names c.1 c.2.1).foldr .name (.after (prover c.2.2) fun x => .pure (answer c.1 c.2.1 x))) fun keys => ?_)
  · rw [Naming.after_run]
    simp only [runs, Naming.last_run, bind_eq, pure_eq, bind_assoc, pure_bind, run_bind, prob_bind, OracleAlgorithm.run, prob_pure, Set.mem_ofPred_eq, List.append_nil]
    exact expect_mono _ fun _ => expect_mono _ fun _ => expect_mono _ fun _ => ind (And.imp_right (wrong _ _ _ _ _))
  · rw [add_comm]; refine Naming.after_bound (fun c => few c.1 c.2.1 ▸ bound ?_ _) (hC _)
    simpa using Naming.after_bound (b := 0) (n := 0) (g := fun x => (.pure (answer c.1 c.2.1 x) : Naming lam D Answer)) (fun _ => by simp [Naming.Bound]) (hP c.2.2)
/-- One commitment alone, and as one of two. -/
theorem alone_iff {S T : Type} (pick : A.Commitment → A.Commitment → A.Commitment) (own : ∀ c, pick c c = c) {extract : A.Keys → A.Commitment → Trace lam → Option S} {judge} {Wrong : Option S → T → Prop} {Wrong'}
    (same : ∀ keys cm cm' tr x, Wrong' (E.model keys.1.1 cm tr) (E.safeguards keys.1.2 cm' tr) x ↔ Wrong (extract keys (pick cm cm') tr) x) :
    CheatsAloneAtMost A extract judge Wrong β ↔ CheatsAtMost A E (fun keys cm cm' => judge keys (pick cm cm')) Wrong' β := by
  refine ⟨fun k a b St committer prover hC hP => le_trans (after_index_le fun f keys first => ?_) (k a b St (fun keys => (committer keys).bind fun c => .pure (pick c.1 c.2.1, c.2.2)) prover (fun _ => queryBound_map _ _ _ (hC _)) hP),
    fun k a b St committer prover hC hP => le_trans (after_index_le fun f keys first => ?_) (k a b St (fun keys => (committer keys).bind fun c => .pure (c.1, c.1, c.2)) prover (fun _ => queryBound_map _ _ _ (hC _)) hP)⟩
  all_goals simp only [withTrace_map, bind_eq, pure_eq, bind_assoc, pure_bind, run_bind, prob_bind, OracleAlgorithm.run, prob_pure, Set.mem_ofPred_eq, own]
  · exact expect_mono _ fun _ => expect_mono _ fun _ => expect_mono _ fun _ => ind (And.imp_right (same ..).1)
  · exact expect_mono _ fun _ => expect_mono _ fun _ => expect_mono _ fun _ => ind (And.imp_right fun h => (same ..).2 ((own _).symm ▸ h))
end Proof.Staged
open Proof.Staged
section
attribute [local irreducible] CheatsAtMost CheatsInStagesAtMost CheatsAloneAtMost
/-- Binding alone is the binding of KL/KeyedNotion, at the same error. -/
theorem bindingAlone_iff : BindingAlone A E β ↔ Binding A E β :=
  have one {T judge} {W : _ → T → Prop} := alone_iff (E := E) (β := β) (extract := fun keys => E.model keys.1.1) (judge := judge) (Wrong := W) (Wrong' := fun m _ => W m) (fun a _ => a) (fun _ => rfl) fun _ _ _ _ _ => .rfl
  have two {T judge} {W : _ → T → Prop} := alone_iff (E := E) (β := β) (extract := fun keys => E.safeguards keys.1.2) (judge := judge) (Wrong := W) (Wrong' := fun _ s => W s) (fun _ b => b) (fun _ => rfl) fun _ _ _ _ _ => .rfl
  ⟨fun k => ⟨one.1 k.1, two.1 k.2, one.1 k.3, two.1 k.4⟩, fun k => ⟨one.2 k.1, two.2 k.2, one.2 k.3, two.2 k.4⟩⟩
/-- The staged games are stronger. -/
theorem StagedBinding.binding (k : StagedBinding E N ε) : Binding A E fun a b => ε (a + b) 1 :=
  ⟨plain_of k.1 (fun a _ => [N.model a]) (fun _ _ => rfl) (fun a _ x => (a, x)) (fun _ _ _ _ => rfl) fun _ _ _ _ _ no ⟨_, yes⟩ => Option.some_ne_none _ ((yes _ _ rfl (.head _)).symm.trans no),
   plain_of k.2 (fun _ b => [N.safeguards b]) (fun _ _ => rfl) (fun _ b x => (b, x)) (fun _ _ _ _ => rfl) fun _ _ _ _ _ no ⟨_, yes⟩ => Option.some_ne_none _ ((yes _ _ rfl (.head _)).symm.trans no),
   plain_of k.3 (fun a _ => [N.model a]) (fun _ _ => rfl) (fun a _ x => (a, x)) (fun _ _ _ _ => rfl) fun _ _ _ _ _ no yes => no (yes _ _ rfl (.head _)),
   plain_of k.4 (fun _ b => [N.safeguards b]) (fun _ _ => rfl) (fun _ b x => (b, x)) (fun _ _ _ _ => rfl) fun _ _ _ _ _ no yes => no (yes _ _ rfl (.head _))⟩
theorem StagedSoundness.soundness (k : StagedSoundness R E N ε) : Soundness R A E fun a b => ε (a + b) 2 :=
  plain_of k (fun a b => [N.model a, N.safeguards b]) (fun _ _ => rfl) (fun a b x => ((a, b), x)) (fun _ _ _ _ => rfl) fun _ _ _ _ _ no ⟨m, s, a, b, yes⟩ => no ⟨m, a _ _ rfl (.head _), s, b _ _ rfl (.tail _ (.head _)), yes⟩
/-- And they follow from the plain ones where extractions agree. -/
theorem Binding.staged (k : Binding A E β) (steady : Steady E N δ) : StagedBinding E N fun t n => β t 0 + δ t (n + 1) :=
  ⟨staged_of (β := β) (δ := δ) (m := 1) (Answer := A.Commitment × _) k.1 steady (·.1) (·.1) (·.2) (names := fun x => [N.model x.1]) (fun _ => le_rfl) (fun _ _ => rfl) fun _ _ _ _ same no => by_contra fun yes =>
      let ⟨m, e⟩ := Option.ne_none_iff_exists'.1 yes; by exact no ⟨m, same.model (.head _) e⟩,
   staged_of (β := β) (δ := δ) (m := 1) (Answer := A.Commitment × _) k.2 steady (·.1) (·.1) (·.2) (names := fun x => [N.safeguards x.1]) (fun _ => le_rfl) (fun _ _ => rfl) fun _ _ _ _ same no => by_contra fun yes =>
      let ⟨m, e⟩ := Option.ne_none_iff_exists'.1 yes; by exact no ⟨m, same.safeguards (.head _) e⟩,
   staged_of (β := β) (δ := δ) (m := 1) (Answer := A.Commitment × _) k.3 steady (·.1) (·.1) (·.2) (names := fun x => [N.model x.1]) (fun _ => le_rfl) (fun _ _ => rfl) fun _ _ _ _ same no e => by exact no (same.model (.head _) e),
   staged_of (β := β) (δ := δ) (m := 1) (Answer := A.Commitment × _) k.4 steady (·.1) (·.1) (·.2) (names := fun x => [N.safeguards x.1]) (fun _ => le_rfl) (fun _ _ => rfl) fun _ _ _ _ same no e => by exact no (same.safeguards (.head _) e)⟩
theorem SoundInStages.of {Sent : Type} {judge} {asked : Sent → Key × Request} (k : CheatsAtMost A E judge (fun model safeguards x => ¬∃ m ∈ model, ∃ s ∈ safeguards, R.holds (asked x).1 m s (asked x).2) ε) (steady : Steady E N δ) :
    SoundInStages R E N judge asked fun t n => ε t 0 + δ t (n + 2) := by
  unfold SoundInStages
  exact staged_of (β := ε) (δ := δ) (m := 2) (Answer := (A.Commitment × A.Commitment) × _) k steady (·.1.1) (·.1.2) (·.2) (names := fun x => [N.model x.1.1, N.safeguards x.1.2]) (fun _ => le_rfl) (fun _ _ => rfl) fun _ _ _ _ same no ⟨m, a, s, b, yes⟩ =>
    by exact no ⟨m, s, same.model (.head _) a, same.safeguards (.tail _ (.head _)) b, yes⟩
theorem Soundness.staged (k : Soundness R A E ε) (steady : Steady E N δ) : StagedSoundness R E N fun t n => ε t 0 + δ t (n + 2) := by
  unfold Soundness at k; exact SoundInStages.of (judge := A.acceptsAll) (asked := fun x => (x.1, x.2.2.1)) k steady
end
/-- **A change of safeguards is sound**: two proofs under one told name of the model, each with commitments of its own, are right for one model, at twice the error. Under one run of the indexer; safeguards whose name wasn't told are any. -/
theorem SoundInStages.acrossChange {Sent : Type} {judge} {asked : Sent → Key × Request} (k : SoundInStages R E N judge asked ε) : let One := (A.Commitment × A.Commitment) × Sent
    CheatsInStagesAtMost A (fun keys (x : One × One) => do pure ((← judge keys x.1.1.1 x.1.1.2 x.1.2) && (← judge keys x.2.1.1 x.2.1.2 x.2.2)))
      (fun keys named x => let name := N.model x.1.1.1; (N.model x.2.1.1 = name ∧ ∃ trace, (name, trace) ∈ named) ∧
        ¬∃ model, FixesModel E N keys named name model ∧ ∀ y ∈ [x.1, x.2], ∃ safeguards, FixesSafeguards E N keys named (N.safeguards y.1.2) safeguards ∧ R.holds (asked y.2).1 model safeguards (asked y.2).2)
      fun t n => 2 * ε t n := by
  intro One t n P bound
  beta_reduce; rw [two_mul]
  refine le_trans ?_ (add_le_add (k t n (fun keys => (P keys).map (·.1)) fun _ => Naming.map_bound _ (bound _)) (k t n (fun keys => (P keys).map (·.2)) fun _ => Naming.map_bound _ (bound _)))
  refine le_trans (MeasureTheory.lintegral_mono fun f => after_index fun keys first => ?_) (MeasureTheory.lintegral_add_left (measurable_prob_run _ _) _).le
  simp only [Naming.map_run, bind_eq, pure_eq, bind_assoc, pure_bind, run_bind, prob_bind, ← expect_add, OracleAlgorithm.run, prob_pure, Set.mem_ofPred_eq, Bool.and_eq_true]
  refine expect_mono _ fun o => ?_
  by_cases one : ∃ m s, FixesModel E N keys o.2 (N.model o.1.1.1.1) m ∧ FixesSafeguards E N keys o.2 (N.safeguards o.1.1.1.2) s ∧ R.holds (asked o.1.1.2).1 m s (asked o.1.1.2).2
  · obtain ⟨m, s, a, b, c⟩ := one
    refine le_add_left (le_trans (expect_mono _ fun _ => expect_mono _ fun _ => ind fun ⟨yes, ⟨same, tr, named⟩, no⟩ => ⟨yes.2, fun ⟨m', s', a', b', c'⟩ => no ?_⟩) (expect_const ..).le)
    cases (a _ _ rfl named).symm.trans ((same ▸ a') _ _ rfl named)
    exact ⟨m, a, List.forall_mem_cons.2 ⟨⟨s, b, c⟩, List.forall_mem_singleton.2 ⟨s', b', c'⟩⟩⟩
  · exact le_add_right (expect_mono _ fun _ => (expect_mono _ fun _ => ind fun h => ⟨h.1.1, one⟩).trans (expect_const ..).le)
theorem IsStaged.of (binding : Binding A E β) (soundness : Soundness R A E β) (steady : Steady E N δ) {δ'} (le : ∀ t n, ∀ j ≤ 2, δ t (n + j) ≤ δ' t n) : IsStaged R E N δ' fun t n => β t 0 + δ' t n :=
  have k := binding.staged steady
  have at' j (h : j ≤ 2) t n : β t 0 + δ t (n + j) ≤ β t 0 + δ' t n := add_le_add le_rfl (le t n j h)
  have more {T judge} {Wrong : _ → List (D × Trace lam) → T → Prop} (h : CheatsInStagesAtMost A judge Wrong fun t n => β t 0 + δ t (n + 1)) : CheatsInStagesAtMost A judge Wrong fun t n => β t 0 + δ' t n := fun t n P b => (h t n P b).trans (at' 1 one_le_two t n)
  ⟨fun t n P b => (steady t n P b).trans (le t n 0 zero_le_two), ⟨more k.1, more k.2, more k.3, more k.4⟩, fun t n P b => (soundness.staged steady t n P b).trans (at' 2 le_rfl t n)⟩
end CommitAndProve.Preprocessing
