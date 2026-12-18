-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsCore.lean: general facts on KL/ArchRuns. Under the rule, the games over runs follow from those in which each run checks and extracts under its own keys. -/
import KL.ArchRuns
import KL.KeyedGCountCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
open Preprocessing.Proof (withTrace_map)
open Preprocessing.Proof renaming bind_assoc → assoc, pure_bind → first
section
variable {lam : ℕ} {I D α β : Type} {Keys Keys' : I → Type} {index : ∀ i, OracleAlgorithm lam (Option (Keys i))} {f : Oracle lam}
theorem untraced (c : OracleAlgorithm lam α) {o} (m : o ∈ (c.withTrace.run f).support) : o.1 ∈ (c.run f).support := by
  have e : (c.withTrace.bind fun o => .pure o.1) = c := by
    clear m; induction c with
    | pure => rfl
    | query q k ih => exact congrArg (OracleAlgorithm.query q) (funext fun r => (assoc ..).trans (ih r))
    | sample n k ih => exact congrArg (OracleAlgorithm.sample n) (funext ih)
  rw [← e, run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨o, m, (PMF.mem_support_pure_iff ..).2 rfl⟩
namespace Staging
/-- The keys in a record are keys that the indexer gives. -/
theorem given (P : Staging lam Keys D α) : ∀ {trace z}, z ∈ ((P.run index trace).run f).support → ∀ b ∈ z.2.1.begun, some b.2 ∈ ((index b.1).run f).support := by
  induction P with
  | pure => intro _ z m; cases (PMF.mem_support_pure_iff ..).1 m; nofun
  | query q k ih => exact fun m => ih _ m
  | sample n k ih => intro _ z m; obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih x m
  | name d k ih =>
    intro _ z m; rw [run, run_bind] at m
    obtain ⟨o, a, m⟩ := (PMF.mem_support_bind_iff ..).1 m; cases (PMF.mem_support_pure_iff ..).1 m; exact ih (z := o) a
  | begin i k ih =>
    intro _ z m; rw [run, run_bind] at m
    obtain ⟨⟨made, tr⟩, a, m⟩ := (PMF.mem_support_bind_iff ..).1 m; rw [run_bind] at m
    obtain ⟨o, c, m⟩ := (PMF.mem_support_bind_iff ..).1 m; cases (PMF.mem_support_pure_iff ..).1 m
    refine List.forall_mem_append.2 ⟨?_, ih _ c⟩
    cases made; · nofun
    exact List.forall_mem_singleton.2 (untraced _ a)
/-- Other names for keys and answer. -/
def recast (g : ∀ i, Keys i → Keys' i) (out : α → β) : Staging lam Keys' D α → Staging lam Keys D β
  | .pure a => .pure (out a)
  | .query q k => .query q fun x => (k x).recast g out
  | .sample n k => .sample n fun x => (k x).recast g out
  | .name d k => .name d (k.recast g out)
  | .begin i k => .begin i fun x => (k (x.map (g i))).recast g out
variable {g : ∀ i, Keys i → Keys' i} {out : α → β}
theorem recast_bound (P : Staging lam Keys' D α) : ∀ {t n r}, P.Bound t n r → (P.recast g out).Bound t n r := by
  induction P with
  | pure => exact fun _ => trivial
  | query q k ih => exact fun b => ⟨b.1, fun x => ih x (b.2 x)⟩
  | sample n k ih => exact fun b x => ih x (b x)
  | name d k ih => exact fun b => ⟨b.1, ih b.2⟩
  | begin i k ih => exact fun b => ⟨b.1, fun x => ih _ (b.2 _)⟩
def _root_.CommitAndProve.Architecture.Record.map (g : ∀ i, Keys i → Keys' i) (record : Record lam Keys D) : Record lam Keys' D := ⟨record.named, record.begun.map fun b => ⟨b.1, g _ b.2⟩⟩
theorem recast_run (P : Staging lam Keys' D α) : ∀ trace, ((P.run (fun i => (index i).bind fun x => .pure (x.map (g i))) trace).bind fun z => .pure (out z.1, z.2)) =
    ((P.recast g out).run index trace).bind fun z => .pure (z.1, z.2.1.map g, z.2.2) := by
  induction P with
  | pure => exact fun _ => rfl
  | query q k ih => exact fun _ => congrArg _ (funext fun x => ih x _)
  | sample n k ih => exact fun _ => congrArg _ (funext fun x => ih x _)
  | name d k ih =>
    intro tr; have := congrArg (OracleAlgorithm.bind · fun z => .pure (z.1, ({ z.2.1 with named := (d, tr) :: z.2.1.named } : Record lam Keys' D), z.2.2)) (ih tr)
    simp only [run, recast, assoc, first] at this ⊢; exact this
  | begin i k ih =>
    intro tr; simp only [run, recast, withTrace_map, assoc, first]
    refine congrArg _ (funext fun o => ?_)
    have := congrArg (OracleAlgorithm.bind · fun z => .pure (z.1, ({ z.2.1 with begun := (o.1.map (g i)).toList.map (⟨i, ·⟩) ++ z.2.1.begun } : Record lam Keys' D), z.2.2)) (ih (o.1.map (g i)) (tr ++ o.2))
    simp only [assoc, first] at this
    refine this.trans (congrArg _ (funext fun z => ?_))
    obtain ⟨_ | _, _⟩ := o <;> rfl
end Staging
/-- The game at one oracle. -/
theorem across_eq (run : OracleAlgorithm lam (α × Record lam Keys D × Trace lam)) (judge : α → OracleAlgorithm lam Bool) (Wrong : Record lam Keys D → Trace lam → α → Prop) :
    PrCoins f (do let (answer, record, trace) ← run
                  let yes ← judge answer
                  pure (yes, record, trace, answer)) {out | out.1 = true ∧ Wrong out.2.1 out.2.2.1 out.2.2.2} =
      expect (run.run f) fun z => if Wrong z.2.1 z.2.2 z.1 then prob ((judge z.1).run f) {true} else 0 := by
  simp only [PrCoins, bind_eq, pure_eq, run_bind, prob_bind, OracleAlgorithm.run, prob_pure, Set.mem_ofPred_eq]
  refine congrArg _ (funext fun z => ?_)
  split
  · simp only [*, and_true]; rw [prob_eq_expect]; exact congrArg _ (funext fun b => by cases b <;> simp)
  · simp only [*, and_false, if_false]; exact expect_const ..
theorem expect_on (p : PMF α) {F G : α → ℝ≥0∞} (le : ∀ a ∈ p.support, F a ≤ G a) : expect p F ≤ expect p G :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases m : a ∈ p.support; · exact mul_le_mul' le_rfl (le a m)
    rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]
/-- **A cheat is one in another game**, by another answer. -/
theorem CheatsAcrossAtMost.via {judge : α → OracleAlgorithm lam Bool} {judge' : β → OracleAlgorithm lam Bool} {Wrong : Record lam Keys D → Trace lam → α → Prop} {Wrong' ε} (k : CheatsAcrossAtMost index judge' Wrong' ε) (out : α → β)
    (sub : ∀ f record trace x, (∀ b ∈ record.begun, some b.2 ∈ ((index b.1).run f).support) → Wrong record trace x → Wrong' record trace (out x) ∧ (judge x).run f = (judge' (out x)).run f) :
    CheatsAcrossAtMost index judge Wrong ε := fun t n r P bound => by
  refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (k t n r (P.recast (fun _ => id) out) (P.recast_bound bound))
  have e := P.recast_run (index := index) (g := fun _ => id) (out := out) []
  have a : (fun i => (index i).bind fun x => .pure (x.map id)) = index := funext fun i => by simp only [Option.map_id, id]; exact bind_pure_right _
  have b (z : β × Record lam Keys D × Trace lam) : (z.1, z.2.1.map (fun _ => id), z.2.2) = z := by simp only [Record.map, id, List.map_id']
  simp only [a, b] at e
  rw [across_eq, across_eq, ← bind_pure_right ((P.recast _ out).run index []), ← e, run_bind, expect_bind]
  refine expect_on _ fun z m => ?_
  simp only [OracleAlgorithm.run, expect_pure]
  split; swap; · exact zero_le
  obtain ⟨u, v⟩ := sub f _ _ _ (P.given m) ‹_›
  rw [if_pos u, v]
theorem inTurn_run {St : Type} : ∀ {n : ℕ} {Out : Fin n → Type} {a b : ∀ i, St → OracleAlgorithm lam (Out i × St)}, (∀ i st, (a i st).run f = (b i st).run f) → ∀ st, (inTurn a st).run f = (inTurn b st).run f
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, a, b, e, st => by simp only [inTurn, run_bind, e, inTurn_run (a := fun i => a i.succ) (b := fun i => b i.succ) fun i => e i.succ]
theorem allParts_run {blocks} {a b : Part blocks → OracleAlgorithm lam Bool} (e : ∀ part, (a part).run f = (b part).run f) : (allParts a).run f = (allParts b).run f := by
  simp only [allParts, run_bind, e]
  refine congrArg _ (funext fun x => congrArg (PMF.bind · _) (inTurn_run (fun i st => ?_) x))
  simp only [run_bind, e]
variable {S S' : Side lam} (same : S.Same S') (k : S.keys f) (k' : S'.keys f) {cm : S.Commitment} {cm' : S'.Commitment} (e : cm ≍ cm')
include same e
theorem Side.Same.verify {π π'} (u : π ≍ π') : S.verifyCommit f k cm π = S'.verifyCommit f k' cm' π' := by
  obtain ⟨rfl, one⟩ := same; cases e; cases u; rw [Subtype.ext (one f k.2 k'.2)]
theorem Side.Same.found {trace value} (u : S.extract f k cm trace = some value) : ∃ found ∈ S'.extract f k' cm' trace, found ≍ value := by
  obtain ⟨rfl, one⟩ := same; cases e; rw [Subtype.ext (one f k.2 k'.2)] at u; exact ⟨_, u, .rfl⟩
end
end CommitAndProve.Architecture
namespace CommitAndProve.Architecture.Runs
variable {lam : ℕ} {I D : Type} {X : Runs lam I D}
/-- At each naming this value is extracted under the run's own key. -/
def FixesOwn (record : X.Record) (c : X.Committed) (value : X.Data c.run.1 c.part) : Prop :=
  ∀ cm, X.name _ cm = c.name → ∀ trace, (c.name, trace) ∈ record.named → X.extractor _ c.part (c.run.2.1 c.part) cm trace = some value
/-- All commitments were checked under the run of the proof. -/
def Proved.Own (x : X.Proved) : Prop := ∀ part, (x.checked part).toCommitted = x.committed part
variable (X) in
/-- Each run binds and is sound beside the others, under its own keys. -/
structure Beside (β ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  member : X.CheatsAtMost Checked.check (fun record _ c => c.run ∈ record.begun ∧ ¬∃ value, FixesOwn record c.toCommitted value) β
  one : X.CheatsAtMost (fun x : Σ c : X.Committed, X.Data _ c.part × (X.argument _).Coins c.part => (X.argument _).opens _ (x.1.run.2.1 _) x.1.commitment x.2.1 x.2.2)
    (fun record _ x => x.1.run ∈ record.begun ∧ ¬FixesOwn record x.1 x.2.1) β
  sound : X.CheatsAtMost Proved.check (fun record _ x => (x.run ∈ record.begun ∧ x.Own) ∧ ¬∃ data, (∀ part, FixesOwn record (x.committed part) (data part)) ∧ (X.relation _).holds x.key data x.request) ε
section
variable (rule : X.OneKey) {f : Oracle lam} {record : X.Record} (given : ∀ b ∈ record.begun, some b.2 ∈ ((X.argument b.1).index.run f).support)
include given in
def keyAt {run : X.Begun} (m : run ∈ record.begun) (part) : ((X.argument run.1).side (X.extractor run.1) part).keys f := ⟨run.2.1 part, _, given _ m, rfl⟩
include rule given
theorem FixesOwn.fixes {c : X.Committed} (m : c.run ∈ record.begun) {value} (own : FixesOwn record c value) : Fixes record c value := fun other m' shares named trace told => by
  obtain ⟨same, names⟩ := rule.2 _ _ shares
  have types : (X.argument other.run.1).Commitment = (X.argument c.run.1).Commitment := (congrArg Side.Commitment same.1).symm
  have k {A B : Type} (e : A = B) {g : B → D} {g' : A → D} (h : g ≍ g') (a : A) : g (cast e a) = g' a := by subst e; cases h; rfl
  exact same.found (keyAt given m _) (keyAt given m' _) (cast_heq types _) (own _ ((k types names _).trans named) trace told)
theorem check_eq (names : ∀ i, (X.argument i).NamesCommitKeys) {c c' : X.Checked} (m : c.run ∈ record.begun) (m' : c'.run ∈ record.begun) (shares : X.Shares c.at c'.at)
    (e : c.commitment ≍ c'.commitment) (u : c.proof ≍ c'.proof) : c.check.run f = c'.check.run f := by
  have one (c : X.Checked) (m : c.run ∈ record.begun) : (X.argument _).named (c.run.2.2 c.key).2 c.part = (X.argument _).name _ (c.run.2.1 c.part) := by
    by_contra no
    exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 (names _ f)) (given _ m) ⟨_, rfl, _, _, no⟩
  simp only [Checked.check, one c m, one c' m']
  exact (rule.2 _ _ shares).1.verify (keyAt given m _) (keyAt given m' _) e u
end
/-- **From the rule to the games over runs**, at the same errors. -/
theorem Beside.isSound {β ε} (own : X.Beside β ε) (rule : X.OneKey) (names : ∀ i, (X.argument i).NamesCommitKeys) : X.IsSound β ε := by
  refine ⟨rule, names, ⟨own.member.via id fun f _ _ c given k => ⟨⟨k.1, fun ⟨v, a⟩ => k.2 ⟨v, a.fixes rule given k.1⟩⟩, rfl⟩, own.one.via id fun f _ _ c given k => ⟨⟨k.1, fun a => k.2 (a.fixes rule given k.1)⟩, rfl⟩⟩, ?_⟩
  unfold Soundness CheatsAtMost
  let mine (x : X.Proved) : X.Proved := if all : ∀ part, X.Shares (x.committed part).at (x.checked part).at then
    { x with checked part := ⟨x.committed part, x.key, cast (congrArg Side.CommitProof (rule.2 _ _ (all part)).1.1).symm (x.checked part).proof⟩ } else x
  refine CheatsAcrossAtMost.via own.sound mine fun f record _ x given won => ?_
  obtain ⟨fits, no⟩ := won
  have all part := (fits.2 part).2.1
  rw [show mine x = _ from dif_pos all]
  refine ⟨⟨⟨fits.1, fun _ => rfl⟩, fun ⟨data, a, b⟩ => no ⟨data, fun part => (a part).fixes rule given fits.1, b⟩⟩, ?_⟩
  simp only [Proved.check, run_bind]
  exact congrArg (PMF.bind · _) (allParts_run fun part => check_eq rule given names (fits.2 part).1 fits.1 (rule.1.symm (all part)) (fits.2 part).2.2 (cast_heq ..).symm)
end CommitAndProve.Architecture.Runs
