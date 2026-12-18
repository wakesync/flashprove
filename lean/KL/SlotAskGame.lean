-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SlotAskGame.lean: a service whose parts are cut by the ask, and two worlds that differ only at inputs under draws that are hidden until they are shown. After KL/KeyedSlotGame. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedSlotHand
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
variable {I : Interface} {A B Ask : Type}
abbrev Interface.asking (I : Interface) (Ask : Type) : Interface := { I with Ask }
/-- The same service; an ask gets its cut of the batch's part. -/
def Service.asking (service : Service I) (ask : I.Ask) (cut : Ask → I.Part → I.Part) : Service (I.asking Ask) :=
  ⟨service.State, service.start, service.batch, fun σ i a => (service.part σ i ask).bind fun p => .done (p.1.map (cut a), p.2)⟩
/-- With an ask the simulator gets only what this ask tells. -/
def ServiceSimulator.perAsk (simulator : ServiceSimulator I A B) : ServiceSimulator I A (I.Ask → B) := { simulator with part σ i a told := simulator.part σ i a (told a) }
/-- Giving out a part changes nothing. -/
def Service.Still (service : Service I) : Prop := ∀ σ i a, ∃ p, service.part σ i a = .done (p, σ)
theorem atNoValues {S : ServiceSimulator I A B} {s leak limits ε} : ZeroKnowledgeAtValuesBy (fun _ => none) S s leak limits ε ↔ ZeroKnowledgeBy S s leak limits ε := Iff.rfl
end VerifiableInference
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Posting
open Ride (expect_swap expect_le_one event_eq event_bind event_map' event_mono union_le event_none)
local notation "Batch" => VerifiableInference.Batch
variable {I J : Interface} {X A B A' B' Ask : Type}
/-- An adversary that a tree plays against the service below sees what the tree gives out. -/
theorem viaTree {values} {S : ServiceSimulator I A B} {s : Service I} {leak limits ε} (zk : ZeroKnowledgeAtValuesBy values S s leak limits ε) (root : Commitment → I.Published → Posting.Tree I X) {n} (few : n ≤ limits.batches)
    (ok : ∀ c p, (root c p).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c p).erase.Bounded limits.queries limits.parts 0) :
    statisticalDistance (ProbWithValues values (s.world.start >>= fun y => (root y.1 y.2.1).out s.world n y.2.2)) (eventProbability ((S.world leak n).start >>= fun y => (root y.1 y.2.1).out (S.world leak n) n y.2.2)) ≤ ε := by
  have near := (zk ⟨scheduler root, fun c p => (root c p).erase, n, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩).1
  rw [← Extending.experiment_back, ← Extending.experiment_back]
  simp only [statisticalDistance, ProbWithValues, Extending.run_map, eventProbability, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (back root ⁻¹' event) le_rfl).trans near
section
variable (ask : I.Ask) (cut : Ask → I.Part → I.Part) (sched : ServiceView (I.asking Ask) → Option (Batch I.Mode))
/-- It asks for each batch's part at once. -/
def eager : Adversary (I.asking Ask) → ℕ → ServiceView (I.asking Ask) → Posting.Tree I (ServiceView (I.asking Ask))
  | .stop, _, v | .nextBatch _, 0, v => .stop v
  | .query x next, n, v => .query x fun d => eager (next d) n { v with queryLog := v.queryLog ++ [(x, d)] }
  | .sample b next, n, v => .sample b fun d => eager (next d) n { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch next, n + 1, v => (sched v).elim (.stop v) fun b => .nextBatch v b fun s => .askPart v.batches.length ask fun _ => eager (next s) n { v with batches := v.batches ++ [s] }
  | .askPart i a next, n, v => .askPart i ask fun p => eager (next (p.map (cut a))) n { v with parts := v.parts ++ [(i, a, p.map (cut a))] }
def eagerWorld (W : World PMF I) : World PMF (I.asking Ask) where
  State := W.State × ℕ
  start := W.start.map fun s => (s.1, s.2.1, s.2.2, 0)
  draw := W.draw
  query σ y := (W.query σ.1 y).map fun a => (a.1, a.2, σ.2)
  batch σ b := (W.batch σ.1 b).bind fun s => (W.part s.2 σ.2 ask).map fun p => (s.1, p.2, σ.2 + 1)
  part σ i a := (W.part σ.1 i ask).map fun p => (p.1.map (cut a), p.2, σ.2)
variable {sched}
theorem eager_ok {P : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, P b) : ∀ (D : Adversary (I.asking Ask)) n v q p, D.Bounded q p v.batches.length →
    (eager ask cut sched D n v).Batches P ∧ (eager ask cut sched D n v).erase.Bounded q (p + n) v.batches.length
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => ⟨trivial, trivial⟩
  | .query x next, _, v, _, _, b => have k d := eager_ok fits (next d) _ { v with queryLog := v.queryLog ++ [(x, d)] } _ _ (b.2 d); ⟨fun d => (k d).1, b.1, fun d => (k d).2⟩
  | .sample _ next, _, v, _, _, b => have k d := eager_ok fits (next d) _ { v with randomSamples := v.randomSamples ++ [d.val] } _ _ (b d); ⟨fun d => (k d).1, fun d => (k d).2⟩
  | .askPart i a next, n, v, _, p, b => have k (d : Option I.Part) := eager_ok fits (next (d.map (cut a))) n { v with parts := v.parts ++ [(i, a, d.map (cut a))] } _ _ (b.2.2 _)
    ⟨fun d => (k d).1, b.1.trans_le le_self_add, b.2.1, fun d => (k d).2.mono le_rfl (by have := b.1; omega)⟩
  | .nextBatch next, n + 1, v, _, _, b => by
    rw [eager]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    have k s := eager_ok fits (next s) n { v with batches := v.batches ++ [s] } _ _ (by simpa using b s)
    exact ⟨⟨fits _ _ e, fun s _ => (k s).1⟩, fun s => ⟨Nat.succ_pos _, Nat.lt_succ_self _, fun _ => by simpa using (k s).2⟩⟩
theorem eager_real {s : Service I} (still : s.Still) : ∀ (D : Adversary (I.asking Ask)) n v σ, (eager ask cut sched D n v).out s.world n σ = (s.asking ask cut).world.steps sched D n v σ
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query x next, _, _, _ => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => eager_real still (next d) ..)
  | .sample b next, _, _, _ => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => eager_real still (next d) ..)
  | .askPart _ _ next, _, _, _ => Eq.symm ((Ride.assoc ..).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun d => (eager_real still (next _) ..).symm)))
  | .nextBatch next, n + 1, v, σ => by
    rw [eager, World.steps]
    obtain _ | b := sched v; · rfl
    refine congrArg (RandomizedOracleAlgorithm.bind _) (funext fun y => ?_)
    obtain ⟨p, e⟩ := still y.2 v.batches.length ask
    exact (congrArg (RandomizedOracleAlgorithm.bind · _) e).trans (eager_real still (next _) ..)
theorem eager_ideal (W : World PMF I) : ∀ (D : Adversary (I.asking Ask)) n v σ, (eager ask cut sched D n v).out W n σ = (eagerWorld ask cut W).steps sched D n v (σ, v.batches.length)
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query x next, _, v, _ => Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun d => (eager_ideal W (next _) _ { v with queryLog := v.queryLog ++ [(x, d.1)] } _).symm)))
  | .sample _ next, _, v, _ => congrArg (PMF.bind _) (funext fun d => eager_ideal W (next _) _ { v with randomSamples := v.randomSamples ++ [d.val] } _)
  | .askPart i a next, _, v, _ => Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun d => (eager_ideal W (next _) _ { v with parts := v.parts ++ [(i, a, d.1.map (cut a))] } _).symm)))
  | .nextBatch next, n + 1, v, σ => by
    rw [eager, World.steps]
    obtain _ | b := sched v; · rfl
    refine Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.bind_map ..).trans (congrArg _ (funext fun p => ?_)))))
    have := eager_ideal W (next y.1) n { v with batches := v.batches ++ [y.1] } p.2
    rw [List.length_append] at this; exact this.symm
end
/-- New draws differ from each other and from the old. -/
def New (z x : List X) : Prop := x.Nodup ∧ ∀ a ∈ x, a ∉ z
theorem new_rare {p : PMF X} {δ} (single : ∀ a, eventProbability p {a} ≤ δ) : ∀ k (z : List X), eventProbability (draws (List.replicate k p)) {x | ¬ New z x} ≤ k * ((z.length + k : ℕ) * δ)
  | 0, z => event_none fun x m => by cases (PMF.mem_support_pure_iff ..).1 m; simp [New]
  | k + 1, z => by
    have old (z : List X) : eventProbability p {a | a ∈ z} ≤ z.length * δ := (event_mono _ fun x _ m => by exact ⟨x, m, rfl⟩).trans (union_le p z ({·}) fun a _ => single a)
    rw [List.replicate_succ, draws, event_bind, Nat.cast_succ, add_mul, one_mul, ← expect_const p (k * _)]
    refine miss (fun x => by rw [event_eq]; exact expect_le_one _ fun y => Set.indicator_le_self' (fun _ _ => zero_le_one) y) ((old z).trans (by gcongr; omega)) fun x n => ?_
    rw [event_map']
    refine (event_mono (F := {y | ¬ New (x :: z) y}) _ fun y _ (u : ¬ New z (x :: y)) v => u ⟨List.nodup_cons.2 ⟨fun c => v.2 x c (.head _), v.1⟩, List.forall_mem_cons.2 ⟨n, fun a m c => v.2 a m (.tail _ c)⟩⟩).trans
      ((new_rare single k (x :: z)).trans (le_of_eq ?_))
    rw [List.length_cons, Nat.add_right_comm, Nat.add_assoc]
/-- As Shut, but each batch hides so many new draws, and an ask may show some: the second world makes these only then. -/
structure Ajar (W W' : World PMF I) (p : PMF X) (d : X) (Hit : BitString → Set X) (count most : ℕ) where
  Ahead : ℕ → List X → W.State → W'.State → Prop
  made : W'.State → ℕ
  long : ∀ n z σ τ, Ahead n z σ τ → z.length = made τ ∧ z.length + n * most ≤ count * most
  start : Over W.start W'.start fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Ahead count [] a.2.2 b.2.2
  draw : W.draw = W'.draw
  query : ∀ n z σ τ y, Ahead n z σ τ → (∀ x ∈ z, x ∉ Hit y) → Over (W.query σ y) (W'.query τ y) fun a b => a.1 = b.1 ∧ Ahead n z a.2 b.2
  batch : ∀ τ b n z σ, Ahead (n + 1) z σ τ → Over (W.batch σ b) ((W'.batch τ b).bind fun b => (draws (List.replicate most p)).map (b, ·)) fun a b => New z b.2 → a.1 = b.1.1 ∧ Ahead n (z ++ b.2) a.2 b.1.2
  part : ∀ τ i ask, ∃ (P : ℕ → Prop) (K : List X → Option I.Part × W'.State), W'.part τ i ask = (draws (List.replicate (made τ) p)).map K ∧
    ∀ n z σ y w, Ahead n z σ τ → w.length = z.length → (∀ j, z.getD j d = if P j then y.getD j d else w.getD j d) → ∃ σ', W.part σ i ask = PMF.pure ((K y).1, σ') ∧ Ahead n w σ' (K y).2
variable {W W' : World PMF I} {p : PMF X} {d : X} {Hit : BitString → Set X} {count most : ℕ} (g : Ajar W W' p d Hit count most) {δ : ℝ≥0∞} (rare : ∀ y, eventProbability p (Hit y) ≤ δ) (single : ∀ a, eventProbability p {a} ≤ δ)
  (sched : ServiceView I → Option (Batch I.Mode)) (F : ServiceView I → ℝ≥0∞)
namespace Ajar
def worst (D : Adversary I) (n v τ z) := ⨆ σ, ⨆ _ : g.Ahead n z σ τ, expect (W.steps sched D n v σ) F
include rare single
theorem steps (one : ∀ v, F v ≤ 1) : ∀ (D : Adversary I) n v q r s τ k, D.Bounded q r s →
    expect (draws (List.replicate k p)) (worst g sched F D n v τ) ≤ expect (W'.steps sched D n v τ) F + (q + n * most : ℕ) * ((count * most : ℕ) * δ) := by
  have le_one D n v τ z : worst g sched F D n v τ z ≤ 1 := iSup₂_le fun _ _ => expect_le_one _ one
  have off D n v τ k c (no : ¬(k = g.made τ ∧ k + n * most ≤ count * most)) : expect (draws (List.replicate k p)) (worst g sched F D n v τ) ≤ c :=
    ((expect_mono_support _ (G := fun _ => 0) fun z u => iSup₂_le fun σ t => absurd (by simpa [draws_length u] using g.long _ _ _ _ t) no).trans_eq (expect_const ..)).trans zero_le
  intro D
  induction D with
  | stop => exact fun _ _ _ _ _ _ _ _ => ((expect_mono _ fun z => iSup₂_le fun _ _ => le_rfl).trans_eq (expect_const ..)).trans le_self_add
  | query y next ih =>
    intro n v q r s τ k b
    by_cases le : k = g.made τ ∧ k + n * most ≤ count * most; swap; · exact off _ _ _ _ _ _ le
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.1.ne'
    refine (miss (c := (count * most : ℕ) * δ) (g := fun z => expect (W'.query τ y) fun a => worst g sched F (next a.1) n { v with queryLog := v.queryLog ++ [(y, a.1)] } a.2 z) (le_one _ _ _ _)
      ((draws_rare _ fun _ m => List.eq_of_mem_replicate m ▸ rare y).trans (by rw [List.length_replicate]; gcongr; omega)) fun z good => iSup₂_le fun σ t => ?_).trans ?_
    · erw [expect_bind]
      refine g.query _ _ _ _ y t (fun x m c => good ⟨x, m, c⟩) _ _ ?_
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, r⟩
      exact le_iSup₂_of_le _ r le_rfl
    · erw [expect_swap, expect_bind]
      refine (add_le_add_left (more fun a _ => ih a.1 n _ q _ _ a.2 k (b.2 _)) _).trans (le_of_eq ?_)
      rw [add_assoc, ← add_one_mul, ← Nat.cast_succ, Nat.succ_add]
  | sample c next ih =>
    intro n v q r s τ k b
    refine (expect_mono _ (G := fun z => expect (W'.draw c) fun a => worst g sched F (next a) n { v with randomSamples := v.randomSamples ++ [a.val] } τ z) fun z => iSup₂_le fun σ t => ?_).trans ?_
    · erw [expect_bind, g.draw]; exact expect_mono _ fun a => le_iSup₂_of_le σ t le_rfl
    · erw [expect_swap, expect_bind]; exact more fun a _ => ih a n _ q _ _ τ k (b _)
  | nextBatch next ih =>
    rintro (_ | n) v q r s τ k b; · exact ((expect_mono _ fun z => iSup₂_le fun _ _ => le_rfl).trans_eq (expect_const ..)).trans le_self_add
    by_cases le : k = g.made τ ∧ k + (n + 1) * most ≤ count * most; swap; · exact off _ _ _ _ _ _ le
    rw [World.steps]
    cases e : sched v with
    | none => exact ((expect_mono _ fun z => iSup₂_le fun _ _ => by rw [World.steps, e]).trans_eq (expect_const ..)).trans le_self_add
    | some t' =>
    let next' (a : Shown I × W'.State) z := worst g sched F (next a.1) n { v with batches := v.batches ++ [a.1] } a.2 z; let c : ℝ≥0∞ := most * ((count * most : ℕ) * δ)
    refine (expect_mono_support _ (G := fun z => (expect (W'.batch τ t') fun a => expect (draws (List.replicate most p)) fun z' => next' a (z ++ z')) + c) fun z u => iSup₂_le fun σ t => ?_).trans ?_
    · erw [World.steps, e, expect_bind]
      refine (g.batch τ t' n z σ t _ (fun a => if New z a.2 then next' a.1 (z ++ a.2) else 1) ?_).trans ?_
      · rintro ⟨_, _⟩ ⟨⟨_, _⟩, _⟩ k
        by_cases c : New z ‹List X›
        · obtain ⟨rfl, r⟩ := k c; refine le_of_le_of_eq ?_ (if_pos c).symm; exact le_iSup₂_of_le _ r le_rfl
        · exact (expect_le_one _ one).trans_eq (if_neg c).symm
      simp only [expect_bind, expect_map]
      refine more fun a _ => miss (fun x => by split; exacts [le_one .., le_rfl]) ((new_rare single most z).trans ?_) fun x (k : ¬¬_) => (if_pos (not_not.1 k)).le
      have := draws_length u; rw [List.length_replicate] at this; have := le.2; rw [add_one_mul] at this
      dsimp only [c]; gcongr; omega
    · rw [expect_add, expect_const]; erw [expect_swap, expect_bind]
      refine (add_le_add_left (more fun a _ => le_of_eq_of_le ?_ (ih a.1 n { v with batches := v.batches ++ [a.1] } q _ _ a.2 (k + most) (b _))) _).trans (le_of_eq ?_)
      · rw [List.replicate_add, draws_append, expect_bind]; simp only [expect_map]; rfl
      rw [add_assoc, ← add_mul, ← Nat.cast_add, add_one_mul, Nat.add_assoc]
  | askPart i x next ih =>
    intro n v q r s τ k b
    by_cases le : k = g.made τ ∧ k + n * most ≤ count * most; swap; · exact off _ _ _ _ _ _ le
    obtain ⟨P, K, e, lies⟩ := g.part τ i x
    let μ := draws (List.replicate k p); let H (f : ℕ → X) := worst g sched F (.askPart i x next) n v τ ((List.range k).map f)
    have back : expect μ (worst g sched F (.askPart i x next) n v τ) = expect (μ.map fun a j => a.getD j d) H := by
      have e z (u : z ∈ μ.support) : (List.range k).map (z.getD · d) = z := have := draws_length u; List.ext_getElem (by simp_all) fun j a c => by simp [c]
      rw [expect_map]; exact le_antisymm (expect_mono_support _ fun z u => (congrArg (worst g sched F _ n v τ) (e z u)).ge) (expect_mono_support _ fun z u => (congrArg (worst g sched F _ n v τ) (e z u)).le)
    rw [back, merged p d k P]; simp only [expect_bind, expect_map]
    erw [World.steps, e, ← le.1, expect_bind, expect_map]
    refine more fun y u => le_trans (expect_mono_support _ fun w u' => iSup₂_le fun σ t => ?_) (ih (K y).1 n _ q _ _ (K y).2 k (b.2.2 _))
    have ly := draws_length u; have lw := draws_length u'; rw [List.length_replicate] at ly lw
    obtain ⟨σ', e', t'⟩ := lies n _ σ y w t (by simpa using lw) fun j => by by_cases c : j < k <;> simp [c, ly, lw, List.getD_eq_getElem?_getD]
    erw [World.steps, e', pure_then]; exact le_iSup₂_of_le σ' t' le_rfl
include g
theorem near {D q r} (b : ∀ c u, Adversary.Bounded (D c u) q r 0) : statisticalDistance (eventProbability (W.experiment sched D count)) (eventProbability (W'.experiment sched D count)) ≤ (q + count * most : ℕ) * ((count * most : ℕ) * δ) := by
  have le E : pr (W.experiment sched D count) E ≤ pr (W'.experiment sched D count) E + (q + count * most : ℕ) * ((count * most : ℕ) * δ) := by
    rw [show ∀ p, pr p E = _ from (event_eq · E), show ∀ p, pr p E = _ from (event_eq · E)]
    erw [expect_bind, expect_bind, ← expect_const W'.start ((_ : ℕ) * _), ← expect_add]
    refine g.start _ _ ?_
    rintro ⟨c, u, σ⟩ ⟨_, _, τ⟩ ⟨rfl, rfl, t⟩
    refine le_trans ?_ (steps g rare single sched (E.indicator 1) (fun v => Set.indicator_le_self' (fun _ _ => zero_le_one) v) _ count _ _ _ _ τ 0 (b c u))
    erw [expect_pure]; exact le_iSup₂_of_le σ t le_rfl
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 (le E)) (tsub_le_iff_left.2 ((ENNReal.add_le_add_iff_right (pr_ne_top _ Eᶜ)).1 ((pr_add_compl ..).trans_le ?_)))
  rw [add_assoc, add_comm (_ * _)]
  exact (pr_add_compl _ E).symm.trans_le (add_le_add le_rfl (le _))
end Ajar
include rare single in
/-- From whole parts to cuts by the ask, by a simulator that is told less. -/
theorem asked {values} {S : ServiceSimulator I A B} {S' : ServiceSimulator (I.asking Ask) A' B'} {s : Service I} {leak leak' parts ε} {limits : Limits I.Mode} (ask cut) (still : s.Still)
    (zk : ZeroKnowledgeAtValuesBy values S s leak { limits with parts := parts + limits.batches } ε) (ajar : ∀ n ≤ limits.batches, Ajar (eagerWorld ask cut (S.world leak n)) (S'.world leak' n) p d Hit n most) (steady : Consistent S') :
    ZeroKnowledgeAtValuesBy values S' (s.asking ask cut) leak' { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * δ)) := fun run => by
  have few : run.batchCount ≤ limits.batches := run.few
  refine ⟨(Extending.triangle _ _ _).trans (add_le_add ?_ (((ajar _ few).near rare single _ run.bounded).trans (by gcongr))), steady.log ..⟩
  have k := viaTree zk (fun c u => eager ask cut run.scheduler (run.adversary c u) run.batchCount { commitment := c, published := u }) few fun c u =>
    (eager_ok ask cut run.fits _ _ { commitment := c, published := u } _ _ (run.bounded c u)).imp_right (·.mono le_rfl (Nat.add_le_add_left few _))
  simp only [eager_real ask cut still, eager_ideal] at k
  exact Eq.mp (congrArg (fun x => statisticalDistance _ (eventProbability x) ≤ ε) (PMF.bind_map ..).symm) k
end FlashProve.Compiler.OwnSlot
