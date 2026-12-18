-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Theorems
import Proofs.Published.Coins

open scoped Proofs.Conditions

/-! The service under published masters is the hall under published roots. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Published
open Statements Proofs.Prover Proofs.Sites Proofs.Joint HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy Issue)
open VerifiableInference (RandomizedOracleAlgorithm)
open Proofs.Keys (Asks bound_bind bound_before bound_mono bound_pure keys_hides)
open scoped ENNReal Proofs.Blind.Kernel
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared

theorem into_inOrder {h : Hash} : ∀ {n} {α : Fin n → Type} {f : ∀ i, RandomizedAlgorithm (α i)} {x : ∀ i, α i},
    (∀ i, x i ∈ ((f i).run h).support) → x ∈ ((inOrder f).run h).support
  | 0, _, _, _, _ => (PMF.mem_support_pure_iff ..).2 (funext fun i => i.elim0)
  | n + 1, α, f, x, m => by
    simp only [inOrder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, m 0, Fin.tail x, into_inOrder fun i => m i.succ, (Fin.cons_self_tail x).symm⟩

theorem steps_start {I : Interface} (V : World PMF I) (start sched) (a : Adversary I) : ∀ n u s, World.steps { V with start } sched a n u s = V.steps sched a n u s := by
  induction a with
  | stop => intros; simp only [World.steps]
  | nextBatch k ih => rintro (_ | n) u s <;> simp only [World.steps, ih]
  | _ => rename_i ih; intros; simp only [World.steps, ih]

abbrev _root_.Statements.Ties.proveWith {n files plans} (X : @Ties n files plans) {own} (M : X.Matrices own) (coins : Fin X.masters → PublishedRandomness) (kept) := X.prove M kept fun j => (coins j).run
abbrev _root_.Statements.Installation.serviceWith {n} (V : Installation n) (S : Statements.Searches) (y : V.Secrets) (M : S.Secrets) (coins : Fin V.ties.masters → PublishedRandomness) (c) :=
  V.service S y c (inOrder fun _ => drawShared V.cells) (S.prove M) fun j => (coins j).run

section
variable {n files plans} (X : @Ties n files plans) {own} (M : X.Matrices own) (coins : Fin X.masters → PublishedRandomness) (kept : Fin n → CommitOutput × RandomTape)
theorem proveWith_eq : X.proveWith M coins kept = (do
    let masters ← inOrder fun j => releaseWith (X.tie (X.maker j)) (X.labels (X.maker j)) (M.master j) (M.masterArrays j) (coins j)
    let proofs ← inOrder fun e => (X.tie e).proveUnder (X.separators e) (own _) (arrayOf (M.master (X.masterOf e))) (M.tieArrays e) (kept (X.setupOf e)) (masters (X.masterOf e))
    pure (fun j => (masters j).1.commitment, proofs)) := rfl

theorem possible (h) : ∀ t ∈ ((X.proveWith M coins kept).run h).support, t ∈ ((X.prove M kept).run h).support := by
  rw [proveWith_eq]
  simp only [Ties.prove, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff]
  refine fun t ⟨a, m, k⟩ => ⟨a, into_inOrder fun j => ?_, k⟩
  have m := mem_inOrder m j
  rw [run_releaseWith, PMF.mem_support_pure_iff] at m
  exact m ▸ mem_coins h _ _

theorem bound_proveWith (few : X.count ≤ 32) : (X.proveWith M coins kept).QueryBound (2 ^ 60) := by
  have masters : X.masters ≤ X.count := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective X.makes)
  rw [proveWith_eq]
  exact bound_mono (bound_bind (bound_inOrder fun _ => bound_releaseWith ..) fun _ =>
    bound_before (bound_inOrder fun _ => MasterRuns.bound_under _ _ _ _ _ _ _) fun _ => bound_pure _ _) (by omega)
end

variable {n : ℕ} {V : Installation n} {c : Fin (V.coServices.last + 1)} {S : Statements.Searches} (coins : Fin V.ties.masters → PublishedRandomness)

variable (c) in
def tiesWith (y : V.Secrets) (a : ∀ i, Started c y (.inl i)) := V.ties.proveWith y.masters coins fun i => ((a i).2.2.2.releases.1, (a i).2.2.2.ρ false)

theorem run_startWith (y M h) : (V.serviceWith S y M coins c).start.run h = ((inOrder fun _ => drawShared V.cells).run h).bind fun shared =>
    ((sitesStart c y shared).run h).bind fun a => ((judgesStart c y shared).run h).bind fun b => ((S.prove M).run h).bind fun f => ((tiesWith c coins y a).run h).bind fun t =>
    PMF.pure (fun _ => false, (fun i => ((both a b i).1, (both a b i).2.1), t, f), fun i => (both a b i).2.2, []) := by
  refine (Joint.run_startBy ..).trans ?_
  iterate 3 refine congrArg _ (funext fun _ => ?_)
  exact PMF.bind_comm ..

theorem serves {y M limits Q} (k : HoldsInEveryRun (fixedInner V c S y M) limits Q) : HoldsInEveryRun (V.serviceWith S y M coins c) limits Q := by
  intro run h v m
  refine k run h v ?_
  rw [Wrapper.run_experiment] at m ⊢
  obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  refine (PMF.mem_support_bind_iff ..).2 ⟨x, ?_, ?_⟩
  · dsimp only at mx ⊢
    rw [run_startWith] at mx
    erw [Joint.run_start]
    simp only [PMF.mem_support_bind_iff] at mx ⊢
    obtain ⟨s, ms, a, ma, b, mb, f, mf, t, mt, e⟩ := mx
    exact ⟨s, ms, a, ma, b, mb, t, possible _ _ _ _ _ t mt, f, mf, e⟩
  · exact (congrArg (v ∈ PMF.support ·) (steps_start (Wrapper.atHash (fixedInner V c S y M) h) _ _ _ _ _ _)).mp m

theorem asks (small : Small V) (few : S.count ≤ 16) (y M) : Asks (V.serviceWith S y M coins c) (2 ^ 62) (5 * 2 ^ 53) :=
  have k := service_asksBy small S y c (fun _ => bound_proveWith _ _ coins _ small.2.2) (bound_inOrder (q := 0) fun _ => bound_drawShared V.cells) (bound_searches few M)
  ⟨bound_mono k.start (by norm_num), k.batch, k.bitCheck⟩

variable {Z : Seating V c} {N : ℕ} {L} {same : Z.leaves = L} {y : V.Secrets} {x : (Z.hall N same).Secrets} (holds : Z.Holds N same y x) {coins} {P : Fin V.ties.masters → Issue}
  (issues : ∀ j, Issues (V.ties.tie (V.ties.maker j)) (V.ties.labels (V.ties.maker j)) (y.masters.master j) (y.masters.masterArrays j) (coins j) (P j))

theorem told_is (Z : Seating V c) {M : ∀ _, _} {σ : _ → _} (issues : ∀ j, Issues (V.ties.tie (V.ties.maker j)) (V.ties.labels (V.ties.maker j)) (M j) (σ j) (coins j) (P j)) (e) : (Z.tie e).joined.told = (P (V.ties.masterOf e)).tie.told :=
  ((Z.hall 0 rfl).same e).2.trans ((congrArg JoinedBy.told (Z.joined_eq _)).trans ((Masters.told_eq ..).trans (issues _).told.symm))

include holds issues
set_option maxHeartbeats 1000000 in
theorem ties_coupled (h) (marked : Z.Marked h) {a : ∀ i, Started c y (.inl i)} {z : ∀ k, Commitment × List SrcFiles × (((Z.hall N same).node k).service (x.held k)).State}
    (begins : ∀ i, Z.Begins y x h (.inl i) (a i) (z _)) (usual : ∀ k, z k ∈ ((((Z.hall N same).node k).service (x.held k)).start.run (ruledHash h)).support) :
    Coupled (fun t p => t = readTies V (fun i => (a i).2.1) p) ((tiesWith c coins y a).run h)
      ((HallBy.filesUnder x P fun k => (z k).2.2.2.2.1).run (ruledHash h)) := by
  let J := Z.hall N same
  simp only [tiesWith, proveWith_eq, HallBy.filesUnder, KL.filesAt, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_bind', run_done, Masters.each_step, PMF.pure_bind]
  refine (Sites.inOrder_coupled fun j => ((issues j).alike h).mono
      (S := fun a b => _ ∧ b ∈ PMF.support _) fun _ _ _ m k => And.intro k m).bind fun masters _ masters' _ released => ?_
  refine (Sites.inOrder_coupled (R := fun e π made => π = Masters.equalityProof (V.ties.tie e).text (a (V.ties.setupOf e)).2.1
    (masters' (V.ties.masterOf e)).2.1 made) fun e => ?_).bind fun proofs _ made _ same =>
      Coupled.pure (Prod.ext (funext fun j => (congrArg (·.1) (released j).1.2.1.1).symm) (funext same))
  obtain ⟨d, r, -, ⟨_, ⟨⟩, drawn⟩, u, v⟩ := begins (V.ties.setupOf e)
  have mem : Chair.keep _ _ _ r ∈ ((J.node (J.memberOf e)).honest.sample.run (ruledHash h)).support := by
    have m := usual (J.memberOf e)
    erw [v, ← KL.Final.Beside.outset_own, run_outset] at m
    obtain ⟨r', m, e⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (congrArg (·.2.2.2.2.1) e : r' = Chair.keep _ _ _ r) ▸ m
  obtain ⟨tapes, string, own, shares⟩ := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose_spec.choose_spec.2.2.2.2 y h _ _ (marked _) d r drawn mem
  rw [← holds.own] at string own shares
  obtain ⟨⟨tape, ⟨posted, key⟩, lies⟩, drawn⟩ := released (V.ties.masterOf e)
  rw [← Z.same_half e] at lies tape
  have rows := (holds.rows (V.ties.masterOf e)).trans (issues _).rows.symm
  have tied := x.tied e; rw [rows] at tied
  have one : (J.joined e).secret tied = (J.joined e).secret (x.tied e) := by congr 1; rw [rows]
  have k := prove_as (Z.grounded e) (V.ties.tie e) (Z.joined_eq e) (V.ties.labels e).1 (congrArg (· e |>.2) holds.fill) (x.tied e) ((congrArg _ (holds.own _)).trans (Z.own_eq e y)) (holds.rows _) _ (masters' (V.ties.masterOf e)).1 tape h
    string own lies shares (one ▸ JoinedBy.carried _ _ (told_is Z issues e) tied (P _).tied _ ((P _).made _ _ drawn))
  have state : (z (J.memberOf e)).2.2.2.2.1 = Chair.keep _ _ _ r := congrArg (·.2.2.2.2.1) v
  rw [← tapes] at k
  have k' := k.mono (S := fun π made => π = Masters.equalityProof (V.ties.tie e).text (started (V.provers y c (.inl _)) (y.own _) h d).2.1 (masters' (V.ties.masterOf e)).2.1 made) (by
    rintro _ - _ - rfl
    rw [posted]
    simp only [Masters.equalityProof, ← key]
    rfl)
  rw [u]
  erw [state]
  exact byKernel% k'

set_option maxHeartbeats 2000000 in
theorem under_starts (cells : N = V.cells) (none : S.count = 0) (M) {h} (marked : Z.Marked h) : Starts (Z.turns id) (fun m => scoreOf c y m.1) (V.serviceWith S y M coins c)
    (HallBy.seatsUnder x P) (V.limits y 0).admits h (Seating.seatsNoted S Z N same) (Seating.readSeats S Z N same) := by
  let J := Z.hall N same
  have empty : (S.prove M).run h = PMF.pure (fun _ => (default, {}, [], [])) := (PMF.map_id _).symm.trans
    (Eq.trans (congrArg (PMF.map · _) (funext fun _ => funext fun j => (j.cast none).elim0)) (PMF.map_const ..))
  have start : (HallBy.seatsUnder x P).start.run (ruledHash h) = ((FloorBy.draw ⟨n, N, L⟩).run (ruledHash h)).bind fun ν =>
      ((RandomizedOracleAlgorithm.each fun k => HallBy.outset x k ν).run (ruledHash h)).bind fun z => ((HallBy.filesUnder x P fun i => (z i).2.2.2.2.1).run (ruledHash h)).bind fun files =>
        PMF.pure (default, (fun i => ((z i).1, (z i).2.1), files), fun i => (z i).2.2, []) := by
    simp only [HallBy.seatsUnder, VerifiableInference.Service.also, FlashProve.Compiler.Kits.together, run_bind', run_done, PMF.bind_bind, PMF.pure_bind]
  unfold Starts
  erw [run_startWith, start, ← cells]
  simp only [empty, PMF.pure_bind]
  refine (Seating.draws h same N _).bind fun shared _ ν drawn shares => ?_
  have each i : Coupled (Z.Begins y x h i) ((startOf c y (shared ∘ (V.server i).commitmentOf) i).run h) ((HallBy.outset x (place V i) ν).run (ruledHash h)) := by
    have k := (Z.at' i).start y h _ _ (marked _) N (shared ∘ (V.server i).commitmentOf) (ν ∘ (V.server i).commitmentOf) fun g => by rw [Seating.leaves_eq, same]; exact shares _
    rw [← holds.own] at k
    unfold HallBy.outset HallBy.Secrets.held
    rwa [show J.master (place V i) = _ from congrArg (V.server · |>.commitmentOf) (Equiv.symm_apply_apply ..)]
  have two := both_coupled (h := h) (h' := ruledHash h) (α := Started c y) (f := fun i => startOf c y (shared ∘ (V.server i).commitmentOf) i)
    (β := fun k => Commitment × List SrcFiles × ((J.node k).service (x.held k)).State) (f' := fun k => HallBy.outset x k ν) (R := Z.Begins y x h) each
  have join {α β γ : Type} (μ : PMF α) (μ' : PMF β) (f : α → β → PMF γ) : (μ.bind fun a => μ'.bind (f a)) = (μ.bind fun a => μ'.bind fun b => PMF.pure (a, b)).bind fun u => f u.1 u.2 := by
    simp only [PMF.bind_bind, PMF.pure_bind]
  rw [join]
  refine two.bind fun a _ z m k => ?_
  have usual := HallBy.begins (J := J) (x := x) holds.tied drawn z (FlashProve.Compiler.Star.mem_each m)
  have begun i : Begun (V.provers y c i) (y.own i) ((Z.at' i).Good y) (x.held (place V i)) (Z.adder i) h (both a.1 a.2 i) (z (place V i)) := by
    obtain ⟨d, r, k, -, u, v⟩ : Z.Begins y x h i (both a.1 a.2 i) (z (place V i)) := by
      obtain i | j := i
      exacts [k.1 i, k.2 j]
    rw [u, v]; exact k.begun
  refine (ties_coupled holds issues h marked (a := a.1) (z := z) k.1 usual).bind fun t _ p _ e => Coupled.pure ?_
  dsimp only
  erw [noting_start, noteAll_eq]
  simp only [show ∀ p k, (Seating.seatsNoted S Z N same).shows p k = (p, k.2) from fun _ _ => Prod.ext (hall_shows ..) rfl]
  refine ⟨rfl, ?_, ?_⟩
  · rw [e]; exact read_eq (a := both a.1 a.2) (own := fun i => ((z (place V i)).1, (z (place V i)).2.1))
      (fun i => Prod.ext (begun i).commitment ((begun i).published.trans (by rw [Seating.setups_eq]; rfl))) ..
  · erw [show nowOf _ h (Seating.seatsNoted S Z N same) _ _ = _ from Seating.hall_now h default (fun i => ((z i).1, (z i).2.1), p)]
    have sims i : Sims (fun _ => scoreOf c y i) (A := ProofStrings) (B := List SrcFiles) (batchProverOf c y i) ((J.node (place V i)).service (x.held _)) (fun m => (V.limits y 0).admits ⟨i, m⟩) h (turnsBy (Z.at' i).μ).slots
        (Z.nowAt h (fun i => ((z (place V i)).1, (z (place V i)).2.1)) i) (both a.1 a.2 i).2.2 (z (place V i)).2.2 := by
      have := (holds.stands i).sims (begun i); rwa [Seating.setups_eq] at this
    exact (switch_all (fun k => ((J.node k).service (x.held k) : Src _ (List SrcFiles))) (place V).injective (HallBy.seatsUnder x P).start).sims
      (P := fun i => (V.server i).iop) (Z := batchProverOf c y) (first := pure (both a.1 a.2)) (admits := (V.limits y 0).admits) sims ⟨rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem transfer (cells : N = V.cells) (few : V.coServices.count + V.judges ≤ 16) (none : S.count = 0) (M) (fair : (Z.indexes S).Fair) {sim ε t}
    (zk : VerifiableInference.ZeroKnowledgeBy sim (VerifiableInference.Service.after (I := (Z.hall N same).seated) (Z.indexes S).making.asExperimentStep
      fun made => HallBy.seatsUnder (J := (Z.hall N same).mark (Z.marksOf ((Z.indexes S).tags made))) (x.mark _) P) (fun b => PMF.pure (taggedTells x b)) ⟨HallBy.takes x, t, 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 58, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (simulator (Z.turns id) (Z.seatsBehind S N same) (Seating.readSeats S Z N same) sim)
      (V.serviceWith S y M coins c) (V.leak y) (V.limits y t) (ε + 1 / 2 ^ 250) :=
  Joint.transfer (Fine.behind fun _ => Seating.seats_fine (Z := Z.under _ _) few) (Keeps.behind (t := plainTakes x) (u := plainTells x) (t' := HallBy.takes x) (u' := taggedTells x) fun made => by exact (hall_keeps (x.mark (Z.marksOf ((Z.indexes S).tags made)))).noting _) (Z.own_turns Function.injective_id y)
    (fun h => Starts.behind (by rw [making_at fair]; exact under_starts (Z := Z.under _ _) (holds.mark _ _) issues cells none M (Z.marked_under (S := S) h))) holds.tells zk

end Proofs.Published
