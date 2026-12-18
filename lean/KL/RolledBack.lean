-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RolledBack.lean: a service that the watcher puts back to the state in which an earlier batch began; bit checks of lost batches are refused. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.Drawn
import FaceProof.ExtendedHides
noncomputable section
namespace KL
open FlashProve.Posting VerifiableInference
open scoped ENNReal
variable {I : Interface} {A B : Type}
/-- An ask is a bit check, or none: a return to the start of the batch. Only a bit check of a batch that the service still holds is answered. -/
abbrev returning (I : Interface) : Interface := { I with Ask := Option I.Ask, Part := Option I.Part }
/-- **The service.** Beside each state stand the numbers of the batches that it holds. -/
def rolledBack (service : Service I) : Service (returning I) where
  State := (service.State × List ℕ) × List (service.State × List ℕ)
  start := service.start.bind fun started => .done (started.1, started.2.1, (started.2.2, []), [])
  batch state mode requests := (service.batch state.1.1 mode requests).bind fun made => .done (made.1, made.2.1, (made.2.2, state.1.2 ++ [state.2.length]), state.2 ++ [state.1])
  part state batch
    | none => .done (none, state.2.getD batch state.1, state.2)
    | some ask => if batch ∈ state.1.2 then (service.part state.1.1 (state.1.2.idxOf batch) ask).bind fun made => .done (some made.1, (made.2, state.1.2), state.2) else .done (none, state)
abbrev Ledger : Type := List ℕ × List (List ℕ)
def Ledger.next (b : Ledger) : Ledger := (b.1 ++ [b.2.length], b.2 ++ [b.1])
def Ledger.back (b : Ledger) (batch : ℕ) : Ledger := (b.2.getD batch b.1, b.2)
/-- The simulator only notes which batches are lost. -/
def forgetting (simulator : ServiceSimulator I A B) : ServiceSimulator (returning I) A B where
  State := Ledger × simulator.State
  start count := (simulator.start count).map fun x => (x.1, x.2.1, ([], []), x.2.2)
  query s input := (simulator.query s.2 input).map fun x => (x.1, s.1, x.2)
  batch s mode requests told := (simulator.batch s.2 mode requests told).map fun x => (x.1, x.2.1, s.1.next, x.2.2)
  part s batch ask told := match ask with
    | none => PMF.pure (none, s.1.back batch, s.2)
    | some ask => if batch ∈ s.1.1 then (simulator.part s.2 batch ask told).map fun x => (some x.1, s.1, x.2) else PMF.pure (none, s)
/-- The view with the bit checks that were answered. -/
def answeredBitChecks (view : ServiceView (returning I)) : ServiceView I := { view with parts := view.parts.filterMap fun x => x.2.1.bind fun ask => x.2.2.map (x.1, ask, ·) }
/-- A bit check is refused only after a return to its batch or an earlier one. -/
def RefusedIfLost (view : ServiceView (returning I)) : Prop := ∀ batch ask, (batch, some ask, none) ∈ view.parts → ∃ earlier ≤ batch, (earlier, none, none) ∈ view.parts
namespace Rolled
variable (sched : ServiceView (returning I) → Option (Batch I.Mode))
def build : Adversary (returning I) → ℕ → ServiceView (returning I) → Ledger → Tree I (ServiceView (returning I))
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, n, v, b => .query x fun d => build (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } b
  | .sample c next, n, v, b => .sample c fun d => build (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } b
  | .nextBatch next, n + 1, v, b => (sched v).elim (.stop v) fun x => .nextBatch v x fun shown => build (next shown) n { v with batches := v.batches ++ [shown] } b.next
  | .askPart i none next, n, v, b => build (next none) n { v with parts := v.parts ++ [(i, none, none)] } (b.back i)
  | .askPart i (some a) next, n, v, b => if i ∈ b.1 then .askPart i a fun p => build (next (some p)) n { v with parts := v.parts ++ [(i, some a, some p)] } b
    else build (next none) n { v with parts := v.parts ++ [(i, some a, none)] } b
variable {sched}
theorem built {P : Batch I.Mode → Prop} (fits : ∀ v, ∀ x ∈ sched v, P x) (adv : Adversary (returning I)) : ∀ n v b q p s, adv.Bounded q p s → (build sched adv n v b).erase.Bounded q p s ∧ (build sched adv n v b).Batches P := by
  induction adv with
  | «stop» => exact fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  | query x k ih => exact fun n v b q p s h => ⟨⟨h.1, fun d => (ih d _ _ _ _ _ _ (h.2 d)).1⟩, fun d => (ih d _ _ _ _ _ _ (h.2 d)).2⟩
  | sample x k ih => exact fun n v b q p s h => ⟨fun d => (ih d _ _ _ _ _ _ (h d)).1, fun d => (ih d _ _ _ _ _ _ (h d)).2⟩
  | nextBatch k ih =>
    rintro (_ | n) v b q p s h; · exact ⟨trivial, trivial⟩
    rw [build]; cases e : sched v; exacts [⟨trivial, trivial⟩, ⟨fun d => (ih d _ _ _ _ _ _ (h d)).1, fits v _ e, fun d => (ih d _ _ _ _ _ _ (h d)).2⟩]
  | askPart i a k ih =>
    intro n v b q p s h
    have skip v b := (ih none n v b _ _ _ (h.2.2 _)).imp_left (·.mono le_rfl (Nat.sub_le p 1))
    cases a <;> rw [build]; · exact skip ..
    split; exacts [⟨⟨h.1, h.2.1, fun d => (ih _ _ _ _ _ _ _ (h.2.2 _)).1⟩, fun d => (ih _ _ _ _ _ _ _ (h.2.2 _)).2⟩, skip ..]
variable {limits : Limits I.Mode} (run : Run (returning I) limits)
def root (c : Commitment) (p : I.Published) := build run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } ([], [])
def below : Run I limits := ⟨scheduler (root run), fun c p => (root run c p).erase, run.batchCount,
  fun _ x m => Tree.replay_batch (P := fun x => limits.admits x.mode (x.members.map (·.1))) _ (built run.fits _ _ _ _ _ _ _ (run.bounded ..)).2 _ _ _ _ x m, fun c p => (built run.fits _ _ _ _ _ _ _ (run.bounded c p)).1, run.few⟩
def Coupled {α β : Type} (x : PMF α) (y : PMF β) (R : α → β → Prop) : Prop := ∀ (γ : Type) (k : α → PMF γ) (k' : β → PMF γ), (∀ a b, R a b → k a = k' b) → x.bind k = y.bind k'
structure Follows (V : World PMF (returning I)) (W : World PMF I) (R : Ledger → V.State → W.State → Prop) : Prop where
  start : Coupled V.start W.start fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ R ([], []) x.2.2 y.2.2
  draw : V.draw = W.draw
  query : ∀ {b v w}, R b v w → ∀ i, Coupled (V.query v i) (W.query w i) fun x y => x.1 = y.1 ∧ R b x.2 y.2
  batch : ∀ {b v w}, R b v w → ∀ i, Coupled (V.batch v i) (W.batch w i) fun x y => x.1 = y.1 ∧ R b.next x.2 y.2
  part : ∀ {b v w}, R b v w → ∀ i < b.2.length, (∃ v', V.part v i none = PMF.pure (none, v') ∧ R (b.back i) v' w) ∧
    ∀ a, if i ∈ b.1 then Coupled (V.part v i (some a)) (W.part w i a) fun x y => x.1 = some y.1 ∧ R b x.2 y.2 else V.part v i (some a) = PMF.pure (none, v)
def Noted (l : List (ℕ × Option I.Ask × Option (Option I.Part))) (b : Ledger) : Prop := let lost i := ∃ j ≤ i, (j, none, none) ∈ l
  (∀ i a, (i, some a, none) ∈ l → lost i) ∧ (∀ i < b.2.length, i ∈ b.1 ∨ lost i) ∧ ∀ j, ∀ line ∈ b.2[j]?, ∀ i < j, i ∈ line ∨ lost i
theorem Follows.experiment {V W R} (f : Follows (I := I) V W R) : (V.experiment run.scheduler run.adversary run.batchCount).map (fun z => (z, answeredBitChecks z, RefusedIfLost z)) =
    (W.experiment (below run).scheduler (below run).adversary run.batchCount).map fun u => (back (root run) u, u, True) := by
  have steps (adv : Adversary (returning I)) : ∀ n z b v w q p, adv.Bounded q p b.2.length → R b v w → Noted z.parts b → InStep (root run) (answeredBitChecks z) (build run.scheduler adv n z b) →
      (V.steps run.scheduler adv n z v).map (fun z => (z, answeredBitChecks z, RefusedIfLost z)) = (W.steps (scheduler (root run)) (build run.scheduler adv n z b).erase n (answeredBitChecks z) w).map fun u => (back (root run) u, u, True) := by
    have ends {z b} (k : Noted z.parts b) (s : InStep (root run) (answeredBitChecks z) (.stop z)) : (PMF.pure z).map (fun z => (z, answeredBitChecks z, RefusedIfLost z)) = (PMF.pure (answeredBitChecks z)).map fun u => (back (root run) u, u, True) := by
      rw [PMF.pure_map, PMF.pure_map, back, s, eq_true (show RefusedIfLost z from k.1)]; rfl
    induction adv with
    | «stop» => exact fun _ _ _ _ _ _ _ _ _ => ends
    | query x k ih => exact fun n z b v w q p h r t s => (PMF.map_bind ..).trans (.trans (f.query r x _ _ _ (by rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩; exact ih d _ _ _ _ _ _ _ (h.2 d) r t (s.query d))) (PMF.map_bind ..).symm)
    | sample c k ih => exact fun n z b v w q p h r t s => (PMF.map_bind ..).trans (.trans (by rw [f.draw]; exact congrArg _ (funext fun d => ih d _ _ _ _ _ _ _ (h d) r t (s.sample d))) (PMF.map_bind ..).symm)
    | nextBatch k ih =>
      rintro (_ | n) z b v w q p h r t s; · exact ends t s
      rw [build] at s ⊢; rw [World.steps]; revert s; rcases run.scheduler z with _ | x; · exact ends t
      intro s
      simp only [Option.elim, Tree.erase, World.steps, show scheduler (root run) (answeredBitChecks z) = some x from congrArg Prod.snd (s [] [] [] [])]
      refine (PMF.map_bind ..).trans (.trans (f.batch r x _ _ _ ?_) (PMF.map_bind ..).symm)
      rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩
      refine ih d _ _ _ _ _ q p (by simpa [Ledger.next] using h d) r ⟨t.1, fun i lt => ?_, fun j l m i lt => ?_⟩ (s.batch d)
      · simp only [Ledger.next, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton] at lt ⊢
        exact (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (fun a => (t.2.1 i a).imp_left .inl) fun a => .inl (.inr a)
      · simp only [Ledger.next, Option.mem_def, List.getElem?_append] at m; split at m; · exact t.2.2 j l m i lt
        obtain ⟨e, rfl⟩ := List.getElem?_eq_some_iff.1 m; simp only [List.length_singleton, List.getElem_singleton] at e ⊢; exact t.2.1 i (by omega)
    | askPart i a k ih =>
      intro n z b v w q p h r t s
      obtain ⟨⟨v', e, r'⟩, asked⟩ := f.part r i h.2.1
      have more {x j} (y : ∃ j' ≤ j, (j', none, none) ∈ z.parts) : ∃ j' ≤ j, (j', none, none) ∈ z.parts ++ [x] := y.imp fun _ => .imp_right (List.mem_append_left _)
      have kept {x} (new : ∀ j a, (j, some a, none) = x → ∃ j' ≤ j, (j', none, none) ∈ z.parts) : Noted (z.parts ++ [x]) b :=
        ⟨fun j a m => more ((List.mem_append.1 m).elim (t.1 j a) fun m => new j a (List.mem_singleton.1 m)), fun j lt => (t.2.1 j lt).imp_right more, fun j l m i lt => (t.2.2 j l m i lt).imp_right more⟩
      have same (a) : answeredBitChecks { z with parts := z.parts ++ [(i, a, none)] } = answeredBitChecks z := by simp [answeredBitChecks]
      rw [World.steps]; rcases a with _ | a <;> rw [build] at s ⊢
      · rw [e]; refine (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (same none ▸ ih none _ _ (b.back i) _ _ _ _ (h.2.2 _) r' ⟨(kept (by rintro _ _ ⟨⟩)).1, fun j _ => ?_, (kept (by rintro _ _ ⟨⟩)).2.2⟩ ((same none).symm ▸ s))
        refine (lt_or_ge j i).elim (fun lt => (kept (by rintro _ _ ⟨⟩)).2.2 i _ ?_ j lt) fun le => .inr ⟨i, le, List.mem_append_right _ (.head _)⟩
        simp [Ledger.back, h.2.1]
      replace asked := asked a
      split_ifs at s asked ⊢ with held
      · refine (PMF.map_bind ..).trans (.trans (asked _ _ _ ?_) (PMF.map_bind ..).symm)
        rintro ⟨_, _⟩ ⟨d, _⟩ ⟨⟨⟩, r⟩
        have e : answeredBitChecks { z with parts := z.parts ++ [(i, some a, some d)] } = { answeredBitChecks z with parts := (answeredBitChecks z).parts ++ [(i, a, d)] } := by simp [answeredBitChecks]
        exact e ▸ ih (some d) _ _ _ _ _ _ _ (h.2.2 _) r (kept (by rintro _ _ ⟨⟩)) (e.symm ▸ s.part d)
      rw [asked]; exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (same _ ▸ ih none _ _ b _ _ _ _ (h.2.2 _) r (kept (by rintro _ _ ⟨⟩; exact (t.2.1 i h.2.1).resolve_left held)) ((same _).symm ▸ s))
  refine (PMF.map_bind ..).trans (.trans (f.start _ _ _ ?_) (PMF.map_bind ..).symm)
  rintro ⟨c, p, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, r⟩
  exact steps _ _ _ _ _ _ _ _ (run.bounded c p) r ⟨nofun, nofun, nofun⟩ fun _ _ _ _ => rfl
theorem ideal (X : ServiceSimulator I A B) (leak count) : Follows ((forgetting X).world leak count) (X.world leak count) fun b v w => v = ((b, w.1), w.2) ∧ w.2.length = b.2.length := by
  refine ⟨fun _ k k' e => ?_, rfl, ?_, ?_, ?_⟩
  · exact ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (.trans (congrArg _ (funext fun x => e _ _ ⟨rfl, rfl, rfl, rfl⟩)) (PMF.bind_map ..).symm)
  · rintro b _ w ⟨rfl, l⟩ i _ k k' e
    exact ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (.trans (congrArg _ (funext fun x => e _ _ ⟨rfl, rfl, l⟩)) (PMF.bind_map ..).symm)
  · rintro b _ w ⟨rfl, l⟩ i _ k k' e
    simp only [ServiceSimulator.world, forgetting, bind, pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => e _ _ ⟨rfl, rfl, by simp [Ledger.next, l]⟩))
  rintro b _ w ⟨rfl, l⟩ i lt
  simp only [ServiceSimulator.world, forgetting, List.getElem?_eq_getElem (l ▸ lt)]
  refine ⟨⟨_, PMF.pure_map .., rfl, l⟩, fun a => ?_⟩
  split; swap; · exact PMF.pure_map ..
  exact fun _ k k' e => ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (.trans (congrArg _ (funext fun x => e _ _ ⟨rfl, rfl, l⟩)) (PMF.bind_map ..).symm)
variable {S : Service I} {S' : Service (returning I)} (f : ∀ h, ∃ R, Follows (S'.world.at h) (S.world.at h) R)
omit run
include f
theorem holds {P} (k : HoldsInEveryRun S limits P) : HoldsInEveryRun S' limits fun h z => P h (answeredBitChecks z) ∧ RefusedIfLost z := fun run h z seen => by
  obtain ⟨_, f⟩ := f h; have e := f.experiment run
  rw [← World.experiment_at, ← World.experiment_at] at e
  obtain ⟨u, m, y⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨z, seen, rfl⟩)
  obtain ⟨a, b⟩ := Prod.mk.inj (Prod.mk.inj y).2
  exact ⟨a ▸ k (below run) h _ m, b.mp trivial⟩
theorem hides {X : ServiceSimulator I A B} {leak e} (k : ZeroKnowledgeBy X S leak limits e) : ZeroKnowledgeBy (forgetting X) S' leak limits e := fun run => by
  obtain ⟨near, zero⟩ := k (below run)
  have at' {V W R} (f : Follows (I := I) V W R) (E) := (PMF.toOuterMeasure_map_apply _ _ E).symm.trans ((congrArg (·.toOuterMeasure E) (f.experiment run)).trans (PMF.toOuterMeasure_map_apply ..))
  refine ⟨iSup_le fun E => le_of_eq_of_le ?_ ((le_iSup _ (back (root run) ⁻¹' E)).trans near), (at' (ideal X leak _) {x | ¬x.2.1.queryLog.Consistent}).trans zero⟩
  rw [show eventProbability _ E = eventProbability _ (back (root run) ⁻¹' E) from at' (ideal X leak _) (Prod.fst ⁻¹' E), show Prob _ E = Prob _ (back (root run) ⁻¹' E) from MeasureTheory.lintegral_congr fun h => by
    rw [World.experiment_at, World.experiment_at]; exact at' (f h).choose_spec (Prod.fst ⁻¹' E)]; rfl
omit f
theorem few {α β : Type} {u : RandomizedOracleAlgorithm α} {f : α → β} {m} (h : u.QueryBound m) : (u.bind fun a => .done (f a)).QueryBound m := Nat.zero_add m ▸ QueryBound.bind' (n := 0) (fun _ => by exact trivial) _ h
theorem all {α β : Type} {f : α → β} {Q : α → Prop} {P : β → Prop} (u : RandomizedOracleAlgorithm α) (h : u.Always Q) (g : ∀ a, Q a → P (f a)) : (u.bind fun a => .done (f a)).Always P := by
  induction u with
  | done => exact g _ h
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
theorem asks {a b c} (k : S.AsksAtMost a b c) : (rolledBack S).AsksAtMost a b c := by
  obtain ⟨R, x, y, z⟩ := k
  refine ⟨fun s => R s.1.1 ∧ ∀ t ∈ s.2, R t.1, few x, all _ y fun _ r => ⟨r, nofun⟩, fun s r => ⟨fun m q => ⟨few ((z _ r.1).1 m q).1, all _ ((z _ r.1).1 m q).2 fun _ u => ⟨u, List.forall_mem_append.2 ⟨r.2, List.forall_mem_singleton.2 r.1⟩⟩⟩, fun i a => ?_⟩⟩
  cases a
  · refine ⟨trivial, ?_, r.2⟩
    show R (s.2.getD i s.1).1; rw [List.getD_eq_getElem?_getD]; cases e : s.2[i]?; exacts [r.1, r.2 _ (List.mem_of_getElem? e)]
  simp only [rolledBack]; split; exacts [⟨few ((z _ r.1).2 ..).1, all _ ((z _ r.1).2 ..).2 fun _ u => ⟨u, r.2⟩⟩, ⟨trivial, r⟩]
end Rolled
end KL
