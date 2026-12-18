-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keys.Worlds

/-! A run with restores is a function of a run without them, if the service's state changes only in
its list of evidence. The plain run asks for every bit check, and its view is replayed to find the
restores and to drop the bit checks of lost batches. -/

noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
namespace Proofs.Keys
variable {I : Interface} {α β γ A B : Type}

/-- The batches held now, and those held by each backup. -/
abbrev Ledger : Type := List ℕ × List (List ℕ)
def Ledger.base (l : Ledger) (r : Option ℕ) : List ℕ := (r.bind (l.2[·]?)).getD l.1
def Ledger.next (l : Ledger) (r : Option ℕ) : Ledger := (l.base r ++ [l.2.length], l.2 ++ [l.base r])
def Ledger.mask (l : Ledger) (i : ℕ) (e : Option α) : Option α := if i ∈ l.1 then e else none

theorem Ledger.base_cases (l : Ledger) (r : Option ℕ) : l.base r = l.1 ∨ ∃ j ∈ r, l.2[j]? = some (l.base r) := by
  obtain _ | j := r
  · exact .inl rfl
  cases e : l.2[j]? <;> simp [base, e]

abbrev plainBatch {Mode : Type} (b : Batch (Option ℕ × Mode)) : Batch Mode := ⟨b.mode.2, b.members⟩
abbrev marked (r : Option ℕ) (s : Shown I) : Shown I.withRestores := ((r, s.1), s.2)

@[reducible] def restoring (W : World PMF I) : World PMF I.withRestores where
  State := W.State × Ledger
  start := W.start.map fun r => (r.1, r.2.1, r.2.2, [], [])
  draw := W.draw
  query s x := (W.query s.1 x).map fun r => (r.1, r.2, s.2)
  batch s b := (W.batch s.1 (plainBatch b)).map fun r => (marked b.mode.1 r.1, r.2, s.2.next b.mode.1)
  ask s i a := (W.ask s.1 i a).map fun r => (s.2.mask i r.1, r.2, s.2)

section Replay
variable (sch : ServiceView I.withRestores → Option (Batch (Option ℕ × I.Mode)))

def below : Adversary I.withRestores → ServiceView I.withRestores → Ledger → Adversary I
  | .stop, _, _ => .stop
  | .query x k, v, l => .query x fun d => below (k d) { v with trace := v.trace ++ [(x, d)] } l
  | .sample b k, v, l => .sample b fun d => below (k d) { v with randomSamples := v.randomSamples ++ [d.val] } l
  | .nextBatch k, v, l => (sch v).elim .stop fun b => .nextBatch fun s =>
    below (k (marked b.mode.1 s)) { v with batches := v.batches ++ [marked b.mode.1 s] } (l.next b.mode.1)
  | .ask i a k, v, l => .ask i a fun e => below (k (l.mask i e)) { v with asks := v.asks ++ [(i, a, l.mask i e)] } l

def replay (u : ServiceView I) : Adversary I.withRestores → ServiceView I.withRestores → Ledger → ServiceView I.withRestores
  | .stop, v, _ => v
  | .query x k, v, l => u.trace[v.trace.length]?.elim v fun e =>
    replay u (k e.2) { v with trace := v.trace ++ [(x, e.2)] } l
  | .sample _ k, v, l => u.randomSamples[v.randomSamples.length]?.elim v fun d =>
    replay u (k (Fin.ofNat _ d)) { v with randomSamples := v.randomSamples ++ [d] } l
  | .nextBatch k, v, l => (sch v).elim v fun b => u.batches[v.batches.length]?.elim v fun s =>
    replay u (k (marked b.mode.1 s)) { v with batches := v.batches ++ [marked b.mode.1 s] } (l.next b.mode.1)
  | .ask i a k, v, l => u.asks[v.asks.length]?.elim v fun e =>
    replay u (k (l.mask i e.2.2)) { v with asks := v.asks ++ [(i, a, l.mask i e.2.2)] } l

theorem below_bounded (adv : Adversary I.withRestores) : ∀ v l q p p' s, p ≤ p' → adv.Bounded q p s → (below sch adv v l).Bounded q p' s := by
  induction adv with
  | stop => intros; trivial
  | query x k ih => exact fun v l q p p' s le b => ⟨b.1, fun d => ih d _ _ _ _ _ _ le (b.2 d)⟩
  | sample x k ih => exact fun v l q p p' s le b d => ih d _ _ _ _ _ _ le (b d)
  | ask x what k ih => exact fun v l q p p' s le b => ⟨b.1.trans_le le, b.2.1, fun d => ih _ _ _ _ _ _ _ (Nat.sub_le_sub_right le 1) (b.2.2 _)⟩
  | nextBatch k ih =>
    intro v l q p p' s le b; rw [below]
    cases sch v
    exacts [trivial, fun d => ih _ _ _ _ _ _ _ le (b _)]

def Lost (batches : List (Shown I.withRestores)) (i : ℕ) : Prop := ∃ k > i, ∃ s ∈ batches[k]?, ∃ j ∈ s.1.1, j ≤ i

theorem Lost.more {batches : List (Shown I.withRestores)} {i} (h : Lost batches i) (l) : Lost (batches ++ l) i :=
  let ⟨k, lt, s, m, r⟩ := h
  ⟨k, lt, s, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m, r⟩

/-- The view `v` with restores, its ledger, and the plain view `u`. -/
structure Over (v : ServiceView I.withRestores) (l : Ledger) (u : ServiceView I) : Prop where
  commitment : v.commitment = u.commitment
  published : v.published = u.published
  trace : v.trace = u.trace
  samples : v.randomSamples = u.randomSamples
  batches : v.batches.map (fun s => (s.1.2, s.2)) = u.batches
  bitChecks : v.asks.length = u.asks.length
  answered : ∀ i a e, (i, a, some e) ∈ v.asks → (i, a, some e) ∈ u.asks
  refused : ∀ i a, (i, a, none) ∈ v.asks → Lost v.batches i ∨ (i, a, none) ∈ u.asks ∧ i < v.batches.length
  backups : l.2.length = v.batches.length
  held : ∀ i < l.2.length, i ∈ l.1 ∨ Lost v.batches i
  saved : ∀ (j : ℕ) line, l.2[j]? = some line → ∀ i < j, i ∈ line ∨ Lost v.batches i

theorem Over.batch {v l} {u : ServiceView I} (o : Over v l u) (r s) :
    Over { v with batches := v.batches ++ [marked r s] } (l.next r) { u with batches := u.batches ++ [s] } := by
  have base (i) (lt : i < l.2.length) : i ∈ l.base r ∨ Lost (v.batches ++ [marked r s]) i := by
    obtain e | ⟨j, m, e⟩ := l.base_cases r
    · exact e ▸ (o.held i lt).imp_right (·.more _)
    obtain lt' | le := Nat.lt_or_ge i j
    exacts [(o.saved j _ e i lt').imp_right (·.more _), .inr ⟨v.batches.length, o.backups ▸ lt, marked r s, by simp, j, m, le⟩]
  refine ⟨o.1, o.2, o.3, o.4, by simp [← o.batches], o.6, o.7, fun i a m => ?_, by simp [Ledger.next, o.backups], fun i lt => ?_, fun j line e i lt => ?_⟩
  · exact (o.refused i a m).imp (·.more _) (And.imp_right fun _ => by rw [List.length_append]; omega)
  · simp only [Ledger.next, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton] at lt ⊢
    obtain lt | e := Nat.lt_succ_iff_lt_or_eq.1 lt
    exacts [(base i lt).imp_left .inl, .inl (.inr e)]
  · simp only [Ledger.next, List.getElem?_append, List.getElem?_singleton] at e
    split_ifs at e
    · exact (o.saved j _ e i lt).imp_right (·.more _)
    · cases e; exact base i (by omega)

theorem Over.bitCheck {v l} {u : ServiceView I} (o : Over v l u) {i} (lt : i < v.batches.length) (a e) :
    Over { v with asks := v.asks ++ [(i, a, l.mask i e)] } l { u with asks := u.asks ++ [(i, a, e)] } := by
  refine ⟨o.1, o.2, o.3, o.4, o.5, by simp [o.bitChecks], ?_, ?_, o.backups, o.held, o.saved⟩ <;>
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Ledger.mask]
  · rintro j b x (m | ⟨rfl, rfl, m⟩)
    · exact .inl (o.answered j b x m)
    · split_ifs at m; exact .inr ⟨rfl, rfl, m⟩
  · rintro j b (m | ⟨rfl, rfl, m⟩)
    · exact (o.refused j b m).imp_right (And.imp_left .inl)
    obtain h | h := o.held j (o.backups ▸ lt)
    exacts [.inr ⟨.inr ⟨rfl, rfl, m.trans (if_pos h)⟩, lt⟩, .inl h]

theorem Over.stuck {v l} {u : ServiceView I} (o : Over v l u) (adv) : replay sch u adv v l = v := by
  cases adv <;> simp [replay, o.trace, o.samples, o.bitChecks, ← o.batches]
  cases sch v <;> rfl

def Extends (u w : ServiceView I) : Prop :=
  u.trace <+: w.trace ∧ u.randomSamples <+: w.randomSamples ∧ u.batches <+: w.batches ∧ u.asks <+: w.asks ∧
    u.commitment = w.commitment ∧ u.published = w.published

theorem next_of {l m : List α} {x} (h : l ++ [x] <+: m) : l <+: m ∧ m[l.length]? = some x := by
  obtain ⟨t, rfl⟩ := h; simp

theorem Coupled.pure {R : α → β → Prop} {a b} (h : R a b) : Coupled (PMF.pure a) (PMF.pure b) R := fun _ _ _ e => by
  rw [PMF.pure_bind, PMF.pure_bind, e a b h]

theorem Coupled.bind {R : α → β → Prop} (z : PMF γ) {f g} (h : ∀ c, Coupled (f c) (g c) R) : Coupled (z.bind f) (z.bind g) R :=
  fun _ _ _ e => by rw [PMF.bind_bind, PMF.bind_bind]; exact congrArg _ (funext fun c => h c _ _ _ e)

theorem restoring_steps (W : World PMF I) (back : ServiceView I → ServiceView I.withRestores) (adv : Adversary I.withRestores) :
    ∀ n v l u s q p, adv.Bounded q p v.batches.length → Over v l u → (∀ w, Extends u w → back w = replay sch w adv v l) →
    Coupled ((restoring W).steps sch adv n v (s, l)) (W.steps (fun u => (sch (back u)).map plainBatch) (below sch adv v l) n u s)
      fun v u => v = back u ∧ ∃ l, Over v l u := by
  have here {v l u adv} (o : Over v l u) (h : ∀ w, Extends u w → back w = replay sch w adv v l) : back u = v :=
    (h u ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, rfl, rfl⟩).trans (o.stuck sch adv)
  induction adv with intro n v l u s q p b o h
  | stop => rw [below, steps_stop, steps_stop]; exact .pure ⟨(here o h).symm, l, o⟩
  | query x k ih =>
    rw [below, steps_query, steps_query, PMF.bind_map]
    refine .bind _ fun r => ih _ _ _ _ _ _ _ _ (b.2 _) { o with trace := congrArg (· ++ _) o.trace } fun w ⟨e, x⟩ => ?_
    rw [h w ⟨(next_of e).1, x⟩, replay, congrArg List.length o.trace, (next_of e).2]; rfl
  | sample x k ih =>
    rw [below, steps_sample, steps_sample]
    refine .bind _ fun r => ih _ _ _ _ _ _ _ _ (b _) { o with samples := congrArg (· ++ _) o.samples } fun w ⟨x, e, y⟩ => ?_
    rw [h w ⟨x, (next_of e).1, y⟩, replay, congrArg List.length o.samples, (next_of e).2, Option.elim_some, Fin.ofNat_val_eq_self]
  | ask i what k ih =>
    rw [below, steps_bitCheck, steps_bitCheck, PMF.bind_map]
    refine .bind _ fun r => ih _ _ _ _ _ _ _ _ (b.2.2 _) (o.bitCheck b.2.1 _ _) fun w ⟨x, y, z, e, same⟩ => ?_
    rw [h w ⟨x, y, z, (next_of e).1, same⟩, replay, o.bitChecks, (next_of e).2]; rfl
  | nextBatch k ih =>
    have done := Coupled.pure (R := fun v u => v = back u ∧ ∃ l, Over v l u) ⟨(here o h).symm, l, o⟩
    rw [below]
    obtain _ | n := n
    · cases sch v <;> simpa only [Option.elim_some, Option.elim_none, steps_zero, steps_stop] using done
    rw [steps_batch]
    cases is : sch v with
    | none => simpa only [Option.elim_none, steps_stop] using done
    | some c =>
      simp only [Option.elim_some, steps_batch, here o h, is, Option.map_some, PMF.bind_map]
      refine .bind _ fun r => ih _ _ _ _ _ _ q p (by simpa using b _) (o.batch _ _) fun w ⟨x, y, e, z⟩ => ?_
      rw [h w ⟨x, y, (next_of e).1, z⟩, replay, is, Option.elim_some,
        show v.batches.length = u.batches.length by simp [← o.batches], (next_of e).2]; rfl

end Replay

/-- The limits with restores, and with `bitChecks` bit checks. -/
abbrev restoredLimits {Mode : Type} (limits : Limits Mode) (bitChecks : ℕ) : Limits (Option ℕ × Mode) :=
  { limits with admits := fun mode => limits.admits mode.2, asks := bitChecks }

theorem restoring_run {limits : Limits I.Mode} {bitChecks} (le : bitChecks ≤ limits.asks) (run : Run I.withRestores (restoredLimits limits bitChecks)) :
    ∃ (plain : Run I limits) (back : ServiceView I → ServiceView I.withRestores), plain.batchCount = run.batchCount ∧ ∀ W : World PMF I,
      Coupled ((restoring W).experiment run.scheduler run.adversary run.batchCount) (W.experiment plain.scheduler plain.adversary plain.batchCount)
        fun v u => v = back u ∧ ∃ l, Over v l u := by
  let back (u : ServiceView I) := replay run.scheduler u (run.adversary u.commitment u.published)
    { commitment := u.commitment, published := u.published } ([], [])
  refine ⟨⟨fun u => (run.scheduler (back u)).map plainBatch,
    fun c p => below run.scheduler (run.adversary c p) { commitment := c, published := p } ([], []), run.batchCount, fun u b m => ?_,
    fun c p => below_bounded _ _ _ _ _ _ _ _ le (run.bounded c p), run.few⟩, back, rfl, fun W => ?_⟩
  · obtain ⟨b, k, rfl⟩ := Option.mem_map.1 m
    exact run.fits _ b k
  rw [experiment_eq, experiment_eq, PMF.bind_map]
  refine .bind _ fun r => restoring_steps _ W back _ _ _ _ _ _ _ _ (run.bounded ..)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun, nofun, rfl, nofun, nofun⟩ fun w e => ?_
  simp only [back, ← e.2.2.2.2.1, ← e.2.2.2.2.2]

theorem Coupled.eq_map {x : PMF α} {y : PMF β} {f : β → α} {R : α → β → Prop} (h : Coupled x y fun a b => a = f b ∧ R a b) : x = y.map f :=
  (PMF.bind_pure x).symm.trans (h _ _ _ fun _ _ e => congrArg PMF.pure e.1)

theorem Coupled.holds {x : PMF α} {y : PMF β} {f : β → α} {R : α → β → Prop} (h : Coupled x y fun a b => a = f b ∧ R a b) {b}
    (m : b ∈ y.support) : R (f b) b := by
  have := h Prop (fun _ => PMF.pure True) (fun b => PMF.pure (R (f b) b)) fun a b e => congrArg _ (eq_true (e.1 ▸ e.2)).symm
  have m : R (f b) b ∈ (x.bind fun _ => PMF.pure True).support :=
    this ▸ (PMF.mem_support_bind_iff ..).2 ⟨b, m, (PMF.mem_support_pure_iff ..).2 rfl⟩
  rw [PMF.bind_const] at m
  exact of_eq_true ((PMF.mem_support_pure_iff ..).1 m)

/-- After the start, only a list changes, from which asks are answered. `put` replaces that list. -/
structure Logs {E : Type} (Z : Service I) (put : Z.State → List E → Z.State) : Prop where
  start : ∀ h, Z.start.run h = (Z.start.run h).map fun r => (r.1, r.2.1, put r.2.2 [])
  batch : ∀ h s m r, ∃ p : PMF (I.BatchString × (ℕ → I.Package) × E), ∀ l,
    (Z.batch (put s l) m r).run h = p.map fun x => (x.1, x.2.1, put s (l ++ [x.2.2]))
  bitCheck : ∃ cut : I.Ask → E → Option I.Answer, ∀ s l i a, Z.ask (put s l) i a = pure (l[i]?.bind (cut a), put s l)

theorem restores_real {E : Type} {Z : Service I} {put : Z.State → List E → Z.State} (logs : Logs Z put) (blank : E) (h sch adv n) :
    (Z.withRestores.world.experiment sch adv n).run h = (restoring (worldAt Z h)).experiment sch adv n := by
  let own (s : Z.State) (all : List E) (line : List ℕ) := (put s (line.map (all.getD · blank)), line)
  rw [run_experiment]
  refine @Mirrors.experiment _ (worldAt Z.withRestores h) (restoring (worldAt Z h)) (fun x y => ∃ s all, y.1 = put s all ∧ x = (own s all y.2.1, y.2.2.map (own s all)) ∧
    y.2.2.length = all.length ∧ ∀ line ∈ y.2.1 :: y.2.2, ∀ i ∈ line, i < all.length) ⟨rfl, fun r x => ?_, ?_, ?_⟩ ?_ sch adv n
  · dsimp only [worldAt, restoring]; rw [PMF.pure_map]; exact .pure ⟨rfl, r⟩
  · rintro _ ⟨_, l⟩ ⟨s, all, rfl, rfl, len, lt⟩ ⟨⟨r, m⟩, members⟩
    obtain ⟨p, e⟩ := logs.batch h s m (members.map (·.1))
    have base : (r.bind ((l.2.map (own s all))[·]?)).getD (own s all l.1) = own s all (l.base r) := by
      cases r <;> simp [Ledger.base]
    have mem : l.base r ∈ l.1 :: l.2 := by
      obtain e | ⟨j, -, e⟩ := l.base_cases r
      exacts [e ▸ .head _, .tail _ (List.mem_of_getElem? e)]
    dsimp only [worldAt, restoring, Service.withRestores] at len lt ⊢
    rw [base]; erw [RandomizedAlgorithm.run_map h (Z.batch ..)]
    rw [e, e]; simp only [PMF.map_comp]
    refine .maps p fun x => ⟨rfl, s, all ++ [x.2.2], rfl, ?_, by simp [Ledger.next, len], ?_⟩
    · have same (line) (m : line ∈ l.1 :: l.2) : line.map ((all ++ [x.2.2]).getD · blank) = line.map (all.getD · blank) :=
        List.map_congr_left fun i k => List.getD_append _ _ _ _ (lt line m i k)
      have rest : l.2.map (own s (all ++ [x.2.2])) = l.2.map (own s all) := List.map_congr_left fun line m => by simp only [own, same line (.tail _ m)]
      simp only [Function.comp, Ledger.next, List.map_append, rest, List.map_singleton, List.length_map]
      simp only [own, List.map_append, same _ mem]; simp [len]
    · simp only [Function.comp, Ledger.next, List.forall_mem_cons, List.forall_mem_append, List.length_append, List.length_singleton]
      have more (line) (m : line ∈ l.1 :: l.2) i k := Nat.lt_succ_of_lt (lt line m i k)
      exact ⟨⟨more _ mem, by omega, nofun⟩, fun _ m => more _ (.tail _ m), more _ mem, nofun⟩
  · rintro _ ⟨_, l⟩ ⟨s, all, rfl, rfl, len, lt⟩ i a
    obtain ⟨cut, asked⟩ := logs.bitCheck
    have : (Z.withRestores.ask (own s all l.1, l.2.map (own s all)) i a) = pure (l.mask i (all[i]?.bind (cut a)), own s all l.1, l.2.map (own s all)) := by
      dsimp only [Service.withRestores, own, Ledger.mask]
      split_ifs with m
      · rw [asked, List.getElem?_map, List.getElem?_idxOf m]; simp [lt l.1 (.head _) i m]
      · rfl
    dsimp only [worldAt, restoring]
    rw [this, asked, RandomizedAlgorithm.run_pure, PMF.pure_map]
    exact .pure ⟨rfl, s, all, rfl, rfl, len, lt⟩
  · dsimp only [worldAt, restoring, Service.withRestores]
    erw [RandomizedAlgorithm.run_map h Z.start]
    rw [logs.start h]; simp only [PMF.map_comp]
    exact .maps _ fun r => ⟨rfl, rfl, r.2.2, [], rfl, rfl, rfl, by simp⟩

def forgetting (S : ServiceSimulator I A B) : ServiceSimulator I.withRestores A B where
  State := S.State × Ledger
  start n := (S.start n).map fun r => (r.1, r.2.1, r.2.2, [], [])
  query s x := (S.query s.1 x).map fun r => (r.1, r.2, s.2)
  batch s m requests told := (S.batch s.1 m.2 requests told).map fun r => (r.1, r.2.1, r.2.2, s.2.next m.1)
  ask s i a told := (S.ask s.1 i a told).map fun r => (s.2.mask i r.1, r.2, s.2)

theorem restores_ideal (S : ServiceSimulator I A B) (leak : Batch I.Mode → PMF (A × B)) (sch adv n) :
    ((forgetting S).world (fun b => leak (plainBatch b)) n).experiment sch adv n = (restoring (S.world leak n)).experiment sch adv n := by
  refine Mirrors.experiment (V := (forgetting S).world _ n) (W := restoring (S.world leak n)) (R := fun x y => x = ((y.1.1, y.2), y.1.2)) ?_ ?_ ..
  · refine ⟨rfl, ?_, ?_, ?_⟩ <;> rintro _ ⟨⟨t, told⟩, l⟩ rfl x <;> [skip; skip; intro a] <;>
      refine .of_eq (fun r => (r.1, (r.2.1.1, r.2.2), r.2.1.2)) ?_ fun _ => ⟨rfl, rfl⟩ <;>
      simp only [ServiceSimulator.world, forgetting]
    · simp only [PMF.map_comp]; rfl
    · simp only [pmf_bind, pmf_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]; rfl
    · cases told[x]? <;> simp only [PMF.map_comp, pmf_pure, PMF.pure_map, Ledger.mask, ite_self]; rfl
  · refine .of_eq (fun r => (r.1, r.2.1, (r.2.2.1.1, r.2.2.2), r.2.2.1.2)) ?_ fun _ => ⟨rfl, rfl, rfl⟩
    simp only [ServiceSimulator.world, forgetting, PMF.map_comp]; rfl

variable {E : Type} {Z : Service I} {put : Z.State → List E → Z.State} (logs : Logs Z put) (blank : E) {limits : Limits I.Mode} {bitChecks : ℕ} (le : bitChecks ≤ limits.asks)
include logs blank le

theorem restores_holds {property} (holds : HoldsInEveryRun Z limits property) :
    HoldsInEveryRun Z.withRestores (restoredLimits limits bitChecks) fun h v => ∃ l u, Over v l u ∧ property h u := by
  intro run h v m
  obtain ⟨plain, back, -, c⟩ := restoring_run le run
  rw [restores_real logs blank, (c _).eq_map, PMF.support_map] at m
  obtain ⟨u, m, rfl⟩ := m
  obtain ⟨l, o⟩ := (c _).holds m
  exact ⟨l, u, o, holds plain h u (run_experiment Z .. ▸ m)⟩

theorem restores_hides {S : ServiceSimulator I A B} {leak e} (hides : ZeroKnowledgeBy S Z leak limits e) :
    ZeroKnowledgeBy (forgetting S) Z.withRestores (fun b => leak (plainBatch b)) (restoredLimits limits bitChecks) e := by
  intro run
  obtain ⟨plain, back, count, c⟩ := restoring_run le run
  have real (E) : Prob (Z.withRestores.world.experiment run.scheduler run.adversary run.batchCount) E =
      Prob (Z.world.experiment plain.scheduler plain.adversary plain.batchCount) (back ⁻¹' E) :=
    lintegral_congr fun h => by rw [restores_real logs blank, (c _).eq_map, PMF.toOuterMeasure_map_apply, run_experiment]
  obtain ⟨near, consistent⟩ := hides plain
  have ideal := c (S.world leak plain.batchCount)
  nth_rewrite 1 [count] at ideal
  simp only [restores_ideal, ideal.eq_map, PMF.toOuterMeasure_map_apply, distance_le, real]
  refine ⟨fun E => distance_le.1 near _, nonpos_iff_eq_zero.1 (le_trans (PMF.toOuterMeasure_mono _ fun u ⟨bad, m⟩ => ?_) consistent.le)⟩
  obtain ⟨l, o⟩ := ideal.holds m
  simpa only [Set.mem_preimage, Set.mem_setOf_eq, o.trace] using bad

end Proofs.Keys
