-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A constraint is batched in. -/
import Modular.DescentTrack
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open List TermOf Function
variable [Setting] [Walk] {I I' : Order} {lucky lucky' : Prop} {d d' : Descent.V} {w : W} {r : Rider} {a : Tensor.V} {θ : Tabs F}
structure _root_.Readable.Direct.Mod.Tensor.V.Sound (a : Tensor.V) : Prop where
  (nodup : a.axes.Nodup) (axes : ∀ v ∈ a.axes, 0 < v.size ∧ v.masks = []) (terms : ∀ t ∈ a.terms, t.Good)
def _root_.Readable.Direct.Mod.Tensor.V.Zero (a : Tensor.V) (θ : Tabs F) : Prop := ∀ η, InRange η → a.val θ η = 0
def _root_.Readable.Direct.Mod.Tensor.V.wide (a : Tensor.V) : Axes := a.axes.filter (·.size > 1)
/-- The terms of a tensor, times factors on its axes. -/
theorem owed_weighed (h : a.Sound) {fs} (has : ∀ v, v ∈ variablesOf.V fs ↔ v ∈ a.wide) :
    owed θ (a.terms.map fun t => ⟨t.coef, t.factors ++ fs⟩) = sumOn a.wide (fun ξ => prodVal θ fs ξ * a.val θ ξ) 0 := by
  simp only [Tensor.V.val, owed_eq, sumVal_eq, ← sum_map_mul_left, sumOn_listSum, map_map]
  refine congrArg _ (map_congr_left fun t m => ?_)
  have sub v (k : v ∈ a.wide) : v ∉ (vars.V t).removeAll a.axes := fun c => (mem_remove.1 c).2 (mem_filter.1 k).1
  rw [comp, val_eq_sumOn (A := a.wide ++ (vars.V t).removeAll a.axes) .zero
    (.filter _ (nodup_append.2 ⟨h.nodup.filter _, nodup_others, fun v k _ c e => sub v k (e ▸ c)⟩)) fun v ne => ?_, sumOn_append]
  · congr; funext ξ; rw [val_eq, ← sumOn_mul (reads_prodVal.mono fun v k => sub v ((has v).1 k))]
    congr; funext ζ; rw [prodVal_append]; ring
  · have : v ∈ vars.V (⟨t.coef, t.factors ++ fs⟩ : TermV) ↔ v ∈ vars.V t ∨ v ∈ a.wide := by
      simp only [← has, mem_varsV, mem_variablesOf, mem_append, or_and_right, exists_or]
    have k : v ∈ a.axes → v ∈ a.wide := fun k => mem_filter.2 ⟨k, by have := (h.axes v k).1; simp; omega⟩
    simp only [this, mem_append, mem_remove, not_mem_nil]; tauto
/-- A constraint, the key under which its vectors are foretold, and the tables at which it fails. -/
structure Target where
  (rule : Tensor.V) (key : List ℕ) (θ : Tabs F)
def Target.plan (T : Target) : List (Axis × Origin) := T.rule.wide.zip (unflat (Setting.future T.key))
def Logged (H : ℕ → Drawn) (n : ℕ) (v : Atom.V) : Prop := v.origin.1 < n ∧ ∀ m, sizes v.axes = [m] →
  ∃ u ∈ H v.origin.1 (v.origin.2.1, m, v.origin.2.2), ∀ θ, ∀ j < m, v.val θ [j] = u j
def Tracks (T : Target) (d : Descent.V) : Prop := ∃ H, (∀ v ∈ d.vectors, Logged H d.sources v) ∧ Alive H T.plan (T.rule.val T.θ) d.sources
variable {T : Target}
theorem fst_zip_sublist {α β} : ∀ (l : List α) (m : List β), (l.zip m).map (·.1) <+ l
  | [], _ => .slnil | _ :: _, [] => nil_sublist _ | _ :: l, _ :: m => (fst_zip_sublist l m).cons₂ _
theorem Target.axes {p} (m : p ∈ T.plan) : p.1 ∈ T.rule.wide := (of_mem_zip m).1
/-- What to ask of the next source of vectors. -/
theorem Tracks.step (g : lucky → T.rule.Sound ∧ Tracks T d) : ∃ (keys : _) (x : {η // InRange η} → Values),
    ∀ D d', Sourced D d d' → (lucky → D.Shows keys x) → lucky → Tracks T d' := by
  by_cases l : lucky; swap; · exact ⟨[], 0, fun _ _ _ _ k => (l k).elim⟩
  obtain ⟨ok, H, old, alive⟩ := g l
  refine ⟨_, _, fun D d' ⟨new, n, e, k⟩ luck _ => ⟨update H d.sources D, fun v m => ?_, n ▸ alive.step ?_ (fun p m => ?_) (luck l)⟩⟩
  · rw [e, ← Array.mem_toList_iff, Array.toList_appendList, mem_append, Array.mem_toList_iff] at m
    rcases m with m | m
    · exact ⟨by have := (old v m).1; omega, by rw [update_of_ne (old v m).1.ne]; exact (old v m).2⟩
    · exact ⟨by have := (k v m).1; omega, by rw [(k v m).1, update_self]; exact (k v m).2⟩
  · exact (ok.nodup.filter _).sublist (fst_zip_sublist ..)
  · exact (ok.axes _ (mem_filter.1 (T.axes m)).1).1
theorem Tracks.like (h : Tracks T d) (e : d.Like d') : Tracks T d' := by obtain ⟨_, _, _, _, rfl⟩ := e; exact h
theorem known_val {v : Atom.V} {e} (h : v.kind = .known e) : v.val θ = e := funext fun _ => by rw [atom_val_eq, h]; rfl
theorem goes_batchIn (Φ : Floor I lucky) (Φ' : Floor I' lucky') {picks key} (h : a.Sound) (track : lucky → T.rule.Sound ∧ Tracks T d)
    (join : ∀ R : Rider, (∀ θ, a.Zero θ → R θ = 0) → (lucky → T.rule = a → T.key = key → R T.θ ≠ 0) → Joins I I' R)
    (s : StandsOn I d w r) :
    Goes (batchIn.V a picks key) d w fun _ d' w' => d.Near d' ∧ (lucky → Tracks T d') ∧ StandsOn I' d' w' r := by
  unfold batchIn.V; goesM; rename_i len
  refine (Goes.mapM (fun done fs d' w' => d.Near d' ∧ (lucky → Tracks T d') ∧ StandsOn I d' w' r ∧
    Forall₂ (fun x f => f.2 = [x.1] ∧ f.1 ∈ d'.vectors ∧ sizes f.1.axes = [x.1.size]) done fs) ⟨.refl, fun l => (track l).2, s, .nil⟩ ?_).mono ?_
  · rintro done ⟨v, _ | i⟩ rest fs d₁ w e ⟨near, tr, s, old⟩
    · have m : v ∈ a.wide := (of_mem_zip (e ▸ by simp : (v, 0) ∈ zip a.wide picks)).1
      obtain ⟨keys, x, next⟩ := Tracks.step fun l => ⟨(track l).1, tr l⟩
      refine .bind (.lift (Walk.mono (Φ.vector (fun j i => x j [i]) s.2.2) fun k w ⟨s', luck⟩ => .bind ?_))
      refine Φ.make (makes_known (by simpa [Unmasked] using (h.axes v (mem_filter.1 m).1).2)) ⟨s.1, s.2.1, s'⟩ fun y w ⟨g, ax, kind, _, flat⟩ s => ?_
      unfold newDraw.V; goesM
      refine ⟨near, next (fun q => if q = (0, v.size, 0) then some (k.1 [·]) else none) _ ⟨[{ y with origin := (d₁.sources, 0, 0) }], rfl, by simp, ?_⟩
        fun l => shows_one (by simpa using (mem_filter.1 m).2) (luck l), ⟨{ s.1 with vectors := fun z m => ?_ }, s.2⟩,
        rel_append (old.imp fun _ _ q => ⟨q.1, Array.mem_push_of_mem _ q.2.1, q.2.2⟩) (.cons ⟨rfl, by simp, by simp [ax, sizes]⟩ .nil)⟩
      · simp only [mem_singleton, forall_eq, ax, true_and]
        rintro _ ⟨⟩; exact ⟨_, if_pos rfl, fun θ j _ => congrFun (known_val (by exact kind)) _⟩
      · obtain m | rfl := Array.mem_push.1 m; exacts [s.1.vectors z m, ⟨g.marked, _, kind, (· flat |>.elim)⟩]
    · goesM; rename_i sz
      refine ⟨near, tr, s, rel_append old (.cons ⟨rfl, ?_, of_decide_eq_true sz⟩ .nil)⟩
      by_cases lt : i < d₁.vectors.size; · simp [lt]
      rw [getElem!_neg d₁.vectors i lt] at sz; cases of_decide_eq_true sz
  rintro fs d₁ w ⟨near, tr, s, all⟩
  replace all : Forall₂ (fun x (f : FactorV) => f.2 = [x] ∧ f.1 ∈ d₁.vectors ∧ sizes f.1.axes = [x.size]) a.wide fs := by
    rw [← map_fst_zip (l₁ := a.wide) (l₂ := picks) (of_decide_eq_true len).ge]; exact forall₂_map_left_iff.2 all
  refine .bind (.lift (Walk.mono (Φ.foretell s.2.2) fun _ w ⟨s', told⟩ => ?_)); goesM; rename_i apart
  refine .lift (Walk.mono (join (fun θ => sumOn a.wide (fun ξ => prodVal θ fs ξ * a.val θ ξ) 0) (fun θ z => ?_) ?_ w _ s') fun k w s' => .bind ?_)
  · exact (sumOn_congr .zero fun ξ i _ => by rw [z ξ i, mul_zero]).trans sumOn_zero
  · rintro l rfl rfl; obtain ⟨H, log, alive⟩ := tr l
    have plan : T.plan = T.rule.wide.zip (fs.map (·.1.origin)) := by rw [Target.plan, told l, unflat_flat]
    have key : ∀ {A fs}, Forall₂ (fun x (f : FactorV) => f.2 = [x] ∧ f.1 ∈ d₁.vectors ∧ sizes f.1.axes = [x.size]) A fs →
        let L := A.zip (fs.map (·.1.origin)); (∀ p ∈ L, p.2.1 < d₁.sources ∧ (H p.2.1 (keyOf p)).isSome) ∧ L.map (·.1) = A ∧
        ∀ ξ, (∀ v ∈ A, ξ v < v.size) → (L.map fun p => (H p.2.1 (keyOf p)).getD 0 (ξ p.1)).prod = prodVal T.θ fs ξ := fun f => by
      induction f with
      | nil => simp [prodVal_eq]
      | cons q _ ih =>
        obtain ⟨u, e, val⟩ := (log _ q.2.1).2 _ q.2.2
        refine ⟨forall_mem_cons.2 ⟨⟨(log _ q.2.1).1, Option.isSome_of_mem e⟩, ih.1⟩, congrArg _ ih.2.1, fun ξ c => ?_⟩
        rw [forall_mem_cons] at c; have := ih.2.2 ξ c.2
        simp only [prodVal_eq, map_cons, zip_cons_cons, prod_cons, q.1, map_nil, val _ _ c.1, keyOf, Option.mem_def.1 e, Option.getD_some] at this ⊢; rw [this]
    obtain ⟨seen, axes, val⟩ := key all
    have once : (coinsOf T.plan).Nodup := cast (congrArg _ (by rw [plan, coinsOf, flatMap_def, zipWith_comm, ← map_uncurry_zip_eq_zipWith]; rfl)) (of_decide_eq_true apart)
    obtain ⟨η, i, ne⟩ := alive once fun p m _ => (seen p (plan ▸ m)).2
    · rw [plan, filter_eq_self.2 fun p m => decide_eq_true (seen p m).1, contracted, axes, sumOn_congr' fun ξ c _ => by rw [val ξ c]] at ne
      refine fun z => ne (.trans (ReadsOnly.sumOn (p := (· ∈ T.rule.axes)) (.mul (reads_prodVal.mono fun v m => ?_) fun _ _ e => ?_) _ _ _ fun v m => ?_) z)
      · obtain ⟨f, m, k⟩ := mem_variablesOf.1 m; obtain ⟨x, c, q⟩ := forall₂_right_mem all m
        rw [q.1, mem_singleton] at k; exact k ▸ (mem_filter.1 c).1
      · simp only [Tensor.V.val, sumVal_eq]; exact congrArg _ (map_congr_left fun _ _ => reads_val _ _ fun v m => e v m.2)
      · have := i v (h.axes v m.1).1; have : ¬ v.size > 1 := fun c => m.2 (mem_filter.2 ⟨m.1, decide_eq_true c⟩); show _ = 0; omega
  refine Φ'.make (r := fun θ => r θ + _) (makes_known (A := []) nofun) ⟨s.1, trivial, same_rider s' fun _ => add_right_comm ..⟩ fun y w ⟨g, ax, kind, _⟩ s => ?_
  have more : Goods ((y, []) :: fs) := ⟨⟨by simp, forall_mem_cons.2 ⟨by simp [ax], fun f m => ?_⟩⟩, forall_mem_cons.2 ⟨g, fun f m => ?_⟩⟩
  · refine (adds_addTerms Φ' (forall_mem_map.2 fun t m => ?_) _ _ _ (s.congr fun θ => congrArg _ ?_)).mono
      fun _ _ _ q => ⟨near.like q.1, fun l => (tr l).like q.1, q.2⟩
    · exact (goods_append.2 ⟨(h.terms t m).goods, more⟩).sub (h.terms t m).coef fun _ => id
    · beta_reduce; rw [owed_weighed h fun v => ?_, ← sumOn_smul]
      · congr; funext ξ; simp [prodVal_eq, known_val kind, mul_assoc, flat.V, digits.V]
      · simp only [mem_variablesOf, exists_mem_cons_iff, not_mem_nil, false_or]
        exact ⟨fun ⟨f, m, k⟩ => let ⟨x, c, q⟩ := forall₂_right_mem all m; mem_singleton.1 (q.1 ▸ k) ▸ c,
          fun m => let ⟨f, c, q⟩ := forall₂_right_mem all.flip m; ⟨f, c, q.1 ▸ mem_singleton_self _⟩⟩
  all_goals obtain ⟨x, c, q⟩ := forall₂_right_mem all m
  · rw [q.1, q.2.2]; exact ⟨rfl, by simpa using (h.axes x (mem_filter.1 c).1).2⟩
  · exact (s.1.vectors _ q.2.1).1
end Readable.Direct.Mod
