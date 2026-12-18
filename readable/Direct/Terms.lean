-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The value of an expression in any ring, under a reading of arrays and coins. -/
import Direct.World
noncomputable section
namespace Readable.Direct
open KL Finset Function
variable [Setting] {R : Type} [CommRing R] {I : Reading R} {ω : World}
/-- The world in which v has the value i. -/
def World.bind (ω : World) (v : Var) (h : ω.level ≤ v.name) (i : ℕ) : World :=
  { ω with
    level := v.name + 1, has x := ω.has x ∧ x.e v = i, base x a := ω.base x a.1, seen a := ω.seen a ∨ a = .var v, first a h := .inl (ω.first a h)
    free x u k m a := ⟨ω.free x u k (by omega) a.1, (update_of_ne (by rintro rfl; omega) ..).trans a.2⟩ }
theorem World.le_bind (ω : World) (v h i) : ω ≤ ω.bind v h i := ⟨h.trans v.name.le_succ, fun _ => And.left, fun _ => .inl, fun _ _ => id⟩
theorem den_var (v h i) : den (ω.bind v h i) (var v) i := ⟨by simp [World.bind], fun x a => (val_var ..).trans a.2⟩
theorem den_num {n} : den ω (num n) n := ⟨nofun, fun _ _ => val_num ..⟩
theorem den_ixs {is : List Ix} {ns} (h : den ω is ns) :
    (∀ v ∈ is.flatMap Aff.vars, v.name < ω.level ∧ ω.seen (.var v)) ∧ ∀ x, ω.has x → is.map (Aff.val x.e) = ns := by
  induction h with
  | nil => simp
  | cons h _ ih => exact ⟨List.forall_mem_append.2 ⟨h.1, ih.1⟩, fun x m => by rw [List.map_cons, h.2 x m, ih.2 x m]⟩
namespace Reads
variable {a b : Ex} {x y : R} {n : ℕ}
theorem factor {h : Head} {is ns} (may : I.H ω.seen (h, is)) (args : den ω is ns)
    (value : ∀ z, ω.has z → h.val (I.T z.τ) (I.C z.τ z.ρ) ns = x) : Reads I ω (.factor h is) x := fun j m =>
  show Tidy _ _ j j [one (h, is)] ∧ ∀ z, _ → sumT _ _ [one (h, is)] _ = _ from
  ⟨⟨le_rfl, List.forall_mem_singleton.2 ⟨List.forall_mem_singleton.2 may, nofun, fun v a =>
    ((den_ixs args).1 v (by simpa [Term.vars, one] using a)).imp (·.trans_le m) .inr⟩⟩, fun z a => by simp [(den_ixs args).2 z a, value z a]⟩
theorem number (c : ℤ) : Reads I ω (.number c) c := fun j m =>
  show Tidy _ _ j j (if c = 0 then [] else [⟨c, [], []⟩]) ∧ ∀ z, _ → sumT _ _ (if c = 0 then [] else [⟨c, [], []⟩]) _ = _ by
    split <;> simp [Tidy, Term.vars, *]
theorem zero : Reads I ω 0 0 := Int.cast_zero (R := R) ▸ number 0
theorem one : Reads I ω 1 1 := Int.cast_one (R := R) ▸ number 1
theorem add (h : Reads I ω a x) (g : Reads I ω b y) : Reads I ω (a + b) (x + y) := fun j m => by
  obtain ⟨⟨a1, a3⟩, a4⟩ := h j m; obtain ⟨⟨b1, b3⟩, b4⟩ := g _ (m.trans a1)
  show Tidy _ _ j (b (a j).2).2 ((a j).1 ++ (b (a j).2).1) ∧ ∀ z, _ → sumT _ _ ((a j).1 ++ (b (a j).2).1) _ = _
  exact ⟨⟨a1.trans b1, List.forall_mem_append.2 ⟨fun t u => ⟨(a3 t u).1, (a3 t u).2.1, fun v w => ((a3 t u).2.2 v w).imp_left (·.trans_le b1)⟩,
    fun t u => ⟨(b3 t u).1, fun v w => a1.trans ((b3 t u).2.1 v w), (b3 t u).2.2⟩⟩⟩,
    fun z u => by rw [sumT_append, a4 z u, b4 z u]⟩
theorem neg (h : Reads I ω a x) : Reads I ω (-a) (-x) := fun j m => by
  obtain ⟨⟨a1, a3⟩, a4⟩ := h j m
  show Tidy _ _ j (a j).2 ((a j).1.map Term.neg) ∧ ∀ z, _ → sumT _ _ ((a j).1.map Term.neg) _ = _
  exact ⟨⟨a1, List.forall_mem_map.2 a3⟩, fun z u => by rw [sumT_neg, a4 z u]⟩
theorem sub (h : Reads I ω a x) (g : Reads I ω b y) : Reads I ω (a - b) (x - y) := sub_eq_add_neg x y ▸ h.add g.neg
theorem mul (h : Reads I ω a x) (g : Reads I ω b y) : Reads I ω (a * b) (x * y) := fun j m => by
  obtain ⟨⟨a1, a3⟩, a4⟩ := h j m; obtain ⟨⟨b1, b3⟩, b4⟩ := g _ (m.trans a1)
  show Tidy _ _ j (b (a j).2).2 ((a j).1.flatMap fun s => (b (a j).2).1.map s.inside) ∧
    ∀ z, _ → sumT _ _ ((a j).1.flatMap fun s => (b (a j).2).1.map s.inside) _ = _
  generalize (a j).1 = ss at *; generalize (b (a j).2).1 = ts at *
  refine ⟨⟨a1.trans b1, List.forall_mem_flatMap.2 fun s u => List.forall_mem_map.2 fun t w => ⟨List.forall_mem_append.2 ⟨(a3 s u).1, (b3 t w).1⟩,
    List.forall_mem_append.2 ⟨(a3 s u).2.1, fun v c => a1.trans ((b3 t w).2.1 v c)⟩, fun v c => ?_⟩⟩, fun z u => ?_⟩
  · exact (List.mem_append.1 (varsOf_append .. ▸ c)).elim (fun c => ((a3 s u).2.2 v c).imp (·.trans_le b1) (.imp_left (List.mem_append_left _)))
      fun c => ((b3 t w).2.2 v c).imp_right (.imp_left (List.mem_append_right _))
  · rw [← a4 z u]; clear a4
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have hs := (a3 s (by simp)).2
      rw [List.flatMap_cons, sumT_append, ih fun t c => a3 t (by simp [c]), sumT_cons, add_mul,
        sumT_inside _ _ fun t c v d e => absurd ((b3 t c).2.1 v e) (not_le.2 (hs.2 v d).1),
        sumOver_inv (g := fun e => y * prodF _ _ s.fs e) (fun e => ω.has { z with e }) _
          (fun e c v d i _ => ω.free _ v i (m.trans (hs.1 v d)) c) (fun e c => by rw [b4 _ c, mul_comm]) _ u, sumOver_mul, Term.val]
      ring
theorem upTo {f} {g : ℕ → R} (h : ∀ ω', ω ≤ ω' → ∀ i k, k < n → den ω' i k → Reads I ω' (f i) (g k)) :
    Reads I ω (.upTo n f) (∑ i ∈ range n, g i) := by
  unfold Ex.upTo
  split; · simpa [*] using zero
  by_cases e : n = 1; · simpa [e] using h _ le_rfl 0 0 (by omega) den_num
  erw [if_neg e]
  intro j m
  let v : Var := ⟨n - 1, j⟩
  have k i (c : i < n) := h _ (ω.le_bind v m i) _ i c (den_var ..) (j + 1) le_rfl
  show Tidy _ _ j (f (var v) (j + 1)).2 ((f (var v) (j + 1)).1.map fun t => { t with bound := v :: t.bound }) ∧
    ∀ z, _ → sumT _ _ ((f (var v) (j + 1)).1.map fun t => { t with bound := v :: t.bound }) _ = _
  generalize (f (var v) (j + 1)).1 = ts at *
  obtain ⟨a1, a3⟩ := (k 0 (by omega)).1
  refine ⟨⟨by omega, List.forall_mem_map.2 fun t u => ⟨fun f c => I.mono (fun _ e d => d.resolve_right (e _)) ((a3 t u).1 f c),
    List.forall_mem_cons.2 ⟨le_rfl, fun w c => by have := (a3 t u).2.1 w c; omega⟩, fun w c => ((a3 t u).2.2 w c).imp_right <| by
      rintro (d | d | d); exacts [.inl (.tail _ d), .inr d, .inl (Seen.var.inj d ▸ .head _)]⟩⟩, fun z u => ?_⟩
  rw [← sum_congr rfl fun i c => (k i (mem_range.1 c)).2 _ ⟨ω.free z v i m u, update_self ..⟩]
  clear k a3
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, sumT_cons, ih, sum_add_distrib, Term.val, sumOver_cons, mul_sum,
                      show v.top + 1 = n by dsimp only [v]; omega]
theorem total {as xs} (h : List.Forall₂ (Reads I ω) as xs) : Reads I ω (total as) xs.sum := by
  induction h with
  | nil => exact zero
  | @cons a _ as _ h _ ih =>
    have : Readable.total (a :: as) = a + Readable.total as := by
      show (_ >>= _ : StateM ..) = (a >>= fun x => (List.mapM (m := StateM ℕ) id as >>= _) >>= _ : StateM ..)
      erw [List.mapM_cons (m := StateM ℕ)]; rfl
    exact this ▸ h.add ih
theorem product {as xs} (h : List.Forall₂ (Reads I ω) as xs) : Reads I ω (product as) xs.prod := by
  induction h with
  | nil => exact one
  | cons h _ ih => exact h.mul ih
theorem same {i j m} (h : den ω i m) (g : den ω j n) : Reads I ω (same i j) (if m = n then 1 else 0) :=
  factor I.tie (.cons h (.cons g .nil)) fun _ _ => by simp
theorem sameAll {is js ms ns} (h : den ω is ms) (g : den ω js ns) : Reads I ω (sameAll is js) (if ms = ns then 1 else 0) := by
  unfold Readable.sameAll
  split; swap; · rw [if_neg]; exacts [zero, by rintro rfl; exact ‹¬ _› (h.length_eq.trans g.length_eq.symm)]
  induction h generalizing js ns with
  | nil => cases g; exacts [one, by simp at *]
  | cons h _ ih =>
    cases g; · simp at *
    convert (same h ‹_›).mul (ih ‹_› (Nat.succ.inj ‹_›)) using 1; rfl
    simp [← ite_and, and_comm]
/-- Terms whose sum the world fixes. -/
theorem ofTerms {ts vs is l} {g : List ℕ → R} (may : ∀ t ∈ ts, (∀ f ∈ t.fs, I.H ω.seen f) ∧ t.free ⊆ vs) (same : ∀ {a f g}, I.H a f → g.1 = f.1 → (varsOf [f] = [] → g = f) → I.H a g)
    (args : den ω is l) (value : ∀ z, ω.has z → sumT (I.T z.τ) (envAt vs l) ts (I.C z.τ z.ρ) = g l) :
    Reads I ω (.ofTerms ts vs is) (if l.length = vs.length then g l else 0) := by
  unfold Ex.ofTerms; rw [args.length_eq]
  by_cases len : l.length = vs.length; swap; · rw [if_neg len]; exact (if_pos len).symm ▸ zero
  rw [if_pos len]; refine (if_neg (not_not.2 len)).symm ▸ fun j m => ?_
  have each u (c : u ∈ vs) : den ω (subBy (vs.zip is) u) (envAt vs l u) := by
    clear may value; induction args generalizing vs with
    | nil => cases List.length_eq_zero_iff.1 len.symm; cases c
    | cons a _ ih =>
      obtain _ | ⟨v, vs⟩ := vs; · cases c
      by_cases e : u = v; · simpa [subBy, envAt, e] using a
      simpa [subBy, envAt, List.lookup_cons, beq_false_of_ne e, Ne.symm e] using ih (Nat.succ.inj len) ((List.mem_cons.1 c).resolve_left e)
  refine ⟨⟨Nat.le_add_right .., List.forall_mem_map.2 fun t u => ⟨List.forall_mem_map.2 fun f c => same ((may t u).1 f c) rfl fun e => ?_,
    List.forall_mem_map.2 fun _ _ => Nat.le_add_left .., fun v c => ?_⟩⟩, fun z u => ?_⟩
  · refine Prod.ext rfl ((List.map_congr_left fun ⟨n, ms⟩ b => ?_).trans (List.map_id _))
    obtain rfl : ms = [] := by simp [varsOf, Aff.vars] at e; exact e _ b
    rfl
  · obtain ⟨w, b, c⟩ : ∃ w ∈ t.vars, v ∈ (if w ∈ t.bound then var (moved j w) else subBy (vs.zip is) w).vars := by
      simp only [Term.vars, Term.inst, subAll, varsOf, List.flatMap_map, Aff.vars, Aff.sub, List.mem_flatMap, List.mem_map] at c ⊢
      obtain ⟨f, p, a, q, _, ⟨n, r, k, s, rfl⟩, rfl⟩ := c
      exact ⟨_, ⟨f, p, a, q, n, r, rfl⟩, k, s, rfl⟩
    split at c
    · cases List.mem_singleton.1 c
      have : w.name + 1 ≤ unusedIn ts := le_foldr_max (List.mem_flatMap.2 ⟨t, u, List.mem_map_of_mem ‹_›⟩)
      exact ⟨by simp only [moved]; omega, .inl (List.mem_map_of_mem ‹_›)⟩
    · exact ((each w ((may t u).2 (Term.mem_free.2 ⟨b, ‹_›⟩))).1 v c).imp (by omega) .inr
  · exact (sumT_inst _ fun t a w b v c => ((each w ((may t a).2 b)).1 v c).1.trans_le m).trans
      ((sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t a w b => (each w ((may t a).2 b)).2 z u).trans (value z u))
theorem void (h : Reads I ω a x) (none : ∀ z, ¬ω.has z) : Reads I ω a y := fun j m => ⟨(h j m).1, fun z u => (none z u).elim⟩
end Reads
def overAll : List ℕ → (List ℕ → R) → R
  | [], f => f []
  | n :: ns, f => ∑ i ∈ range n, overAll ns fun is => f (i :: is)
theorem Reads.overAll {ns f} {g : List ℕ → R} (h : ∀ ω', ω ≤ ω' → ∀ i k, den ω' i k → Reads I ω' (f i) (g k)) :
    Reads I ω (.overAll ns f) (overAll ns g) := by
  induction ns generalizing ω f g with
  | nil => exact h _ le_rfl _ _ .nil
  | cons n ns ih => exact .upTo fun _ a _ _ _ b => ih fun _ c _ _ d => h _ (a.trans c) _ _ (.cons (Sem.mono c b) d)
end Readable.Direct
