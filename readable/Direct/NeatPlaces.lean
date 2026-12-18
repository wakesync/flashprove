-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tests that tiles and pages have their places. -/
import Direct.Neat
import Direct.NeatMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Finset Menu
variable {α J : Type} {s : State} {n : ℕ}
/-- W and the numbers D under weights z. -/
def underCoins (W : F) (l : List α) (D : α → F) (z : List F) : F := W + (l.zipWith (fun a k => k * D a) z).sum
theorem multilinear_underCoins (W) (l : List α) (D) : Multilinear (underCoins W l D) := fun p t => by
  induction p generalizing l W with
  | nil => cases l; exacts [⟨W, 0, by simp [underCoins]⟩, ⟨underCoins W _ D t, D _, fun x => by simp only [underCoins, List.nil_append, List.zipWith_cons_cons, List.sum_cons]; ring⟩]
  | cons k p ih =>
    obtain _ | ⟨a, l⟩ := l; · exact ⟨W, 0, by simp [underCoins]⟩
    simpa [underCoins, add_assoc] using ih (W + k * D a) l
theorem underCoins_zero {W} {l : List α} {D} (h : ∀ z, z.length = l.length → underCoins W l D z = 0) : W = 0 ∧ ∀ a ∈ l, D a = 0 := by
  induction l generalizing W with
  | nil => simpa [underCoins] using h
  | cons a l ih =>
    have on (k : F) := ih (W := W + k * D a) fun z e => by simpa [underCoins, add_assoc] using h (k :: z) (by simpa)
    have zero : W = 0 := by simpa using (on 0).1
    exact ⟨zero, List.forall_mem_cons.2 ⟨by simpa [zero] using (on 1).1, (on 0).2⟩⟩
theorem sum_takeV {r : List CoinV} (h : n ≤ r.length) (g : ℕ → F) :
    ∑ j ∈ range (2 ^ n), eqAtV (r.take n) j * g j = ∑ y ∈ range (2 ^ r.length), eqAtV r y * g (y % 2 ^ n) := by
  simpa [eqAtV_eqF] using sum_take (r := r.map (·.val 0)) (by simpa) g
theorem le_largest' {l : List ℕ} (h : n ∈ l) : n ≤ l.foldl max 0 := by
  rw [List.foldl_max]; exact le_max_of_le_right (List.le_max?_getD_of_mem h)
variable [Setting]
theorem once_labelsAt {x : Paged} {r} (len : List.length r = x.bits) : AtOnce (Paged.labelsAt.V x r) fun w =>
    (∃ first, (x.name, first, x.pages * x.bits * 2) ∈ Setting.parameters.words) ∧
    ∀ page < x.pages, w [page] = ∑ a ∈ range (2 ^ x.bits), eqAtV r a * x.labelIs page a := by
  obtain e | ⟨first, -, e, -⟩ := once_firstWord (name := x.name) (n := x.pages * x.bits * 2)
  · exact .inl (by unfold Paged.labelsAt.V word.V; rw [e]; rfl)
  refine once_word.bind fun w h => AtOnce.bind (.pure (p := (· = _)) rfl) ?_; rintro _ rfl
  refine (AtOnce.mapM_eq fun _ _ => .pure rfl).bind ?_; rintro _ rfl
  refine AtOnce.vector.mono fun w g => ⟨⟨first, let ⟨_, _, a, _⟩ := List.lookup_eq_some_iff.1 e; a ▸ List.mem_append_right _ (.head _)⟩, fun page lt => (g.2 page lt).trans ?_⟩
  refine Eq.trans (b := labelAt (fun b e => wordAt x.name (2 * (x.bits * page + b) + e)) r) ?_ (by simp [labelAt_eq, len, Paged.labelIs])
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun q m => ?_)
  have b : q.2 < x.bits := by have := List.mem_zipIdx m; omega
  simp only [Function.comp, tops_cons, tops_nil, clip_cons lt, clip_nil, onFirst_cons, onNone_nil]
  refine sum_congr rfl fun i m => ?_
  have m := mem_range.1 m
  simp only [clip_cons b, clip_cons m, clip_nil, onFirst_cons, onNone_nil]
  rw [mul_comm, h.2 _ (digit_pair (digit_pair lt b).1 m).1]
  rfl
theorem live_sum (x : Paged) (c : ℕ → F) : Paged.live.V x (fun b => ∑ a ∈ range n, c a * if b = a then 1 else 0) =
    ∑ a ∈ range n, c a * Paged.live.V x fun b => if b = a then 1 else 0 := by
  have : Lin (Paged.live.V x) := by unfold Paged.live.V Chunks.over.V; linear
  exact (congrArg _ (funext fun l => by rw [Finset.sum_apply])).trans ((map_sum (this.mk' _) (fun a b => c a * if b = a then 1 else 0) _).trans
    (sum_congr rfl fun a _ => this.2 (c a) _))
variable [j : Judge]
theorem wp_point_if {Q} (y : J → ℕ → F) (h : ∀ (r : List CoinV) u o, r.length = n →
    (Sure → (∀ j, ∑ i ∈ range (2 ^ n), eqAtV r i * y j i = 0) → ∀ j, ∀ i < 2 ^ n, y j i = 0) → Q r (s.at u o)) : wp (V.point n false) s Q := by
  by_cases e : j = strict
  · subst e; exact wp_point y fun r u o a b => h r u o a fun _ => b
  · exact wp_point_all fun r u o a _ => h r u o a (absurd · e)
theorem wp_underCoins_if {Q} (W) (l : List α) (D : J → α → F) (h : ∀ (r : List CoinV) u o, r.length = l.length →
    (Sure → (∀ j, underCoins W l (D j) (r.map (·.val 0)) = 0) → ∀ j, W = 0 ∧ ∀ a ∈ l, D j a = 0) → Q r (s.at u o)) : wp (V.point l.length false) s Q := by
  by_cases e : j = strict
  · subst e; exact wp_point_form _ (fun j => multilinear_underCoins W l (D j)) fun r u o a _ b => h r u o a fun _ z j => underCoins_zero (b z j)
  · exact wp_point_all fun r u o a _ => h r u o a (absurd · e)
theorem Probes.each {α} {l : List α} {f : α → V Unit} {P R : α → Prop} (h : ∀ a ∈ l, Probes (f a) (P a) (R a)) :
    Probes (l.forM f) (∀ a ∈ l, P a) (∀ a ∈ l, R a) := fun s W fine => by
  induction l generalizing s W with
  | nil => exact wp_pure ⟨nofun, 0, .refl fine, fun _ => rfl, fun _ e => ⟨by simpa using e, nofun⟩⟩
  | cons a l ih =>
    refine wp_then (h a (.head _) s W fine) fun _ s' ⟨b, δ, g, u, v⟩ => wp_mono (ih (fun a m => h a (.tail _ m)) s' (W + δ) g.fine)
      fun _ _ ⟨b', δ', g', u', v'⟩ => ⟨List.forall_mem_cons.2 ⟨b, b'⟩, δ + δ', g.trans g', fun p => ?_, fun y e => ?_⟩
    · rw [u (p a (.head _)), u' fun a m => p a (.tail _ m), add_zero]
    · have := v' y (by rwa [add_assoc]); exact (v y this.1).imp_right fun p => List.forall_mem_cons.2 ⟨p, this.2⟩
/-- A number under a fresh coin. -/
theorem tests_coin {m : CoinV → V Unit} {R} {D : F} (h : ∀ k, ∀ s : State, s.Fine → wp (m k) s fun _ s' => R ∧ Gains s s' fun _ => k.val 0 * D) :
    Probes (V.coins 1 (degreeRisk 1) >>= m) (D = 0) R := fun s W fine =>
  wp_bind (wp_batch_if (fun _ : Unit => W) (fun _ _ => D) fun k u o one luck => wp_mono (h k _ (fine.at u o)) fun _ _ ⟨a, g⟩ =>
    ⟨a, _, g.at, fun e => by rw [e, mul_zero], fun y e => (luck y (fun _ => by simpa [CoinV.entry] using e) ()).imp_right (· 0 one_pos)⟩)
theorem tests_tiles {T : Readable.Tree} {x : Area} (on : x.tensors = (T.on x).map (.map (·.bits) id)) : Probes (testTiles.V T x) (x.Counted T) := fun s W fine => by
  let N := x.bits - x.tile
  let D (y : ℕ) (q : Tiled × ℕ) := ∑ t ∈ range x.tiles, x.holds x.bits q.2 y t - liveTiles.V q.1 [y % 2 ^ (q.1.bits - q.1.tile)]
  have few (q) (m : q ∈ T.on x) : q.1.bits - q.1.tile ≤ N := by
    have : q.1.bits ≤ x.bits := le_largest' (by rw [on, List.map_map]; exact List.mem_map_of_mem m)
    have := of_decide_eq_true (List.mem_filter.1 m).2; omega
  unfold testTiles.V; rw [show x.tensors.length = (T.on x).length by simp [on]]
  refine wp_bind (wp_underCoins_if W (T.on x) (fun y : Fin (2 ^ N) => D y) fun k u o _ luck => wp_bind (wp_point_if (n := N)
    (fun _ : Unit => fun y => underCoins W (T.on x) (D y) (k.map (·.val 0))) fun r u o len luck' => ?_))
  refine wp_bind ((once_onTiles fun q m => ?_).gives.wp fun w ⟨_, at'⟩ => wp_then (wp_addKnown ((fine.at _ _).at u o)) fun _ s' g => wp_mono
    (wp_forM (fun done s'' => Gains s' s'' fun _ => (done.map fun q => -(q.2.val 0 * ∑ y ∈ range (2 ^ N),
      eqAtV r y * liveTiles.V q.1.1 [y % 2 ^ (q.1.1.bits - q.1.1.tile)])).sum) (.refl g.fine) fun done q _ t e g' => ?_) fun _ _ g' => ?_)
  · obtain ⟨i, _, rfl⟩ := List.getElem_of_mem m; simpa using ⟨_, List.getElem_mem _⟩
  · have le := len ▸ few q.1 (List.of_mem_zip (e ▸ List.mem_append_right _ (.head _))).1
    refine wp_bind ((AtOnce.eqArray fun h => by rw [Nat.pow_eq_one.1 h |>.resolve_left nofun]; rfl).gives.wp fun v ⟨_, a⟩ =>
      wp_bind (wp_define fun y _ b => wp_mono (wp_addKnown g'.fine) fun _ _ u => (g'.trans u).congr fun _ => ?_))
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← len, ← sum_takeV le fun y => liveTiles.V q.1.1 [y], mul_sum, Pi.add_apply]
    congr 2; exact sum_congr rfl fun i m => by rw [a i (mem_range.1 m), b [i] (.cons (mem_range.1 m) .nil), mul_assoc]
  have total : ∑ t ∈ range x.tiles, w [t] + (((T.on x).zip k).map fun q => -(q.2.val 0 * ∑ y ∈ range (2 ^ N),
      eqAtV r y * liveTiles.V q.1.1 [y % 2 ^ (q.1.1.bits - q.1.1.tile)])).sum =
      ∑ y ∈ range (2 ^ N), eqAtV r y * underCoins 0 (T.on x) (D y) (k.map (·.val 0)) := by
    rw [sum_congr rfl fun t m => at' t (mem_range.1 m), List.take_of_length_le len.le,
      show x.tensors.zipWith _ k = (T.on x).zipWith (fun q k => (q.2, k.val 0)) k by rw [on, List.zipWith_map_left]; rfl]
    simp only [labelAt_eq, len, underCoins, zero_add]
    generalize T.on x = l; clear * -
    induction l generalizing k with
    | nil => simp
    | cons q l ih =>
      obtain _ | ⟨c, k⟩ := k; · simp
      simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, sum_add_distrib, mul_add, ← ih]
      simp only [D, Area.holds, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]; rw [sum_comm]; ring
  refine ⟨trivial, _, (g.trans g').at.at.congr fun _ => total, fun h => sum_eq_zero fun y m => ?_, fun y e => ?_⟩
  · rw [underCoins, List.sum_eq_zero fun a m' => ?_, add_zero, mul_zero]
    obtain ⟨i, _, rfl⟩ := List.getElem_of_mem m'
    rw [List.getElem_zipWith, show D y _ = 0 from sub_eq_zero.2 (h _ (List.getElem_mem _) y (mem_range.1 m)), mul_zero]
  · have := luck y fun i => luck' y (fun _ => ?_) () i i.2
    · exact ⟨(this ⟨0, Nat.two_pow_pos _⟩).1, fun q m y lt => sub_eq_zero.1 ((this ⟨y, lt⟩).2 q m)⟩
    have one : ∑ i ∈ range (2 ^ N), eqAtV r i = 1 := len ▸ eqBy_total _ r
    simpa only [underCoins, mul_add, sum_add_distrib, ← sum_mul, one, one_mul, zero_add] using e
theorem tests_pages {forms : List Paged} : Probes (testPages.V forms) (∀ x ∈ forms, x.Counted)
    (∀ x ∈ forms, x.name.startsWith "pages" ∧ ∃ first, (x.name, first, x.pages * x.bits * 2) ∈ Setting.parameters.words) := fun s W fine => by
  let D (x : Paged) (a : ℕ) := ∑ page ∈ range x.pages, x.labelIs page a -
    (Paged.live.V x (fun b => if b = a then 1 else 0) + if a = x.blank then x.pages - Paged.live.V x 1 else 0)
  have few (x) (m : x ∈ forms) : x.bits ≤ largest (forms.map (·.bits)) := le_largest' (List.mem_map_of_mem m)
  refine wp_bind (wp_point_if (fun (x : {x // x ∈ forms}) y => D x (y % 2 ^ x.1.bits)) fun r u o len luck => wp_mono
    (Probes.each (P := fun x => ∑ a ∈ range (2 ^ x.bits), eqAtV (r.take x.bits) a * D x a = 0) (fun x m => ?_) _ W (fine.at u o))
    fun _ _ ⟨a, δ, g, p, q⟩ => ⟨a, δ, g.at, fun h => p fun x m => sum_eq_zero fun a lt => ?_, fun y e => (q y e).imp_right fun h x m a lt => ?_⟩)
  · refine fun s W fine => wp_bind (wp_require fun ok => tests_coin (fun k s fine => ?_) s W fine)
    have ⟨pos, named⟩ := of_decide_eq_true ok
    rw [eqArray.V, if_neg (Nat.one_lt_two_pow pos.ne').ne']
    refine wp_bind (wp_bind (wp_define_clip fun w _ e => wp_pure (wp_then ((once_labelsAt (List.length_take_of_le (len ▸ few x m))).gives s) ?_)))
    rintro v _ ⟨rfl, ex, b⟩
    refine wp_mono (wp_addKnown fine) fun _ _ g => ⟨⟨named, ex⟩, g.congr fun _ => congrArg _ ?_⟩
    have e (b) : w [b] = ∑ a ∈ range (2 ^ x.bits), eqAtV (r.take x.bits) a * if b = a then 1 else 0 := by
      simp [e, KL.clip, Nat.le_sub_one_iff_lt]
    simp only [e, live_sum, D, sum_congr rfl fun p m => b p (mem_range.1 m), mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm, sub_sub]; simp [eq_comm]; split <;> ring
  · rw [show D x a = 0 from sub_eq_zero.2 (h x m a (mem_range.1 lt)), mul_zero]
  · have := luck y (fun x => len ▸ (sum_takeV (len ▸ few x x.2) _).symm.trans (h x x.2)) ⟨x, m⟩ a (lt.trans_le (Nat.pow_le_pow_right two_pos (few x m)))
    rw [Nat.mod_eq_of_lt lt] at this; exact sub_eq_zero.1 this
theorem Probes.forM {α} {l : List α} {f : α → V Unit} {P : α → Prop} (h : ∀ a ∈ l, Probes (f a) (P a)) : Probes (l.forM f) (∀ a ∈ l, P a) :=
  fun s W fine => wp_mono (Probes.each h s W fine) fun _ _ => .imp_left fun _ => trivial
end Readable.Direct
