-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 1 of the fingerprint, the point and the scale. -/
import Direct.FingerprintFacts
import Direct.BinaryEndTest
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
theorem most_le {α : Type} (g : α → ℕ) : ∀ (l : List α) n, n ≤ (l.map g).foldl max n ∧ ∀ x ∈ l, g x ≤ (l.map g).foldl max n
  | [], _ => ⟨le_rfl, nofun⟩
  | a :: l, n => have h := most_le g l (max n (g a)); ⟨(le_max_left ..).trans h.1, List.forall_mem_cons.2 ⟨(le_max_right ..).trans h.1, h.2⟩⟩
theorem firsts_apart {α : Type} (g : α → ℕ) : ∀ (l : List α) n, let z := l.zip ((l.map g).scanl (· + ·) n)
    z.map (·.1) = l ∧ z.Pairwise (fun a b => a.2 + g a.1 ≤ b.2) ∧ n ≤ ((l.map g).scanl (· + ·) n).getLast! ∧
      ∀ a ∈ z, n ≤ a.2 ∧ a.2 + g a.1 ≤ ((l.map g).scanl (· + ·) n).getLast!
  | [], _ => by simp
  | a :: l, n => by
    obtain ⟨h1, h2, h3, h4⟩ := firsts_apart g l (n + g a)
    have last : (n :: (l.map g).scanl (· + ·) (n + g a)).getLast! = ((l.map g).scanl (· + ·) (n + g a)).getLast! := by cases l <;> simp
    simp only [List.map_cons, List.scanl_cons, List.zip_cons_cons, h1, List.pairwise_cons, List.forall_mem_cons, last]
    exact ⟨trivial, ⟨fun b m => (h4 b m).1, h2⟩, by omega, ⟨le_rfl, h3⟩, fun b m => (h4 b m).imp_left (le_trans (by omega))⟩
variable [Setting] {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {f : Fingerprint.V}
local notation "c" => Setting.parameters.cards
theorem printOf_sub {α : Type} (ts : List α) (slab n) (u v : α → ℕ → ℕ → ℕ → ℕ → ℕ → E) (k) :
    printOf ts slab n (fun t a b d e g => u t a b d e g - v t a b d e g) k = printOf ts slab n u k - printOf ts slab n v k := by
  induction ts with
  | nil => simp [printOf]
  | cons t l ih => simp only [printOf, List.map_cons, List.sum_cons, Slab.print, mul_sub, sum_sub_distrib] at ih ⊢; rw [ih]; ring
def Uncoded (printed : List (Table.V × List Queried.V)) : Prop := ∀ x ∈ printed, x.1.coded = [] ∧ ∀ d ∈ x.2, d.table.toTable.coded = []
variable [J : Judge]
theorem wp_luckyStrings {n risk C} (E : (ℕ → ℕ) → Prop) (luck : Pr [n] (fun raw => ¬ E (raw 0)) ≤ up risk)
    (h : ∀ x, (Strictly → E x) → C { size := n, raw := x } s) : wp (V.strings n risk) s C := by
  by_cases e : J = strict
  · subst e; exact wp_strings E (fun _ => luck) fun x a => h x fun _ => a
  · exact wp_strings_all fun x _ => h x (absurd · e)
theorem wp_factor {n} {g : Factors (ℕ → E) → (ℕ → E) → E} (h : ∀ k, Weighs n (g k)) {Q} (go : ∀ y : LeafV, (∀ l, IsBit (y l)) →
    (Strictly → (∀ k, g k (fun j => spell 128 (y [·, j])) = 0) → ∀ k b, g k b = 0) → Q (n, y) s) :
    wp (V.strings (roundUp n 32 / 2) (1 / 2 ^ 128)) s fun k s' => wp (do let y ← V.made k (.lanes (roundUp n 32)); pure (n, y)) s' Q :=
  (wp_luckyStrings _ (Weighs.luck Setting.ground.gen h) fun x luck => wp_bind (wp_made fun y _ e _ _ => wp_pure (go y
    (fun l => by simp only [e, Made.val, clip, IsBit]; split_ifs <;> simp) (by simp only [e]; exact luck))))
theorem wp_drawPolynomialsCoded {printed bits} {plainly : Prop} (plain : plainly → Uncoded printed) (Ω θ) : wp (drawPolynomials.V printed bits) (b, q, i, o, s) fun f p =>
    (∃ u v, p = (b, q, i, o, s.at u v)) ∧ f.Of q printed ∧ f.Formed b.hashed plainly ∧ (Strictly → f.Tells Ω θ) := by
  delta drawPolynomials.V; wp_step
  refine wp_mono (wp_mapM_each (· = (b, q, i, o, s)) (fun x y => y = (x.1, x.2.map fun d => (d, q.picksOf d))) rfl ?_) ?_
  · rintro x - _ rfl; wp_step
    refine wp_mono (wp_mapM_each (· = (b, q, i, o, s)) (fun d y => (d, q.picksOf d) = y) rfl ?_) ?_
    · rintro d - _ rfl; delta picks.V queriesOf.V; wp_step; exact ⟨rfl, rfl⟩
    · rintro ys _ ⟨all, rfl⟩; wp_step
      exact ⟨congrArg _ (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 all : _ = ys).symm, rfl⟩
  rintro ts _ ⟨all, rfl⟩
  replace all : printed.map (fun x => (x.1, x.2.map fun d => (d, q.picksOf d))) = ts :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (all.imp fun _ _ => Eq.symm)
  wp_step; refine wp_require fun held => ?_; wp_step; refine wp_work fun u v => ?_
  obtain ⟨fst, apart, -, room⟩ := firsts_apart (fun x : Table.V × List (Queried.V × LeafV) => Table.chunks.V x.1) ts 0
  have wide := (most_le (·.1.A) ts 0).2; have high := (most_le (Table.rows.V ·.1) ts 0).2
  delta Factors.mapV; dsimp only; wp_step
  rw [← List.map_uncurry_zip_eq_zipWith]
  generalize ts.zip _ = z at fst apart room ⊢
  generalize hT : z.map (β := Printed.V) _ = T
  have from' t (m : t ∈ T) : ((t.toTable, t.queried), t.firstChunk) ∈ z := by obtain ⟨x, u, rfl⟩ := List.mem_map.1 (hT ▸ m); exact u
  have among t (m : t ∈ T) : (t.toTable, t.queried) ∈ ts := fst ▸ List.mem_map_of_mem (from' t m)
  have run t (m : t ∈ T) a (ha : a < t.slab.A) : a / 4096 < ceilDiv ((ts.map (·.1.A)).foldl max 0) 4096 := by
    have : t.slab.A ≤ _ := wide _ (among t m); unfold ceilDiv; omega
  have pairs t (m : t ∈ T) : t.slab.rows / 2 ≤ (ts.map (Table.rows.V ·.1)).foldl max 0 / 2 := Nat.div_le_div_right (high _ (among t m))
  have chunks t (m : t ∈ T) : t.slab.first + t.slab.J1 * t.slab.J2 ≤ _ := (room _ (from' t m)).2
  let G := printOf T (·.slab) c fun t card j1 a j2 k => spell 64 (t.slab.pair θ card j1 a j2 k) - t.target Ω card j1 a j2 k
  let S (y : LeafV) (j) := spell 128 (y [·, j])
  refine wp_factor (g := fun k x => G { k with b1 := x }) (fun k => printOf_spread fun _ _ _ _ _ _ a _ _ _ _ _ =>
    ⟨a % 4096, Nat.mod_lt a (by norm_num), _, fun _ => by simp only [mul_assoc]; rfl⟩) fun y1 bit1 l1 => wp_bind (wp_bind ?_)
  refine wp_factor (g := fun k x => G { k with b1 := S y1, b2 := x }) (fun k => printOf_spread fun t m _ _ _ _ a ha _ _ _ _ =>
    ⟨_, run t m a ha, _, fun x => by dsimp only; rw [mul_comm _ (x _)]; simp only [mul_assoc]; rfl⟩) fun y2 bit2 l2 => wp_bind (wp_bind ?_)
  refine wp_factor (g := fun k x => G { k with b1 := S y1, b2 := S y2, d := x }) (fun k => printOf_spread fun t m _ _ _ _ _ _ _ _ _ h =>
    ⟨_, h.trans_le (pairs t m), _, fun x => by dsimp only; rw [mul_comm _ (x _)]; simp only [mul_assoc]; rfl⟩) fun y3 bit3 l3 => wp_bind (wp_bind ?_)
  refine wp_factor (g := fun k x => G ⟨S y1, S y2, S y3, x, k.c2⟩) (fun k => printOf_spread fun t m _ h _ _ _ _ _ _ _ _ =>
    ⟨_, h, _, fun x => by dsimp only; rw [mul_comm _ (x _)]; simp only [mul_assoc]; rfl⟩) fun y4 bit4 l4 => wp_bind (wp_bind ?_)
  refine wp_factor (g := fun _ x => G ⟨S y1, S y2, S y3, S y4, x⟩) (fun k => printOf_spread fun t m _ _ j1 h _ _ j2 g _ _ =>
    ⟨t.slab.first + t.slab.J2 * j1 + j2, lt_of_lt_of_le (by nlinarith) (chunks t m), _, fun x => by dsimp only; rw [mul_comm _ (x _)]⟩) fun y5 bit5 l5 => ?_
  wp_step
  replace plain (yes : plainly) t (m : t ∈ T) : t.toTable.coded = [] ∧ ∀ x ∈ t.queried, x.1.table.toTable.coded = [] := by
    obtain ⟨x, m, e⟩ := List.mem_map.1 (all ▸ among t m)
    obtain ⟨e, e'⟩ := Prod.mk.inj e
    exact ⟨e ▸ (plain yes x m).1, e' ▸ List.forall_mem_map.2 (plain yes x m).2⟩
  refine ⟨⟨_, _, rfl⟩, ?_, ⟨⟨le_rfl, le_rfl, List.forall_mem_map.2 fun t m => ⟨run t m, pairs t m, chunks t m⟩, fun yes t m => ?_⟩,
    ⟨bit1, bit2, bit3, bit4, bit5⟩, plain, fun t m => ?_⟩, fun l e t m card h0 j1 h1 a h2 j2 h3 k h4 => sub_eq_zero.1 ?_⟩
  · rw [Fingerprint.V.Of, all, ← fst, ← hT, List.map_map]; rfl
  · unfold Printed.V.forms; cases e : t.queried.head?
    exacts [(plain yes t m).1, (plain yes t m).2 _ (List.mem_of_mem_head? e)]
  · have := List.all_eq_true.1 held _ (among t m)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine this.imp_right fun h => ?_
    split_ifs at h ⊢
    · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h; exact h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at h; exact h
  · refine printOf_zero (hT ▸ List.pairwise_map.2 apart) (fun k => l1 l (fun k => l2 l (fun k => l3 l (fun k => l4 l (fun k => l5 l (fun _ => ?_) k _) k _) k _) k _) k _)
      t m card h0 j1 h1 a h2 j2 h3 k h4
    rw [printE, print, Fingerprint.V.slabs, List.map_map] at e
    exact (printOf_sub ..).trans (sub_eq_zero.2 e)
theorem wp_drawFingerprintCoded {tables copies} {plainly : Prop} (plain : plainly → Uncoded (printedOf tables copies)) (Ω θ) :
    wp (drawFingerprint.V tables copies) (b, q, i, o, s) fun x p => (∃ u v, p = (b, q, i, o, s.at u v)) ∧ (x = none → printedOf tables copies = []) ∧
      ∀ f ∈ x, f.Of q (printedOf tables copies) ∧ f.Formed b.hashed plainly ∧ (Strictly → f.Tells Ω θ) := by
  delta drawFingerprint.V; extract_lets printed
  rw [show printed = printedOf tables copies from rfl]
  refine wp_ite (fun e => wp_pure ⟨⟨_, _, rfl⟩, fun _ => List.isEmpty_iff.1 e, fun _ m => (Option.not_mem_none _ m).elim⟩) fun _ => ?_
  wp_use wp_drawPolynomialsCoded plain Ω θ
  exact fun f p h => ⟨h.1, fun e => (Option.some_ne_none _ e).elim, fun _ e => Option.some.inj e ▸ h.2⟩
theorem wp_drawPolynomials {printed bits} (plain : Uncoded printed) (Ω θ) : wp (drawPolynomials.V printed bits) (b, q, i, o, s) fun f p =>
    (∃ u v, p = (b, q, i, o, s.at u v)) ∧ f.Of q printed ∧ f.Formed b.hashed ∧ (Strictly → f.Tells Ω θ) := wp_drawPolynomialsCoded (fun _ => plain) Ω θ
theorem wp_drawFingerprint {tables copies} (plain : Uncoded (printedOf tables copies)) (Ω θ) :
    wp (drawFingerprint.V tables copies) (b, q, i, o, s) fun x p => (∃ u v, p = (b, q, i, o, s.at u v)) ∧ (x = none → printedOf tables copies = []) ∧
      ∀ f ∈ x, f.Of q (printedOf tables copies) ∧ f.Formed b.hashed ∧ (Strictly → f.Tells Ω θ) := wp_drawFingerprintCoded (fun _ => plain) Ω θ
theorem wp_printPoint (fine : s.Fine) (μ Ω θ b) : wp (Fingerprint.drawPoint.V f) s fun f' s' => Gains s s' 0 ∧
    f' = { f with point := f'.point, scale := f'.scale } ∧ f'.Fixed s' ∧ (Strictly → f'.Points μ Ω θ b) := by
  delta Fingerprint.drawPoint.V drawE.V
  refine wp_then (wp_fixed fine) fun _ s₁ ⟨g₁, a⟩ => wp_then (wp_fixed g₁.fine) fun _ s₂ ⟨g₂, d⟩ => wp_then (wp_fixed g₂.fine) fun _ s₃ ⟨g₃, e⟩ =>
    wp_bind (wp_drawPoint (Y := 5) (X := 383) (trueN_fits f.slabs c f.coins θ) le_rfl (by norm_num) (by norm_num) (f.N.at μ 1 [·, ·]) fun z u v tells =>
    wp_bind (wp_bind (wp_luckyStrings (fun x => b.worth μ Ω (·.value) + element Setting.ground.gen 1 x 0 * f.gap μ Ω = 0 → b.worth μ Ω (·.value) = 0 ∧ f.gap μ Ω = 0)
      (by rw [riskE, Nat.cast_one]; exact affine_element ..) fun x luck =>
    wp_made fun y _ is _ _ => ?_)))
  wp_steps
  refine ⟨(((g₁.trans g₂).trans g₃).congr (by simp)).to_at _ _, rfl, ⟨⟨g₃.keeps _ (g₂.keeps _ a), g₃.keeps _ d, e⟩, rfl⟩, fun l => ⟨tells l, ?_⟩⟩
  rw [ext_storedAt .nil]; have := luck l
  simp only [onNone, is, Fingerprint.V.gap, Fingerprint.V.aim, Fingerprint.V.coinsE, Fingerprint.V.coins] at this ⊢; exact this
end Readable.Direct
