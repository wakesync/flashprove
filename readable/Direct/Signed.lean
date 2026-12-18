-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Entry constraints that pass the test can't cancel. -/
import Direct.StageRowsMath
import Protocol.Rows
import KL.SceneLaw
namespace Readable.Direct
open KL KL.Even Function
variable {rules : List EntryRule} {w : ℕ} {x : ℕ → ℤ}

def products (x : ℕ → ℤ) (l : List (Even.Form × Even.Form)) : ℤ := (l.map fun q => q.1.val x * q.2.val x).sum
theorem val_whole (f : Form) : (f.whole w).val x = f.at w x := by
  have (l : List (ℕ × ℤ)) : ((l.filter (·.2 ≠ 0)).map fun q => q.2 * x q.1).sum = (l.map fun q => q.2 * x q.1).sum := by
    induction l with
    | nil => rfl
    | cons q l ih => by_cases z : q.2 = 0 <;> simp_all
  rw [Form.whole, Even.Form.val, this, List.map_map, add_comm]; rfl
theorem products_whole (r : EntryRule) : products x (r.map (Prod.map (·.whole w) (·.whole w))) = ruleAt r w x := by
  simp [products, ruleAt, Function.comp_def, val_whole]
theorem products_le (bits : ∀ j, x j = 0 ∨ x j = 1) (l) (s : ℤ := 1) (one : |s| = 1 := by rfl) : s * products x l ≤ (l.map fun q => q.1.size * q.2.size).sum :=
  (List.sum_map_mul_left ..).ge.trans <| List.sum_le_sum fun ⟨a, b⟩ _ => (le_abs_self _).trans <| by
    have := a.bounds bits; have := b.bounds bits
    rw [abs_mul, one, one_mul, abs_mul]; unfold Even.Form.size; dsimp only
    exact mul_le_mul (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by omega)
theorem products_single {L : List (List _)} (one : ∀ l ∈ L, l.length = 1) (z : ∀ l ∈ L, products x l = 0) :
    ∀ q ∈ L.flatten, q.1.val x * q.2.val x = 0 := fun q m => by
  obtain ⟨l, a, b⟩ := List.mem_flatten.1 m; obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 (one l a)
  simpa [products, List.mem_singleton.1 b] using z _ a
/-- The values of g at all settings of these planes. -/
def digitsOf : List ℕ → ((ℕ → ℤ) → ℤ) → ℤ
  | [], g => g 0
  | j :: l, g => digitsOf l g + digitsOf l (fun x => g (update x j 1)) * 2 ^ (32 * 2 ^ l.length)
def BitsOn (l : List ℕ) (x : ℕ → ℤ) : Prop := (∀ j, x j = 0 ∨ x j = 1) ∧ ∀ j ∉ l, x j = 0
section
variable {l : List ℕ} {j : ℕ} {g h : (ℕ → ℤ) → ℤ}
theorem BitsOn.cons (b : BitsOn l x) : BitsOn (j :: l) x ∧ BitsOn (j :: l) (update x j 1) :=
  ⟨⟨b.1, fun k m => b.2 k fun u => m (.tail _ u)⟩, fun k => by by_cases e : k = j <;> simp [e, b.1 k],
    fun k m => by simp at m; simp [m.1, b.2 k m.2]⟩
theorem digitsOf_congr (e : ∀ x, BitsOn l x → g x = h x) : digitsOf l g = digitsOf l h := by
  induction l generalizing g h with
  | nil => exact e 0 ⟨by simp, by simp⟩
  | cons j l ih => rw [digitsOf, digitsOf, ih fun x b => e x b.cons.1, ih fun x b => e _ b.cons.2]
theorem digitsOf_add : digitsOf l (fun x => g x + h x) = digitsOf l g + digitsOf l h := by
  induction l generalizing g h <;> simp only [digitsOf, *]; ring
theorem digitsOf_mul (c) : digitsOf l (fun x => c * g x) = c * digitsOf l g := by
  induction l generalizing g <;> simp only [digitsOf, *]; ring
theorem digitsOf_const (c) : digitsOf l (fun _ => c) = c * onesAt l := by
  induction l <;> simp [digitsOf, onesAt, twice, Int.shiftLeft_eq, *]; ring
theorem val_update (f : Even.Form) (z : x j = 0) : f.val (update x j 1) = f.val x + coefAt j f := by
  obtain ⟨c, p⟩ := f; simp only [Even.Form.val, coefAt, add_assoc, add_right_inj]
  induction p with
  | nil => rfl
  | cons q p ih => by_cases e : q.1 = j <;> simp [e, z, ih] <;> ring
theorem digitsOf_step (n : j ∉ l) (e : ∀ x, x j = 0 → g (update x j 1) = g x + h x) : digitsOf (j :: l) g = twice l (digitsOf l g) (digitsOf l h) := by
  rw [digitsOf, digitsOf_congr fun x b => e x (b.2 j n), digitsOf_add, twice, Int.shiftLeft_eq]
theorem formAt_eq (n : l.Nodup) (f) : formAt f l = digitsOf l (f.val ·) := by
  induction l with
  | nil => simp [formAt, digitsOf, Even.Form.val]
  | cons j l ih => rw [formAt, digitsOf_step (List.nodup_cons.1 n).1 fun _ => val_update f, digitsOf_const, ih n.of_cons]
theorem sumAt_eq (n : l.Nodup) (s) : sumAt s l = digitsOf l (products · s) := by
  induction l with
  | nil => simp [sumAt, digitsOf, products, Even.Form.val]
  | cons j l ih =>
    rw [sumAt, ih n.of_cons, digitsOf_step (List.nodup_cons.1 n).1 (h := fun x => (s.map fun q =>
      coefAt j q.1 * q.2.val x + coefAt j q.2 * (q.1.val x + coefAt j q.1)).sum) fun x z => by
        simp only [products, val_update _ z, ← List.sum_map_add]; congr 2; funext; ring]
    congr 1; clear ih
    induction s with
    | nil => simp [digitsOf_const]
    | cons q s ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, digitsOf_add, digitsOf_mul, digitsOf_const, formAt_eq n.of_cons]
theorem digitsOf_range (r : ∀ x, BitsOn l x → 0 ≤ g x ∧ g x < 2 ^ 32) : ∃ a : ℕ, digitsOf l g = a ∧ a < 2 ^ (32 * 2 ^ l.length) := by
  induction l generalizing g with
  | nil => have := r 0 ⟨by simp, by simp⟩; exact ⟨(g 0).toNat, by simp [digitsOf, this], by simp; omega⟩
  | cons j l ih =>
    obtain ⟨a, e, u⟩ := ih fun x b => r x b.cons.1; obtain ⟨b, f, v⟩ := ih fun x b => r _ b.cons.2
    exact ⟨a + b * 2 ^ (32 * 2 ^ l.length), by simp [digitsOf, e, f], by rw [List.length_cons, pow_succ, ← mul_assoc, mul_two, pow_add]; nlinarith⟩
theorem digitsOf_le (r : ∀ x, BitsOn l x → (0 ≤ g x ∧ g x < 2 ^ 32) ∧ 0 ≤ h x ∧ h x < 2 ^ 32)
    (e : (digitsOf l g).toNat &&& (digitsOf l h).toNat = (digitsOf l h).toNat) (b : BitsOn l x) : h x ≤ g x := by
  induction l generalizing g h x with
  | nil =>
    obtain rfl : x = 0 := funext fun k => b.2 k (by simp)
    have := r 0 b; have := e ▸ Nat.and_le_left (n := (digitsOf [] g).toNat) (m := (digitsOf [] h).toNat); simp only [digitsOf] at this; omega
  | cons j l ih =>
    obtain ⟨a, ea, ua⟩ := digitsOf_range fun x b => (r x b.cons.1).1; obtain ⟨a', ea', -⟩ := digitsOf_range fun x b => (r _ b.cons.2).1
    obtain ⟨c, ec, uc⟩ := digitsOf_range fun x b => (r x b.cons.1).2; obtain ⟨c', ec', -⟩ := digitsOf_range fun x b => (r _ b.cons.2).2
    simp only [digitsOf, ea, ea', ec, ec'] at e; norm_cast at e
    have low := congrArg (· % 2 ^ (32 * 2 ^ l.length)) e; have high := congrArg (· / 2 ^ (32 * 2 ^ l.length)) e
    simp only [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt, Nat.div_eq_of_lt, ua, uc, zero_add] at low high
    have cut : BitsOn l (update x j 0) := ⟨fun k => by by_cases e : k = j <;> simp [e, b.1 k], fun k m => by by_cases e : k = j <;> simp [e, b.2 k, m]⟩
    rcases b.1 j with z | z
    · simpa [← z] using ih (fun x b => r x b.cons.1) (by simpa [ea, ec] using low) cut
    · simpa [← z] using ih (fun x b => r _ b.cons.2) (by simpa [ea', ec'] using high) cut
end
theorem triedOut_ok (bits : ∀ j, x j = 0 ∨ x j = 1) {s} (h : triedOut s) : 0 ≤ products x s := by
  simp only [triedOut, Bool.and_eq_true, decide_eq_true_eq] at h
  generalize e : List.dedup (α := ℕ) _ = l at h; have n : l.Nodup := e ▸ List.nodup_dedup _
  rw [sumAt_eq n, ← digitsOf_const, ← digitsOf_add] at h
  have := digitsOf_le (x := fun k => if k ∈ l then x k else 0) (fun y b => by
    have := products_le b.1 s; have := products_le b.1 s (-1); omega) h.2 ⟨fun k => by dsimp only; split; exacts [bits k, .inl rfl], fun k m => if_neg m⟩
  refine (le_add_iff_nonneg_left _).1 this |>.trans_eq (congrArg _ (List.map_congr_left fun q m => ?_))
  have k (f : Even.Form) (u : f.2 ⊆ q.1.2 ++ q.2.2) : (f.val fun k => if k ∈ l then x k else 0) = f.val x :=
    congrArg (f.1 + List.sum ·) (List.map_congr_left fun p v => by
      dsimp only; rw [if_pos (e ▸ List.mem_dedup.2 (List.mem_flatMap.2 ⟨q, m, List.mem_map_of_mem (u v)⟩))])
  rw [k _ (by simp), k _ (by simp)]
theorem val_given (bits : ∀ j, x j = 0 ∨ x j = 1) {f known} (z : ∀ q ∈ known, Even.Form.val x q.1 * Even.Form.val x q.2 = 0) (n : f.val x ≠ 0) (g) :
    (givenNotZero f known g).val x = g.val x := by
  unfold givenNotZero; generalize e : List.flatMap _ _ = fixed
  have at' j c (m : fixed.lookup j = some c) : x j = if c < 0 then 1 else 0 := by
    obtain ⟨k, a, b⟩ := List.mem_flatMap.1 (e ▸ (by obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 m; simp : (j, c) ∈ fixed))
    simp only [List.mem_filter, decide_eq_true_eq] at a b
    have v : k.2.val x = k.2.lo := ((mul_eq_zero.1 (z k a.1)).resolve_left (a.2.1 ▸ n)).trans a.2.2.symm
    have le (p : ℕ × ℤ) : min 0 p.2 ≤ p.2 * x p.1 := by rcases bits p.1 with u | u <;> simp [u]
    have := mt (fun u => List.sum_lt_sum (fun p => min 0 p.2) (fun p => p.2 * x p.1) (fun p _ => le p) ⟨(j, c), b.1, u⟩) (add_left_cancel v).not_gt
    rcases bits j with u | u <;> simp [u] at this ⊢ <;> omega
  obtain ⟨c, p⟩ := g; simp only [Even.Form.val, add_assoc, add_right_inj]
  induction p with
  | nil => rfl
  | cons q p ih =>
    cases m : fixed.lookup q.1 with
    | none => simp [m, ← ih]; ring
    | some d => by_cases u : d < 0 <;> simp [m, ← ih, at' _ _ m, u, add_assoc]
theorem given_ok (bits : ∀ j, x j = 0 ∨ x j = 1) {f g known zero} (h : let put := givenNotZero f known
    nonnegBy 300 (known.map (Prod.map put put)) (List.map (Prod.map put put) zero) (put f) (put g))
    (z : ∀ q ∈ known, Even.Form.val x q.1 * Even.Form.val x q.2 = 0) (y : products x zero = 0) : 0 ≤ f.val x * g.val x := by
  by_cases n : f.val x = 0; · simp [n]
  simpa [val_given bits z n] using nonnegBy_ok bits _ _ _ _ _ h (List.forall_mem_map.2 (by simpa only [Prod.map, val_given bits z n] using z))
    (by simpa [products, Function.comp_def, val_given bits z n] using y)
theorem underOne_ok (bits : ∀ j, x j = 0 ∨ x j = 1) {known f} (h : underOne known f) (z : ∀ q ∈ known, Even.Form.val x q.1 * Even.Form.val x q.2 = 0) :
    0 ≤ f.val x := by
  have le (p : ℕ × ℤ) : min 0 p.2 ≤ p.2 * x p.1 := by rcases bits p.1 with u | u <;> simp [u]
  simp only [underOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.isSublist_iff_sublist] at h
  obtain h | ⟨one, ⟨⟨_, l⟩, g⟩, m, rfl, (rfl : g = (-1, l)), up, sub⟩ := h; · exact h.trans (add_le_add_right (List.sum_le_sum fun p _ => le p) _)
  have := (sub.map fun p => p.2 * x p.1).sum_le_sum (List.forall_mem_map.2 fun p u => (min_eq_left (up p u)).ge.trans (le p))
  have e := mul_eq_zero.1 (z _ m); simp only [Even.Form.val, List.map_map, Function.comp_def, neg_mul, one] at this e ⊢
  have n := List.sum_neg (f.2.map fun q => q.2 * x q.1); rw [List.map_map] at n; simp only [Function.comp_def] at n; omega
/-- Each is not negative if those in front are 0. -/
def Rising (x : ℕ → ℤ) (front L : List (List (Even.Form × Even.Form))) : Prop :=
  ∀ a l b, L = a ++ l :: b → (∀ k ∈ front ++ a, products x k = 0) → 0 ≤ products x l
theorem Rising.append {front L K} (h : Rising x front L) (g : Rising x (front ++ L) K) : Rising x front (L ++ K) := fun a l b e z => by
  rcases List.append_eq_append_iff.1 e with ⟨c, rfl, u⟩ | ⟨_ | ⟨k, c⟩, rfl, u⟩
  · exact g c l b u (by simpa using z)
  · exact g [] l b u.symm (by simpa using z)
  · cases u; exact h a l c rfl z
/-- What the step definite requires. -/
def Definite (rules : List EntryRule) (w entries : ℕ) : Prop := let all := rules.map fun r => r.map (Prod.map (·.whole w) (·.whole w))
  (∀ l ∈ all, (entries : ℤ) * (l.map fun q => q.1.size * q.2.size).sum ≤ 2 ^ 126) ∧ rising all
theorem Definite.signed {n} (h : Definite rules w n) : ∃ l, (∀ r, r ∈ l ↔ r ∈ rules) ∧ Signed l w n := by
  simp only [Definite, rising, List.partition_eq_filter_filter, Bool.and_eq_true, List.all_eq_true] at h
  set φ : EntryRule → _ := (·.map (Prod.map (·.whole w) (·.whole w)))
  generalize es : (rules.map φ).filter _ = single at h; generalize et : (rules.map φ).filter _ = sums at h
  generalize eb : single.filter (nonnegs 1 []) = free at h; generalize ef : (sums.take 1).filter _ = first at h
  have sub' k (m : k ∈ free) : k ∈ single ∧ nonnegs 1 [] k := List.mem_filter.1 (eb ▸ m)
  have mem k : k ∈ single ++ sums ↔ k ∈ rules.map φ := by subst es et; simp only [List.mem_append, List.mem_filter, ← and_or_left]; simp [em]
  have one : ∀ l ∈ single, l.length = 1 := by subst es; exact fun l m => by have := (List.mem_filter.1 m).2; exact of_decide_eq_true this
  have split : sums = first ++ sums.drop first.length ∧ (∀ x, (∀ k ∈ first, products x k = 0) → products x first.flatten = 0) := by
    subst ef; rcases sums with _ | ⟨s, _⟩; · simp [products]
    simp only [List.take, List.filter]; split <;> simp [products]
  have all k : k ∈ free ++ first ++ single ++ sums.drop first.length ↔ k ∈ rules.map φ := by
    rw [← mem]; nth_rewrite 2 [split.1]; have := sub' k; simp only [List.mem_append]; tauto
  obtain ⟨l, e, sub⟩ : ∃ l : List EntryRule, l.map φ = free ++ first ++ single ++ sums.drop first.length ∧ ∀ r ∈ l, r ∈ rules := by
    replace all k := (all k).1; generalize free ++ first ++ single ++ _ = L at all
    induction L with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons k L ih =>
      obtain ⟨l, rfl, s⟩ := ih fun k m => all k (by simp [m]); obtain ⟨r, m, rfl⟩ := List.mem_map.1 (all k (by simp))
      exact ⟨r :: l, rfl, by simpa [m] using s⟩
  refine ⟨l ++ rules, fun r => by simpa using sub r, fun i r m => ⟨1, rfl, fun x bits z => ?_⟩⟩
  have up : Rising x [] ((l ++ rules).map φ) := by
    rw [List.map_append, e]
    refine .append (.append (.append (.append (fun a k b e _ => ?_) fun a k b e z => ?_) fun a k b e z => ?_) fun a k b e z => ?_) fun a k b e z => (z k ?_).ge
    · exact nonnegs_ok bits _ _ _ (sub' k (by simp [e])).2 (by simp)
    · have m : k ∈ first := by simp [e]
      rw [← ef, List.mem_filter] at m
      refine (Bool.or_eq_true_iff.1 m.2).elim (triedOut_ok bits) fun u => nonnegs_ok bits _ _ _ u fun q m =>
        products_single (fun l m => one l (sub' l m).1) (fun l m => z l (by simp [m])) q (List.mem_filter.1 m).1
    · obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 (one k (by simp [e]))
      have known q (m : q ∈ a.flatten.reverse) := products_single (fun l m => one l (by simp [e, m])) (fun l m => z l (by simp [m])) q (List.mem_reverse.1 m)
      obtain u | u := Bool.or_eq_true_iff.1 (h.2.1 (q :: a.flatten.reverse) (by simp [e]))
      · simpa [products] using (Bool.and_eq_true_iff.1 u).elim fun u v => mul_nonneg (underOne_ok bits u known) (underOne_ok bits v known)
      obtain u | u := Bool.or_eq_true_iff.1 u
      · obtain ⟨p, -, u⟩ := List.any_eq_true.1 u
        simpa [products, Form.val_set] using nonneg_ok bits _ _ _ _ (List.all_eq_true.1 u (x p.1) (by simpa using bits p.1)) nofun
      simpa [products] using given_ok bits u
        (fun q m => known q (List.mem_filter.1 m).1)
        (split.2 x fun l m => z l (by simp [m]))
    · exact nonnegs_ok bits _ _ _ (h.2.2 k (by simp [e])) fun q m => products_single one (fun l m => z l (by simp [m])) q (List.mem_filter.1 m).1
    · exact List.mem_append_left _ ((all k).2 (by simp [e]))
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 m
  rw [one_mul, ← products_whole]
  refine ⟨up (((l ++ rules).take i).map φ) _ (((l ++ rules).drop (i + 1)).map φ) ?_ ?_,
    (mul_le_mul_of_nonneg_left ((one_mul _).ge.trans (products_le bits _)) (Nat.cast_nonneg _)).trans (h.1 _ ?_)⟩
  · rw [← List.map_cons (f := φ), ← List.map_append, List.getElem_cons_drop, List.take_append_drop]
  · exact List.forall_mem_map.2 fun r m => (products_whole r).trans (z r m)
  · exact List.mem_map_of_mem ((List.mem_append.1 (List.getElem_mem lt)).elim (sub _) id)
/-- **Entry constraints** that pass the test, for bits. -/
theorem keeps_iff' {p} {ι : Type} [Big p] {S : Finset ι} {v : ι → ℕ → ZMod p} {slots width zeros rows n : ℕ} (bits : ∀ q ∈ S, ∀ row < rows, Bit (v q row))
    (fit : slots * width ≤ rows) (z : zeros ≤ width) (h : Definite rules (width - zeros) (n * slots)) (le : S.card ≤ n) (few : S.card * (slots + 1) < 2 ^ 47) :
    OnGram rules slots width zeros rows (S.card : ZMod p) (∑ q ∈ S, v q · * v q ·) ↔ ∀ q ∈ S, Obeys rules slots width zeros rows (v q) := by
  obtain ⟨l, same, signed⟩ := h.signed
  replace signed : Signed l _ (S.card * slots) := fun i r m => (signed i r m).imp fun _ => .imp_right fun k x a b => ⟨(k x a b).1,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right _ le) (k x a b).1).trans (k x a b).2⟩
  have keeps : Obeys (R := ZMod p) rules slots width zeros rows = Obeys l slots width zeros rows := funext fun _ => propext
    ⟨fun k => ⟨k.1, k.2, fun s a r m => k.3 s a r ((same r).1 m)⟩, fun k => ⟨k.1, k.2, fun s a r m => k.3 s a r ((same r).2 m)⟩⟩
  rw [keeps, ← keeps_iff bits fit z signed few]
  exact ⟨fun k => ⟨k.1, k.2, fun r m => k.3 r ((same r).1 m)⟩, fun k => ⟨k.1, k.2, fun r m => k.3 r ((same r).2 m)⟩⟩
end Readable.Direct
