-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeGridOk.lean: what the cells' rules say, and the values of expressions at cells that meet them. -/
import KL.TapeLawOk
namespace KL.Tape
open Finset Function Word HashCore.F128
section
variable {Z : Type} [CommRing Z] {τ : Leaves Z} {ρ : Coins Z} {file : ℕ → Option Filed} {g : Grid} {e : Env}
def Wires.gate (t : Wires) (w : ℕ → Z) (i : ℕ) : Z := w (t.at' i) * w (t.at' (t.G + i))
def Wires.Solves (t : Wires) (w : ℕ → Z) : Prop := ∀ c, 0 < (t.gates c).2 → w c = ∑ f ∈ range (t.gates c).2, t.gate w ((t.gates c).1 + f)
def Filed.Is (τ : Leaves Z) (d : ℕ) (q : Filed) : Prop := ∀ i ≤ q.rows, ∀ v < 2 ^ q.width, τ d [i, v] = if v = Word.digitOf q.a q.low q.width i then 1 else 0
theorem radix_last (v : Var) (l : List Var) : (radix (l ++ [v])).val e = e v + (v.top + 1) * (radix l).val e := by
  induction l <;> simp [*, volume, tops]; ring
theorem digits_sum {a n} {x : Aff} : ∀ {D vs low e} (F : ℕ → Z), (∀ d ∈ D, ∀ q ∈ file d, q.Is τ d) → digitsOf file a n D vs low → vs.Nodup → (∀ v ∈ x.vars, v ∉ vs) → x.val e < n →
    sumOver vs (fun e => prodF τ ρ (D.zipWith (fun d v => (.leaf d, [x, var v])) vs) e * F ((radix vs.reverse).val e)) e = F (Sorting.nat a (x.val e) / 2 ^ low % volume (tops vs))
  | [], [], _, _, _, _, _, _, _, _ => by simp [volume, tops, Nat.mod_one]
  | d :: D, v :: vs, low, e, F, hf, h, n, apart, lt => by
    simp only [digitsOf, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨q, m, ⟨rfl, wide, rows, rfl⟩, h⟩ := h
    rw [List.nodup_cons] at n
    have keep i : x.val (update e v i) = x.val e := x.val_update (apart v · (.head _)) i
    have dl : Word.digitOf q.a q.low q.width (x.val e) < 2 ^ q.width := Nat.mod_lt _ (by positivity)
    rw [sumOver_cons, sum_congr rfl fun i u => (sumOver_ext _ _ fun e' k => ?_).trans (digits_sum (fun y => τ d [x.val e, i] * F (i + (v.top + 1) * y)) (fun d m => hf d (.tail _ m)) h n.2 (fun v m k => apart v m (.tail _ k)) (keep i ▸ lt)),
      wide, sum_congr rfl fun i u => by rw [hf d (.head _) q m _ (by omega) i (mem_range.1 u), ite_mul, one_mul, zero_mul, keep], sum_ite_eq_of_mem' _ _ _ (mem_range.2 dl)]
    · rw [Word.digitOf, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul, ← wide]; rfl
    · simp [radix_last, Head.val, k v n.1, ← keep i, x.congr fun v m => k v fun u => apart v m (.tail _ u)]; ring
theorem digitsOf_tops {a n} : ∀ {D vs us low}, tops us = tops vs → digitsOf file a n D vs low → digitsOf file a n D us low
  | [], [], [], _, _, h => h
  | _ :: _, _ :: _, _ :: _, _, e, h => by
    simp only [digitsOf, Option.any_eq_true, Bool.and_eq_true, (List.cons.inj e).1] at h ⊢
    exact h.imp fun _ h => ⟨h.1, h.2.1, digitsOf_tops (List.cons.inj e).2 h.2.2⟩
theorem Grid.found {t} (h : g.find file = some t) : ∃ a, t = g.wires a ∧ g.ok ∧ digitsOf file a (2 * g.G * (g.k.top + 1)) g.D g.vs 0 := by
  simp only [find, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨q, -, h, rfl⟩ := h; exact ⟨_, rfl, h⟩
theorem met_equal {f ts} : Met τ ρ (equal f ts) ↔ ∀ e, Ok e → f.1.val τ ρ (f.2.map (Aff.val e)) = sumT τ e ts ρ := forall₂_congr fun _ _ => by rw [← sub_eq_zero (b := sumT ..), ← sumT_equal]; rfl
theorem two_vars {k r : Var} (ne : k ≠ r) {P : ℕ → ℕ → Prop} : (∀ e, Ok e → P (e k) (e r)) ↔ ∀ a ≤ k.top, ∀ b ≤ r.top, P a b :=
  ⟨fun h a ha b hb => by simpa [ne] using h _ ((ok_zero.update ha).update hb), fun h _ he => h _ (he _) _ (he _)⟩
theorem cell_val (c r) : (g.cell c r).1.val τ ρ ((g.cell c r).2.map (Aff.val e)) = τ g.W [g.H * e g.k + (c + e r)] := by simp [Grid.cell, Head.val, Aff.val, add_left_comm]
theorem block_iff {a c first r f} (hf : ∀ d ∈ g.D, ∀ q ∈ file d, q.Is τ d) (h : digitsOf file a (2 * g.G * (g.k.top + 1)) g.D g.vs 0) (same : tops g.us = tops g.vs)
    (n : (g.k :: r :: f :: (g.vs.reverse ++ g.us.reverse)).Nodup) (le : first + (f.top + 1) * (r.top + 1) ≤ g.G) : Met τ ρ (g.block c first r f) ↔
    ∀ k ≤ g.k.top, ∀ j ≤ r.top, τ g.W [g.H * k + (c + j)] = ∑ i ∈ range (f.top + 1), (g.wires a).gate (τ g.W [·]) (2 * g.G * k + (first + (f.top + 1) * j) + i) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, List.mem_reverse, not_or, List.nodup_append, List.nodup_reverse] at n
  rw [Grid.block, met_equal, ← two_vars n.1.1]
  refine forall₂_congr fun e he => Eq.congr (cell_val ..) ?_
  simp only [sumT_cons, sumT_nil, add_zero, Term.val, Int.cast_one, one_mul, sumOver_cons, sumOver_append]
  refine sum_congr rfl fun i u => ?_
  have val c {e' : Env} (u : ∀ v ∉ g.vs, e' v = update e f i v) : Aff.val e' ⟨c, [(2 * g.G, g.k), (f.top + 1, r), (1, f)]⟩ = c + (2 * g.G * e g.k + (f.top + 1) * e r + i) := by simp [Aff.val, u, n, add_assoc]
  have lt : g.G + first + (2 * g.G * e g.k + (f.top + 1) * e r + i) < 2 * g.G * (g.k.top + 1) := by have := he g.k; have := he r; have := mem_range.1 u; nlinarith
  rw [sumOver_perm _ (List.reverse_perm _), sumOver_ext _ _ fun e' k => ?_, digits_sum (ρ := ρ) (x := ⟨first, [(2 * g.G, g.k), (f.top + 1, r), (1, f)]⟩) (fun y => τ g.W [y] * τ g.W [(g.wires a).at' (g.G + first + (2 * g.G * e g.k + (f.top + 1) * e r + i))]) hf h n.2.2.2.1 (by simp [Aff.vars, n]) (by rw [val first fun _ _ => rfl]; omega),
    val first fun _ _ => rfl]
  · simp only [Wires.gate, Wires.at', Grid.wires, Grid.size, pow_zero, Nat.div_one]; congr 5 <;> ring
  rw [prodF_append_fun, sumOver_mul_left _ _ _ _ fun e'' u => prodF_env _ fun v m => u v fun y => ?_, Grid.side, Grid.side, prodF_append, mul_assoc, prodF_append_fun, sumOver_perm _ (List.reverse_perm _)]
  · have := digits_sum (ρ := ρ) (τ g.W [·]) hf (digitsOf_tops same h) n.2.2.2.2.1 (by simp [Aff.vars, n]) ((val (g.G + first) k).trans_lt lt)
    simp only [prodF_cons, prodF_nil, mul_one, Head.val, List.map, this, val _ k, same]; simp [Wires.at', Grid.wires, Grid.size]
  · rw [List.mem_reverse] at y
    obtain ⟨x, m, b, m', u⟩ := mem_varsOf.1 m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, _, rfl⟩ := List.getElem_of_mem m
      simp only [List.getElem_zipWith, List.mem_cons, List.not_mem_nil, or_false] at m'
      rcases m' with rfl | rfl <;> simp [Aff.vars, var] at u; · rcases u with rfl | rfl | rfl <;> simp_all
      exact n.2.2.2.2.2 _ (List.getElem_mem _) _ y u.symm
    · simp at m; subst m; simp at m'; subst m'; exact n.2.2.2.2.2 v (by simpa using u) v y rfl
theorem Wires.gates_at (t : Wires) (k) {j} (h : j < t.H) : t.gates (t.H * k + j) = if t.C ≤ k ∨ t.start ≤ j then (0, 0) else if j < t.n16 then (2 * t.G * k + 16 * j, 16) else
    if j < t.n16 + t.n2 then (2 * t.G * k + 14 * t.n16 + 2 * j, 2) else (2 * t.G * k + 15 * t.n16 + t.n2 + j, 1) := by simp only [gates, Run.div_add h]
/-- **The cells' rules.** -/
theorem cells_iff {t} (found : g.find file = some t) (hf : ∀ d ∈ g.D, ∀ q ∈ file d, q.Is τ d) : (∀ c ∈ g.cells, Met τ ρ c) ↔
    t.Solves (τ g.W [·]) ∧ ∀ k ≤ g.k.top, ∀ j ≤ g.rx.top, τ g.W [g.H * k + (g.start + j)] = g.given τ ((g.k.top + 1) * j + k) := by
  obtain ⟨a, rfl, ok, h⟩ := Grid.found found
  simp only [Grid.ok, List.forall_mem_cons, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨f1, n1⟩, ⟨f2, n2⟩, ⟨f3, n3⟩, -⟩, ne, same, le, -⟩ := ok
  simp only [Grid.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, ← and_assoc]
  refine and_congr ?_ (by rw [met_equal, ← two_vars ne]; exact forall₂_congr fun e _ => Eq.congr (cell_val ..) (by simp [sumT, Grid.given, comp_def, Head.val, Aff.val]))
  have at' := (g.wires a).gates_at
  unfold Grid.stop Grid.start at le
  rw [block_iff hf h same n1 (by rw [f1]; unfold Grid.G; omega), block_iff hf h same n2 (by rw [f2]; unfold Grid.G; omega), block_iff hf h same n3 (by rw [f3]; unfold Grid.G; omega), f1, f2, f3]
  simp only [show (g.wires a).H = g.H from rfl, show (g.wires a).C = g.k.top + 1 from rfl, show (g.wires a).start = g.start from rfl, Grid.start, show (g.wires a).n16 = g.r16.top + 1 from rfl,
    show (g.wires a).n2 = g.r2.top + 1 from rfl, show (g.wires a).G = g.G from rfl] at at'
  refine ⟨fun ⟨⟨b1, b2⟩, b3⟩ c => ?_, fun s => ⟨⟨fun k _ j _ => ?_, fun k _ j _ => ?_⟩, fun k _ j _ => ?_⟩⟩
  · rw [← Nat.div_add_mod c g.H, at' _ (Nat.mod_lt _ (by omega))]
    generalize c / g.H = k, c % g.H = j
    split_ifs <;> intro u; · cases u
    · simpa using b1 k (by omega) j (by omega)
    · convert b2 k (by omega) (j - (g.r16.top + 1)) (by omega) using 4 <;> omega
    · convert b3 k (by omega) (j - (g.r16.top + 1 + (g.r2.top + 1))) (by omega) using 4 <;> omega
  all_goals refine (s _ ?_).trans ?_ <;> rw [at' _ (by omega)] <;> split_ifs <;> first | omega | (congr! 3; omega)
end

def Ex.val (w : ℕ → ZMod p128) : Ex → ZMod p128 | .const a => Word.toZ a | .cell a .. => w a | .mul x y .. => x.val w * y.val w | .add x y .. => x.val w + y.val w
variable {w : ℕ → ZMod p128} {S : Seats}
theorem Ex.like_ok {n x y} (h : like n x y) : x.val w = y.val w := by fun_induction like n x y <;> simp_all [val]
theorem toZ_zero : Word.toZ 0 = 0 := Nat.cast_zero
theorem toZ_one : Word.toZ 1 = 1 := Nat.cast_one
theorem toZ_cast (z) : Word.toZ (cast z) = z := by
  unfold cast; dsimp only; split; swap; exact toZ_int z
  have : Word.toZ (low z.natAbs.toUInt64 0 0) = (z.natAbs : ℤ) := by
    rw [Int.cast_natCast, ← toZ_ofNat, ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
  split; exacts [by rw [toZ_sub, toZ_zero, this, Int.ofNat_natAbs_of_nonpos (by omega)]; simp, by rw [this, Int.natAbs_of_nonneg (by omega)]]
theorem Seats.hom (seat : ∀ x, (S.seat x).val w = x.val w) (same : ∀ x y, S.same x y → x.val w = y.val w) (fix : ∀ r < 288, w (S.spot r) = fixed r) : Hom S.alg (·.val w) ∧ ∀ x, (S.laid x).val w = x.val w := by
  have times x y : (times S x y).val w = x.val w * y.val w := by rw [times, seat]; split; exacts [rfl, mul_comm ..]
  have plus x y : (plus S x y).val w = x.val w + y.val w := by rw [plus, seat]; split; exacts [rfl, add_comm ..]
  have byte r (h : r < 256) : (S.input r).val w = r := (fix r (by omega)).trans (by simp [fixed, h])
  have spell fuel n r c (h : ∀ i < fuel, w (S.spot (r + i)) = c * 256 ^ i) (lt : n < 256 ^ fuel) : (spell S fuel n r).val w = n * c := by
    induction fuel generalizing n r c with
    | zero => simp_all [spell]
    | succ fuel ih =>
      have ih := ih (n / 256) (r + 1) (c * 256) (fun i u => by rw [add_right_comm, add_assoc, h _ (by omega)]; ring) (by omega)
      have one : (S.input r).val w = c := (h 0 (by omega)).trans (by simp)
      have low : Ex.val w (if n % 256 = 1 then S.input r else Tape.times S (S.input (n % 256)) (S.input r)) = (n % 256 : ℕ) * c := by split; exacts [by simp [*], by rw [times, one, byte _ (by omega)]]
      conv_rhs => rw [← Nat.mod_add_div n 256]
      rw [spell]; split; · simp [*]; ring
      dsimp only; split; · simp [low, Nat.div_eq_of_lt ‹_›]
      rw [plus, low, ih]; push_cast; ring
  have wired a : (wired S a).val w = Word.toZ a := by
    have lt (a : W) : a.val < 256 ^ 16 := a.val_lt.trans (by norm_num)
    unfold wired; simp only [whole_eq]; split
    · rename_i h; rw [byte _ (UInt64.lt_iff_toNat_lt.1 h.2), Word.toZ, W.val, h.1]; rfl
    split
    · exact (spell _ _ _ 1 (fun i u => (fix _ (by omega)).trans (by simp [fixed, show 256 + i < 272 by omega])) (lt a)).trans (mul_one _)
    · rw [spell _ _ _ (-1) (fun i u => (fix _ (by omega)).trans (by simp [fixed, show ¬272 + i < 256 by omega])) (lt _), ← Word.toZ, toZ_sub, toZ_zero]; ring
  have sum x y : (S.sum x y).val w = x.val w + y.val w := by unfold Seats.sum; (repeat' split) <;> simp [*, Ex.val, toZ_add, toZ_zero, add_comm]
  refine ⟨⟨toZ_zero, toZ_one, toZ_cast, fun x y => ?_, sum, fun x y => ?_, same⟩, fun x => by unfold laid; (repeat' split) <;> simp [*, Ex.val]⟩
  · show (S.prod x y).val w = _; unfold Seats.prod; (repeat' split) <;> simp [*, Ex.val, toZ_mul, toZ_zero, toZ_one, mul_comm]
  · have : (S.input 272).val w = -1 := (fix _ (by omega)).trans (by simp [fixed])
    show (S.less x y).val w = _; unfold Seats.less; split <;> simp only [*, Ex.val, toZ_sub, toZ_zero] <;> ring
theorem all_iff {n : ℕ} {f : ℕ → Bool} : (n.all fun i _ => f i) ↔ ∀ i < n, f i := by induction n with | zero => simp | succ n ih => rw [Nat.forall_lt_succ_right, ← ih]; simp
theorem Wires.holds_ok {t : Wires} (s : t.Solves w) (zero : w (t.spot 0) = 0) (one : w (t.spot 1) = 1) {c x} (h : t.holds c x) : w c = x.val w := by
  have eat last x i (h : t.eat last x i ≤ last) : i ≤ t.eat last x i ∧ x.val w = ∑ j ∈ Ico i (t.eat last x i), t.gate w j := by
    fun_induction Wires.eat t last x i <;> try omega
    · rename_i a b; obtain ⟨b, b'⟩ := b h; obtain ⟨a, a'⟩ := a (b.trans h); exact ⟨a.trans b, by rw [Ex.val, a', b', sum_Ico_consecutive _ a b]⟩
    · simp_all [Ex.val, gate]
    · simp_all [Ex.val, gate]
    · rename_i x _ _ _ _ _; cases x <;> simp_all [Ex.nil, Ex.val, toZ_zero]
  simp only [holds, decide_eq_true_eq, all_iff] at h
  obtain ⟨a, b⟩ := eat _ _ _ h.2.1
  rw [s c h.1, b, ← Nat.add_sub_cancel_left (t.gates c).1 (t.gates c).2, ← sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← sum_Ico_consecutive _ a h.2.1, sum_Ico_eq_sum_range _ (t.eat ..),
    sum_eq_zero (s := range _) fun j u => by rw [gate, h.2.2 j (mem_range.1 u), zero, zero_mul], add_zero]
end KL.Tape
