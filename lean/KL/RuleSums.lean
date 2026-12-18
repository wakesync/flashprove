-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RuleSums.lean: all that a pass of the client's rule on a group asks of the scores. -/
import KL.Reading
namespace KL.Reading
theorem fresh_same : ∀ {l seen}, (∀ x ∈ fresh l seen, 0 < Row.a x) → fresh l seen = l ∧ let seeds := (l.filter (·.kind ≠ 0)).map (·.r.seed); seeds.Nodup ∧ ∀ s ∈ seeds, s ∉ seen
  | [], _, _ => ⟨rfl, .nil, nofun⟩
  | x :: l, seen, h => by
    unfold fresh at h ⊢; split at h <;> rename_i k <;> obtain ⟨a, b⟩ := List.forall_mem_cons.1 h <;> obtain ⟨e, n, m⟩ := fresh_same b
    · rw [if_pos k, e, List.filter_cons_of_neg (by simp; omega)]; exact ⟨rfl, n, m⟩
    have new : x.r.seed ∉ seen := fun y => by simp [y] at a
    rw [if_neg k, e, if_neg new, List.filter_cons_of_pos (by simp; omega)]
    exact ⟨rfl, List.nodup_cons.2 ⟨fun y => m _ y (.head _), n⟩, List.forall_mem_cons.2 ⟨new, fun s y z => m s y (.tail _ z)⟩⟩
def capped (x : Row) : ℕ := let d := x.n + min x.n 128; min ((price x.n x.a * 4096 + d - 1) / d) (32 * 4096)
def Read (P : List Row) : Prop := let words := sum P (·.n)
  (64 * P.length ≤ words ∧ words ≤ 1024 * P.length) ∧ 4 * sum P (fun x => price x.n x.a) ≤ 31 * (words + 128 * P.length) ∧ openWords P ≤ min (words / 20) (1024 + words / 250) ∧
  5 * P.countP (·.far > 0) ≤ 4 * P.length ∧ opened P ≤ 1 + P.length / 100 ∧ sum P capped ≤ 31 * 1024 * P.length
theorem three (l : List Row) (p q r : Row → Bool) (one : ∀ x, (p x).toNat + (q x).toNat + (r x).toNat = 1) :
    opened l = opened (l.filter p) + opened (l.filter q) + opened (l.filter r) ∧ l.length = (l.filter p).length + (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => have := one x; revert this; simp only [opened, List.filter_cons] at *; cases p x <;> cases q x <;> cases r x <;> simp [List.countP_cons] <;> omega
theorem group_asks {rs salt alarm} (h : (group rs salt alarm).2) : let rows := rowsOf rs; let P k := rows.filter fun x => x.kind = k ∧ x.number ∈ picks rows salt
    (∀ x ∈ rows, 0 < x.a) ∧ ((rows.filter (·.kind ≠ 0)).map (·.r.seed)).Nodup ∧ 20 * openWords rows ≤ sum rows (·.n) ∧ opened rows ≤ 3 + 64 * rows.length / 1000 ∧ doubtful rows = false ∧
    (∃ k ∈ [0, 1], 30 ≤ (P k).length) ∧ ∀ k ∈ [0, 1], 30 ≤ (P k).length → Read (P k) := by
  intro rows P; obtain ⟨-, pos, few, some⟩ := group_passes h; obtain ⟨same, seeds, -⟩ := fresh_same fun x m => (pos x m).1
  rw [same] at pos few some
  unfold group at h; dsimp only at h; split at h <;> try cases h
  rename_i e _; have l := pooled_line e
  unfold pooled at e; dsimp only at e; rw [same] at e l; rw [if_neg (by rw [l]; nofun), if_neg (not_not.2 l)] at e
  have e : ¬ (line rows salt).2.2.any (fun k => k.read ∧ k.opened > 1 + k.n / 100) := fun y => by rw [if_pos (.inr y)] at e; cases e
  change (line rows salt).1 = _ at l; unfold line at l e; dsimp only at l e
  rw [show rows.filter (·.a > 0) = rows from List.filter_eq_self.2 fun x m => decide_eq_true (pos x m).1] at l e
  split_ifs at l with a b c
  simp only [decide_eq_true_eq, not_or, List.any_map, List.all_map, List.any_eq_true, List.all_eq_true, Function.comp, not_exists, not_and] at b c e
  have read k (m : k ∈ [0, 1]) (n : 30 ≤ (P k).length) : Read (P k) := by
    have u : ¬(sums (P k)).above := b.1 k m; have v : (sums (P k)).good := (c.1 k m).resolve_left (not_lt.2 n); have w : (sums (P k)).read → ¬ opened (P k) > 1 + (P k).length / 100 := e k m
    generalize P k = Q at *; unfold Read
    simp only [sums, fewOpen, Bool.and_eq_true, decide_eq_true_eq, not_and, not_or, Bool.not_eq_true', decide_eq_false_iff_not] at u v w
    have := u v.1.1.1; have := w v.1.1.1; refine ⟨by omega, by omega, by omega, by omega, by omega, v.2⟩
  refine ⟨fun x m => (pos x m).1, seeds, few, ?_, Bool.eq_false_iff.2 b.2.2.2.1, some.imp fun _ k => ⟨k.1, k.2.1⟩, read⟩
  let f (k) (x : Row) : Bool := (sums (P k)).read && decide (x.kind = k ∧ x.number ∈ picks rows salt)
  have part k (m : k ∈ [0, 1]) : opened (rows.filter (f k)) ≤ 1 + (rows.filter (f k)).length / 100 := by
    unfold f; cases y : (sums (P k)).read; · simp [opened]
    exact not_lt.1 (e k m y)
  have t := three rows (f 0) (f 1) (fun x => x.number ∉ picks rows salt ∨ !(([0, 1].map fun k => sums (P k))[x.kind]?.any (·.read))) fun x => by
    unfold f; generalize P = P; by_cases y : x.number ∈ picks rows salt <;> rcases x.kind with _ | _ | _ <;> simp [y] <;> cases (sums _).read <;> rfl
  have := part 0 (.head _); have := part 1 (.tail _ (.head _)); have r := b.2.1; dsimp only [P] at t; omega
theorem exact_zero {r : Request} (far : r.unlisted) (h : (reply r).1 = "exact") : (r.score.getD (0, 0, 0)).1 = 0 := by
  have no (n) : noBars n ≠ "exact" := fun z => by
    unfold noBars at z; dsimp only at z; generalize (ite (n < 1000) _ _ : String) = s at z; replace z := congrArg (·.toList.head?) z; simp [toString, String.toList_append] at z
  unfold reply at h; dsimp only at h; by_cases y : (row r 0).exact; swap; · rw [if_neg y, if_pos far] at h; exact absurd h (no _)
  exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 y).2
/-- The lot of a line. -/
def lotOf (salt : String) (number : ℕ) : List ℕ := let name := toString number; (Quick.Run.L (Hash.blake false s!"pick\n{salt}\nrequest-{"".pushn '0' (8 - name.length)}{name}\t".toUTF8)).map (·.toNat)
theorem mem_picks {all salt i} : i ∈ picks all salt ↔ ∃ x ∈ all, x.number = i ∧ x.kind ≠ 2 ∧ ∀ y ∈ all, y.kind ≠ 2 → y.r.prompt = x.r.prompt → lotOf salt x.number ≤ lotOf salt y.number := by
  show i ∈ (let lots := (all.filter (·.kind ≠ 2)).map fun x => (x, lotOf salt x.number); (lots.filter fun (x, k) => lots.all fun (y, l) => y.r.prompt ≠ x.r.prompt ∨ k ≤ l).map (·.1.number)) ↔ _
  generalize lotOf salt = lot
  simp only [List.filter_map, List.map_map, List.mem_map, List.mem_filter, List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq, ← imp_iff_not_or, and_imp]; tauto
variable {α : Type} {l : List α} {f : α → Row} {lost : α → ℤ}
/-- The true loss is within the score and the clip. -/
def Row.Bounds (x : Row) (lost : ℤ) : Prop := (0 < x.a ∧ x.a ≤ 6 ∧ 0 < x.n) ∧ lost ≤ 2816 * x.n ∧ (x.a ≠ 6 → lost ≤ 4 * price x.n x.a)
theorem Row.Bounds.near {x : Row} {v} (b : x.Bounds v) : (x.a ≠ 6 → v ≤ 64 * (x.n + 128)) ∧ (x.a = 6 → v ≤ 4 * price x.n x.a + 2688 * x.n) ∧ 1024 * min ((v : ℚ) / (x.n + min x.n 128 : ℕ)) 128 ≤ capped x := by
  obtain ⟨⟨p, q, n⟩, u, w⟩ := b; unfold capped; dsimp only; generalize hd : x.n + min x.n 128 = d
  have d0 : 0 < d := by omega
  refine ⟨fun y => ?_, fun y => by rw [y]; unfold price; omega, ?_⟩
  · replace w := w y; unfold price at w; generalize x.a = a at *; interval_cases a <;> omega
  rw [Nat.cast_min, le_min_iff]; refine ⟨?_, by have := min_le_right ((v : ℚ) / d) 128; push_cast; linarith⟩
  have c : price x.n x.a * 4096 ≤ (price x.n x.a * 4096 + d - 1) / d * d := by have := Nat.div_add_mod' (price x.n x.a * 4096 + d - 1) d; have := Nat.mod_lt (price x.n x.a * 4096 + d - 1) d0; omega
  generalize (_ + d - 1) / d = k at c; have d1 : (0 : ℚ) < d := by exact_mod_cast d0
  by_cases y : x.a = 6
  · have : 131072 ≤ k := Nat.le_of_mul_le_mul_right (le_trans (by rw [y]; unfold price; omega) c) d0
    have : (131072 : ℚ) ≤ k := by exact_mod_cast this
    have := min_le_right ((v : ℚ) / d) 128; linarith
  · refine (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ d1]; have := w y; have : 1024 * v ≤ (k * d : ℕ) := by omega
    exact_mod_cast this
theorem summed (b : ∀ x ∈ l, (f x).Bounds (lost x)) : let rows := l.map f; let loose := l.filter fun x => 64 * ((f x).n + 128) < lost x
    (loose.length ≤ opened rows ∧ (loose.map (f · |>.n)).sum ≤ openWords rows) ∧ (l.map lost).sum ≤ 64 * (sum rows (·.n) + 128 * l.length) + 2752 * openWords rows ∧
    (l.map lost).sum ≤ 4 * sum rows (fun x => price x.n x.a) + 2688 * openWords rows ∧ 1024 * (l.map fun x => min ((lost x : ℚ) / ((f x).n + min (f x).n 128 : ℕ)) 128).sum ≤ sum rows capped := by
  induction l with
  | nil => simp [opened, openWords, sum]
  | cons x l ih =>
    obtain ⟨u, v⟩ := List.forall_mem_cons.1 b; obtain ⟨i, j, k, m⟩ := ih v; obtain ⟨p, q, r⟩ := u.near; obtain ⟨-, s, t⟩ := u
    refine ⟨?_, ?_, ?_, by simp only [sum, List.map_cons, List.sum_cons, Nat.cast_add] at *; linarith⟩ <;> clear m r ih <;>
      simp only [opened, openWords, sum, List.map_cons, List.filter_cons, List.countP_cons, decide_eq_true_eq] at * <;> split_ifs <;> (try simp only [List.map_cons, List.sum_cons, List.length_cons]) <;> omega
end KL.Reading
