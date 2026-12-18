-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindMade.lean: the leaves that a draw makes of check matrices, on words. -/
import KL.KindOk
namespace KL.Run
open Finset KL.Word HashCore.F128

theorem seat_spec (s : ℕ) : ∀ ns off i, let q := seat s ns off i; (q.2.2 = 0 ↔ s * ns.sum ≤ i) ∧ ∀ j < q.2.2, seat s ns off (i + j) = (q.1, q.2.1 + j, q.2.2 - j)
  | [], _, _ => by simp [seat]
  | n :: ns, off, i => by
    have ih := seat_spec s ns (off + n) (i - s * n)
    simp only [seat, List.sum_cons, mul_add] at ih ⊢
    split
    · rename_i h
      have n0 : 0 < n := Nat.pos_of_mul_pos_left (i.zero_le.trans_lt h)
      have := Nat.mod_lt i n0
      refine ⟨by dsimp only; omega, fun j hj => ?_⟩
      dsimp only at hj
      have e : i + j = n * (i / n) + (i % n + j) := by rw [← add_assoc, Nat.div_add_mod]
      have e1 : (i + j) / n = i / n := by rw [e, Nat.mul_add_div n0, Nat.div_eq_of_lt (a := i % n + j) (by omega), add_zero]
      have e2 : (i + j) % n = i % n + j := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos ((Nat.div_lt_iff_lt_mul n0).1 (e1 ▸ (Nat.div_lt_iff_lt_mul n0).2 h)), e1, e2, add_assoc, Nat.sub_add_eq]
    · exact ⟨by omega, fun j hj => by rw [if_neg (by omega), show i + j - s * n = i - s * n + j by omega, ih.2 j hj]⟩
theorem shelved_spec (s : ℕ) : ∀ (all : List (List ℕ)) first i, let q := shelved s all first i
    (q.2.2 = 0 ↔ s * (all.map List.sum).sum ≤ i) ∧ ∀ j < q.2.2, shelved s all first (i + j) = (q.1, q.2.1 + j, q.2.2 - j)
  | [], _, _ => by simp [shelved]
  | ns :: more, first, i => by
    have ih := shelved_spec s more (first + s) (i - s * ns.sum)
    have own := seat_spec s ns 0
    simp only [shelved, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    split
    · refine ⟨by have := (own i).1; dsimp only at this ⊢; omega, fun j hj => ?_⟩
      have a := (own i).2 j hj
      have b := (own (i + j)).1
      rw [a] at b; dsimp only at b hj
      rw [if_pos (by omega), a]
    · exact ⟨by omega, fun j hj => by rw [if_neg (by omega), show i + j - s * ns.sum = i - s * ns.sum + j by omega, ih.2 j hj]⟩
namespace Both
variable (b : Both)
theorem get_add {x dx n i : ℕ} (h : (shelved b.sides b.shelves 0 x).2.2 ≠ 0) (hi : i < most (shelved b.sides b.shelves 0 x).2.2 dx n) :
    b.get (x + dx * i) = (b.T (shelved b.sides b.shelves 0 x).1).get ((shelved b.sides b.shelves 0 x).2.1 + dx * i) := by
  have : dx * i < (shelved b.sides b.shelves 0 x).2.2 := by
    unfold most at hi
    split at hi
    · subst dx; omega
    · have := (Nat.le_div_iff_mul_le (x := i) (by omega)).1 (Nat.le_of_lt_succ (lt_min_iff.1 hi).2)
      rw [mul_comm]; omega
  simp only [get, (shelved_spec ..).2 _ this]
  rw [if_neg (by omega)]
theorem most_le (l dx n) : most l dx n ≤ n := by unfold most; split <;> omega
theorem dot_eq (dx e dz) : ∀ fuel x z n, b.dot dx e dz fuel x z n = sumFrom (fun i => b.get (x + dx * i) * e.getD (z + dz * i) 0) n 0 0
  | 0, _, _, _ => by rw [dot]; rfl
  | fuel + 1, x, z, n => by
    rw [dot]; split; · rw [dot]; rfl
    rename_i h
    simp only [dot_eq dx e dz fuel, dot_ok, sumFrom_zero]
    conv_rhs => rw [← Nat.add_sub_cancel' (most_le (shelved b.sides b.shelves 0 x).2.2 dx n), sum_range_add]
    simp only [mul_add, add_assoc]
    exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [b.get_add (not_or.1 h).2 (mem_range.1 hi)])
theorem lay_eq (dx) : ∀ fuel x n acc, b.lay dx fuel x n acc = pushAll (fun i => b.get (x + dx * i)) n 0 acc
  | 0, _, _, _ => by rw [lay]
  | fuel + 1, x, n, acc => by
    rw [lay]; split; · rw [lay]
    rename_i h
    rw [← Array.toList_inj]
    simp only [lay_eq dx fuel, lay_ok, pushAll_eq]
    conv_rhs => rw [← Nat.add_sub_cancel' (most_le (shelved b.sides b.shelves 0 x).2.2 dx n), List.range_add]
    simp only [List.map_append, List.map_map, Function.comp_def, zero_add, mul_add, add_assoc, List.append_assoc]
    rw [List.map_congr_left fun i hi => b.get_add (not_or.1 h).2 (List.mem_range.1 hi)]
def vec : Vec W := let fuel := b.sides * (b.shelves.map List.length).sum
  { Vec.of b.get with dot := fun x dx e z dz n => b.dot dx e dz fuel x z n, lay := fun x dx n => b.lay dx fuel x n
                      dot_ok := fun _ _ _ _ _ _ => b.dot_eq .., lay_ok := fun _ _ _ _ => b.lay_eq ..
                      dots := fun x dx ex e z dz ez n u => pushAll (fun j => b.dot ex e ez fuel (x + dx * j) (z + dz * j) n) u 0, dots_ok := fun _ _ _ _ _ _ _ _ _ _ => by simp only [b.dot_eq]; rfl }
end Both
/-- K with its fast product. -/
def MatKind.mat (k : MatKind) (z : ℕ → Side) (h : k.offsets = false ∧ ∀ s, (z s).Good k.shape) : Mat W where
  f i t := k.entry z i t
  size left := if left then k.rows else k.shape.sums
  times left w := if left then .of fun t => sumFrom (fun i => k.entry z i t * w.getD i 0) k.rows 0 0 else (k.times z w).vec
  ok left w i := by
    cases left; swap; rfl
    obtain ⟨h0, g⟩ := h
    have e : k.times z w = ⟨k.sides, k.shelves, fun s => tables k.slots (z s).A (z s).B (z s).C w⟩ := by
      simp only [MatKind.times, List.map_map]; exact congrArg _ (held_eq fun _ _ => rfl)
    show (k.times z w).get i = _
    simp only [e, Both.get, (shelved_spec ..).1, sumFrom_zero, MatKind.entry, MatKind.rows, MatKind.count, MatKind.K, h0, Bool.false_eq_true, if_false]
    split
    · exact (sum_eq_zero fun t _ => by rw [if_neg (by omega)]; simp).symm
    rw [sum_congr rfl fun t ht => by rw [if_pos ⟨by omega, mem_range.1 ht⟩]]
    obtain ⟨a1, a2, a3, a4⟩ := g (shelved k.sides k.shelves 0 i).1
    exact a4 ▸ tables_get le_rfl a1 a2 a3 ..

/-- Two at a time. -/
def inPairs {α β : Type} (f : α → β) : List α → List β
  | a :: b :: l => let x := Task.spawn (prio := .max) fun _ => f a; let y := f b; let x := x.get; x :: y :: inPairs f l
  | l => l.map f
theorem inPairs_eq {α β : Type} (f : α → β) : ∀ l, inPairs f l = l.map f
  | _ :: _ :: l => by rw [inPairs, inPairs_eq f l]; rfl
  | [] | [_] => rfl
variable [Big p128] (kinds : Kinds) (x : ℕ → Strings)
/-- One draw for each label, shape and number. -/
def Draws : Type := {l : List ((ℕ × Shape × ℕ) × Side) // ∀ q ∈ l, q.2 = q.1.2.1.matrix (x q.1.1) q.1.2.2}
def Kinds.draws (made : List (ℕ × ℕ × Made)) : Draws x :=
  ⟨inPairs (fun q => (q, q.2.1.matrix (x q.1) q.2.2)) (made.flatMap fun q => match q.2.2 with
    | .matrix kind .. => (kinds.find kind).elim [] fun k => (List.range k.shape.sides).map fun s => (q.2.1, k.shape.one, k.skip + s) | _ => []).dedup, by simp only [inPairs_eq, List.forall_mem_map]; simp⟩
variable {x}
def Draws.one (D : Draws x) (label : ℕ) (h : Shape) (j : ℕ) : {z // z = h.matrix (x label) j} := match e : D.1.find? (·.1 = (label, h.one, j)) with
  | some q => ⟨q.2, by rw [D.2 q (List.mem_of_find?_eq_some e), of_decide_eq_true (List.find?_some e :)]; rfl⟩
  | none => ⟨h.matrix (x label) j, rfl⟩
def Draws.stack (D : Draws x) (label : ℕ) (k : MatKind) : {a // held a (k.draw (x label)) = k.draw (x label)} :=
  ⟨((List.range k.shape.sides).map fun s => (D.one label k.shape (k.skip + s)).1).toArray, held_eq fun _ _ => (D.one ..).2⟩
omit [Big p128] in
theorem find_ok {kinds : Kinds} {kind k} (h : kinds.find kind = some k) : k.shape.ok ∧ ∀ ns ∈ k.shelves, ns.sum ≤ k.slots := of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
/-- **The leaf** Made.matrix kind shape B of this label. -/
def Kinds.rep (D : Draws x) (label kind : ℕ) (shape : List ℕ) (B : ℕ) : Rep W := match e : kinds.find kind with
  | none => .fn fun l => ofZ ((Made.matrix kind shape B).val (fun _ _ l => kinds.plane kind (x label) l) (fun _ => 0) l)
  | some k => let a := D.stack label k; let z := held a.1 (k.draw (x label))
    if shape.map (· + 1) = [k.rows, k.shape.sums] ∧ k.bound ≤ B then
      if h : k.offsets = false then .mat (k.mat z ⟨h, by simp only [z]; rw [a.2]; exact fun _ => matrix_good (find_ok e).1 ..⟩) else .tab shape (pushAll (fun t => (k.entry z 0 t : W)) k.shape.sums 0 #[])
    else .fn fun l => ofZ ((Made.matrix kind shape B).val (fun _ _ l => k.entry z (l.headD 0) (l.getD 1 0)) (fun _ => 0) l)
theorem Kinds.rep_val (D : Draws x) {label y} (hy : x label = bytesOf y) (kind shape B l) :
    Word.toZ ((kinds.rep D label kind shape B).val l) = (Made.matrix kind shape B).val (kinds.gen p128) y l := by
  have z0 : Word.toZ 0 = 0 := Nat.cast_zero
  unfold Kinds.rep
  split <;> rename_i e
  · simp only [Made.val, Kinds.gen, e, ← hy]; exact toZ_ofZ _
  rename_i k
  dsimp only
  generalize_proofs
  have hz := (D.stack label k).2
  generalize held (D.stack label k).1 (k.draw (x label)) = z at *
  simp only [Made.val, Kinds.gen, e, ← hy, ← hz]
  split
  swap; exact toZ_ofZ _
  rename_i h
  obtain ⟨h, hB⟩ := h
  obtain ⟨n, m, rfl⟩ := List.length_eq_two.1 (by simpa using congrArg List.length h : shape.length = 2)
  simp only [List.map, List.cons.injEq, and_true] at h
  have col (l : List ℕ) : sizes (p := p128) (fun l => k.entry z (l.headD 0) (l.getD 1 0)) (n + 1) l ≤ B := by
    refine le_trans ?_ ((column_le (find_ok e) y (l.getD 0 0)).trans hB)
    rw [← hy, ← hz, ← h.1]
    exact sum_le_sum fun i _ => Dist.natAbs_le _
  simp only [Made.shape, List.headD_cons, col, if_true, clip]
  by_cases g : In l [n, m]
  · obtain ⟨i, hi, t, ht, rfl⟩ := g.two
    rw [if_pos g]
    split
    · exact toZ_int _
    · obtain rfl : i = 0 := by simp_all [MatKind.rows]
      simp only [Rep.val, inB, flat, volume, List.map, List.prod_cons, List.prod_nil, zero_mul, mul_one, zero_add, add_zero, zero_le, ht, decide_true, Bool.and_self, if_true]
      rw [pushAll_get _ (by omega)]; exact toZ_int _
  · rw [if_neg g]
    split
    · simp only [Rep.val]
      split; swap; exact z0
      obtain ⟨i, t, rfl⟩ := List.length_eq_two.1 ‹_›
      refine (toZ_int _).trans ?_
      rw [MatKind.entry, if_neg fun c => g (In.pair (by simp at c; omega) (by simp at c; omega))]; simp
    · simp only [Rep.val]; rw [if_neg (mt inB_iff.1 g), z0]
end KL.Run
