-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The forms of a coded table fix its planes. -/
import Direct.CopiesClean
import Direct.Fingerprint
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {t : Table.V} {x x' y : ℕ → F} {Ω : Hashes} (P : t.Plain)
local notation "c" => cardCount
theorem coded_rows (h : t.coded ≠ []) : (Table.asHashed.V t).rows = roundUp (t.slots * t.coded.length) 4 := by
  delta Table.asHashed.V Table.words.V; simp [h, Table.rows.V]
theorem code_eq {u : Printed.V} (row) : u.code x row = formsAt u.forms u.toTable.slots u.toTable.width x row := by
  unfold Printed.V.code formsAt; simp only [List.isEmpty_iff]; split; · rfl
  simp only [formRow, mul_assoc, ← mul_sum, pick_digits]; rfl
section
variable {q : QueryState.V} {k : Copy.V} {tables : List Placed.V} {g stage : ℕ} {f : Fingerprint.V}
theorem forms_copy {u : Printed.V} (of : k.Of tables g stage) (e : u.queried = k.queried.map fun d => (d, q.picksOf d)) : u.forms = k.forms := by
  have := List.ne_nil_of_mem (Of.head of); unfold Printed.V.forms Copy.V.forms; rw [e]; cases u : k.queried <;> simp_all
/-- What will be shown of these tables. -/
def toShow (q : QueryState.V) (l : List (Table.V × List Queried.V)) : Tabs F → Tabs F := Fingerprint.V.shown
  ⟨l.map fun x => ⟨x.1, 0, x.2.map fun d => (d, q.picksOf d)⟩, ⟨default, default, default, default, default⟩, default, default, default, default, default⟩
theorem toShow_eq {l θ} (h : f.Of q l) : toShow q l θ = f.shown θ := funext fun id => by
  have := congrArg (List.map fun x => Printed.V.mk x.1 0 x.2) h
  simp only [List.map_map, Function.comp_def] at this
  simp only [toShow, Fingerprint.V.shown, ← this, List.find?_map]
  exact (Option.elim_map ..).trans rfl
end
theorem of_at {v card j1 a j2 row lane} (lt : row < (Table.asHashed.V t).rows) : (Table.asHashed.V t).of v [card, j1, a, (Table.asHashed.V t).rows * j2 + row, lane] =
    formsAt t.coded t.slots t.width (v [card, j1, a, Table.rows.V t * j2 + ·, lane]) row := coding_at lt fun e => (hashed_rows e).symm
theorem forms_past (h : t.coded ≠ []) {row} (le : (Table.asHashed.V t).rows ≤ row) : formsAt t.coded t.slots t.width x row = 0 :=
  (if_neg h).trans (if_neg ((le_roundUp four_pos).trans (coded_rows h ▸ le)).not_gt)
theorem forms_congr {forms slots width row} (h : forms ≠ []) (e : ∀ r < slots * width, x r = y r) : formsAt forms slots width x row = formsAt forms slots width y row := by
  simp only [formsAt, if_neg h]
  exact ite_congr rfl (fun u => sum_congr rfl fun p m => congrArg _ (e _ (digits_lt ((Nat.div_lt_iff_lt_mul (List.length_pos_iff.2 h)).2 u) (mem_range.1 m)))) fun _ => rfl
include P
theorem kept (h : (∀ row < Table.rows.V t, Bit (x row)) ∧ Obeys t.rules t.slots t.width 0 (Table.rows.V t) x) {i} (hi : i < t.slots) :
    (∀ p < t.width, Bit (x (t.width * i + p))) ∧ ∀ rule ∈ t.rules, ruleAt rule t.width (fun p => x (t.width * i + p)) = 0 :=
  ⟨fun _ hp => h.1 _ (row_lt (le_roundUp P.align) hi hp), h.2.rules i hi⟩
theorem forms_bit (h : (∀ row < Table.rows.V t, Bit (x row)) ∧ Obeys t.rules t.slots t.width t.zeros (Table.rows.V t) x) :
    ∀ row < Table.rows.V t, Bit (formsAt t.coded t.slots t.width x row) := fun row lt => by
  unfold formsAt; split_ifs with a b; · exact h.1 _ lt
  swap; · exact .inl rfl
  obtain ⟨-, -, z, D⟩ := P.coded a; have n := List.length_pos_iff.2 a
  exact (D _ (kept P (z ▸ h) ((Nat.div_lt_iff_lt_mul n).2 b))).1 _ (by rw [getElem!_pos t.coded _ (Nat.mod_lt _ n)]; exact List.getElem_mem _)
theorem gives_one (a : t.coded ≠ []) (room : (Table.asHashed.V t).rows ≤ Table.rows.V t) (h : t.Gives y x) (h' : t.Gives y x') :
    ∀ row < Table.rows.V t, x row = x' row := fun row lt => by
  refine (le_or_gt (t.slots * t.width) row).elim (fun e => (h.1.2.1 _ lt e).trans (h'.1.2.1 _ lt e).symm) fun e => ?_
  have w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt e); have i := (Nat.div_lt_iff_lt_mul w).2 e
  refine Nat.div_add_mod row t.width ▸ ((P.coded a).2.2.2 _ (kept P h.1 i)).2 _ (kept P h'.1 i) (fun f m => ?_) _ (Nat.mod_lt _ w)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
  have r := (digits_lt i hk).trans_le (((le_roundUp four_pos).trans_eq (coded_rows a).symm).trans room)
  simpa only [formsAt, a, digits_lt i hk, two_digits hk, if_true, if_false, getElem!_pos t.coded k hk] using (h.2 _ r).trans (h'.2 _ r).symm
/-- A clean column with the forms under the root is the reference's. -/
theorem under_at (room : (Table.asHashed.V t).rows ≤ Table.rows.V t) {card j1 a j2 lane} (h0 : card < c) (h1 : j1 < t.J1) (h2 : a < t.A) (h3 : j2 < t.J2)
    (h5 : lane < 32) (clean : t.coded ≠ [] → (∀ row < Table.rows.V t, Bit (x row)) ∧ Obeys t.rules t.slots t.width 0 (Table.rows.V t) x)
    (h : ∀ row < Table.rows.V t, formsAt t.coded t.slots t.width x row = Ω.column (Table.asHashed.V t) card j1 a j2 lane row) :
    ∀ row < Table.rows.V t, x row = t.under Ω [card, j1, a, Table.rows.V t * j2 + row, lane] := fun row lt => by
  unfold Table.V.under; split_ifs with e
  · simpa only [formsAt, e, Hashes.column, hashed_rows e, lt, if_true] using h row lt
  have some : ∃ z, t.Gives _ z ∧ _ := ⟨x, ⟨clean e, h⟩, Nat.zero_lt_of_lt lt⟩
  refine .trans ?_ (clip_inside (shape := [_, _, _, _, 32]) (.cons h0 <| .cons h1 <| .cons h2 <| .cons (digits_lt h3 lt) <| .cons h5 .nil)).symm
  show _ = (fun y r => if h : ∃ x, t.Gives y x ∧ 0 < Table.rows.V t then h.choose r else 0)
    (Ω.column _ card j1 a ((Table.rows.V t * j2 + row) / _) lane) ((Table.rows.V t * j2 + row) % _)
  rw [(two_digits lt).1, (two_digits lt).2]; refine .trans ?_ (dif_pos some).symm
  exact gives_one P e room ⟨clean e, h⟩ some.choose_spec.1 row lt
omit P in
theorem under_clip : clip (t.slab.shape c) (t.under Ω) = t.under Ω := by
  unfold Table.V.under; split_ifs with e; swap; · exact clip_clip ..
  rw [Hashes.bits, hashed_rows e]; exact clip_clip ..
end Readable.Direct
