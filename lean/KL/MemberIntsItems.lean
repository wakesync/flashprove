-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsItems.lean: tensors from a list, each 0 past its live entries. -/
import KL.MemberIntsKit
import KL.MemberLaid
namespace KL.Eval.Transformer
open Finset Allow.DenseEq
open Ints (Layer word)
open Spec (Tensors placed unplaced prime)
open Conditions (Everywhere IsSingle)
/-- Key, room, sign and bits. -/
abbrev Slot := String × List ℕ × Bool × ℕ
def Slot.Has (s : Slot) (y : ℤ) : Prop := if s.2.2.1 then IsSigned s.2.2.2 y else IsUnsigned s.2.2.2 y
structure Item where
  (slot : Slot) (live : List ℕ) (f : List ℕ → ℤ)
def Item.val (q : Item) (l : List ℕ) : ℤ := if List.Forall₂ (· < ·) l q.live then q.f l else 0
def Item.Ok (q : Item) : Prop := List.Forall₂ (· ≤ ·) q.live q.slot.2.1 ∧ Everywhere q.live (q.slot.Has <| q.f ·)
def table (l : List Item) : Layer := fun k => (l.find? (·.slot.1 = k)).elim 0 (·.val)
def Holds (l : List Item) (x : Layer) : Prop := ∀ q ∈ l, x q.slot.1 = q.val
variable {l : List Item} {q : Item} {x : Layer}
theorem Slot.zero (s : Slot) : s.Has 0 := by unfold Has IsSigned IsUnsigned; split <;> simp
theorem Item.Ok.has (h : q.Ok) (u) : q.slot.Has (q.val u) := by unfold val; split; exacts [h.2 _ ‹_›, q.slot.zero]
theorem Item.Ok.inside (h : q.Ok) {u} (z : q.val u ≠ 0) : List.Forall₂ (· < ·) u q.slot.2.1 := by
  have a : List.Forall₂ (· < ·) u q.live := by by_contra c; exact z (if_neg c)
  exact List.forall₂_iff_get.2 ⟨a.length_eq.trans h.1.length_eq, fun j y v => (a.get y (a.length_eq ▸ y)).trans_le (h.1.get _ v)⟩
theorem holds_table (n : (l.map (·.slot.1)).Nodup) : Holds l (table l) := fun q m => by
  unfold table; cases f : l.find? (·.slot.1 = q.slot.1); · simpa using List.find?_eq_none.1 f q m
  rw [List.inj_on_of_nodup_map n (List.mem_of_find?_eq_some f) m (by simpa using List.find?_some f)]; rfl
theorem table_cases (l k) : table l k = 0 ∨ ∃ q ∈ l, q.slot.1 = k ∧ table l k = q.val := by
  unfold table; cases f : l.find? (·.slot.1 = k); exacts [.inl rfl, .inr ⟨_, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, rfl⟩]
theorem Holds.has (h : Holds l x) (ok : ∀ q ∈ l, q.Ok) {s} (m : s ∈ l.map (·.slot)) (u) : s.Has (x s.1 u) := by obtain ⟨q, n, rfl⟩ := List.mem_map.1 m; exact h q n ▸ (ok q n).has u
theorem holds_append {a b} : Holds (a ++ b) x ↔ Holds a x ∧ Holds b x := List.forall_mem_append
theorem Slot.Has.small {s : Slot} {y} (h : s.Has y) (b : s.2.2.2 ≤ 100) : 2 * |y| < prime := by
  have p : (2 : ℤ) ^ s.2.2.2 ≤ 2 ^ 100 ∧ (2 : ℤ) ^ (s.2.2.2 - 1) ≤ 2 ^ 100 := ⟨pow_le_pow_right₀ one_le_two b, pow_le_pow_right₀ one_le_two (by omega)⟩
  unfold Has IsSigned IsUnsigned at h; rw [Spec.prime_val, abs_eq_max_neg]; split at h <;> omega
/-! ## Words, switches and masks -/
def lone (key : String) (room b : ℕ) (y : ℤ) : Item := ⟨(key, [room], false, b), [1], fun _ => y⟩
def run (key : String) (room n : ℕ) : Item := ⟨(key, [room], false, 1), [n], 1⟩
def single (s : String × ℕ × ℤ) : List Item := lone ("words/" ++ s.1) 8 s.2.1 s.2.2 :: if s.2.1 ≤ 48 then [lone ("ints/" ++ s.1) 1 s.2.1 s.2.2] else
  [lone ("ints/" ++ (s.1 ++ "/low")) 1 48 (s.2.2 % 2 ^ 48), lone ("ints/" ++ (s.1 ++ "/high")) 1 s.2.1 (s.2.2 / 2 ^ 48)]
theorem lone_ok {key room b y} (h : IsUnsigned b y) : (lone key (room + 1) b y).Ok := ⟨by simp [lone], fun _ _ => h⟩
theorem run_ok {key room n} (h : n ≤ room) : (run key room n).Ok := ⟨by simpa [run], fun _ _ => by simp [run, Slot.Has, IsUnsigned]⟩
theorem lone_val {key room b y} : (lone key room b y).val [0] = y := by simp [Item.val, lone]
theorem run_val {key room n} : (run key room n).val = Allow.ClassFormat.leading n := funext fun u => by
  rcases u with _ | ⟨a, _ | _⟩ <;> simp [Item.val, run, Allow.ClassFormat.leading]
theorem bit_ok {p : Prop} [Decidable p] : IsUnsigned 1 (if p then 1 else 0) := by unfold IsUnsigned; split <;> simp
theorem single_ok {s} (h : IsUnsigned s.2.1 s.2.2) : ∀ q ∈ single s, q.Ok := by
  unfold single; split <;> simp only [List.forall_mem_cons] <;> refine ⟨lone_ok h, lone_ok ?_, ?_⟩
  exacts [h, nofun, by unfold IsUnsigned; omega, ⟨lone_ok (by unfold IsUnsigned at *; omega), nofun⟩]
theorem single_is {s} (k : Holds (single s) x) (h : IsUnsigned s.2.1 s.2.2) : IsSingle x s.1 s.2.1 ∧ x ("words/" ++ s.1) [0] = s.2.2 ∧ word x ("words/" ++ s.1) = s.2.2 := by
  have a : x ("words/" ++ s.1) = _ := k _ (.head _); have b := (congrFun a [0]).trans lone_val
  suffices IsSingle x s.1 s.2.1 from ⟨this, b, (single_word this).trans b⟩
  refine ⟨b ▸ h, fun j m => by rw [a]; exact if_neg (by simp [lone] at m ⊢; omega), ?_⟩
  unfold single at k; rw [b]; split <;> simp only [*, if_true, if_false] at k
  exacts [(congrFun (k _ (.tail _ (.head _))) _).trans lone_val, ⟨(congrFun (k _ (.tail _ (.head _))) _).trans lone_val, (congrFun (k _ (.tail _ (.tail _ (.head _)))) _).trans lone_val⟩]
/-! ## Groups in parts -/
def moved (P G : ℕ) (k : String) (u : List ℕ) : List ℕ := match spots.lookup k with | some (j, 255) => u.modify j (unplaced P G) | _ => u
def Slot.roomy (s : Slot) : Bool := s.2.2.2 ≤ 100 ∧ Menu.ownerOf s.1 = .ints ∧ (spots.lookup s.1).all fun p => s.2.1[p.1]? = some (p.2 + 1)
theorem get_lt {u v : List ℕ} (h : List.Forall₂ (· < ·) u v) {j n} (k : v[j]? = some n) : u.getD j 0 < n := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 k; have b := h.length_eq ▸ a; simpa [b] using h.get b a
variable (ok : ∀ q ∈ l, q.Ok ∧ q.slot.roomy) {P G : ℕ} (le : P ≤ 4 ∧ G ≤ 64)
include ok le
theorem moved_inside {k u} (z : table l k (moved P G k u) ≠ 0) : ∃ q ∈ l, q.slot.1 = k ∧ List.Forall₂ (· < ·) u q.slot.2.1 := by
  obtain e | ⟨q, m, rfl, e⟩ := table_cases l k <;> rw [e] at z; · exact absurd rfl z
  refine ⟨q, m, rfl, ?_⟩; have a := (ok q m).1.inside z; have r := (of_decide_eq_true (ok q m).2).2.2
  unfold moved at a; split at a; swap; · exact a
  rename_i j e; rw [e] at r; replace r : q.slot.2.1[j]? = some 256 := by simpa using r
  have n : u.length = q.slot.2.1.length := by simpa using a.length_eq
  refine List.forall₂_iff_get.2 ⟨n, fun i y v => ?_⟩
  have := a.get (by simpa using y) v; simp only [List.get_eq_getElem, List.getElem_modify] at this ⊢
  split at this; swap; · exact this
  subst i; rw [(List.getElem?_eq_some_iff.1 r).2] at this ⊢; unfold unplaced at this; split at this <;> omega
theorem seen_table [Menu.Depth] {D} {w : Tensors} {i} (h : ∀ k, Menu.ownerOf k = .ints → w i k = fun u => table l k (moved P G k u))
    (a : Conditions.live (w i "mask/dense*") 4 = P ∧ Conditions.live (w i "mask/dense_groups*") 64 = G) {k} (o : Menu.ownerOf k = .ints) (n : k ≠ "mask/dense*") : (K D).seen w i k = table l k := by
  cases e : spots.lookup k; · rw [plain D w i k ⟨e, n⟩, h k o]; simp only [moved, e]
  rename_i p; obtain ⟨j, t⟩ := p; funext u
  by_cases c : u.getD j 0 ≤ t
  · rw [seen_spot D w i k j t e n u c, h k o, parts_is, groups_is, a.1, a.2]; dsimp only; congr 1; unfold moved; rw [e]
    by_cases z : t = 255; swap; · rw [if_neg z, List.modify_id]; split <;> simp_all
    subst z; refine List.ext_getElem (by simp) fun y _ v => ?_
    simp only [if_true, List.getElem_modify]; split; swap; · rfl
    subst y; exact (Spec.placed_ok P (by omega) G (by omega) _ (by simp [v] at c; omega)).2.1.1
  · rw [seen_past D w i k j t e n u c]; obtain z | ⟨q, m, rfl, z⟩ := table_cases l k <;> rw [z]; · rfl
    by_contra y; have r := (of_decide_eq_true (ok q m).2).2.2; rw [e] at r
    have := get_lt ((ok q m).1.inside (Ne.symm y)) (j := j) (n := t + 1) (by simpa using r); omega
end KL.Eval.Transformer
