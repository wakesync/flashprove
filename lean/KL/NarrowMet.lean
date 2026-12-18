-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowMet.lean: lines that are met over the integers have advice. -/
import KL.NarrowNeat
namespace KL.Narrow
open Spec
variable (levers : Tools) (w : Tensors)
def Shut (g : Gate) : Prop := ∃ b ∈ g, b.val w = 0
/-- The lever's rules hold under any gate. -/
def Obeyed (name : String) (p : Place) (s : List ℤ) : Prop := levers.fine name p s → ∀ L ∈ levers.all.find? (·.name = name), ∀ k gate W, Spec.Based (L.data k p s) W → W.weights = w → (L.rules k p s gate).Hold W
def Lever.Gated (L : Lever) : Prop := ∀ k p s gate W, (∀ e, gate.val W e = 0) → (L.rules k p s gate).Hold W
/-- All but the ranges of words. -/
def Line.Met : Line → Prop
  | .word .. => True | .off g => Shut w g | .one g picks => let n := (picks.map (w 0 · [0])).sum; On w g ∧ n = 1 ∨ Shut w g ∧ n = 0
  | .same g a b => Shut w g ∨ a.val w = b.val w | .most g high a => Shut w g ∨ On w g ∧ 0 ≤ a.val w ∧ a.val w ≤ high | .lever name p g s => Shut w g ∨ Obeyed levers w name p s
def Ranged (l : List Line) : Prop := ∀ name (a b : ℕ), .word name a b ∈ l → a ≤ w 0 name [0] ∧ w 0 name [0] ≤ b
variable {levers w} {W : World} {g : Gate}
theorem Word.val_at {x : Word} (ok : x.ok) (e) : x.ex.val W e = x.val W.weights := by
  obtain ⟨f, k⟩ := of_decide_eq_true ok
  exact (x.ex.val_free (e' := 0) (by simp [f])).trans (x.ex.val_congr _ fun ⟨_, _, _⟩ m => by obtain ⟨⟩ := k _ m; rfl).symm
theorem product_at {l : List Word} (ok : ∀ x ∈ l, x.ok) (e) : (product l).val W e = (l.map (·.val W.weights)).prod := by
  induction l with | nil => rfl | cons x l ih => exact congrArg₂ _ (Word.val_at (ok _ (.head _)) e) (ih fun y m => ok y (.tail _ m))
theorem On.one (on : On W.weights g) (ok : ∀ x ∈ g, x.ok) (e) : (product g).val W e = 1 := (product_at ok e).trans (List.prod_eq_one (List.forall_mem_map.2 on))
theorem Shut.zero (h : Shut W.weights g) (ok : ∀ x ∈ g, x.ok) (e) : (product g).val W e = 0 := let ⟨_, m, z⟩ := h; (product_at ok e).trans (List.prod_eq_zero (z ▸ List.mem_map_of_mem m))
theorem Size.val_at {a : Size} (ok : ∀ x ∈ a.words, x.ok) (e) : a.ex.val W e = a.val W.weights := congrArg _ (product_at ok e)
theorem of_tagged {q} : ∀ {l k n}, q ∈ tagged l k n → q.1 ∈ l
  | _ :: _, _, _, m => by unfold tagged at m; split_ifs at m <;> obtain rfl | m := List.mem_cons.1 m <;> first | exact .head _ | exact .tail _ (of_tagged m)
theorem hold_zero {a : Ex} (h : ∀ e, a.val W e = 0) : Rules.Hold { zero := [a] } W := fun e _ => ⟨List.forall_mem_singleton.2 (h e ▸ dvd_zero _), nofun, nofun⟩
/-- **The advice of the lines.** -/
theorem met_fills {l} (gated : ∀ L ∈ levers.all, L.Gated) (ok : ∀ x ∈ l, x.ok ∧ x.found levers) (one : (more levers.all l).keys.Nodup) (met : ∀ x ∈ l, x.Met levers w) (ranged : Ranged w l) :
    Fills (Keyed (more levers.all l).keys) fun W => Spec.Based (more levers.all l).data W → W.weights = w → (more levers.all l).rules.Hold W := by
  have e : (more levers.all l).keys = (tagged l 0 0).flatMap fun q => if q.1 matches .most .. then [limbs q.2] else [] := by
    simp only [more]; induction tagged l 0 0 with | nil => rfl | cons q t ih => rw [List.filterMap_cons, List.flatMap_cons, ← ih]; obtain ⟨x, k⟩ := q; cases x <;> rfl
  rw [e] at one ⊢
  refine (Fills.list (i := 0) (Q := fun q W => Spec.Based (more levers.all l).data W → W.weights = w → (q.1.rules levers.all q.2).Hold W) (fun ⟨x, k⟩ t => ?_) one).mono (fun _ h => h.2) fun W h D u => .all (List.forall_mem_map.2 fun q m => h q m D u)
  have m : x ∈ l := of_tagged t; have o := ok x m; have h := met x m
  cases x <;> simp only [Line.ok, decide_eq_true_eq, List.all_eq_true, List.forall_mem_append] at o
  case most g high a =>
    have big : (high : ℤ) < 128 ^ ((high.size + 6) / 7) := by exact_mod_cast (Nat.lt_size_self _).trans_le (by rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (fill_room (limbs k) _ _ (fun _ => (g.map (·.val w)).prod * (high - a.val w)) (fun _ _ _ => rfl) fun _ _ => ?_).imp fun W p _ u => p _ fun x _ => ?_
    · obtain ⟨_, m, z⟩ | ⟨on, a⟩ := h
      · rw [List.prod_eq_zero (z ▸ List.mem_map_of_mem m), zero_mul]; exact ⟨le_rfl, by positivity⟩
      · rw [List.prod_eq_one (List.forall_mem_map.2 on), one_mul]; exact ⟨by omega, lt_of_le_of_lt (by omega) big⟩
    · subst u; simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, product_at o.1.1.1, Size.val_at o.1.1.2]; exact sub_zero _
  all_goals refine .none fun W D u => ?_; subst u
  · exact fun e he => ⟨nofun, nofun, List.forall_mem_singleton.2 (by simpa [Narrow.ranged, World.weights, Nat.le_zero.1 (he ⟨0, 90⟩)] using ranged _ _ _ m)⟩
  · exact hold_zero (Shut.zero h o.1)
  · refine hold_zero fun e => ?_; rw [Ex.val_sub, Ex.val_total, List.map_map, sub_eq_zero]
    obtain h | h := h; exacts [(h.1.one o.1 e).trans h.2.symm, (h.1.zero o.1 e).trans h.2.symm]
  · refine hold_zero fun e => ?_; rw [Ex.val_mul, Ex.val_sub, Size.val_at o.1.1.2, Size.val_at o.1.2]
    obtain h | h := h; exacts [by rw [h.zero o.1.1.1, zero_mul], by rw [h, sub_self, mul_zero]]
  obtain ⟨L, a⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true o.2).1; simp only [Line.rules, Line.by, a, Option.elim]
  exact h.elim (fun z => gated L (List.mem_of_find?_eq_some a) _ _ _ _ _ (z.zero o.1)) fun z => z (of_decide_eq_true o.2).2 L a _ _ W (D.mono fun q u => List.mem_flatMap.2 ⟨_, t, by simpa [Line.by, a] using u⟩) rfl
theorem More.passes {X : More} (held : X.held) (small : ∀ i k l, 2 * |w i k l| < prime) (h : Fills (Keyed X.keys) fun W => Spec.Based X.data W → W.weights = w → X.rules.Hold W) : X.rules.Passes X.data w := by
  have held := of_decide_eq_true held
  obtain ⟨V, D, k⟩ := Bridge.based_in (W := ofWeights w) (fun _ _ => small ..) held.1 held.2
  obtain ⟨f, h⟩ := h.world fun q m z => nomatch (held.2 q m).1.symm.trans z.1
  obtain ⟨b, q, same, -⟩ := h V D
  have u : (f V).weights = w := funext₂ fun i x => (same ⟨.weight, i, x⟩ (nomatch ·.1)).trans (k _ nofun)
  exact ⟨_, b, u, q b u⟩
end KL.Narrow
