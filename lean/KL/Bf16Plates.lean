-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Plates.lean: the exact function's plates and coded tables have one setting. -/
import KL.MixCells
import KL.Bf16Rules
namespace KL.Bf16
open Spec Lin
variable {b b' : ℕ → ℤ} {E : Entry} {S : ℚ} {s s' : Site} {L L' : World} {e : Env} {X X' : Dy}

theorem Entry.Loose.one (ok : E.ok) (n : E.shape ≠ .fraction) (h : E.Loose b S) (h' : E.Loose b' S) (m : E.cell.masked.val b' = E.cell.masked.val b) :
    (∀ f ∈ [E.cell.E1, E.cell.E2, E.cell.size, E.cell.rate, E.cell.highest, E.cell.masked, E.cell.F2], f.val b' = f.val b) ∧ (E.Strict b S → E.Strict b' S → Alike b b' 0 E.width) := by
  have v (P : ℕ → Prop) (h : ∀ k, P k → b' k = b k) {l : List Lin} (hl : ∀ f ∈ l, ∀ q ∈ f.ks, P q.1) : ∀ f ∈ l, f.val b' = f.val b :=
    fun f m => congrArg (f.c + List.sum ·) (List.map_congr_left fun q k => by rw [h _ (hl f m q k)])
  have c := h.laid.cell; have k (t : E.Strict b S) (t' : E.Strict b' S) := t.same ok t'
  unfold d cell at *
  cases s : E.shape <;> rw [s] at c k
  · exact ⟨by simp [Shape.reading], fun t t' => k t t' (fun k _ c => absurd c k.not_lt_zero) (.inl rfl)⟩
  · exact absurd s n
  · obtain ⟨x, y, z⟩ := h.stores s ok h'
    exact ⟨v (fun k => k = 0 ∨ 2 ≤ k ∧ k < 44) (fun k c => c.elim (· ▸ x) fun c => y k c.1 c.2) (by decide +kernel),
      fun t t' => k t t' (Alike.trans (n := 2) (fun k _ _ => by interval_cases k; exacts [x, z t t']) y) (val_plane 1 ▸ c.1 1 (by decide))⟩
  · obtain ⟨y, z⟩ := h.decays s ok h' m
    exact ⟨v (fun k => 1 ≤ k ∧ k < 46) (fun k c => y k c.1 c.2) (by decide +kernel), fun t t' => k t t' (Alike.trans (n := 1) (fun k _ _ => by interval_cases k; exact z t t') y) (val_plane 0 ▸ c.1 0 (by decide))⟩
  · obtain ⟨y, z⟩ := h.gates s ok h'
    refine ⟨v (fun k => 2 ≤ k ∧ k < 98) (fun k c => y k c.1 c.2) (by decide +kernel), fun t t' => k t t' ((z t t').trans y) ?_⟩
    obtain ⟨j, i, F⟩ := Gate.facts c.1 c.2
    have := c.1 0 (by decide); have := c.1 1 (by decide); have := F.fine.imp (F.coarse.1 <| .inl <| Nat.lt_succ_of_lt ·) (·.imp_left (F.coarse.1 <| .inr ·))
    simp only [Shape.reading, Gate.reading, val_add, val_plane]; omega
  · obtain ⟨y, z⟩ := h.squares s ok h'
    exact ⟨v (fun k => 1 ≤ k ∧ k < 22) (fun k c => y k c.1 c.2) (by decide +kernel), fun t t' => k t t' (Alike.trans (n := 1) (fun k _ _ => by interval_cases k; exact z t t') y) (val_plane 0 ▸ c.1 0 (by decide))⟩
  · obtain ⟨y, z⟩ := h.logistics s ok h'
    exact ⟨v (fun k => 1 ≤ k ∧ k < 1 + (14 + Logistic.most)) (fun k c => y k c.1 c.2) (by decide +kernel), fun t t' => k t t' (Alike.trans (n := 1) (fun k _ _ => by interval_cases k; exact z t t') y) (val_plane 0 ▸ c.1 0 (by decide))⟩
  · exact ⟨by simp [Shape.reading], fun t t' => k t t' (fun k _ (_ : k < 1) => by interval_cases k; exact (h'.either s ok).1.trans (h.either s ok).1.symm) (val_plane 0 ▸ c.1 0 one_pos)⟩
  · obtain ⟨y, z⟩ := h.wholes s ok h'
    exact ⟨v (fun k => 1 ≤ k ∧ k < 18) (fun k c => y k c.1 c.2) (by decide +kernel), fun t t' => k t t' (Alike.trans (n := 1) (fun k _ _ => by interval_cases k; exact z t t') y) (val_plane 0 ▸ c.1 0 (by decide))⟩
  · obtain ⟨x, y, z⟩ := h.floors s ok h'
    exact ⟨v (fun k => k = 0 ∨ 2 ≤ k ∧ k < 44) (fun k c => c.elim (· ▸ x) fun c => y k c.1 c.2) (by decide +kernel),
      fun t t' => k t t' (Alike.trans (n := 2) (fun k _ _ => by interval_cases k; exacts [x, z t t']) y) (val_plane 1 ▸ c.1 1 (by decide))⟩
theorem Site.strict_at (m : s.entry ∈ entries) (w : s.first + s.entry.width ≤ s.width) {f n} (w' : f + s.entry.second.width ≤ n) (h : (s.rules X).At L e) (t : (s.strict f n).At L e) : s.entry.Strict (s.bits L e) (X.val L e) := by
  have l := loose (entries_ok _ m).1 w h; have z := (loose (s := s.second f n) (entries_ok _ m).2 w' (t.of_all (.head _))).1
  have p := z.fraction rfl (entries_ok _ m).2; have q := (t.of_all (.tail _ (.head _))).exact.zero _ (.head _); have := z.laid.cell.1.spell 0 2 (Nat.le_succ 2)
  simp only [Dy.val_add, l.2.1, Dy.val_two, Dy.val_whole, Ex.val_sub, val_form, val_number, Int.cast_eq_zero] at p q
  exact ⟨l.1, by norm_num at p; exact p, by omega⟩
theorem Site.one (m : s.entry ∈ entries) (w : s.first + s.entry.width ≤ s.width) (h : (s.rules X).At L e) (h' : (s.rules X).At L' e) (x : X.val L' e = X.val L e)
    (mask : s.entry.shape = .decay → (s.part "masked").val L' e = (s.part "masked").val L e) : (∀ a ∈ s.shared, a.val L' e = a.val L e) ∧ (s.value ∈ s.outs → s.value.val L' e = s.value.val L e) ∧
    ∀ {f n}, f + s.entry.second.width ≤ n → (s.strict f n).At L e → (s.strict f n).At L' e → Alike (s.table.bits L e) (s.table.bits L' e) s.first s.entry.width := by
  have l := loose (entries_ok _ m).1 w h; have l' := loose (entries_ok _ m).1 w h'
  have p := l.1.one (entries_ok _ m).1 ((show ∀ E ∈ entries, E.shape ≠ .fraction by decide) _ m) (x ▸ l'.1) (by
    by_cases c : s.entry.shape = .decay; · exact_mod_cast (l'.2.2.2 c).2.symm.trans ((mask c).trans (l.2.2.2 c).2)
    revert c; unfold Entry.cell; cases s.entry.shape <;> simp <;> rfl)
  simp only [List.forall_mem_cons] at p
  refine ⟨?_, fun k => by simp only [l.2.2.1 k, l'.2.2.1 k, Entry.value, Entry.scale, p.1], fun w' t t' k a c => ?_⟩
  · unfold shared; split <;> simp [p.1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le a; exact p.2 (strict_at m w w' h t) (x ▸ strict_at m w w' h' t') k k.zero_le (by omega)
/-- It reads none of the plate's own tensors. -/
def Outer (t : Plate) (a : Dy) : Prop := ∀ n ∈ a.ex.names, n ∉ t.cell.table :: t.inner
instance {t a} : Decidable (Outer t a) := by unfold Outer; infer_instance
theorem Outer.val {t} (h : Outer t X) (o : ∀ n ∉ t.cell.table :: t.inner, L' n = L n) : X.val L' e = X.val L e := by rw [Dy.val, X.ex.val_congr e fun n m => o n (h n m), Dy.val]
theorem Site.sized (m : s.entry ∈ entries) {f n} (w : f + s.entry.second.width ≤ n) (t : (s.strict f n).At L e) : |s.psi.val L e| ≤ (32 : ℕ) := by
  have p := (loose (s := s.second f n) (entries_ok _ m).2 w (t.of_all (.head _))).1.fraction rfl (entries_ok _ m).2
  norm_num [abs_le] at p ⊢; constructor <;> linarith [p.1, p.2]
theorem loose_of {t : Plate} (h : t.own.At L e) (c : t.loose.At L e ∨ t.more.At L e) (k : t.more.At L e → ∀ q ∈ t.loose.exact.sized, |q.1.val L e| ≤ q.2) : t.loose.At L e :=
  c.elim id fun c => ⟨h.plain, h.exact.zero, k c, h.exact.limbs⟩
theorem single_one {more} (h : s.entry ∈ entries) (w : s.first = 0 ∧ s.width = s.entry.width ∧ Outer (single s X more) X ∧ Outer (single s X more) X') (m : s.entry.shape = .decay → s.part "masked" - X' ∈ more) :
    (single s X more).One := fun L L' e _ o G G' c c' =>
  have k {L} G c := loose_of (L := L) (e := e) (t := single s X more) G c fun t => List.forall_mem_singleton.2 (Site.sized h (zero_add _).le t)
  have H := k G c; have H' := k G' c'
  have p := Site.one h (by omega) (H.of_all (.head _)) (H'.of_all (.head _)) (w.2.2.1.val o) fun c => by
    have z := (H.of_all (.tail _ (.head _))).exact.zero _ (m c); have z' := (H'.of_all (.tail _ (.head _))).exact.zero _ (m c)
    rw [Dy.val_sub, sub_eq_zero] at z z'; rw [z, z', w.2.2.2.val o]
  ⟨p.1, fun t t' k (hk : k < s.width) => p.2.2 (zero_add _).le t t' k (by omega) (by omega)⟩
theorem double_one {Y} (h : s.entry ∈ entries) (h' : s'.entry ∈ entries) (same : s'.table = s.table) (y : Y = X' ∨ Y = s.value * X' ∧ s.value ∈ s.outs) (w : (s.first = 0 ∧ s'.first = s.entry.width ∧ s'.width = s.width ∧ s.width = s'.first + s'.entry.width) ∧
    s.entry.shape ≠ .decay ∧ s'.entry.shape ≠ .decay ∧ Outer (double s s' X Y) X ∧ Outer (double s s' X Y) X') : (double s s' X Y).One := fun L L' e _ o G G' c c' =>
  have k {L} G c := loose_of (L := L) (e := e) (t := double s s' X Y) G c fun t =>
    List.forall_mem_cons.2 ⟨Site.sized h (by omega) (t.of_all (.head _)), List.forall_mem_singleton.2 (Site.sized h' le_rfl (t.of_all (.tail _ (.head _))))⟩
  have H := k G c; have H' := k G' c'
  have p := Site.one h (by omega) (H.of_all (.head _)) (H'.of_all (.head _)) (w.2.2.2.1.val o) (absurd · w.2.1)
  have q := Site.one h' (by omega) (H.of_all (.tail _ (.head _))) (H'.of_all (.tail _ (.head _))) (by
    have := w.2.2.2.2.val (e := e) o; rcases y with y | y; exacts [by rw [y, this], by rw [y.1, Dy.val_mul, Dy.val_mul, this, p.2.1 y.2]]) (absurd · w.2.2.1)
  ⟨List.forall_mem_append.2 ⟨p.1, q.1⟩, fun t t' k (hk : k < s.width) => (p.2.2 (by omega) (t.of_all (.head _)) (t'.of_all (.head _))).trans
    (same ▸ q.2.2 le_rfl (t.of_all (.tail _ (.head _))) (t'.of_all (.tail _ (.head _)))) (by omega) k (by omega) (by omega)⟩
macro "listed" : tactic => `(tactic| (repeat first | exact .head _ | refine .tail _ ?_))
/-- **Each plate has one setting.** -/
theorem plates_one : ∀ t ∈ plates, t.One := by
  simp only [plates, List.forall_mem_append, List.forall_mem_cons, List.map]
  refine ⟨⟨⟨double_one (by listed) (by listed) rfl (.inl rfl) (by decide +kernel), single_one (by listed) (by decide +kernel) fun _ => .head _, nofun⟩, ?_, ?_, ?_, nofun⟩, ?_, ?_, nofun⟩
  iterate 3 exact single_one (X' := 0) (by listed) (by decide +kernel) nofun
  all_goals exact double_one (by listed) (by listed) rfl (.inr ⟨rfl, .head _⟩) (by decide +kernel)
theorem codedTabs_one {D F} : ∀ t ∈ codedTabs, t.One D F := by
  simp only [codedTabs, List.forall_mem_cons, List.map]
  refine ⟨?_, ?_, ?_, nofun⟩ <;> exact Site.coded_one (List.mem_append_left _ (by listed)) (by decide +kernel)
end KL.Bf16
