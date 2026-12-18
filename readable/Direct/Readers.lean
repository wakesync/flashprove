-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The readers' checks on plain values. -/
import Direct.Twins.Readers
import Direct.HonestLogic
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {bits : Own} {all : List OwnCheck.V} {s : State} {h : Holder}
def Holder.read (h : Holder) (o : Own) : LeafV := { shape := o.shape, entry := h o.number }
def Passes (bits : Own) (c : OwnCheck.V) (h : Holder) : Prop := OwnCheck.whole.V c bits h.read = 0
/-- All that a reader checks. -/
def Pleased (bits : Own) (all : List OwnCheck.V) (h : Holder) : Prop := (∀ c ∈ all, Passes bits c h) ∧ (all.map (OwnCheck.hold.V · h.read)).sum = 1 ∧
  ∀ c ∈ all, 0 < c.coin.size → OwnCheck.hold.V c h.read * h bits.number [] = h bits.number []
def Numbers (bits : Own) (all : List OwnCheck.V) : Prop :=
  bits.number = Setting.parameters.owns ∧ ∀ c ∈ all, 0 < c.holder.number ∧ c.holder.number < bits.number
theorem pleased_iff (ok : Numbers bits all) : (∀ e ∈ readersChecks.V bits all,
    e (fun o => { shape := o.shape, entry := h (o.number % (Setting.parameters.owns + 1)) }) = 0) ↔ Pleased bits all h := by
  have low {n} (x : n ≤ bits.number) : n % (Setting.parameters.owns + 1) = n := Nat.mod_eq_of_lt (ok.1 ▸ Nat.lt_succ_of_le x)
  have hold c (m : c ∈ all) : OwnCheck.hold.V c (fun o => { shape := o.shape, entry := h (o.number % (Setting.parameters.owns + 1)) }) = OwnCheck.hold.V c h.read := by
    simp only [OwnCheck.hold.V, low (ok.2 c m).2.le, Holder.read]
  simp only [readersChecks.V, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_filter, decide_eq_true_eq, and_imp, sub_eq_zero, low le_rfl]
  refine and_congr (forall₂_congr fun c m => Eq.congr_left ?_) (and_congr (by rw [List.map_congr_left hold]) (forall₃_congr fun c m _ => by rw [hold c m]))
  simp only [OwnCheck.whole.V, hold c m, low le_rfl, Nat.zero_mod]
  refine congrArg₂ _ rfl (congrArg _ (funext fun o => ?_))
  rw [Holder.read, low (by split; exacts [by omega, (ok.2 c m).2.le])]
theorem checkReaders_eq (k) : checkReaders.V bits all k s = .fail ∨ Numbers bits all ∧
    checkReaders.V bits all k s = (readersChecks.V bits all).foldr (fun e => .own fun h =>
      e (fun o => { shape := o.shape, entry := h (o.number % (Setting.parameters.owns + 1)) }) = 0) (k () s) := by
  show @ite _ _ (_) _ _ = _ ∨ _ ∧ @ite _ _ (_) _ _ = _
  split; swap; · exact .inl rfl
  obtain ⟨a, -, -, b⟩ := of_decide_eq_true ‹_›
  refine .inr ⟨⟨a, fun c m => (of_decide_eq_true (List.all_eq_true.1 b c m)).2⟩, ?_⟩
  induction readersChecks.V bits all with
  | nil => rfl
  | cons e l ih => exact congrArg₂ Tree.own (funext fun _ => propext ⟨(· [] .nil), fun x _ m => by cases m; exact x⟩) ih
theorem sound_checkReaders {goal k} (next : Numbers bits all → (k () s).Sound fun r S => goal r (S ⊓ Pleased bits all)) :
    (checkReaders.V bits all k s).Sound goal := by
  obtain e | ⟨ok, e⟩ := checkReaders_eq (bits := bits) (all := all) (s := s) k <;> rw [e]; · rfl
  replace next := next ok
  rw [show Pleased bits all = _ from funext fun h => propext (pleased_iff (h := h) ok).symm] at next
  generalize readersChecks.V bits all = l at next
  induction l generalizing goal with
  | nil => show Tree.Sound _ (k () s); convert next using 4; ext; simp
  | cons e l ih => exact ih (by convert next using 4; ext; simp; tauto)
theorem hp_checkReaders {A L Q} (pass : Numbers bits all → ∀ h, L.good h → ∀ mine, A.serves h mine → Pleased bits all mine) (next : Q () s L) :
    hp A (checkReaders.V bits all) s L Q := fun k a => by
  show (checkReaders.V bits all k s).Honest A L
  obtain e | ⟨ok, e⟩ := checkReaders_eq (bits := bits) (all := all) (s := s) k <;> rw [e]; · trivial
  replace pass := fun h g mine m => (pleased_iff ok).2 (pass ok h g mine m)
  generalize readersChecks.V bits all = l at pass
  induction l with
  | nil => exact a _ _ _ next
  | cons e l ih => exact ⟨fun h g mine m => pass h g mine m e (.head _), ih fun h g mine m e u => pass h g mine m e (.tail _ u)⟩
end Readable.Direct
