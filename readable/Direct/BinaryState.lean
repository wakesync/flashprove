-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the binary claim says, and how its parts move. -/
import Direct.BinaryRoot
import Direct.BinaryRootSumcheck
import Direct.FingerprintTest
import Direct.Sheet
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open KL hiding State
open Finset Direct
variable [Setting]
local notation "c" => Setting.parameters.cards
/-- The words of hashed tables, and the elements under roots. -/
abbrev Direct.Hashes := Hashed → (card j1 a word : ℕ) → E
abbrev Direct.Roots := BinaryRoot.V → (card column row : ℕ) → E
/-- A table's bits on (card, j1, a, long row, lane). -/
def Direct.Hashes.bits (Ω : Hashes) (t : Hashed) : Values := clip [c - 1, t.J1 - 1, t.A - 1, t.J2 * t.rows - 1, 31] fun l =>
  bitsOfE (Ω t (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0 / 2)) (32 * (l.getD 3 0 % 2) + l.getD 4 0)
theorem Direct.Hashes.bits_bit (Ω : Hashes) (t l) : IsBit (Ω.bits t l) := by
  unfold bits clip; split; exacts [bitsOfE_bit .., .inl rfl]
variable (μ : Meanings) (Ω : Hashes) (W : Roots)
def Spelled.V.element (F : Spelled.V) (card i : ℕ) : E := spell 128 (F.bits.at μ 1 [card, i, ·])
def Spelled.V.under (F : Spelled.V) (w : ℕ → ℕ → E) : E := ∑ card ∈ range c, ∑ i ∈ range F.bits.shape[1]!, w card i * F.element μ card i
def Spelled.V.worth (F : Spelled.V) : E := F.under μ fun card i => (F.weights.map (· card i)).sum
def BinaryRoot.V.islandsWorth (x : BinaryRoot.V) : E := ((x.toRootLayout.islands.zip x.folded).map fun q => rowValue q.2 (rowIn (W x) q.1)).sum
def Direct.termsWorth (terms : List (Hashed × RootTerm.V)) : E := (terms.map fun q => termValue q.1 q.2 (Ω q.1)).sum
/-- What the sum-check over the rows leaves. -/
def FoldedRoot.V.owed (x : FoldedRoot.V) : E := x.fold.factor * ∑ card ∈ range c, ∑ i ∈ range x.root.length,
  Lines.fold x.fold.point (x.root.weight x.terms card i) 0 * Lines.fold x.fold.point (W x.root card i) 0
namespace Binary.V
variable (b : Binary.V) (s : State)
def onBits : E := (b.spelled.toList.map (·.worth μ)).sum + (b.parities.map fun q => Bin.ext q.2.entry [] * spell 128 (q.1.numbered μ 0)).sum
def worth : E := b.known.sum + termsWorth Ω b.terms + b.onBits μ + (b.roots.map (·.islandsWorth W)).sum
def Bits (all : Prop := True) : Prop := (∀ q ∈ b.parities, ∀ j < 128, IsBit (q.1.numbered μ 0 j)) ∧
  (all → ∀ F ∈ b.spelled.toList, F.weights ≠ [] → F.bits.Bits F.bits.shape[1]! 128 μ)
/-- **The claim of this layer.** It adds nothing to the claim over p. -/
def Debts : Prop := b.worth μ Ω (·.value) = 0 ∧ b.Bits μ
structure Shaped : Prop where
  spelled : ∀ F ∈ b.spelled.toList, F.bits.Squared F.bits.shape[1]! 128 ∧ Even F.bits.key ∧ (F.weights ≠ [] → s.Fixed F.bits.key)
  parities : ∀ q ∈ b.parities, q.1.Squared (128 / c) 1 ∧ Even q.1.key ∧ s.Fixed q.1.key ∧ q.2.shape = [2]
  terms : ∀ q ∈ b.terms, q.1 ∈ b.hashed ∧ q.2.Linear q.1
  roots : ∀ x ∈ b.roots, x.tables ⊆ b.hashed ∧ Weighed x fun _ => []
  apart : (b.roots.flatMap (·.tables)).Nodup
def Laid : Prop := ∀ x ∈ b.roots, ∀ t ∈ x.tables, Ω t = x.wordsIn (W x) t
structure Fine : Prop extends b.Shaped s where
  (laid : b.Laid Ω (·.value)) (good : ∀ x ∈ b.roots, ∃ l, x.Good l)
/-- Hashed tables keep their words. -/
def Later (b' : Binary.V) (Ω' : Hashes) : Prop := ∀ t ∈ b.hashed, t ∈ b'.hashed ∧ Ω' t = Ω t
def weigh (k : ℕ) (w : ℕ → ℕ → E) : Binary.V := { b with spelled := b.spelled.modify k fun x => ⟨x.bits, w :: x.weights⟩ }
/-- The masks of a sum-check, and the state after it. -/
def mask (masks : ℕ × ℕ) (t : ℕ) : E := let F := b.spelled[masks.1]!
  F.under μ fun card i => if masks.2 + t = F.bits.shape[1]! * card + i then 1 else 0
def masked (masks : ℕ × ℕ) (K : ℕ) (x : OutcomeE.V) : Binary.V := { b.weigh masks.1 fun card i => ∑ t ∈ range (27 * K),
  x.onMasks [t] * if masks.2 + t = b.spelled[masks.1]!.bits.shape[1]! * card + i then 1 else 0 with known := x.known :: b.known }
/-- The roots that close, their terms, and what stays. -/
def ready : List BinaryRoot.V := b.roots.filter (·.tables.all (· ∈ b.done))
def taken (t : Hashed) : List RootTerm.V := ((b.terms.filter (·.1 ∈ b.ready.flatMap (·.tables))).filter (·.1 = t)).map (·.2)
def left : Binary.V := { b with roots := b.roots.filter (!·.tables.all (· ∈ b.done)), masks := b.masks.tail
                                terms := b.terms.filter fun q => !decide (q.1 ∈ b.ready.flatMap (·.tables)) }
def spelt (sheet : Sheet) (x : SecretV) : Binary.V := { b with spelled := b.spelled.push ⟨x, []⟩, held := sheet :: b.held }
def joined (x : BinaryRoot.V) : Binary.V := { b with roots := b.roots ++ [x], hashed := x.tables ++ b.hashed }
def _root_.Readable.Direct.Hashes.lay (x : BinaryRoot.V) : Hashes := fun t => if t ∈ x.tables then x.wordsIn (W x) t else Ω t

variable {μ Ω W b s} {μ' : Meanings} {s' : State} {k : ℕ} {w : ℕ → ℕ → E} {F : Spelled.V}
theorem Later.refl : b.Later Ω b Ω := fun _ m => ⟨m, rfl⟩
theorem Later.trans {b' b'' Ω' Ω''} (h : b.Later Ω b' Ω') (g : b'.Later Ω' b'' Ω'') : b.Later Ω b'' Ω'' :=
  fun t m => ⟨(g t (h t m).1).1, (g t (h t m).1).2.trans (h t m).2⟩
theorem Shaped.mono (h : b.Shaped s) (g : ∀ key, Even key → s.Fixed key → s'.Fixed key) : b.Shaped s' :=
  { h with spelled F m := let ⟨a, e, f⟩ := h.spelled F m; ⟨a, e, fun n => g _ e (f n)⟩
           parities q m := let ⟨a, e, f, d⟩ := h.parities q m; ⟨a, e, g _ e f, d⟩ }
theorem Fine.gains {δ} (h : b.Fine Ω s) (g : Gains s s' δ) : b.Fine Ω s' := { h with toShaped := h.mono fun _ _ => g.keeps _ }
theorem Shaped.congr (h : b.Shaped s) (g : ∀ key, Even key → s.Fixed key → μ' key = μ key) :
    b.worth μ' Ω W = b.worth μ Ω W ∧ (b.Bits μ' ↔ b.Bits μ) := by
  have odd q (m : q ∈ b.parities) : q.1.numbered μ' 0 = q.1.numbered μ 0 := by
    unfold SecretV.numbered SecretV.at; rw [g _ (h.parities q m).2.1 (h.parities q m).2.2.1]
  refine ⟨?_, and_congr (forall₂_congr fun q m => by rw [odd q m]) (forall₄_congr fun _ F m e => by
    unfold SecretV.Bits SecretV.at; rw [g _ (h.spelled F m).2.1 ((h.spelled F m).2.2 e)])⟩
  rw [worth, onBits, List.map_congr_left (l := b.parities) fun q m => by rw [odd q m], List.map_congr_left (l := b.spelled.toList) (g := (·.worth μ)) fun F m => ?_]; rfl
  by_cases e : F.weights = []
  · simp [Spelled.V.worth, Spelled.V.under, e]
  · unfold Spelled.V.worth Spelled.V.under Spelled.V.element SecretV.at; rw [g _ (h.spelled F m).2.1 ((h.spelled F m).2.2 e)]
theorem stable (h : b.Fine Ω s) (g : ∀ key, Even key → s.Fixed key → s'.Fixed key ∧ μ' key = μ key) : b.Fine Ω s' ∧ (b.Debts μ' Ω ↔ b.Debts μ Ω) :=
  have := h.congr (Ω := Ω) (W := (·.value)) fun k e f => (g k e f).2
  ⟨{ h with toShaped := h.mono fun k e f => (g k e f).1 }, by rw [Debts, this.1, this.2]; rfl⟩
theorem Debts.of_empty (h : Binary.empty.V b) : b.Debts μ Ω := by
  simp only [Binary.empty.V, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff] at h
  simp [Debts, worth, onBits, termsWorth, Bits, h]

omit [Setting] in
theorem sum_modify {α} {f : α → α} {g : α → E} {x d} (e : g (f x) = g x + d) : ∀ {l : List α} {k}, l[k]? = some x → ((l.modify k f).map g).sum = (l.map g).sum + d
  | _ :: _, 0, h => by cases h; simp [e, add_right_comm]
  | _ :: l, k + 1, h => by simp [sum_modify e (l := l) (k := k) h, add_assoc]
theorem worth_weigh (h : b.spelled[k]? = some F) : (b.weigh k w).worth μ Ω W = b.worth μ Ω W + F.under μ w := by
  simp only [worth, onBits, weigh, Array.toList_modify]
  rw [sum_modify (d := F.under μ w) _ (Array.getElem?_toList.trans h)]; ring
  simp [Spelled.V.worth, Spelled.V.under, Spelled.V.element, add_mul, sum_add_distrib, add_comm]
theorem Bits.weigh (h : (b.weigh k w).Bits μ) : b.Bits μ := ⟨h.1, fun _ F m e => by
  obtain ⟨j, u⟩ := List.mem_iff_getElem?.1 m
  have := h.2 trivial (if k = j then ⟨F.bits, w :: F.weights⟩ else F) (List.mem_iff_getElem?.2 ⟨j, by
    rw [V.weigh, Array.toList_modify, List.getElem?_modify, u]; rfl⟩)
  split at this; exacts [this nofun, this e]⟩
theorem Shaped.weigh (ok : b.Shaped s) (h : b.spelled[k]? = some F) (fixed : s.Fixed F.bits.key) : (b.weigh k w).Shaped s :=
  { ok with
    spelled G m := by
      obtain ⟨j, e⟩ := List.mem_iff_getElem?.1 m
      rw [Array.getElem?_toList, V.weigh, Array.getElem?_modify] at e
      split at e
      · subst ‹k = j›; rw [h] at e; cases e
        exact (ok.spelled F (List.mem_of_getElem? (Array.getElem?_toList.trans h))).imp_right (.imp_right fun _ _ => fixed)
      · exact ok.spelled G (List.mem_of_getElem? (Array.getElem?_toList.trans e)) }
theorem worth_masked {masks K x} (h : b.spelled[masks.1]? = some F) (S) :
    (b.masked masks K x).worth μ Ω W + x.factor * S = b.worth μ Ω W + x.worth K (b.mask μ masks) S := by
  have := worth_weigh (μ := μ) (Ω := Ω) (W := W) h (w := fun card i => ∑ t ∈ range (27 * K), x.onMasks [t] * if masks.2 + t = F.bits.shape[1]! * card + i then 1 else 0)
  simp only [masked, OutcomeE.V.worth, mask, getElem!_def, h, worth, onBits, Spelled.V.under, mul_sum, sum_mul, List.sum_cons, weigh, mul_assoc] at this ⊢
  rw [sum_cycle] at this
  linear_combination this
omit [Setting] in
theorem sum_parted {α} (l : List α) (p : α → Bool) (g : α → E) : (l.map g).sum = ((l.filter p).map g).sum + ((l.filter (!p ·)).map g).sum := by
  rw [← List.sum_append, ← List.map_append]; exact ((List.filter_append_perm p l).map g).sum_eq.symm
theorem terms_by {T : List Hashed} (nd : T.Nodup) : ∀ l : List (Hashed × RootTerm.V), (∀ q ∈ l, q.1 ∈ T) →
    termsWorth Ω l = (T.map fun t => (((l.filter (·.1 = t)).map (·.2)).map (termValue t · (Ω t))).sum).sum
  | [], _ => by simp [termsWorth]
  | q :: l, h => by
    have := terms_by nd l fun x m => h x (.tail _ m)
    simp only [termsWorth, List.map_cons, List.sum_cons, ← List.sum_toFinset _ nd] at this ⊢
    rw [this, ← sum_ite_eq_of_mem T.toFinset q.1 (fun t => termValue t q.2 (Ω t)) (List.mem_toFinset.2 (h q (.head _))), ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by by_cases e : q.1 = t <;> simp [e]
theorem Shaped.weighed (ok : b.Shaped s) : ∀ x ∈ b.ready, Weighed x b.taken := fun x m =>
  { (ok.roots x (List.mem_of_mem_filter m)).2 with
    terms t _ := List.forall_mem_map.2 fun q m => by
      obtain ⟨m, e⟩ := List.mem_filter.1 m
      exact of_decide_eq_true e ▸ (ok.terms q (List.mem_of_mem_filter m)).2 }
theorem Shaped.left (ok : b.Shaped s) : b.left.Shaped s :=
  { ok with terms q m := ok.terms q (List.mem_of_mem_filter m), roots q m := ok.roots q (List.mem_of_mem_filter m)
            apart := ok.apart.sublist (List.filter_sublist.flatMap _) }
theorem worth_left (ok : b.Shaped s) (laid : b.Laid Ω W) : b.worth μ Ω W = b.left.worth μ Ω W + (b.ready.map fun x =>
    ∑ card ∈ range c, ∑ i ∈ range x.length, ∑ r ∈ range 64, x.weight b.taken card i r * W x card i r).sum := by
  have := terms_by (Ω := Ω) (ok.apart.sublist (List.filter_sublist.flatMap _) : (b.ready.flatMap (·.tables)).Nodup)
    (b.terms.filter (·.1 ∈ b.ready.flatMap (·.tables))) fun q m => of_decide_eq_true (List.mem_filter.1 m).2
  rw [List.map_flatMap, List.flatMap_def (β := E), List.sum_flatten, List.map_map, Function.comp_def, List.map_congr_left (l := b.ready) fun x m =>
    congrArg List.sum (List.map_congr_left (l := x.tables) fun t u => by rw [laid x (List.mem_of_mem_filter m) t u])] at this
  rw [← List.map_congr_left fun x m => (ok.weighed x m).summands (W x), List.sum_map_add, worth, termsWorth,
    sum_parted b.terms (·.1 ∈ b.ready.flatMap (·.tables)), sum_parted b.roots (·.tables.all (· ∈ b.done))]
  simp only [worth, termsWorth, left, onBits, taken, ready, BinaryRoot.V.islandsWorth] at this ⊢
  linear_combination this
variable {x : BinaryRoot.V} (new : ∀ t ∈ x.tables, (x.tables ++ b.hashed).count t = 1)
include new
theorem later_joined : b.Later Ω (b.joined x) (Ω.lay W x) := fun t m => ⟨List.mem_append_right _ m, if_neg fun u => by
  have := new t u; have := List.count_pos_iff.2 m; have := List.count_pos_iff.2 u; simp only [List.count_append] at *; omega⟩
theorem nodup_of_new : x.tables.Nodup := List.nodup_iff_count_eq_one.2 fun t u => by
  have := new t u; have := List.count_pos_iff.2 u; simp only [List.count_append] at *; omega
theorem Shaped.joined (ok : b.Shaped s) (fit : Weighed x fun _ => []) : (b.joined x).Shaped s :=
  { ok with
    terms q m := (ok.terms q m).imp_left (List.mem_append_right _)
    roots := List.forall_mem_append.2 ⟨fun y m => (ok.roots y m).imp_left (List.subset_append_of_subset_right _),
      List.forall_mem_singleton.2 ⟨List.subset_append_left .., fit⟩⟩
    apart := by
      rw [V.joined, List.flatMap_append, List.flatMap_singleton]
      refine ok.apart.append (nodup_of_new new) fun t m u => ?_
      have := new t u; have := List.count_pos_iff.2 u; simp only [List.count_append] at *
      obtain ⟨y, m, v⟩ := List.mem_flatMap.1 m; have := List.count_pos_iff.2 ((ok.roots y m).1 v); omega }
theorem Laid.joined (ok : b.Shaped s) (laid : b.Laid Ω W) : (b.joined x).Laid (Ω.lay W x) W := List.forall_mem_append.2
  ⟨fun y m t u => (later_joined new t ((ok.roots y m).1 u)).2.trans (laid y m t u), List.forall_mem_singleton.2 fun _ u => if_pos u⟩
theorem worth_joined (ok : b.Shaped s) : (b.joined x).worth μ (Ω.lay W x) W = b.worth μ Ω W + x.islandsWorth W := by
  rw [worth, termsWorth, List.map_congr_left fun q m => by rw [(later_joined new _ (ok.terms q m).1).2]]
  simp [worth, joined, onBits, termsWorth, add_assoc]
end Binary.V
abbrev Direct.BV := StateT Binary.V (StateT QueryState.V (StateT IndexState.V (StateT Oracles.V V)))
/-- **The form of a lemma on B**, as Spec. The layers between stay as they are. -/
def Direct.SpecB {β} (m : BV β) (μ : Meanings) (Ω : Hashes) (b : Binary.V) (q : QueryState.V) (o : Oracles.V) (s : State)
    (facts : β → Meanings → Hashes → Binary.V → Oracles.V → State → Prop) (gained : Prop := True) : Prop :=
  ∀ i r, o.Fine μ s → b.Fine Ω s → wp m (b, q, i, o, s) fun x p => ∃ μ' Ω' b' o' s', p = (b', q, i, o', s') ∧ o.Later μ s μ' o' s' ∧
    b.Later Ω b' Ω' ∧ o'.Fine μ' s' ∧ b'.Fine Ω' s' ∧ facts x μ' Ω' b' o' s' ∧
    (o'.Holds μ' s' r ∧ b'.Debts μ' Ω' → o.Holds μ s r ∧ b.Debts μ Ω ∧ gained)
end Readable
