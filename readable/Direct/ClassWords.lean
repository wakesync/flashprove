-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Words keep their ranges. -/
import Direct.ClassKnown
import Direct.Twins.MenuStated
import Direct.NeatWords
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Model
open KL.Menu (Depth)
local notation "𝔽" => Direct.F
theorem makes_each {α β} {l : List α} {f : α → V β} {R} (h : ∀ a ∈ l, Makes (f a) (R a)) : Makes (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ p => (ih fun b m => h b (.tail _ m)).bind fun _ q => .pure (.cons p q)
variable [Setting]
theorem end_to_end {P : 𝔽 → Prop} {xs : List ArrV} (h : ∀ x ∈ xs, ∃ n, x.shape = [n]) (a : ℕ) : let E j := (xs.zipWith (fun x first => overAll x.shape fun is =>
      (if j = first + digits.V (is.zip x.shape) then 1 else 0) * x.entry is) (starts (xs.map (Arr.size.V ·)) a)).sum
    (∀ j < a, E j = 0) ∧ ((∀ j < (xs.map (Arr.size.V ·)).sum, P (E (a + j))) ↔ ∀ x ∈ xs, ∀ i < Arr.size.V x, P (x.entry [i])) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨⟨n, e⟩, h⟩ := List.forall_mem_cons.1 h; obtain ⟨p, q⟩ := ih h (a + n)
    have s (l) : starts (n :: l) a = a :: starts l (a + n) := by cases l <;> simp [starts]
    have z : Arr.size.V x = n := by simp [Arr.size.V, e]
    have o j : overAll x.shape (fun is => (if j = a + digits.V (is.zip x.shape) then 1 else 0) * x.entry is) = if a ≤ j ∧ j < a + n then x.entry [j - a] else 0 := by
      rw [e, ← sum_shift a j (x.entry [·])]; simp [overAll, digits.V]
    simp only [List.map_cons, z, s, List.zipWith_cons_cons, List.sum_cons, o, List.forall_mem_cons, ← q] at p ⊢
    simp only [ite_mul, one_mul, zero_mul] at p ⊢
    refine ⟨fun j m => by rw [p j (by omega), if_neg (by omega), add_zero], fun k => ⟨fun i m => ?_, fun i m => ?_⟩, fun k j m => ?_⟩
    · simpa [p (a + i) (by omega), m] using k i (by omega)
    · simpa [add_assoc] using k (n + i) (by omega)
    by_cases c : j < n; · simpa [p (a + j) (by omega), c] using k.1 j c
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c); simpa [add_assoc] using k.2 j (by omega)
/-- **All words but bits keep their ranges.** -/
def WordsKept : Prop := ∀ q ∈ tested Setting.parameters, rangeOf q.1 ≠ (0, 1) → ∀ j < q.2.2, Among (rangeOf q.1).1 (rangeOf q.1).2 (wordOf q.1 j)
section
variable [Outline] [Stating] {U α : Type} {N : Tabs 𝔽 → U → Prop}
theorem Adds.forIn' {l : List α} {k : α → PUnit → StateT Format.V V (ForInStep PUnit)} {C : α → U → Prop}
    (h : ∀ y ∈ l, Adds N (StateT.lift (k y ⟨⟩)) (· = .yield ⟨⟩) (C y)) : Says N (StateT.lift (ForIn.forIn l ⟨⟩ k)) fun z => ∀ y ∈ l, C y z := by
  induction l with
  | nil => exact (Adds.pure trivial).congr (by simp)
  | cons y l ih =>
    rw [List.forIn_cons]
    refine (lifted ((h y (.head _)).bind (D := fun z => ∀ y ∈ l, C y z) ?_)).congr fun _ _ _ => by rw [List.forall_mem_cons]
    rintro _ rfl; exact ih fun y m => h y (.tail _ m)
theorem says_wordsInRange : Says N (StateT.lift wordsInRange.V) fun _ => WordsKept := by
  refine .lifted (.made (makes_each (R := fun q y => y.2.2 = rangeOf q.1 ∧ y.2.1.shape = [q.2.2] ∧ ∀ j < q.2.2, y.2.1 [j] = wordOf q.1 j) fun q _ =>
    makes_word.bind fun w h => .pure ⟨rfl, h.2.1, fun j m => (h.2.2 (by omega) j).trans (if_pos m)⟩) fun all h => ?_)
  refine (Adds.lifted ((Adds.forIn' (C := fun x _ => ∀ y ∈ all, y.2.2 = x → ∀ i < y.2.1.shape.prod, Among x.1 x.2 (y.2.1 [i])) fun x _ => ?_).next (.pure trivial))).congr
    fun _ _ _ => ?_; swap
  · simp only [and_true, (nodup_dedup _).mem_erase_iff, List.mem_eraseDups, WordsKept]
    trans ∀ y ∈ all, y.2.2 ≠ (0, 1) → ∀ i < y.2.1.shape.prod, Among y.2.2.1 y.2.2.2 (y.2.1 [i])
    · exact ⟨fun k y m n => k _ ⟨n, List.mem_map_of_mem m⟩ y m rfl, by rintro k _ ⟨n, -⟩ y m rfl; exact k y m n⟩
    generalize tested _ = t at h; induction h <;> simp_all only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, List.prod_singleton]
  extract_lets own n
  have one {s k} : Bare [axis s k] := List.forall_mem_singleton.2 ⟨rfl, rfl⟩
  refine .lifted (.made (.pure (Q := (· = _)) rfl) ?_); rintro _ rfl
  simp only [bind_assoc, pure_bind]
  refine .lifted (.made (makes_knownOn one) fun y Y => .lifted (.made (.pure (Q := (· = _)) rfl) ?_)); rintro _ rfl
  refine .lifted (.made .require fun _ t => ?_); obtain ⟨le, few⟩ := of_decide_eq_true t
  have G := (Y.2 0).1; have S c := Adds.shift G.toFair c
  refine (Adds.lifted ((Adds.forIn' (C := fun a z => ∀ θ, N θ z → ∀ η, InRange η → a.Lit η → Once.Spelled (Format.limbsFor (x.2 - x.1)).size (a.val θ η)) fun a m => ?_).next (.pure (by rfl)))).congr
    fun θ z o => ?_
  · obtain ⟨f, F, B, v⟩ : ∃ f : 𝔽 → 𝔽, a.Fair ∧ (∀ v m, a.Bears v m ↔ (y : Tensor.V).Bears v m) ∧ ∀ θ η, InRange η → (y : Tensor.V).Lit η → a.val θ η = f (Tensor.V.val θ y η) := by
      obtain rfl | rfl := List.mem_pair.1 m; exacts [⟨_, S _ _ (.head _)⟩, ⟨_, S _ _ (.tail _ (.head _))⟩]
    have u := F.axes.2.1
    obtain ⟨D, p, q, r⟩ := Adds.spells (N := N) F (fun v m k => (G.plain v m ((B v m).1 k)).elim) u.unmasked.bare (fun _ _ k => (u.unmasked.bounds k).elim)
      fun θ θ' _ _ _ η i _ => by rw [v θ η i G.lit, v θ' η i G.lit, (Y.2 θ).2 η i, (Y.2 θ').2 η i]
    refine .lifted (.made (makes_vectorOn one) fun w W => .lifted (.spelling u.sized (fun _ z g _ _ => q z g) r one (D := D) fun _ l _ s =>
      (Adds.lifted ((p _ _ (s w (W.of fun k η i => ?_))).next (.pure (by rfl)))).congr (by simp)))
    have := i _ (k.2.2 _ (.head _)); simp only [index_one]; generalize e : η _ = j at this ⊢
    refine (if_pos (.cons (Nat.le_pred_of_lt (by simpa)) .nil)).trans ?_
    rw [onFirst_cons, onNone_nil, List.mapIdx_eq_ofFn, List.sum_ofFn, Finset.sum_eq_single ⟨j, by simpa⟩] <;> simp +contextual [Fin.ext_iff, eq_comm]
    exact congrArg _ e.symm
  have a := S x.1 _ (.head _); have b := S x.2 _ (.tail _ (.head _))
  have k := (end_to_end (P := Among x.1 x.2) (xs := own) (List.forall_mem_map.2 fun y m => by
    obtain ⟨i, l, rfl⟩ := List.getElem_of_mem (List.mem_filter.1 m).1; exact ⟨_, (h.get (h.length_eq ▸ l) l).2.1⟩) 0).2
  simp only [own, List.forall_mem_map, List.mem_filter, decide_eq_true_eq, and_imp, zero_add] at k
  refine Iff.trans ?_ k
  rw [and_true, List.forall_mem_cons, List.forall_mem_singleton, show List.sum _ = volume [axis _ n] from (mul_one n).symm, ← all_index Y.proper.1 Y.proper.volume_pos]
  have e ϑ η i := ((Y.2 ϑ).2 η i).trans (if_pos (.cons (Nat.le_pred_of_lt (i _ (Y.proper.2.2 _ (.head _)))) .nil))
  have ea ϑ η i := congrArg (Once.Spelled (Format.limbsFor (x.2 - x.1)).size) ((a.2.2 ϑ η i G.lit).trans (congrArg (· - _) (e ϑ η i)))
  have eb ϑ η i := congrArg (Once.Spelled (Format.limbsFor (x.2 - x.1)).size) ((b.2.2 ϑ η i G.lit).trans (congrArg (_ - ·) (e ϑ η i)))
  simp only [index_one, ← between_iff (Format.Adds.lt_limbs _) le few]
  exact ⟨fun q η i => ⟨(ea θ η i).mp (q.1 θ o η i fun v m l => G.lit v m ((a.2.1 v m).1 l)), (eb θ η i).mp (q.2 θ o η i fun v m l => G.lit v m ((b.2.1 v m).1 l))⟩,
    fun q => ⟨fun ϑ _ η i _ => (ea ϑ η i).mpr (q η i).1, fun ϑ _ η i _ => (eb ϑ η i).mpr (q η i).2⟩⟩
end

/-! ## The words that the rules read -/
omit [Setting]
/-- No label and no mask. -/
def Wordy (name : String) : Prop := let l := name.toList; ¬"/tiles".toList <:+: l ∧ ¬"mask/".toList <+: l ∧ ¬"pages".toList <+: l
instance : DecidablePred Wordy := fun _ => inferInstanceAs (Decidable (_ ∧ _))
theorem wordy_layer {i : ℕ} {x} (h : Wordy x) : Wordy (s!"layer{i}" ++ x) := by
  have (a : List Char) (n : '/' ∉ a) : ¬"/tiles".toList <:+: a ++ x.toList := by
    induction a with
    | nil => exact h.1
    | cons c a ih => exact fun k => (List.infix_cons_iff.1 k).elim (fun k => n ((List.cons_prefix_cons.1 k).1 ▸ .head _)) (ih fun m => n (.tail _ m))
  refine ⟨String.toList_append ▸ this _ ?_, by simp [toString], by simp [toString]⟩
  simpa [toString] using fun m => nomatch Nat.isDigit_of_mem_toDigits (by decide) le_rfl m
def _root_.Readable.Menu.Reading.Plain (r : Reading) : Prop := Wordy r.file ∨ r.file.toList.take 5 = "mask/".toList ∧ ¬r matches .dealt ..
instance : DecidablePred Reading.Plain := fun _ => inferInstanceAs (Decidable (_ ∨ _))
theorem plain_worded {i : ℕ} {x : Worded} (h : ∀ q ∈ x.readings "", Wordy q.2.file) : ∀ q ∈ x.readings s!"layer{i}", q.2.Plain := by
  have e : Wordy "" := by decide +kernel
  have w {x} := wordy_layer (i := i) (x := x); generalize s!"layer{i}" = p at *
  simp only [Worded.readings, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons, Reading.Plain, Reading.file, e, true_and, true_or,
    String.append_assoc (s₁ := p), show toString "" = "" from rfl, String.empty_append, show ∀ s : String, toString s = s from fun _ => rfl] at h ⊢
  exact ⟨⟨fun a b c d => .inl (w (h.1.1 a b c d)), fun a b => ⟨.inl (w (h.1.2 a b).1), nofun⟩⟩,
    fun a b => ⟨.inl (w (h.2 a b).1), .inl (w (h.2 a b).2.1), nofun⟩⟩
variable [Depth]
theorem plain_all : ∀ r ∈ allReadings, r.Plain := by
  have mask (s : String) : ("mask/" ++ s).toList.take 5 = "mask/".toList := by simp
  refine List.forall_mem_map.2 (List.forall_mem_append.2 ⟨of_decide_eq_true ?_, List.forall_mem_flatMap.2 fun i _ => ?_⟩)
  · unfold modelReadings modelNumbers; cases Depth.far <;> same_terms
  simp only [layerReadings, List.forall_mem_append, maskReadings, switchReadings, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons]
  refine ⟨⟨⟨fun _ _ => ⟨.inr ⟨mask _, nofun⟩, .inr ⟨mask _, nofun⟩, nofun⟩, fun _ _ _ _ => .inr ⟨mask _, nofun⟩⟩, plain_worded (by decide +kernel)⟩, ?_⟩
  split; · nofun
  refine List.forall_mem_append.2 ⟨plain_worded (of_decide_eq_true (by same_terms)), List.forall_mem_map.2 fun key m => .inl ?_⟩
  simp only [Reading.file, String.append_assoc (s₁ := toString s!"layer{i}")]
  exact wordy_layer (by revert key; decide +kernel)
variable [Setting]
/-- **Words in the file that pass the tests keep their ranges.** -/
theorem kept_all {areas within} (l : ∀ r ∈ allReadings, r.Listed) (b : WordBits areas within) (k : WordsKept) : ∀ r ∈ allReadings, r.Kept := fun r m => by
  have keeps {name n} (f : InFile name n) (w : Wordy name) : Keeps name n := fun j lt => by
    have i : (name, firstOf name, n) ∈ Setting.parameters.words := by obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 f.1; simp [e]
    have e : rangeOf name = wordRange name := if_neg (by simpa using w.2)
    rw [← e]; by_cases c : rangeOf name = (0, 1)
    · rcases (nil_bitTests.1 (b.nil i c)).1 c j lt with z | z <;> rw [c, z]; exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    · exact k _ (List.mem_sortBy.2 (List.mem_filter.2 ⟨i, decide_eq_true (.inr (by simpa [← Bool.not_eq_true] using w.1))⟩)) c j lt
  have p := plain_all r m; have l := l r m
  cases r; exacts [fun n => keeps l (p.resolve_right (n ·.1)), trivial, keeps l (p.resolve_right (·.2 rfl)), trivial, trivial]
end Readable.Menu.Said
