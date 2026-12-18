-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tests that words are bits. -/
import Direct.Neat
noncomputable section
namespace Readable.Direct
open Finset Menu
theorem bit_iff {a : F} : a * a - a = 0 ↔ Bit a := by rw [← mul_sub_one, mul_eq_zero, sub_eq_zero]; rfl
theorem pick_one {n} {f : ℕ → F} (bits : ∀ i < n, Bit (f i)) (one : ∀ i < n, ∀ j < n, f i = 1 → f j = 1 → i = j) :
    ∃ y : Option ℕ, ∀ i < n, f i = if y = some i then 1 else 0 := by
  by_cases h : ∃ j < n, f j = 1; swap; · exact ⟨none, fun i m => (bits i m).resolve_right fun e => h ⟨i, m, e⟩⟩
  obtain ⟨j, a, b⟩ := h
  refine ⟨j, fun i m => ?_⟩; split
  exacts [Option.some.inj ‹_› ▸ b, (bits i m).resolve_right fun e => ‹¬ _› (congrArg _ (one j a i m b e))]
theorem one_hot {n} {f : ℕ → F} (bits : ∀ i < n, Bit (f i)) (any : Bit (∑ i ∈ range n, f i)) (few : n < prime) :
    ∃ y : Option ℕ, ∀ i < n, f i = if y = some i then 1 else 0 := by
  let S := (range n).filter (f · = 1)
  have e : ∑ i ∈ range n, f i = (#S : ℕ) := by
    rw [natCast_card_filter]; exact sum_congr rfl fun i m => by obtain h | h := bits i (mem_range.1 m) <;> simp [h]
  have inj (k : ℕ) (h : k ≤ 1) (e : (#S : F) = k) : #S ≤ 1 := (CharP.natCast_injOn_Iio F prime
    (((card_filter_le ..).trans_eq (card_range n)).trans_lt few) (show k < prime from h.trans_lt (by decide)) e).trans_le h
  refine pick_one bits fun i a j b u v => card_le_one.1 (?_ : #S ≤ 1) i (mem_filter.2 ⟨mem_range.2 a, u⟩) j (mem_filter.2 ⟨mem_range.2 b, v⟩)
  obtain h | h := e ▸ any; exacts [inj 0 zero_le (by simpa using h), inj 1 le_rfl (by simpa using h)]
theorem places_apart {l : List (ℕ × ℕ)} {a} (one : (l.map (·.2)).Nodup) : let place n := (((l.map (·.2)).zip (l.scanl (· + 2 ^ ·.1) a)).lookup n).get!
    (∀ q ∈ l, a ≤ place q.2) ∧ ∀ p ∈ l, ∀ q ∈ l, p.2 ≠ q.2 → place p.2 + 2 ^ p.1 ≤ place q.2 ∨ place q.2 + 2 ^ q.1 ≤ place p.2 := by
  induction l generalizing a with
  | nil => simp
  | cons q l ih =>
    obtain ⟨new, one⟩ := List.nodup_cons.1 one
    obtain ⟨u, v⟩ := ih (a := a + 2 ^ q.1) one
    have ne p (m : p ∈ l) : (p.2 == q.2) = false := by simpa using fun e : p.2 = q.2 => new (List.mem_map.2 ⟨_, m, e⟩)
    simp +contextual only [List.scanl_cons, List.map_cons, List.zip_cons_cons, List.lookup_cons, List.forall_mem_cons, ne, BEq.rfl, Option.get!_some]
    exact ⟨⟨le_rfl, fun p m => le_self_add.trans (u p m)⟩, ⟨by simp, fun p m _ => .inl (u p m)⟩, fun p m => ⟨fun _ => .inr (u p m), v p m⟩⟩
theorem some_aim : ¬ Nil (1, 1) := fun h => one_ne_zero (h 0 one_pos)
variable [Setting]
variable {areas : List Area} {within : List (String × String)} {x : Area}
theorem nil_bitTests {name n} {x : ℕ → F} : (∀ e ∈ bitTests.V name n x, Nil e) ↔ (rangeOf name = (0, 1) → ∀ i < n, Bit (x i)) ∧
    (name.startsWith "mask/" ∧ n > 1 → (∀ i < n, x i * x 0 - x i = 0) ∧ ∀ i < n - 1, x (1 + i) * x i - x (1 + i) = 0) ∧
    (name.startsWith "pages" → ∀ i < n / 2, x (2 * i) + x (2 * i + 1) - 1 = 0) := by
  unfold bitTests.V; split_ifs <;> simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, Nil, bit_iff, *] <;> simp [and_assoc]
theorem WordBits.nil (h : WordBits areas within) {q} (m : q ∈ Setting.parameters.words) (r : rangeOf q.1 = (0, 1)) :
    ∀ e ∈ bitTests.V q.1 q.2.2 (wordOf q.1), Nil e := h.words q (List.mem_sortBy.2 (List.mem_filter.2 ⟨m, decide_eq_true (.inl r)⟩))
theorem WordBits.hot (h : WordBits areas within) {y : Paged} {first} (named : y.name.startsWith "pages")
    (m : (y.name, first, y.pages * y.bits * 2) ∈ Setting.parameters.words) : y.Hot := fun page a b c => by
  have r : rangeOf y.name = _ := if_pos (.inr named)
  obtain ⟨bits, -, two⟩ := nil_bitTests.1 (h.nil m r)
  have e : wordAt y.name = wordOf y.name := rfl
  have := (digit_pair a c).1
  rw [e]; exact ⟨bits r _ (by dsimp only; omega), sub_eq_zero.1 (two named _ (by dsimp only; omega))⟩
/-- Masks are runs of ones. -/
theorem WordBits.run (h : WordBits areas within) {q} (m : q ∈ Setting.parameters.words) (named : q.1.startsWith "mask/") :
    ∃ k, ∀ i < q.2.2, wordOf q.1 i = ind (i < k) := by
  have r : rangeOf q.1 = _ := if_pos (.inl named)
  obtain ⟨bits, down, -⟩ := nil_bitTests.1 (h.nil m r)
  have ends : ∃ k, q.2.2 ≤ k ∨ wordOf q.1 k = 0 := ⟨_, .inl le_rfl⟩
  refine ⟨Nat.find ends, fun i lt => ?_⟩
  unfold ind; split
  · exact (bits r i lt).resolve_left fun e => Nat.find_min ends ‹_› (.inr e)
  obtain le := Nat.le_of_not_lt ‹_›
  induction i, le using Nat.le_induction with
  | base => exact (Nat.find_spec ends).resolve_left lt.not_ge
  | succ i le ih => simpa [ih (by omega) le.not_gt, add_comm] using (down ⟨named, by omega⟩).2 i (by omega)
theorem _root_.Readable.Area.Labelled.padded (h : x.Labelled) (few : x.tensors.length < prime) : x.Padded := by
  rintro - q m t lt b u v e two
  obtain ⟨hot, any, h⟩ := h t lt; obtain ⟨bits, all⟩ := h b u; obtain ⟨y, is⟩ := one_hot hot any few
  obtain ⟨i, here⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
  rw [is _ i]; split; swap; · exact zero_mul _
  rw [sum_eq_zero fun s m => by
    obtain ⟨a, c⟩ := mem_filter.1 m
    rw [is s (mem_range.1 a), if_neg]; rintro rfl; cases ‹_ = some q.2›; rw [getElem!_pos x.tensors _ i, here] at c; omega] at all
  obtain a | a := bits 0 two_pos <;> obtain c | c := bits 1 one_lt_two <;> rw [a, c] at all <;> first | exact absurd all (by decide) | skip
  interval_cases e <;> simp [a, c]
/-- A tile has at most one tensor. -/
theorem marks_one (h : x.tile > 0 → x.Labelled) (few : x.tensors.length < prime) (one : (x.tensors.map (·.2)).Nodup) {t} (lt : t < x.tiles) :
    ∃ y : Option ℕ, ∀ i < x.tensors.length, x.mark i t = if y = some i then 1 else 0 := by
  unfold Area.mark; split
  · exact one_hot (h ‹_› t lt).1 (h ‹_› t lt).2.1 few
  have e a k : ∑ j ∈ range k, (if t = a + j then 1 else 0 : F) = _ := (sum_congr rfl fun _ _ => (mul_one _).symm).trans (sum_shift a t fun _ => 1)
  refine pick_one (fun i _ => ?_) fun i a j b => ?_ <;> simp only [e]
  · split; exacts [.inr rfl, .inl rfl]
  have := (places_apart (a := 0) (((List.sortBy_perm (r := (·.1 ≥ ·.1)) ..).map _).nodup_iff.2 one)).2 _ (List.mem_sortBy.2 (List.getElem_mem a)) _
    (List.mem_sortBy.2 (List.getElem_mem b))
  simp only [Area.starts, getElem!_pos, a, b, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  intro u v; by_contra ne
  have := this fun e => ne ((one.getElem_inj_iff (hi := by simpa) (hj := by simpa)).1 (by simpa using e))
  dsimp only at this; omega
theorem once_marks : AtOnce (tileMarks.V x) fun hot => ∀ i < x.tensors.length, ∀ t < x.tiles, hot i t = x.mark i t := by
  unfold tileMarks.V Area.mark; split
  exacts [once_labels.bind fun _ h => .pure fun i a t b => (h.2.2 t b).1 i a, .pure fun _ _ _ _ => rfl]
theorem once_newMask {name} : AtOnce (newMask.V name 1) fun m => Mask.entry.V m 0 = wordOf s!"mask/{name}" 0 := by
  refine once_firstWord.bind fun first ⟨e, _⟩ => AtOnce.bind (.pure (p := (· = _)) rfl) ?_; rintro _ rfl
  exact AtOnce.require.bind fun _ _ => .pure (by simp only [wordOf, firstOf, e]; rfl)
theorem once_allWords : AtOnce allWords.V fun l => (∀ y ∈ l, ∀ e ∈ bitTests.V y.1 y.2.1.shape.head! (y.2.1 [·]), Nil e) ↔
    ∀ q ∈ tested Setting.parameters, ∀ e ∈ bitTests.V q.1 q.2.2 (wordOf q.1), Nil e := by
  refine (AtOnce.mapM (r := fun q y => (∀ e ∈ bitTests.V y.1 y.2.1.shape.head! (y.2.1 [·]), Nil e) ↔ ∀ e ∈ bitTests.V q.1 q.2.2 (wordOf q.1), Nil e)
    fun q _ => once_word.bind fun w ⟨e, h⟩ => .pure ?_).mono fun l h => by generalize tested _ = t at *; induction h <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, *]
  simp only [nil_bitTests, e, List.head!_cons]
  refine and_congr (by simp +contextual [h]) (and_congr (imp_congr_right fun _ => and_congr ?_ ?_) (imp_congr_right fun _ => ?_)) <;>
    exact forall₂_congr fun i _ => by rw [h, h] <;> omega
/-- The weights for its length, if there are any, don't cancel the vector. -/
def Uncancelled (T : Assoc ℕ ArrV) (e : ℕ × (ℕ → F)) : Prop := ∀ w ∈ T[e.1]?, ∑ i ∈ range e.1, w [i] * e.2 i ≠ 0
section
variable [j : Judge] {m m' : StateT (Assoc ℕ ArrV) V Unit} {P P' : Prop}
/-- Tests under shared weights. If P fails, some vector that isn't 0 is not ok, and the weights see it. -/
def Aims (m : StateT (Assoc ℕ ArrV) V Unit) (P : Prop) : Prop := ∃ ok : ℕ × (ℕ → F) → Prop, ((∀ e, ¬ Nil e → ok e) → P) ∧
  ∀ e, ¬ Nil e → ∀ T s (W : F), State.Fine s → (Sure → W = 0 → Uncancelled T e) → wp m (T, s) fun _ p =>
    ∃ δ : F, Gains s p.2 (fun _ => δ) ∧ (P → δ = 0) ∧ (Sure → W + δ = 0 → W = 0 ∧ Uncancelled p.1 e ∧ ok e)
theorem Aims.tests (h : Aims m P) : Probes (m.run' {}) P := fun s W fine => by
  obtain ⟨ok, good, h⟩ := h
  obtain ⟨e, ne, back⟩ : ∃ e, ¬ Nil e ∧ (ok e → P) := by
    by_contra no; push Not at no; exact (no _ some_aim).2 (good fun e ne => (no e ne).1)
  exact wp_run' (wp_mono (h e ne _ s W fine fun _ _ => nofun) fun _ _ ⟨δ, g, a, b⟩ => ⟨trivial, δ, g, a, fun u v => ⟨(b u v).1, back (b u v).2.2⟩⟩)
theorem Aims.congr (h : Aims m P) (e : P ↔ P') : Aims m P' := propext e ▸ h
theorem Aims.bind (h : Aims m P) (g : Aims m' P') : Aims (m >>= fun _ => m') (P ∧ P') := by
  obtain ⟨ok, good, h⟩ := h; obtain ⟨ok', good', g⟩ := g
  refine ⟨fun e => ok e ∧ ok' e, fun a => ⟨good fun e ne => (a e ne).1, good' fun e ne => (a e ne).2⟩, fun e ne T s W fine pre => ?_⟩
  exact wp_then (h e ne T s W fine pre) fun _ p ⟨δ, G, a, b⟩ => wp_mono (g e ne p.1 p.2 (W + δ) G.fine fun u v => (b u v).2.1) fun _ _ ⟨δ', G', a', b'⟩ =>
    ⟨δ + δ', G.trans G', fun p => by rw [a p.1, a' p.2, add_zero], fun u v =>
      have := b' u (add_assoc W .. ▸ v); ⟨(b u this.1).1, this.2.1, (b u this.1).2.2, this.2.2⟩⟩
theorem Aims.forM {α} {l : List α} {f : α → _} {P : α → Prop} (h : ∀ a ∈ l, Aims (f a) (P a)) : Aims (l.forM f) (∀ a ∈ l, P a) := by
  induction l with
  | nil => exact ⟨⊤, fun _ => nofun, fun _ _ _ _ _ fine pre => wp_pure ⟨0, .refl fine, fun _ => rfl, fun u v => by simp_all⟩⟩
  | cons a l ih => exact ((h a (.head _)).bind (ih fun a m => h a (.tail _ m))).congr List.forall_mem_cons.symm
theorem Aims.once {α} {m : V α} {p f} (h : AtOnce m p) (g : ∀ a, p a → Aims (f a) P) : Aims (StateT.lift m >>= f) P := by
  obtain rfl | ⟨a, rfl, u⟩ := h
  · exact ⟨⊥, fun a => (a _ some_aim).elim, fun _ _ _ _ _ _ _ => wp_bind (wp_lift wp_fail)⟩
  · exact (g a u).imp fun _ => .imp_right fun h e ne T s W fine pre => wp_bind (wp_lift (wp_pure (h e ne T s W fine pre)))
theorem wp_coin_if {s C} (c a : F) (h : ∀ (k : CoinV) u o, (Sure → c + k.val 0 * a = 0 → c = 0 ∧ a = 0) → C k (s.at u o)) : wp (V.coins 1 (degreeRisk 1)) s C :=
  wp_batch_if (J := Unit) (fun _ => c) (fun _ _ => a) fun k u o e luck => h k u o (by simpa [CoinV.entry, e] using luck)
theorem wp_coinBox_if {s shape apart Q} (c : F) (a : Values) (h : ∀ (W : ArrV) u o,
    (Sure → c + overAll shape (fun l => W l * a l) = 0 → c = 0 ∧ ∀ l, InBox l shape → a l = 0) → Q W (s.at u o)) : wp (coinArray.V shape apart) s Q := by
  by_cases e : j = strict
  · subst e; exact wp_coinBox (J := Unit) (fun _ => c) (fun _ => a) fun k u o _ y => h k u o fun _ z => y (fun _ => z) ()
  · exact wp_bind (wp_coins_all fun k u o _ _ => wp_pure (h _ u o (absurd · e)))
/-- New weights see the aim if W is 0, and otherwise don't let a cancel W but entry by entry. -/
theorem wp_weightsFor {T s n e Q} (ne : ¬ Nil e) (W : F) (a : ℕ → F) (pre : Sure → W = 0 → Uncancelled T e)
    (h : ∀ (w : ArrV) u o, (Sure → W = 0 → Uncancelled (T.insert n w) e) →
      (w ∈ T[n]? ∨ T[n]? = none ∧ (Sure → W ≠ 0 → W + ∑ i ∈ range n, w [i] * a i = 0 → ∀ i < n, W + a i = 0)) → Q w (T.insert n w, State.at s u o)) :
    wp (weightsFor.V n) (T, s) Q := by
  have sees w (new : Sure → W = 0 → e.1 = n → ∑ i ∈ range n, ArrV.entry w [i] * e.2 i ≠ 0) (u v) : Uncancelled (T.insert n w) e := fun y m => by
    rw [Option.mem_def, Assoc.get?_insert] at m; split at m
    exacts [by cases m; subst n; exact new u v rfl, pre u v y m]
  refine wp_bind (wp_get (wp_bind (wp_getDM (fun no => wp_bind (wp_lift (wp_eqCoins_if (J := Unit) (fun _ => W) (fun _ => if W = 0 then e.2 else a)
    fun w _ u o _ luck => wp_pure ?_))) fun w old => ?_))) <;> refine wp_bind (wp_modifyGet (wp_pure ?_))
  · exact h w u o (sees w fun u v len z => ne fun i lt => by simpa [v] using luck u (by simpa [v] using z) () i (len ▸ lt))
      (.inr ⟨no, fun u v => by simpa [v] using luck u⟩)
  · exact h w _ _ (sees w fun u v len => by subst len; exact pre u v w old) (.inl old)
theorem aims_zero {n e} : Aims (testZero.V n e) (Nil (n, e)) := by
  refine ⟨(· ≠ (n, e)), fun h => not_not.1 fun ne => h _ ne rfl, fun aim ne T s W fine pre => ?_⟩
  refine wp_bind (wp_lift (wp_coin_if W (if W = 0 then 1 else T[n]?.elim (e 0) fun w => ∑ i ∈ range n, w [i] * e i) fun k u o luck => ?_))
  refine wp_bind (wp_weightsFor ne W (k.val 0 * e ·) pre fun w u o sees how => wp_lift (wp_mono (wp_addKnown (by exact fine)) fun _ _ g => ?_))
  refine ⟨_, g.at.at, fun p => sum_eq_zero fun i m => by rw [show e i = 0 from p i (mem_range.1 m), mul_zero], fun sure z => ?_⟩
  simp only [mul_assoc, ← mul_sum] at z
  have W0 : W = 0 := not_not.1 fun no => no (luck sure ?_).1
  · refine ⟨W0, sees sure W0, ?_⟩
    rintro rfl
    refine sees sure W0 w (by simp) ?_
    simpa [W0, show k.val 0 ≠ 0 by simpa [W0] using luck sure] using z
  rw [if_neg no]
  obtain old | ⟨new, luck⟩ := how; · rwa [old]
  obtain _ | n := n; · simp [no] at z
  rw [new]; exact luck sure no (by simpa only [mul_left_comm _ (k.val 0), ← mul_sum] using z) 0 n.zero_lt_succ
theorem aims_labels : Aims (testLabels.V x) x.Labelled := Aims.once once_labels fun y ⟨_, _, is⟩ => by
  let n := x.tensors.length; let bits := x.bits - x.tile; let bit (e : F) := e * e - e
  let A s t := bit (x.hot s t); let B t := bit (∑ s ∈ range n, x.hot s t); let C k e t := bit (x.digit k e t)
  let D k t := x.digit k 0 t + x.digit k 1 t + ∑ s ∈ range n with k < x.tensors[s]!.1 - x.tile, x.hot s t - 2
  let All (p : (ℕ → F) → Prop) := (∀ s < n, p (A s)) ∧ p B ∧ ∀ k < bits, (∀ e < 2, p (C k e)) ∧ p (D k)
  have mono {p q} (h : All p) (g : ∀ f, p f → q f) : All q :=
    ⟨fun s a => g _ (h.1 s a), g _ h.2.1, fun k a => ⟨fun e b => g _ ((h.2.2 k a).1 e b), g _ (h.2.2 k a).2⟩⟩
  have iff : x.Labelled ↔ All fun f => Nil (x.tiles, f) := by
    simp only [Area.Labelled, All, Nil, A, B, C, D, bit, bit_iff]; simp only [sub_eq_zero]
    exact ⟨fun h => ⟨fun s a t b => (h t b).1 s a, fun t b => (h t b).2.1, fun k a => ⟨fun e c t b => ((h t b).2.2 k a).1 e c, fun t b => ((h t b).2.2 k a).2⟩⟩,
      fun h t b => ⟨fun s a => h.1 s a t b, h.2.1 t b, fun k a => ⟨fun e c => (h.2.2 k a).1 e c t b, (h.2.2 k a).2 t b⟩⟩⟩
  refine ⟨fun aim => All fun f => aim ≠ (x.tiles, f), fun h => iff.2 ⟨fun s a => by_contra fun ne => (h _ ne).1 s a rfl, by_contra fun ne => (h _ ne).2.1 rfl,
    fun k a => ⟨fun e b => by_contra fun ne => ((h _ ne).2.2 k a).1 e b rfl, by_contra fun ne => ((h _ ne).2.2 k a).2 rfl⟩⟩, fun aim ne T s W fine pre => ?_⟩
  refine wp_bind (wp_weightsFor ne W 0 pre fun w _ _ sees _ => wp_bind (wp_lift (wp_define fun any _ isAny => ?_)))
  let dot (f : ℕ → F) := ∑ t ∈ range x.tiles, w [t] * f t
  refine wp_bind (wp_lift (wp_batch_if (J := Unit) (fun _ => W) (fun _ s => dot (A s)) fun a _ _ _ la => ?_))
  refine wp_bind (wp_lift (wp_coin_if (W + ∑ s ∈ range n, a s * dot (A s)) (dot B) fun b _ _ lb => ?_))
  refine wp_bind (wp_lift (wp_coinBox_if (W + ∑ s ∈ range n, a s * dot (A s) + b.val 0 * dot B) (fun l => dot (C l[0]! l[1]!)) fun c _ _ lc => ?_))
  refine wp_bind (wp_lift (wp_batch_if (J := Unit) (fun _ => W + ∑ s ∈ range n, a s * dot (A s) + b.val 0 * dot B + overAll [bits, 2] fun l => c l * dot (C l[0]! l[1]!))
    (fun _ k => dot (D k)) fun d _ _ _ ld => wp_lift (wp_mono (wp_addKnown (by exact fine)) fun _ _ g => ?_)))
  refine ⟨∑ s ∈ range n, a s * dot (A s) + b.val 0 * dot B + overAll [bits, 2] (fun l => c l * dot (C l[0]! l[1]!)) + ∑ k ∈ range bits, d k * dot (D k),
    g.at.at.at.at.at.congr fun _ => ?_, fun p => ?_, fun sure z => ?_⟩
  · have smul c f : c * dot f = dot (c * f ·) := by simp only [dot, mul_sum, mul_left_comm]
    have swap m (f : ℕ → ℕ → F) : ∑ k ∈ range m, dot (f k) = dot fun t => ∑ k ∈ range m, f k t := by simp only [dot, mul_sum]; exact sum_comm
    have add f g : dot f + dot g = dot fun t => f t + g t := by simp only [dot, mul_add, sum_add_distrib]
    simp only [overAll_cons, overAll_nil, List.getElem!_cons_zero, List.getElem!_cons_succ, smul, swap, add]
    refine sum_congr rfl fun t m => congrArg _ ?_
    obtain ⟨hot, digit⟩ := is t (mem_range.1 m)
    have last : (x.tensors.mapIdx fun i q => ∑ k ∈ range (q.1 - x.tile), d k * y.1 [i, t]).sum =
        ∑ k ∈ range bits, d k * ∑ s ∈ range n with k < x.tensors[s]!.1 - x.tile, x.hot s t := by
      simp only [mul_sum, sum_filter, mul_ite, mul_zero]
      rw [sum_comm, List.mapIdx_eq_ofFn, List.sum_ofFn, sum_range]
      refine sum_congr rfl fun i _ => ?_
      have le : x.tensors[i].1 ≤ x.bits := by
        rw [Area.bits, List.foldl_max]; exact le_max_of_le_right (List.le_max?_getD_of_mem (List.mem_map_of_mem (List.getElem_mem i.2)))
      rw [← sum_filter, hot i i.2, getElem!_pos x.tensors _ i.2]
      exact sum_congr (by ext; simp at le ⊢; omega) fun _ _ => rfl
    rw [last, isAny [t] (.cons (mem_range.1 m) .nil)]
    simp only [onFirst_cons, onNone_nil, sum_congr rfl fun s m => hot s (mem_range.1 m), add_sub_assoc, add_assoc, ← sum_sub_distrib, ← sum_add_distrib]
    refine congrArg₂ _ (sum_congr rfl fun s m => by rw [hot s (mem_range.1 m)]) (congrArg _ (sum_add_distrib.symm.trans (sum_congr rfl fun k m => ?_)))
    simp only [sum_range_succ, sum_range_zero, digit k (mem_range.1 m) 0 two_pos, digit k (mem_range.1 m) 1 one_lt_two, C, D, bit]; push_cast; ring
  · obtain ⟨u, v, r⟩ := mono (p := fun f => Nil (x.tiles, f)) (q := (dot · = 0)) (iff.1 p) fun f h => sum_eq_zero fun t m => by rw [show f t = 0 from h t (mem_range.1 m), mul_zero]
    have (k) (m : k < bits) : dot (C k 0) = 0 ∧ dot (C k 1) = 0 ∧ dot (D k) = 0 := ⟨(r k m).1 0 two_pos, (r k m).1 1 one_lt_two, (r k m).2⟩
    simp only [overAll_cons, overAll_nil, sum_range_succ _ 1, sum_range_one, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [sum_eq_zero, v, sum_eq_zero, sum_eq_zero] <;> simp +contextual [this, show ∀ s < n, dot (A s) = 0 from u]
  obtain ⟨z, hd⟩ := ld sure (fun _ => by simpa only [add_assoc] using z) ()
  obtain ⟨z, hc⟩ := lc sure z; obtain ⟨z, hb⟩ := lb sure z; obtain ⟨z, ha⟩ := la sure (fun _ => z) ()
  refine ⟨z, sees sure z, mono (p := (dot · = 0)) (q := fun f => aim ≠ (x.tiles, f)) ⟨ha, hb, fun k lt => ⟨fun e two => hc [k, e] (.cons lt (.cons two .nil)), hd k lt⟩⟩ ?_⟩
  rintro f h rfl; exact sees sure z w (by simp) h
end
theorem tests_words [Judge] : Probes (testWords.V areas within) (WordBits areas within) := by
  refine Aims.tests (((Aims.forM fun _ _ => aims_labels).bind (Aims.once (P := _ ∧ _) once_allWords fun l h => ?_)).congr
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩)
  refine ((Aims.forM fun _ _ => Aims.forM (P := Nil) fun _ _ => aims_zero).congr h).bind (Aims.forM fun q _ => ?_)
  refine ⟨fun _ => _, fun h => h _ some_aim, fun e _ T s W fine pre => wp_bind (wp_lift (wp_coin_if W
    (wordOf s!"mask/{q.1}" 0 * (1 - wordOf s!"mask/{q.2}" 0)) fun k _ _ luck => ?_))⟩
  obtain a | ⟨_, a, u⟩ := once_newMask (name := q.1) <;> obtain b | ⟨_, b, v⟩ := once_newMask (name := q.2) <;> rw [a, b] <;> wp_step
  exact wp_mono (wp_addKnown (by exact fine)) fun _ _ g => ⟨_, g.at, by rw [u, v, mul_assoc]; simp +contextual, fun sure z =>
    have := luck sure (by rwa [u, v, mul_assoc] at z); ⟨this.1, pre sure this.1, this.2⟩⟩
end Readable.Direct
