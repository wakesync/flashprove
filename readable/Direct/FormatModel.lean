-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format that the text states of the model is that of the function. -/
import Direct.Format
import Direct.FormatShape
import Direct.LaidFlat
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function Model
open KL.Ten (Coding Heads codeOf)
local notation "𝔽" => Direct.F
variable [Setting] [M : Model] {given : Atom.V → Prop} {U : Type} {u : Tabs 𝔽 → U} {w : Atom.V} {o : ℕ} {t f : U → ℕ → 𝔽} {K : Coding} {lines : Axes}
namespace Adds
section
variable (W : w.Weight o) (e : ∀ θ, w.entry θ = t (u θ))
include W e
theorem ranged (h : given w) {bits} : Adds given u (ranged.V w bits) (fun _ => True) fun z => Ranged bits (volume w.axes) (t z) := by
  rw [ranged.V]; split
  · exact member h e
  have : (2 : ℤ) ^ bits = 2 ^ (bits - 1) * 2 := by rw [← pow_succ]; congr; omega
  have : (0 : ℤ) < 2 ^ (bits - 1) := by positivity
  exact (between (f := fun z η => t z (index w.axes η)) (fun θ => e θ ▸ W.has θ) (by omega) (by omega)).congr fun θ => all_index (P := (Among _ _ <| t (u θ) ·)) W.axes.1 W.axes.volume_pos
/-- y holds the lines under the gauge. -/
def Gauged (u : Tabs 𝔽 → U) (t : U → ℕ → 𝔽) (K : Coding) (lines : Axes) (y : Tensor.V) : Prop := ∃ gauge columns, gauge.size = K.features ∧ volume columns = K.columns ∧
  y.axes = lines ++ gauge :: columns ∧ ∀ θ, Has y θ fun η => under K (t (u θ)) (index lines η) (η gauge) (index columns η)
theorem short (ax : w.axes = lines ++ features K) {cap looser} (some : 0 < looser) : Adds given u (short.V w K cap looser)
    (fun y => K.bars.length = 1 ∧ Gauged u t K lines y) fun z => AllShort K cap looser (volume w.axes) (t z) := by
  have c := volume_columns K; have s := (Stands.size (v := K.axis) (A := (features K).take 1)).trans K.axes.1; have v := volume_features K
  have z := K.axes; have P := W.axes; have has θ := e θ ▸ W.has θ
  have pos : ∀ b ∈ K.bars, 0 < b := by cases K <;> decide
  rw [short.V]
  generalize features K = l at *; obtain _ | ⟨feature, columns⟩ := l; · exact fail
  obtain hb | ⟨bar, hb⟩ | ⟨_, _, _, hb⟩ : K.bars = [] ∨ (∃ b, K.bars = [b]) ∨ ∃ a b l, K.bars = a :: b :: l := by rcases K.bars with _ | ⟨_, _ | _⟩ <;> simp
  all_goals rw [hb]
  · exact fail
  swap; · exact fail
  dsimp only; rw [show w.axes.take _ = lines from ax ▸ List.take_left' (by simp; omega)]
  generalize g : axis _ K.features = gauge; have gb : gauge.copy = 0 ∧ gauge.masks = [] := g ▸ ⟨rfl, rfl⟩; replace g : gauge.size = K.features := g ▸ rfl
  rw [ax] at P; simp only [ax] at has
  obtain ⟨bl, bf, bc⟩ : Bare lines ∧ _ ∧ Bare columns := by simpa only [Bare, List.forall_mem_append, List.forall_mem_cons] using P.2.1
  refine made .require fun _ small => shown (makes_numbers' (by simp [Bare, gb, bf])) fun G ⟨hG, _⟩ => shown (fun _ => (gives_stored (List.forall_mem_append.2 ⟨bl, List.forall_mem_cons.2 ⟨gb, bc⟩⟩)).mono
    fun _ _ _ k => And.intro k.1 k.2.2) fun y ⟨⟨ya, yp⟩, hy⟩ => ?_
  have Y θ := (hy θ _ (((hG.2 θ).mul (e θ ▸ W.has θ)).summed (by simp) (by simp [Bare, bf]))).congr fun η r => ax ▸
    gauged_val r g c P.1 (by simpa using hG.proper.1) (by simpa using s)
  have n := yp.1.of_append_right; have one : K.bars.length = 1 := by rw [hb]; rfl
  have F θ := (Y θ).fix (n := K.parts.length) (yp.of_sub (List.nodup_singleton gauge) (by simp))
  have most : (4096 * volume columns * bar * looser : ℤ) = strayBound K looser := by simp [strayBound, hb, ← c, mul_assoc]
  replace small := of_decide_eq_true small
  have six : (limbsFor (max cap (128 ^ 5))).size = 6 := by
    have := Nat.size_le.2 (show (max cap (128 ^ 5)).toNat < 2 ^ 42 by omega); have := Nat.lt_size.2 (show 2 ^ 35 ≤ (max cap (128 ^ 5)).toNat by omega)
    simp only [limbsFor, axis, ceilDiv]; omega
  have few : (limbsFor (strayBound K looser)).size = ((strayBound K looser).size + 6) / 7 := by
    have := Nat.size_pos.2 (show 0 < strayBound K looser from Nat.mul_pos (by omega) (Nat.mul_pos (pos _ (by simp [hb])) some))
    simp only [limbsFor, axis, ceilDiv, Int.toNat_natCast]; omega
  rw [most]
  refine ((notNegative (f := fun z η => _ - ∑ a ∈ _, ∑ c ∈ _, under K (t z) (index lines η) a c * under K (t z) (index lines η) a c) fun θ => Has.intCast.sub ((((Y θ).mul (Y θ)).summed n (List.forall_mem_cons.2 ⟨gb, bc⟩)).congr fun η r => squares_val r g c yp.1)).bind fun _ _ =>
    (notNegative (f := fun z η => _ - ∑ c ∈ _, under K (t z) (index lines η) _ c * under K (t z) (index lines η) _ c) fun θ => Has.intCast.sub ((((F θ).mul (F θ)).summed n.of_cons bc).congr fun η r => across_val r g c yp.1 one)).bind fun _ _ =>
    pure ⟨rfl, gauge, columns, g, c, ya, Y⟩).congr fun θ => ?_
  have L := P.of_sub P.1.of_append_left (List.subset_append_left ..)
  rw [AllShort, ax, Direct.volume_append, v, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega)), ← all_index L.1 L.volume_pos]
  simp only [Once.Short, six, few, forall_and, and_true, Int.cast_natCast]
end
theorem withinReach {heads : Axes} {y first Q often} (h : Gauged u t K (heads ++ pair :: coordinate) y)
    (hf : ∀ θ, Has first θ fun η => f (u θ) (index (heads ++ pair :: coordinate) η)) :
    Adds given u (withinReach.V y heads Q often first) (fun _ => True) fun z => AllReach Q K often (volume heads) (t z) (f z) := by
  obtain ⟨gauge, columns, g, c, ya, Y⟩ := h
  have P := ya ▸ (Y 0).1.axes
  rw [withinReach.V]; dsimp only; simp only [ya, List.drop_left, List.map_cons]
  have like (s : String) : Bare ((pair :: coordinate).map fun a => axis (s ++ a.name) a.size) ∧ sizes (pair :: coordinate) = sizes ((pair :: coordinate).map fun a => axis (s ++ a.name) a.size) :=
    ⟨List.forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩, by simp [sizes, axis]⟩
  obtain ⟨bb, sb⟩ := like "column_"; obtain ⟨bd, sd⟩ := like "inner_"; rw [sb] at sd; rw [List.map_cons] at bb sb bd sd sd
  have vol := volume_coordinate; have two : pair.size = 2 := rfl
  generalize axis ("column_" ++ _) _ = b, axis ("inner_" ++ _) _ = d, coordinate.map (fun a => axis ("column_" ++ a.name) _) = B, coordinate.map (fun a => axis ("inner_" ++ a.name) _) = D at *
  clear like; generalize pair = a, coordinate = A at *
  obtain ⟨⟨bh, ba⟩, bg⟩ : (Bare heads ∧ Bare (a :: A)) ∧ Bare (gauge :: columns) := by simpa only [Bare, List.forall_mem_append] using P.2.1
  have zip {A B : Axes} (s : sizes A = sizes B) : ∀ p ∈ A.zip B, p.1.size = p.2.size := fun p m => List.forall₂_zip (List.forall₂_map_left_iff.1 (List.forall₂_map_right_iff.1 (List.forall₂_eq_eq_eq ▸ s))) m
  have outer {x θ φ} (h : Has x θ φ) := h.mul (h.rename ba bb (zip sb))
  have app {A B} (x : Bare A) (y : Bare B) : Bare (A ++ B) := List.forall_mem_append.2 ⟨x, y⟩
  refine made .require fun _ r => made (makes_numbers' (app bh ba)) fun scale ⟨hs, _⟩ => shown (makes_numbers' bh) fun room ⟨hr, many⟩ =>
    shown (makes_marks (app ba bb)) fun eye he => ?_
  obtain ⟨dvd, n⟩ := of_decide_eq_true r
  have p := hr.proper.volume_pos; have pos : (0 : ℤ) < 2 ^ (Q.bits + 4) := by positivity
  have vb : volume (b :: B) = 128 := (congrArg List.prod sb).symm.trans (volume_cons.trans (by rw [two, vol]))
  have b2 : b.size = 2 := (List.cons.inj sb).1.symm.trans two; have vB : volume B = 64 := by rw [volume_cons, b2] at vb; omega
  have all : volume (heads ++ a :: A ++ b :: B) = volume heads * 128 * 128 := by rw [Direct.volume_append, Direct.volume_append, vb, volume_cons, two, vol]
  have at' (η) : index (heads ++ a :: A ++ b :: B) η = 128 * (64 * (2 * index heads η + η a) + index A η) + (64 * η b + index B η) := by
    simp only [index_append, index, vb, vB, volume_cons, two, vol, b2]; ring
  have lt {η} (r : InRange η) : index heads η < volume heads ∧ η a < 2 ∧ index A η < 64 ∧ η b < 2 ∧ index B η < 64 :=
    ⟨index_lt r p, two ▸ r a (by omega), vol ▸ index_lt r (by omega), b2 ▸ r b (by omega), vB ▸ index_lt r (by omega)⟩
  have limbs : (limbsFor (2 ^ (Q.bits + 1))).size = Q.limbs := by
    simp only [limbsFor, axis, ceilDiv, Heads.limbs, show ((2 : ℤ) ^ (Q.bits + 1)).toNat = 2 ^ (Q.bits + 1) by norm_cast, Nat.size_pow]; omega
  have some : 0 < volume (heads ++ a :: A ++ b :: B) := by rw [all]; omega
  refine number (app (app bh ba) bb) (fun _ x r hx only => between (f := fun (z : U × (Place → 𝔽)) η => rest Q K often (index heads η) (fun p c => under K (t z.1) (64 * (2 * index heads η + p) + c))
    (fun p c => f z.1 (64 * (2 * index heads η + p) + c)) (fun p c u v => byIndex (heads ++ a :: A ++ b :: B) z.2 (128 * (64 * (2 * index heads η + p) + c) + (64 * u + v))) (η a) (index A η) (η b) (index B η))
    (fun θ => ((((hr.2 θ).mul (he.2 θ)).sub ((outer (hs.2 θ)).mul ((((outer (Y θ)).summed P.1.of_append_right bg).mul .intCast).add (outer (hf θ))))).sub
      ((outer ((((hx θ).congr fun _ => byIndex_eq (only dvd θ) some).sub .intCast).rename bb bd (zip sd))).summed n.of_append_left.of_append_right bd)).congr fun η r => ?_)
    (by omega) le_rfl) (fun θ r only s k h hh => ?_) fun θ k => ?_
  · simp only [decide_eq_true_eq]; exact rest_at (y := under K (t (u θ))) r g c sb sd two vol n (by simpa using many.ge) p
  · refine ⟨fun p c u v => byIndex (heads ++ a :: A ++ b :: B) r (128 * (64 * (2 * h + p) + c) + (64 * u + v)), fun p _ c _ u _ v _ => ?_⟩
    obtain ⟨η, i, -, x⟩ := exists_index n.of_append_left.of_append_left .zero (i := 128 * (64 * (2 * h + p) + c) + (64 * u + v)) (by rw [all]; omega)
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : h = index heads η ∧ p = η a ∧ c = index A η ∧ u = η b ∧ v = index B η := by have := lt i; rw [at'] at x; omega
    exact ⟨by dsimp only; rw [← x, ← byIndex_eq (only dvd) some i, ← limbs]; exact s η i, k η i⟩
  choose! root k using k
  let R i := root (i / 16384) (i / 8192 % 2) (i / 128 % 64) (i / 64 % 2) (i % 64)
  have back (h p c u v) (_ : p < 2 ∧ c < 64 ∧ u < 2 ∧ v < 64) : R (128 * (64 * (2 * h + p) + c) + (64 * u + v)) = root h p c u v := by simp only [R]; congr 1 <;> omega
  replace k {η} (r : InRange η) := have := lt r; k _ this.1 _ this.2.1 _ this.2.2.1 _ this.2.2.2.1 _ this.2.2.2.2
  refine ⟨fun η => R (index (heads ++ a :: A ++ b :: B) η), fun _ _ e => congrArg R (index_congr e), fun η r => by dsimp only; rw [at', back _ _ _ _ _ (lt r).2, limbs]; exact (k r).1, fun g e η r => ?_⟩
  have := lt r
  refine rest_congr (fun u _ v _ => ⟨?_, ?_⟩) ▸ (k r).2 <;> rw [byIndex_of e n.of_append_left.of_append_left (by rw [all]; omega), back _ _ _ _ _ (by omega)]
omit [Setting] M in
theorem all_two {A B : Axes} {P : ℕ → ℕ → Prop} (p : Proper (A ++ B)) : (∀ η, InRange η → P (index A η) (index B η)) ↔ ∀ i < volume A, ∀ j < volume B, P i j := by
  have v := Direct.volume_append ▸ p.volume_pos
  refine ⟨fun h i a j b => ?_, fun h η r => h _ (index_lt r (Nat.pos_of_mul_pos_right v)) _ (index_lt r (Nat.pos_of_mul_pos_left v))⟩
  obtain ⟨η, r, -, rfl⟩ := exists_index p.1.of_append_left .zero a; obtain ⟨ξ, s, e, rfl⟩ := exists_index p.1.of_append_right r b
  exact index_congr (fun v m => e v (List.disjoint_of_nodup_append p.1 m)) ▸ h ξ s

local notation "Z" => String → ℕ → 𝔽
variable {weight : String → Atom.V} (h : ∀ x ∈ booked, given (weight x.1) ∧ (weight x.1).axes = x.2 ∧ ∃ o, (weight x.1).Weight o)
include h
/-- **The model's format.** -/
theorem model : Adds given (fun θ name => (weight name).entry θ) (model.V weight) (fun _ => M.settings.ok ∧ Taken M.settings)
    fun z => Flat M.settings fun i key => z (textName i key) := by
  obtain ⟨gh, ah, _, wh⟩ := h _ booked_head; obtain ⟨ge, ae, _, we⟩ := h _ booked_embedding; dsimp only at *
  refine made .require fun _ r => ?_
  obtain ⟨ok, cut, vh⟩ := of_decide_eq_true r; obtain ⟨vc, ve, vl, -⟩ := of_decide_eq_true cut
  have block {L j} (m : (L, j) ∈ M.settings.layers.toList.zipIdx) : j < M.settings.layers.size ∧ M.settings.block (j + 1) = L := by
    have := List.mem_zipIdx' m; simp_all [KL.Ten.Settings.block]
  have P := ah ▸ wh.axes; have rows : headLines = headLines.dropLast ++ [lane] := rfl
  refine congr (bind (forIn (Q := fun _ => True) fun (x : (ℕ → Bool) × ℕ) _ => made (makes_marks fun v m => P.2.1 v (List.mem_append_left _ (List.dropLast_subset _ m))) fun _ a =>
      made (makes_marks Names.bare) fun _ b => bind (rule (f := fun (z : Z) η => (if x.1 (index _ η) then 1 else 0) * (if decide (x.2 ≤ index _ η) then 1 else 0) * z "head/lines" (index _ η))
        fun θ => ((a.2 θ).mul (b.2 θ)).mul (wh.has θ)) fun _ _ => pure ⟨rfl, trivial⟩) fun _ _ =>
    bind (forIn (Q := fun x : _ × ℕ => (KL.Ten.shorts M.settings (x.2 + 1) = [] ∧ KL.Ten.columns M.settings (x.2 + 1) = [] ∧ KL.Ten.spreads M.settings (x.2 + 1) = []) ∧
      (∀ Q ∈ [(M.settings.block (x.2 + 1)).q, (M.settings.block (x.2 + 1)).k], Q.bits ≤ 41 ∧ KL.Ten.within Q.reach (2 ^ 41)) ∧ ∀ q ∈ KL.Ten.caps M.settings (x.2 + 1), (codeOf q.gauge).bars.length = 1)
      (C := fun (x : _ × ℕ) (z : Z) => ∀ y ∈ Once.pieces M.settings x.1, Once.Piece M.settings (fun key => z (textName (x.2 + 1) key)) (x.2 + 1) y.1 y.2.1 y.2.2) fun ⟨L, j⟩ m => made .require fun _ none => made .require fun _ reach => ?_) fun _ taken =>
    bind (ranged (t := fun z : Z => z _) we (fun _ => rfl) ge) fun _ _ => bind (ranged (t := fun z : Z => z _) wh (fun _ => rfl) gh) fun _ _ =>
    bind (short (t := fun z : Z => z _) wh (fun _ => rfl) ah four_pos) fun _ q => pure ⟨ok, ?_⟩) fun θ => ?_
  · obtain ⟨hj, rfl⟩ := block m
    refine congr (bind (forIn (C := fun (y : String × Axes × ℕ) (z : Z) => Once.Piece M.settings (fun key => z (textName (j + 1) key)) (j + 1) y.1 (volume y.2.1) y.2.2)
      (Q := fun y : String × Axes × ℕ => ∀ q ∈ (KL.Ten.caps M.settings (j + 1)).find? (·.key = y.1), (codeOf q.gauge).bars.length = 1) fun y k => ?_) fun _ q =>
      pure ⟨rfl, by simpa using none, of_decide_eq_true reach, caps_found q⟩) fun _ => by simp only [← pieces_eq cut vh, List.forall_mem_map, and_true]
    obtain ⟨g, a, _, W⟩ := h _ (booked_layer m k); obtain ⟨-, a', _, W'⟩ := h _ (booked_layer (x := ("first_k", keyAxes, 23)) m (by simp [layerTensors])); dsimp only at *
    refine congr (bind (ranged (t := fun z : Z => z _) W (fun _ => rfl) g) fun _ _ => bind (forIn (C := fun q (z : Z) => Asked M.settings (fun key => z (textName (j + 1) key)) (j + 1) y.1 (volume y.2.1) q)
      (Q := fun q : KL.Ints.Cap => (codeOf q.gauge).bars.length = 1) fun q mq => ?_) fun _ q => pure ⟨rfl, fun x m => q x (Option.mem_toList.2 m)⟩)
      fun _ => by simp only [and_true, a, Option.mem_toList]; rfl
    replace mq := Option.mem_toList.1 mq
    obtain ⟨lines, l, lq, lk⟩ := cap_axes y k q mq
    refine congr (bind (short (t := fun z : Z => z _) W (fun _ => rfl) (a.trans l) one_pos) fun x ⟨one, G⟩ =>
      when (fun c => withinReach (heads := Model.query :: heads) (f := 0) (by rwa [lq c.1] at G) fun _ => Has.ofNat.congr (by simp))
        (when (fun c => withinReach (heads := heads) (by rwa [lk c.1] at G) (f := fun z : Z => z (textName (j + 1) "first_k")) fun θ => ?_) (pure ⟨rfl, one⟩))) fun _ => by rw [and_true, a, volume_cons, vh]; rfl
    have e : s!"layer{j}/first_k" = s!"layer{j}/{"first_k"}" := by simp only [String.append_assoc]; rfl
    exact e ▸ a' ▸ W'.has θ
  · have t j (hj : j < M.settings.layers.size) := taken (M.settings.layers[j], j) (by simp [List.mem_zipIdx_iff_getElem?])
    exact ⟨fun j hj => (t j hj).1, fun j hj => (t j hj).2.2, q.1, fun j hj => (t j hj).2.1⟩
  have vo : volume ownedLines = dims.lines := ve
  have past := all_two (P := fun v c => dims.used ≤ v → (weight "head/lines").entry θ (volume (features M.settings.code) * v + c) = 0) P
  simp only [ah, ae, Direct.volume_append, vo, vl, vc, volume_features, and_true, List.forall_mem_cons] at past ⊢
  refine Iff.trans (and_congr (Iff.trans ?_ past) (and_congr_left' ?_)) ⟨fun x => ⟨fun v a b c d => x.1 v a c d b, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩, fun x => ⟨fun v a c d b => x.1 v a b c d, x.2, x.3, x.4, x.5⟩⟩
  · simp only [← forall_and, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine forall₂_congr fun η r => ?_
    have : η lane < 32 := r _ (by decide)
    rw [index_append, volume_features, show index headLines η = 32 * index headLines.dropLast η + η lane from (congrArg (index · η) rows).trans (index_append.trans (by simp [lane, axis]))]
    generalize Atom.V.entry .. = x; by_cases z : x = 0 <;> simp [z]; omega
  · exact ⟨fun k j hj => k (M.settings.block (j + 1), j) (by simp [List.mem_zipIdx_iff_getElem?, KL.Ten.Settings.block, hj]), fun k x m => (block m).2 ▸ k _ (block m).1⟩
end Adds
omit M in
/-- A whole format, from the empty one. -/
theorem Adds.whole [Outline] {m Q C advice} (h : Adds given u m Q C) (apart : ∀ w, given w → ∃ o ≠ advice, w.Weight o)
    (sees : ∀ θ θ', (∀ i ≠ advice, θ' i = θ i) → u θ' = u θ) : Makes (m ⟨advice, 0, #[], #[]⟩) fun y : Unit × V => Q y.1 ∧ y.2.Fine given ∧ y.2.advice = advice ∧
      ∀ θ, (y.2.Holds θ → C (u θ)) ∧ (C (u θ) → ∃ θ', (∀ i ≠ advice, θ' i = θ i) ∧ y.2.Holds θ') :=
  (h _ ⟨by simp, by simp, rfl, apart⟩ fun _ _ e => sees _ _ fun i n => funext fun l => e i l (absurd · n)).mono fun _ ⟨q, p, t⟩ => ⟨q, p, t.advice, fun θ =>
    ⟨fun k => (t.sound θ k).2, fun c => (t.fill θ c).imp fun _ k => ⟨fun i n => funext fun l => k.1 i l (absurd · n), k.2 _ (fun _ _ _ => rfl) ⟨by simp, by simp⟩⟩⟩⟩
/-- **The text's format holds, with some advice, just if the tensors T have the function's.** -/
theorem model_format {weight : String → Atom.V} {advice} (h : ∀ x ∈ booked, given (weight x.1) ∧ (weight x.1).axes = x.2)
    (apart : ∀ w, given w → ∃ o ≠ advice, w.Weight o) (other : ∀ name, (weight name).reads.headD 0 ≠ advice) :
    Makes (model.V weight ⟨advice, 0, #[], #[]⟩) fun y => y.2.Fine given ∧ y.2.advice = advice ∧ ∀ θ T, Laid M.settings T (fun i key => (weight (textName i key)).entry θ) →
      (y.2.Holds θ → (KL.Ends.Model.ofTen M.settings).Format T) ∧ ((KL.Ends.Model.ofTen M.settings).Format T → ∃ θ', (∀ i ≠ advice, θ' i = θ i) ∧ y.2.Holds θ') :=
  ((Adds.model fun x m => ⟨(h x m).1, (h x m).2, (apart _ (h x m).1).imp fun _ => And.right⟩).whole apart
    fun _ _ e => funext₂ fun name _ => congrFun (e _ (other name)) _).mono fun _ ⟨⟨ok, t⟩, p, a, k⟩ => ⟨p, a, fun θ _ l => by
      rw [format_iff ok t l.small, flat_iff ok t l]; exact k θ⟩
end Readable.Format
