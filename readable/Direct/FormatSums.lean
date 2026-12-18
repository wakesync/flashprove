-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sums of the format's constraints, on the axes of the text. -/
import Direct.FormatFlat
import Direct.Match
namespace Readable.Direct.Once
open Finset Function KL.Ten
local notation "F" => ZMod Readable.prime
variable {A B : Axes} {η : Place} {f : Place → F} {v : Axis}

theorem all_index {P : ℕ → Prop} (n : A.Nodup) (p : 0 < volume A) : (∀ η, InRange η → P (index A η)) ↔ ∀ i < volume A, P i :=
  ⟨fun h _ m => let ⟨_, r, _, e⟩ := exists_index n .zero m; e ▸ h _ r, fun h _ r => h _ (index_lt r p)⟩
open Classical in
/-- f as a function of the index. -/
noncomputable def byIndex (A : Axes) (f : Place → F) (i : ℕ) : F := if c : ∃ η, InRange η ∧ index A η = i then f c.choose else 0
theorem byIndex_eq (h : ReadsOnly f (· ∈ A)) (p : 0 < volume A) (r : InRange η) : f η = byIndex A f (index A η) :=
  have c : ∃ ξ, InRange ξ ∧ index A ξ = index A η := ⟨η, r, rfl⟩
  (h _ _ (index_inj r c.choose_spec.1 p c.choose_spec.2.symm)).trans (by rw [byIndex, dif_pos c])
theorem byIndex_of {g : ℕ → F} (h : ∀ η, InRange η → f η = g (index A η)) (n : A.Nodup) {i} (m : i < volume A) : byIndex A f i = g i := by
  have c : ∃ ξ, InRange ξ ∧ index A ξ = i := (exists_index n .zero m).imp fun _ k => ⟨k.1, k.2.2⟩
  rw [byIndex, dif_pos c, h _ c.choose_spec.1, c.choose_spec.2]
theorem factors (h : ReadsOnly f (· ∈ A)) (p : 0 < volume A) : ∃ g : ℕ → F, ∀ η, InRange η → f η = g (index A η) := ⟨_, fun _ => byIndex_eq h p⟩
theorem sum_two {g : ℕ → ℕ → F} (n : (v :: A).Nodup) (r : InRange η) (h : ∀ ξ, InRange ξ → (∀ a ∉ v :: A, ξ a = η a) → f ξ = g (ξ v) (index A ξ)) :
    sumOn (v :: A) f η = ∑ i ∈ range v.size, ∑ j ∈ range (volume A), g i j :=
  sum_congr rfl fun i m => sumOn_index n.of_cons (r.update (mem_range.1 m)) fun ξ s u => by
    rw [h ξ s fun a x => (u a fun y => x (.tail _ y)).trans (update_of_ne (fun y => x (by simp [y])) ..), u v (List.nodup_cons.1 n).1, update_self]
theorem index_update (h : v ∉ A) (i) : index A (update η v i) = index A η := index_congr fun _ m => update_of_ne (by rintro rfl; exact h m) ..
/-- The new name of a variable. -/
abbrev named (A B : Axes) (v : Axis) : Axis := ((A.zip B).lookup v).getD v
theorem named_off (h : v ∉ A) : named A B v = v := by
  rw [named, List.lookup_eq_none_iff.2 fun p m => by simpa using ne_of_mem_of_not_mem (List.of_mem_zip m).1 h |>.symm]; rfl
theorem index_named (n : A.Nodup) (s : sizes A = sizes B) : index A (η ∘ named A B) = index B η := by
  induction A generalizing B with
  | nil => cases B; exacts [rfl, nomatch s]
  | cons a A ih =>
    obtain _ | ⟨b, B⟩ := B; · cases s
    have s := (List.cons.inj s).2
    rw [index, index, ← ih n.of_cons s, show volume A = volume B from congrArg List.prod s]
    refine congrArg₂ _ (by simp [named]) (index_congr fun x m => ?_)
    have : (x == a) = false := by simpa using ne_of_mem_of_not_mem m (List.nodup_cons.1 n).1
    simp [named, List.lookup, this]
theorem index_named_off {C : Axes} (h : ∀ v ∈ C, v ∉ A) : index C (η ∘ named A B) = index C η := index_congr fun v m => congrArg η (named_off (h v m))

/-- The number whose limbs lie along the axis v. -/
def spelled (A : Axes) (v : Axis) (t : ℕ → F) (η : Place) : F := ∑ k ∈ range v.size, 128 ^ k * t (index A (update η v k))
theorem spelled_val {t} : sumOn (R := F) [v] (fun η => (((List.range v.size).map (128 ^ ·)).getD (index [v] η) 0 : ℤ) * t (index A η)) η = spelled A v t η :=
  sum_congr rfl fun k m => by simp [sumOn, mem_range.1 m]
theorem spelled_reads {t} : ReadsOnly (spelled A v t) fun a => a ∈ A ∧ a ≠ v := fun η ξ e => sum_congr rfl fun k _ => by
  rw [index_congr fun a m => show update η v k a = update ξ v k a from if c : a = v then by simp [c] else by simp [c, e a ⟨m, c⟩]]
theorem spelled_in {t} (p : 0 < volume A) (h : ∀ i < volume A, Among 0 127 (t i)) (r : InRange η) : Spelled v.size (spelled A v t η) := by
  choose! g a b c using h
  have m k (x : k < v.size) := index_lt (r.update x) p
  have := spelled_sum fun k x => And.intro (a _ (m k x)) (b _ (m k x))
  exact ⟨_, this.1, this.2, by push_cast; exact sum_congr rfl fun k x => by rw [c _ (m k (mem_range.1 x))]⟩
theorem exists_limbs (n : A.Nodup) (p : 0 < volume A) (m : v ∈ A) (h : ReadsOnly f fun a => a ∈ A ∧ a ≠ v) (s : ∀ η, InRange η → Spelled v.size (f η)) :
    ∃ t, (∀ i < volume A, Among 0 127 (t i)) ∧ ∀ η, InRange η → spelled A v t η = f η := by
  choose! g a b c using fun x (k : Spelled v.size x) => k
  obtain ⟨t, e⟩ := factors (f := fun η => (g (f η) / 128 ^ η v % 128 : ℤ)) (fun η ξ e => by simp only [h η ξ fun a x => e a x.1, e v m]) p
  refine ⟨t, (all_index n p).1 fun η r => ⟨_, by omega, by omega, (e η r).symm⟩, fun η r => ?_⟩
  rw [c _ (s η r), ← Int.emod_eq_of_lt (a _ (s η r)) (Int.lt_of_le_sub_one (b _ (s η r))), ← KL.Spec.sum_limbs]; push_cast
  exact sum_congr rfl fun k x => by rw [← e _ (r.update (mem_range.1 x)), h.update (by simp), update_self]

variable [Dims] {K : Coding} {u : ℕ → F} {lines columns : Axes} {gauge feature : Axis} (r : InRange η)
  (g : gauge.size = K.features) (c : volume columns = K.columns)
include r g c
theorem gauged_val (n : (lines ++ feature :: columns).Nodup) (ne : gauge ≠ feature) (s : feature.size = K.features) :
    sumOn [feature] (fun η => (K.gauge.flatten.getD (index [gauge, feature] η) 0 : ℤ) * u (index (lines ++ feature :: columns) η)) η =
      under K u (index lines η) (η gauge) (index columns η) := by
  have a : η gauge < K.features := g ▸ r _ (by have := K.axes; omega)
  have G : ∀ a < K.features, ∀ j < K.features, K.gauge.flatten.getD (K.features * a + j) 0 = (K.gauge.getD a []).getD j 0 := by cases K <;> decide
  obtain ⟨x, -⟩ := List.nodup_cons.1 (List.nodup_middle.1 n); rw [List.mem_append, not_or] at x
  simp only [sumOn, under, s]
  refine sum_congr rfl fun j m => ?_
  simp only [index, index_append, volume_cons, volume_nil, index_update x.1, index_update x.2, update_self, update_of_ne ne, s, c, mul_one, one_mul, add_zero, G _ a j (mem_range.1 m)]
  congr 2; ring
variable {y : ℕ → ℕ → ℕ → F} (n : (lines ++ gauge :: columns).Nodup)
include n
theorem squares_val : sumOn (gauge :: columns) (fun η => y (index lines η) (η gauge) (index columns η) * y (index lines η) (η gauge) (index columns η)) η =
    ∑ a ∈ range K.features, ∑ c ∈ range K.columns, y (index lines η) a c * y (index lines η) a c := by
  rw [← g, ← c]
  exact sum_two n.of_append_right r fun ξ _ e => by rw [index_congr fun a m => e a (List.disjoint_of_nodup_append n m)]
theorem across_val (one : K.bars.length = 1) : let z := sumOn [gauge] fun η => if index [gauge] η = K.parts.length then y (index lines η) (η gauge) (index columns η) else 0
    sumOn columns (fun η => z η * z η) η = ∑ c ∈ range K.columns, y (index lines η) K.parts.length c * y (index lines η) K.parts.length c := by
  have row : K.parts.length < K.features := by revert one; cases K <;> decide
  obtain ⟨x, n⟩ := List.nodup_cons.1 (List.nodup_middle.1 n); rw [List.mem_append, not_or] at x
  rw [← c]
  refine sumOn_index n.of_append_right r fun ξ _ e => ?_
  simp [sumOn, index_update x.1, index_update x.2, g, row, index_congr fun a m => e a (List.disjoint_of_nodup_append n m)]
omit n

/-- The matrix of a head, with rows on a :: A, columns on b :: B and the root's inner index on d :: D. -/
theorem rest_at {heads D : Axes} {a b d : Axis} {Q : Heads} {often : ℤ} {first root : ℕ → F} (sb : sizes (a :: A) = sizes (b :: B)) (sd : sizes (b :: B) = sizes (d :: D))
    (two : a.size = 2) (vol : volume A = 64) (n : ((heads ++ a :: A ++ b :: B) ++ d :: D ++ gauge :: columns).Nodup) (many : volume heads ≤ Q.reach.size) (p : 0 < volume heads) :
    let ρ := named (a :: A) (b :: B); let σ := named (b :: B) (d :: D); let lines := heads ++ a :: A; let h := index heads η
    let s (η : Place) : F := (((List.range (128 * volume heads)).map fun i => Q.scale[64 * (i / 128) + i % 64]!).getD (index lines η) 0 : ℤ)
    let z (η : Place) := y (index lines η) (η gauge) (index columns η); let w (η : Place) := root (index (lines ++ b :: B) η) - (2 ^ Q.bits : ℤ)
    ((Q.reach.toList.map (· ^ 2 - 128 * 2 ^ (Q.bits + 4))).getD h 0 : ℤ) * (if 129 ∣ index (a :: A ++ b :: B) η then 1 else 0) -
      s η * s (η ∘ ρ) * (sumOn (gauge :: columns) (fun η => z η * z (η ∘ ρ)) η * often + first (index lines η) * first (index lines (η ∘ ρ))) -
      sumOn (d :: D) (fun η => w (η ∘ σ) * w ((η ∘ ρ) ∘ σ)) η =
    rest Q K often h (fun p c => y (64 * (2 * h + p) + c)) (fun p c => first (64 * (2 * h + p) + c))
      (fun p c u v => root (128 * (64 * (2 * h + p) + c) + (64 * u + v))) (η a) (index A η) (η b) (index B η) := by
  intro ρ σ lines h s z w
  obtain ⟨b2, vb⟩ := List.cons.inj sb; obtain ⟨d2, vd⟩ := List.cons.inj sd
  replace vb : volume B = 64 := (congrArg List.prod vb).symm.trans vol; replace vd : volume D = 64 := (congrArg List.prod vd).symm.trans vb
  change a.size = b.size at b2; change b.size = d.size at d2
  simp only [List.nodup_append (l₂ := _ :: _), List.forall_mem_append, List.forall_mem_ne] at n
  obtain ⟨⟨⟨⟨-, na, ha⟩, nb, hb, ab⟩, nd, ⟨hd, ad⟩, bd⟩, ng, ⟨⟨hg, ag⟩, bg⟩, -⟩ := n
  have L (ξ) : index lines ξ = 64 * (2 * index heads ξ + ξ a) + index A ξ := by simp only [lines, index_append, index, volume_cons, two, vol]; ring
  have L' (ξ : Place) : index lines (ξ ∘ ρ) = 64 * (2 * index heads ξ + ξ b) + index B ξ := by
    rw [index_append, index_named na sb, index_named_off ha]; simp only [index, volume_cons, two, vol, vb]; ring
  have W (ξ : Place) : index (lines ++ b :: B) (ξ ∘ σ) = 128 * index lines ξ + index (d :: D) ξ := by
    rw [index_append, index_named nb sd, index_named_off (List.forall_mem_append.2 ⟨hb, ab⟩), volume_cons, vb, ← b2, two]
  have keep {C : Axes} {ξ : Place} (e : ∀ x ∉ C, ξ x = η x) (x : ∀ v ∈ heads, v ∉ C) (y : ∀ v ∈ a :: A, v ∉ C) (t : ∀ v ∈ b :: B, v ∉ C) :
      index heads ξ = h ∧ ξ a = η a ∧ index A ξ = index A η ∧ ξ b = η b ∧ index B ξ = index B η :=
    ⟨index_congr fun v m => e v (x v m), e _ (y _ (.head _)), index_congr fun v m => e v (y v (.tail _ m)), e _ (t _ (.head _)), index_congr fun v m => e v (t v (.tail _ m))⟩
  have := r a (by omega); have := r b (by omega); have := index_lt (A := A) r (by omega); have := index_lt (A := B) r (by omega); have hh : h < _ := index_lt r p
  have S (p c) (x : p < 2) (y : c < 64) : ((List.range (128 * volume heads)).map fun i => Q.scale[64 * (i / 128) + i % 64]!).getD (64 * (2 * h + p) + c) 0 = Q.scale.getD (64 * h + c) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, Array.getElem!_eq_getD]; congr <;> omega
  rw [rest, ← g, ← c, ← sum_two ng r, show range 2 = range d.size by rw [← d2, ← b2, two], show range 64 = range (volume D) by rw [vd], ← sum_two nd r]
  · congr 3
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [Heads.room, hh.trans_le many]
    · refine if_congr ?_ rfl rfl
      rw [index_append]; simp only [index, volume_cons, vol, vb, ← b2, two]
      rw [(by decide +kernel : ∀ i < 128, ∀ j < 128, (129 ∣ 2 * 64 * i + j ↔ i = j)) _ (by omega) _ (by omega)]; omega
    · simp only [s, L']; rw [L, S _ _ (by omega) (by omega), S _ _ (by omega) (by omega)]
    · rw [L', L]
  · intro ξ _ e
    simp only [w, W, L']; rw [index_named_off fun v m x => ad v x m]; simp [L, keep e hd ad bd, index, vd]
  · intro ξ _ e
    simp only [z, L']; rw [index_named_off fun v m x => ag v x (.tail _ m), comp_apply, show ρ gauge = gauge from named_off fun x => ag _ x (.head _)]
    simp only [L, keep e hg ag bg]
end Readable.Direct.Once
