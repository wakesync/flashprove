-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sums of a scan, with their brackets moved. -/
import Direct.Match
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Scan
open Direct
open List
variable {R : Type} [CommRing R] {A B T K G M P W C S : Axes} {τ : Axis → Axis} {f g : Place → R} {η : Place}
abbrev Reads (f : Place → R) (A : Axes) : Prop := ReadsOnly f (· ∈ A)
abbrev Off (f : Place → R) (A : Axes) : Prop := ReadsOnly f (· ∉ A)
/-- τ exchanges the axes T of tokens, which are among G, with those of keys. -/
structure Swap (τ : Axis → Axis) (T K G : Axes) : Prop where
  (twice : Function.Involutive τ) (size : ∀ v, (τ v).size = v.size) (fixes : ∀ v ∉ T ++ K, τ v = v)
  (sub : T ⊆ G) (perm : (G ++ K).map τ ~ G ++ K)
@[irreducible] def hit (a v : Axis) : ℕ := [a].count v
theorem count_hit {a v} : (a :: A).count v = hit a v + A.count v := by rw [hit, ← count_append]; rfl
/-- Goals on members of lists without common members, given further facts on members. -/
macro "apart " n:term:max hs:(ppSpace colGt term:max)* : tactic => do
  let all ← hs.foldlM (fun a h => `(fun v => And.intro ($a v) ($h v))) (← `(nodup_iff_count_le_one.1 $n))
  `(tactic| (intro v; have h := $all v; revert h; simp only [← count_pos_iff, count_append, count_hit, count_nil]; intros; omega))
theorem pull (h : Off g B) : g η * sumOn B f η = sumOn B (fun η => g η * f η) η := (sumOn_mul h).symm
theorem pull' (h : Off g B) : sumOn B f η * g η = sumOn B (fun η => f η * g η) η := by simp only [mul_comm _ (g _), pull h]
theorem join : sumOn A (fun η => sumOn B f η) η = sumOn (A ++ B) f η := sumOn_append.symm
namespace Swap
variable (s : Swap τ T K G)
include s
theorem range (r : InRange η) : InRange (η ∘ τ) := fun v p => s.size v ▸ r _ ((s.size v).symm ▸ p)
theorem fixed (h : ∀ v ∈ B, v ∉ G ++ K) : ∀ v ∈ B, τ v = v := fun v m =>
  s.fixes v fun k => h v m (append_subset.2 ⟨subset_append_of_subset_left _ s.sub, subset_append_right ..⟩ k)
theorem push (h : ∀ v ∈ B, v ∉ G ++ K) : sumOn B f (η ∘ τ) = sumOn B (fun η => f (η ∘ τ)) η := by
  rw [← sumOn_rename (p := ⊤) τ (fun _ _ e => congrArg f (funext (e · trivial))) (fun v _ => s.size v) fun _ _ _ _ e => s.twice.injective e,
    map_congr_left (s.fixed h), map_id']
theorem turn (h : ∀ v ∈ B, v ∉ G ++ K) : sumOn (G ++ K ++ B) f 0 = sumOn (G ++ K ++ B) (fun η => f (η ∘ τ)) 0 := by
  rw [← sumOn_perm (l := (G ++ K ++ B).map τ) (f := fun η => f (η ∘ τ)) (by rw [map_append, map_congr_left (s.fixed h), map_id']; exact s.perm.append_right _),
    sumOn_rename (p := ⊤) τ (fun _ _ e => congrArg f (funext (e · trivial))) (fun v _ => s.size v) fun _ _ _ _ e => s.twice.injective e]; rfl
theorem off (k : Off f B) (h : ∀ v ∈ B, v ∉ G ++ K) : Off (fun η => f (η ∘ τ)) B := fun _ _ e =>
  k _ _ fun v n => e _ fun m => n (s.twice.injective (s.fixed h _ m) ▸ m)
theorem still (k : Off f (T ++ K)) (η) : f (η ∘ τ) = f η := k _ _ fun v n => congrArg η (s.fixes v n)
theorem back (η : Place) : (η ∘ τ) ∘ τ = η := funext fun v => congrArg η (s.twice v)

variable {u v l j x w y h b c k o q a U : Place → R}
/-- From keys to the tokens that see them. -/
theorem tokens (n : (G ++ M ++ W ++ K).Nodup) (hu : Off u K) (hv : Reads v (G ++ M)) (hv' : ∀ η, v (η ∘ τ) = v η) (hl : Reads l (G ++ M))
    (hh : Reads h (G ++ M)) (live : ∀ η, InRange η → l η * h η * y η = h η * (u (η ∘ τ) * l (η ∘ τ))) :
    sumOn (G ++ M ++ W) (fun η => u η * v η * (l η * sumOn K (fun η => w (η ∘ τ) * h (η ∘ τ)) η)) 0 =
    sumOn (G ++ M) (fun η => v η * h η * (l η * sumOn (W ++ K) (fun η => y η * w η) η)) 0 := by
  simp only [pull (B := K) (hl.mono (by apart n)), pull (B := K) (hu.mul (hv.mono (by apart n))),
    pull (B := W ++ K) (hl.mono (by apart n)), pull (B := W ++ K) ((hv.mul hh).mono (by apart n)), join]
  rw [sumOn_perm (l' := G ++ K ++ (M ++ W)) (perm_iff_count.2 (by apart n)), s.turn (by apart n),
    sumOn_perm (l := G ++ M ++ _) (l' := G ++ K ++ (M ++ W)) (perm_iff_count.2 (by apart n))]
  refine sumOn_congr .zero fun η r _ => ?_
  simp only [s.back, hv']; linear_combination -(v η * w η) * live η r
/-- From the parts to the windows. -/
theorem windows (n : (P ++ G ++ M ++ W ++ K).Nodup) (hu : Off u (W ++ K)) (hu' : ∀ η, u (η ∘ τ) = u η) (hv : Reads v (G ++ M)) (hl : Reads l (G ++ M))
    (hk : Reads k (G ++ M ++ W)) (hw : Off w P) (hg : Off g P) (live : ∀ η, InRange η → l η * l (η ∘ τ) * g (η ∘ τ) = l η * g (η ∘ τ))
    (hh : ∀ η, InRange η → h η = l η * sumOn P (fun η => u η * o η) η) :
    sumOn (P ++ G ++ M) (fun η => u η * v η * (l η * sumOn (W ++ K) (fun η => k η * w (η ∘ τ) * (o (η ∘ τ) * g (η ∘ τ))) η)) 0 =
    sumOn (G ++ M ++ W) (fun η => v η * (l η * sumOn K (fun η => w (η ∘ τ) * (h (η ∘ τ) * g (η ∘ τ))) η) * k η) 0 := by
  have p : ∀ v ∈ P, v ∉ G ++ K := by apart n
  simp only [pull (B := W ++ K) (hl.mono (by apart n)), pull (B := W ++ K) (hu.mul (hv.mono (by apart n))),
    pull (B := K) (hl.mono (by apart n)), pull (B := K) (hv.mono (by apart n)), pull' (B := K) (hk.mono (by apart n)), join]
  rw [sumOn_perm (l' := G ++ M ++ W ++ K ++ P) (perm_iff_count.2 (by apart n)), sumOn_append]
  refine sumOn_congr .zero fun η r _ => ?_
  have e := pull (B := P) (η := η) (f := fun η => u (η ∘ τ) * o (η ∘ τ)) ((((hv.mul hl).mono (by apart n)).mul (hk.mono (by apart n))).mul ((s.off hw p).mul (s.off hg p)))
  rw [hh _ (s.range r), s.push p, sumOn_congr' fun ξ _ _ => ?_, ← e]
  · linear_combination -(v η * k η * w (η ∘ τ) * sumOn P (fun η => u (η ∘ τ) * o (η ∘ τ)) η) * live η r
  · rw [hu']; ring
/-- From states to keys. -/
theorem keys (n : (P ++ G ++ M ++ W ++ K ++ S).Nodup) (hu : Reads u (G ++ S)) (hu' : ∀ η, u (η ∘ τ) = u η) (hv : Reads v G) (hj : Reads j G)
    (hl : Reads l (G ++ M)) (hx : Reads x (P ++ G ++ M)) (hb : Reads b (G ++ S)) (ho : Off o S) (hw : Off w S) (hk : Off k S) (hg : Off g S)
    (live : ∀ η, InRange η → l η * j η * x η = x η) (eg : ∀ η, InRange η → g η = j η * v η) :
    sumOn (G ++ S) (fun η => u η * v η * (j η * sumOn (P ++ M ++ W ++ K) (fun η => o η * w η * (k (η ∘ τ) * b (η ∘ τ) * x (η ∘ τ))) η)) 0 =
    sumOn (P ++ G ++ M) (fun η => l η * sumOn (W ++ K) (fun η => k η * w (η ∘ τ) * (o (η ∘ τ) * g (η ∘ τ))) η * x η *
      (j η * sumOn S (fun η => u η * b η) η)) 0 := by
  have p : ∀ v ∈ S, v ∉ G ++ K := by apart n
  simp only [pull (B := P ++ M ++ W ++ K) (hj.mono (by apart n)), pull (B := P ++ M ++ W ++ K) ((hu.mono (by apart n)).mul (hv.mono (by apart n))),
    pull (B := W ++ K) (hl.mono (by apart n)), pull' (B := W ++ K) (hx.mono (by apart n)),
    pull' (B := W ++ K) ((hj.mono (by apart n)).mul (((hu.mul hb).sumOn S).mono (by apart n))), join]
  simp only [pull (B := S) (hj.mono (by apart n)), pull (B := S) (((hl.mono (by apart n)).mul ((hk.mul (s.off hw p)).mul
    ((s.off ho p).mul (s.off hg p)))).mul (hx.mono (by apart n))), join]
  rw [sumOn_perm (l' := G ++ K ++ (P ++ M ++ W ++ S)) (perm_iff_count.2 (by apart n)), s.turn (by apart n),
    sumOn_perm (l := P ++ G ++ M ++ _ ++ _) (l' := G ++ K ++ (P ++ M ++ W ++ S)) (perm_iff_count.2 (by apart n))]
  refine sumOn_congr .zero fun η r _ => ?_
  simp only [s.back, hu', eg _ (s.range r)]
  linear_combination -(u η * v (η ∘ τ) * j (η ∘ τ) * o (η ∘ τ) * w (η ∘ τ) * k η * b η) * live η r
/-- From channels to states. -/
theorem states (n : (P ++ G ++ M ++ W ++ K ++ S ++ C).Nodup) (hU : Reads U (G ++ M ++ C)) (hq : ∀ η, q (η ∘ τ) = q η) (hj : Reads j G)
    (hl : Reads l (G ++ M)) (hx : Off x P) (hc : Reads c (G ++ S)) (hb : Off b (P ++ C)) (ho : Off o C) (hw : Off w (P ++ C)) (hk : Off k (P ++ C))
    (ha : Off a (P ++ C)) (live : ∀ η, InRange η → l η * l η = l η ∧ j η * j η * l (η ∘ τ) * x (η ∘ τ) = l η * x (η ∘ τ))
    (parts : ∀ η, InRange η → l η * U η = l η * sumOn P (fun η => o η * q η) η) (ey : ∀ η, InRange η → y η = l η * sumOn C (fun η => q η * x η) η) :
    sumOn (G ++ M ++ C) (fun η => U η * (l η * (a η * x η + sumOn (W ++ K ++ S) (fun η => w η * (k (η ∘ τ) * b (η ∘ τ) * x (η ∘ τ)) * c η) η))) 0 =
    sumOn (G ++ S) (fun η => j η * sumOn (P ++ M ++ W ++ K) (fun η => o η * w η * (k (η ∘ τ) * b (η ∘ τ) * y (η ∘ τ))) η * (j η * c η)) 0 +
      sumOn (P ++ G ++ M) (fun η => y η * (l η * (o η * a η))) 0 := by
  have p : ∀ v ∈ P, v ∉ G ++ K := by apart n
  have p' : ∀ v ∈ C, v ∉ G ++ K := by apart n
  have left {f : Place → R} (h : Off f (P ++ C)) : Off f P := h.mono fun _ a b => a (mem_append_left _ b)
  have right {f : Place → R} (h : Off f (P ++ C)) : Off f C := h.mono fun _ a b => a (mem_append_right _ b)
  have both {A f g} (hf : Off f P) (e : ∀ η, InRange η → g η = sumOn C (fun η => l η * (o η * q η) * f η) η) :
      sumOn (A ++ C) (fun η => U η * (l η * f η)) 0 = sumOn (A ++ P) g 0 := by
    rw [sumOn_congr (f := g) .zero fun η r _ => e η r, join, sumOn_perm (l := A ++ P ++ C) (l' := A ++ C ++ P) (perm_iff_count.2 (by apart n)),
      sumOn_append (l' := P)]
    exact sumOn_congr .zero fun η r _ => by rw [← pull' hf, ← pull (hl.mono (by apart n)), ← parts η r]; ring
  simp only [mul_add, sumOn_add, pull (B := W ++ K ++ S) (hl.mono (by apart n)), pull (B := W ++ K ++ S) (hU.mono (by apart n)),
    pull (B := P ++ M ++ W ++ K) (hj.mono (by apart n)), pull' (B := P ++ M ++ W ++ K) ((hj.mono (by apart n)).mul (hc.mono (by apart n))), join]
  rw [add_comm]; congr 1
  · rw [sumOn_perm (l' := G ++ M ++ W ++ K ++ S ++ C) (perm_iff_count.2 (by apart n)),
      sumOn_perm (l := G ++ S ++ _) (l' := G ++ M ++ W ++ K ++ S ++ P) (perm_iff_count.2 (by apart n))]
    refine both (((left hw).mul (s.off (((left hk).mul (left hb)).mul hx) p)).mul (hc.mono (by apart n))) fun η r => ?_
    have e := pull (B := C) (η := η) (f := fun η => q (η ∘ τ) * x (η ∘ τ)) (((((hj.mul hj).mono (by apart n)).mul (hc.mono (by apart n))).mul
      (ho.mul (right hw))).mul (s.off (((right hk).mul (right hb)).mul (hl.mono (by apart n))) p'))
    rw [ey _ (s.range r), s.push p', sumOn_congr (f := fun η => l η * _ * _) r fun ξ i _ => ?_, ← e]; · ring
    rw [hq]; linear_combination -(o ξ * q ξ * w ξ * k (ξ ∘ τ) * b (ξ ∘ τ) * c ξ) * (live ξ i).2
  · rw [sumOn_perm (l := P ++ G ++ M) (l' := G ++ M ++ P) (perm_iff_count.2 (by apart n))]
    refine both ((left ha).mul hx) fun η r => ?_
    rw [ey η r, pull (hl.mono (by apart n)), pull' ((hl.mono (by apart n)).mul (ho.mul (right ha)))]
    exact sumOn_congr r fun ξ i _ => by linear_combination (o ξ * q ξ * a ξ * x ξ) * (live ξ i).1
end Swap
theorem last_scanl (l : List ℕ) (s) : (l.scanl (· + ·) s).getLast! = s + l.sum := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [sum_cons, ← add_assoc, ← ih]; cases l <;> simp
/-- Weights that lie in runs of their own meet only their like. -/
theorem blocks {α β} {n : α → ℕ} {U : α → R} {o c : β → ℕ → R} {N s} {l : List α} {ys} (h : Forall₂ (fun q y => ∃ i < n q.1,
      (∀ p < N, p < q.2 ∨ q.2 + n q.1 ≤ p → o y p = 0) ∧ (∀ p < N, p ≠ q.2 + i → c y p = 0) ∧ (q.2 + i < N → o y (q.2 + i) * c y (q.2 + i) = U q.1))
      (l.zip ((l.map n).scanl (· + ·) s)) ys) (le : s + (l.map n).sum ≤ N) : (∀ p < s, (ys.map (o · p)).sum = 0 ∧ (ys.map (c · p)).sum = 0) ∧
    ∑ p ∈ .range N, (ys.map (o · p)).sum * (ys.map (c · p)).sum = (l.map U).sum := by
  induction l generalizing s ys with
  | nil => cases h; simp
  | cons a l ih =>
    rw [map_cons, scanl_cons, zip_cons_cons] at h; rw [map_cons, sum_cons] at le
    obtain _ | ⟨⟨i, lt, x, y, z⟩, h⟩ := h; obtain ⟨low, all⟩ := ih h (by omega); dsimp only at *
    refine ⟨fun p k => by simp [low p (by omega), x p (by omega) (.inl k), y p (by omega) (by omega)], ?_⟩
    simp only [map_cons, sum_cons]
    rw [← all, ← z (by omega), ← Finset.sum_eq_single_of_mem (f := fun p => o _ p * c _ p) _ (Finset.mem_range.2 (by omega : s + i < N))
      fun p k ne => by rw [y p (Finset.mem_range.1 k) ne, mul_zero], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p k => ?_; have k := Finset.mem_range.1 k
    by_cases e : p < s + n a; · simp [low p e]
    simp [x p k (by omega), y p k (by omega)]
end Readable.Scan
