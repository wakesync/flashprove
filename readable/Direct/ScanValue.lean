-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The value of a scan. -/
import Direct.ScanWays
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Scan
open Direct hiding bare
open List hiding keys
open Menu Hybrid Model
variable [M : Outline] [B : Bounds] [Setting] {m : View} {A L : Axes} (θ : Tabs F) (η : Place)
def truth (p : Bool) : F := if p then 1 else 0
/-- The key is not later than the token. -/
def pastAt : F := let near := truth (η keySpan < η Model.span) + truth (η keySpan = η Model.span) * truth (η Model.key ≤ η pos)
  if far then truth (B.order[index keyChunks η]! < B.order[index chunkAxes η]!) + truth (index keyChunks η = index chunkAxes η) * near else near
abbrev Digit := Tensor.V × String × ℕ × Axes × List ℕ
def Digit.by (q : Digit) (p : ℕ → ℕ → Bool) : F := sumOn [mark] (fun ξ => q.1.val θ ξ * truth (p q.2.2.2.2[index q.2.2.2.1 ξ]! (ξ mark))) η
/-- By digit: the key lies ahead of the edge, and it is the first digit in which they differ. -/
def aheads : F → List Digit → List F
  | _, [] => []
  | equal, q :: l => equal * q.by θ η (· < ·) :: aheads (equal * q.by θ η (· = ·)) l
def windowAt (hots : List Tensor.V) : F :=
  let sign ξ : F := ([-1, 0, 1, -1] : List ℤ).getD (index [window, edge] ξ) 0; let all ξ := aheads θ ξ 1 (hots.zip edgeDigits)
  let low ξ := sign ξ * ((all ξ).drop far.toNat).sum
  ([1, 0] : List ℤ).getD (η window) 0 * pastAt η + if M.spans ≤ 32 then sumOn [edge] low η else
    sumOn (edge :: spanDigits) (fun ξ => (if ξ keySpan = index spanDigits ξ then 1 else 0) * low ξ) η +
      sumOn [edge] (fun ξ => sign ξ * ((all ξ).take far.toNat).sum) η
variable {θ η}
theorem makes_pairs (b : Bare (A ++ L)) (p : ℕ → ℕ → Bool) : Makes (sparse.V (A ++ L) fun i => p (i / volume L) (i % volume L))
    (One · fun _ η => truth (p (index A η) (index L η))) := (makes_numbers' b).bind fun _ ⟨h, _⟩ => .pure ⟨le_rfl, fun θ => (h.2 θ).val.bulk.congr fun η r => by
  have := index_lt r h.proper.volume_pos; have pos := Nat.pos_of_mul_pos_left (volume_append ▸ h.proper.volume_pos); have lt := index_lt r pos
  simp [indicator, this, -volume_append]; simp [index_append, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, truth]⟩
theorem makes_aheads {l : List Digit} {step} {ps : List (Tensor.V × (Tabs F → Place → F))} {e f} (h : ∀ q ∈ l, ∀ as e f, One e f → Makes (step (as, e) q)
    fun r => ∃ y z, r = (as ++ [y], z) ∧ All y (fun θ η => f θ η * q.by θ η (· < ·)) ∧ One z fun θ η => f θ η * q.by θ η (· = ·))
    (x : One e f) (a : ∀ p ∈ ps, All p.1 p.2) : Makes (l.foldlM step (ps.map (·.1), e)) fun q => ∃ qs : List (Tensor.V × (Tabs F → Place → F)),
      q.1 = qs.map (·.1) ∧ (∀ p ∈ qs, All p.1 p.2) ∧ ∀ θ η, qs.map (·.2 θ η) = ps.map (·.2 θ η) ++ aheads θ η (f θ η) l := by
  induction l generalizing ps e f with
  | nil => exact .pure ⟨ps, rfl, a, by simp [aheads]⟩
  | cons q l ih =>
    refine (h q (.head _) _ _ _ x).bind ?_; rintro _ ⟨y, z, rfl, u, v⟩
    simpa only [map_append, map_singleton, aheads, append_assoc, singleton_append] using
      ih (ps := ps ++ [(y, _)]) (fun q i => h q (.tail _ i)) v (forall_mem_append.2 ⟨a, forall_mem_singleton.2 u⟩)
theorem Frame.makes_windows (φ : Frame m []) {hots} (h : ∀ a ∈ hots, Own a) : Makes (Hybrid.windows.V hots) (All · (windowAt · · hots)) := by
  have n := φ.all.1; have b : Bare (keyChunks ++ chunkAxes) := fun v i => φ.pairs.2.2.1 v (by rw [φ.text_eq, keys]; revert v; simp +contextual [or_imp])
  have one {a b : Axis} (x : a.copy = 0 ∧ a.masks = [] := by exact ⟨rfl, rfl⟩) (y : b.copy = 0 ∧ b.masks = [] := by exact ⟨rfl, rfl⟩) : Bare ([a] ++ [b]) := by
    simp [Bare, x, y]
  unfold Hybrid.windows.V
  refine (makes_pairs one (· < ·)).bind fun _ a₁ => (makes_pairs one (· = ·)).bind fun _ a₂ => (makes_pairs one (· ≤ ·)).bind fun _ a₃ =>
    Makes.bind (Q := (All · fun _ => pastAt)) ?_ fun _ past => ?_
  · have near := all_two a₁.2 (a₂.mul a₃).2; unfold pastAt; cases far; · exact .pure (by simpa using near)
    exact (makes_pairs b (B.order[·]! < B.order[·]!)).bind fun _ c₁ => (makes_pairs b (· = ·)).bind fun _ c₂ => (makes_weighing c₂.2 near).bind fun _ c => .pure (by simpa using all_two c₁.2 c)
  refine (makes_numbers' (by simp [Bare, window, axis])).bind fun _ w => (makes_weighing (fun θ => (w.1.2 θ).val) past).bind fun _ past =>
    (makes_numbers' one).bind fun _ s => Makes.bind (Q := fun q => ∃ ps : List (Tensor.V × (Tabs F → Place → F)), q.1 = ps.map (·.1) ∧
      (∀ p ∈ ps, All p.1 p.2) ∧ ∀ θ η, ps.map (·.2 θ η) = aheads θ η 1 (hots.zip edgeDigits)) ?_ ?_
  · have each : ∀ q ∈ hots.zip edgeDigits, Own q.1 ∧ Bare (q.2.2.2.1 ++ [mark]) := fun q i => ⟨h _ (of_mem_zip i).1, by
      have := (of_mem_zip i).2; generalize q.2 = y at *; revert y; unfold edgeDigits
      split_ifs <;> simp [Bare, keyChunks, spanDigits, keySpan, spanAxis, Model.key, mark, axis, or_imp, forall_and]⟩
    refine makes_aheads (ps := []) (f := 1) (fun q i _ _ _ x => ?_) ⟨le_rfl, fun _ => (Val.number (c := 1) (by simp)).congr (by simp)⟩ (by simp)
    obtain ⟨o, b⟩ := each q i
    have step {y} p (k : One y fun _ η => truth (p q.2.2.2.2[index q.2.2.2.1 η]! (index [mark] η))) : Makes (sumOver.V (q.1 * y) [mark]) (One · (q.by · · p)) :=
      (makes_over (o.mul k).2 (by simp [Proper, Bare, mark, axis])).mono fun _ u => ⟨u.1 ▸ (length_map _).trans_le (o.mul k).1, by simpa [Digit.by] using u.2⟩
    exact (makes_pairs b (q.2.2.2.2[·]! < ·)).bind fun _ k => (step (· < ·) k).bind fun y u =>
      (makes_pairs b (q.2.2.2.2[·]! = ·)).bind fun _ k => (step (· = ·) k).bind fun z v => .pure ⟨_, _, rfl, (x.mul u).2, x.mul v⟩
  rintro ⟨_, _⟩ ⟨ps, rfl, all, e⟩
  have s θ := (s.1.2 θ).val; dsimp only; rw [← map_take, ← map_drop]
  refine (makes_weighing s (all_sumOf fun p i => all p (mem_of_mem_take i))).bind fun _ c => (makes_weighing s (all_sumOf fun p i => all p (mem_of_mem_drop i))).bind fun _ a => ?_
  simp only [map_take, map_drop, e, index_one] at c a past; unfold windowAt; split
  · exact (makes_over a (φ.proper (by apart n))).bind fun _ a => (makes_name (all_two past a.2) (by simp)).mono fun _ => And.right
  refine (makes_name past (by simp)).bind fun _ p => (makes_name a (by simp)).bind fun _ a => (makes_name c (by simp)).bind fun _ c =>
    (φ.makes_byEdges p.2.own a.2.own c.2.own).bind fun _ w => (makes_name (w.congr fun θ η r => ?_) (by simp [p.2.good, a.2.good, c.2.good])).mono fun _ => And.right
  rw [(p.2 θ).2 η r, sumOn_congr r fun ξ i _ => congrArg _ ((a.2 θ).2 ξ i), sumOn_congr r fun ξ i _ => (c.2 θ).2 ξ i]; rfl
/-- **The scan.** turn exchanges the axes of tokens with those of keys. -/
theorem makes_scan {x bc k : Atom.V} {skip hots} (g : x.Good ∧ bc.Good ∧ k.Good) (s : skip.Fair) (h : ∀ a ∈ hots, Own a) :
    Makes (scan.V x bc k skip hots) fun a => ¬a.Numbers ∧ Frame (viewOf.V x) [] ∧ On a (Atom.sized.V x) fun θ η => skip.val θ η * (x : Tensor.V).val θ η +
      sumOn (window :: keys ++ states) (fun η => windowAt θ η hots * ((k : Tensor.V).val θ (η ∘ turn) * (Tensor.fix.V bc [side] 0).val θ (η ∘ turn) *
        (x : Tensor.V).val θ (η ∘ turn)) * (Tensor.fix.V bc [side] 1).val θ η) η := by
  refine (makes_fits (by simp [Unmasked])).bind fun _ ⟨φ, _⟩ => (makes_name (fun _ => .self s) (by simp)).bind fun y ⟨_, hy⟩ => (φ.makes_windows h).bind fun W hW => ?_
  have G : ∀ a ∈ [x, y, bc, k, W], a.Good := by simp [g, hy.good, hW.good]
  have := φ.spans
  refine ((means_value G).partialSum' G fun q => ⟨q.2.1 ▸ g.1.fine.masks, φ.many (L := three (viewOf.V x)) (by masked)⟩).mono fun a ⟨⟨q, o⟩, no⟩ =>
    ⟨no, φ, q.2.1 ▸ ⟨o.1, o.2.congr fun θ η r => ?_⟩⟩
  beta_reduce; rw [(hy θ).2 η r, sumOn_congr r fun ξ i _ => by rw [(hW θ).2 ξ i]]; rfl
end Readable.Scan
