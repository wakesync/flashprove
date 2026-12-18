-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the page Opening: its second and third step. -/
import Direct.HonestOracle
import Direct.HonestRuns
import Direct.HonestBits
import Direct.HonestStackTest
import Direct.Opening
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
attribute [-instance] Readable.Direct.decoded
attribute [local irreducible] wpg wp
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L L' L'' : Ledger} {sheet : Sheet} {x : Opening.V} {p q : Oracles.V × State}
local notation "c" => cardCount
local notation "folds" => Setting.parameters.folds

theorem Runs.add {shape} (h : Runs o s L L' p) : hp A (Sheet.add.V sheet shape) p L' fun a q L'' => L'' = L' ∧ q.2 = p.2 ∧ Runs o s L L' q ∧
    a.Picks ∧ Even a.key ∧ ¬p.2.Fixed a.key ∧ a.shape = c :: shape ∧ ∃ y ∈ p.1.sheets[sheet.number]?, ∃ lo, y.size ≤ lo ∧ a.key = y.all.key ∧
      a.Area lo (lo + shape.prod) ∧ ∃ y' ∈ q.1.sheets[sheet.number]?, y'.all = y.all ∧ y'.size = lo + shape.prod := by
  let := A.judge
  refine hp_mono (h.step serves_add fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ => by rw [e]) ?_
  rintro a q _ ⟨g, rfl, e, pa, even, -, pending, sa, y, my, lo, le, -, is, e', aa, -⟩
  exact ⟨rfl, e, g, pa, even, pending, sa, y, my, lo, le, by rw [is]; rfl, aa, { y with size := lo + shape.prod },
    by rw [e', Option.mem_def, Array.getElem?_modify, if_pos rfl, my]; rfl, rfl, rfl⟩
/-- New room is filled. -/
theorem Runs.fill {w : SecretV} {v lo hi y} {i : ℕ} (h : Runs o s L L' p) (m : y ∈ p.1.sheets[i]?) (key : w.key = y.all.key) (area : w.Area lo hi) (within : hi ≤ y.size)
    (blank : L'.mind.Blank w.key lo hi) (new : ∀ z ∈ o.sheets, z.all.key = w.key → z.size ≤ lo) (settled : L'.Settled v) :
    Runs o s L (L'.think (·.fill w v)) p ∧ L'.Grown (L'.think (·.fill w v)) ∧ (L'.think (·.fill w v)).Has w v :=
  have ⟨a, d, has, free⟩ := sure_fill h.sure m key area within blank fun l _ => (settled.map (· l)).but
  ⟨⟨a, after_trans h.after d, (h.frame.but.trans (frameBut_fill free) h.after.sheets fun _ => id).frame new, h.ending,
    fun g D μ u => h.holds g D μ (d.allows g D μ u).1⟩, d.grown a, has⟩
theorem serves_addFolds : Serves A (addFolds.V sheet) o s L 0 0 fun _ o' s' _ => o'.ending = o.ending ∧ s'.pending = s.pending := Runs.serves fun sure => by
  let := A.judge
  unfold addFolds.V
  refine hp_then ((Runs.refl sure).step serves_layBits fun _ _ _ _ h => by rw [h.2.2]) fun _ ⟨o₁, s₁⟩ L₁ ⟨g₁, e₁, _⟩ => ?_
  have l₁ := g₁.sure.lists
  have start := (Runs.refl g₁.sure).lists (valued := []) ⟨l₁.1, List.forall_mem_nil _, l₁.3⟩ fun _ _ u x m => u x (List.mem_append_right _ m)
  refine hp_bind (hp_lift (hp_pure (hp_bind (hp_modifyGet ?_))))
  refine hp_then (hp_for (fun _ p L => Runs o₁ s₁ L₁ L p ∧ p.2.pending = s.pending) ⟨start, congrArg _ e₁⟩ ?_) fun _ p L₂ g₂ => ?_
  · rintro done x _ ⟨o₂, s₂⟩ L₂ split ⟨g₂, e₂⟩
    have m : x ∈ o₁.valued := by simp [show o₁.valued = _ from split]
    obtain ⟨hx, fixed, closed⟩ := l₁.2 x m
    obtain ⟨_, μ₁, f₁⟩ := g₁.sure.shape; have whole := (f₁.openings.1 x (by simp [m])).oracle.2.1
    obtain ⟨D, μ, f₂⟩ := g₂.sure.shape
    suffices ∀ u v, hp A _ (o₂, s₂.at u v) L₂ _ from hp_ite (fun _ => hp_bind (hp_lift (hp_wp (wp_work this)))) fun _ => this _ _
    refine fun u v => hp_bind (hp_lift (hp_wp (wp_coins_all fun mix u v _ _ => ?_)))
    have g₃ := g₂.gains ((Gains.refl f₂.state.1).to_at u v) fun _ _ _ _ _ _ => rfl
    refine hp_then g₃.add ?_
    rintro a ⟨o₄, _⟩ _ ⟨rfl, rfl, g₄, pa, even, pending, sa, y, my, lo, le, key, aa, y₄, m₄, all₄, size₄⟩
    refine hp_then g₄.add ?_
    rintro b ⟨o₅, _⟩ L₂ ⟨rfl, rfl, g₅, pb, -, -, sb, _, m₄', mid, le', -, ab, y₅, m₅, all₅, size₅⟩
    cases Option.mem_unique m₄ m₄'
    refine hp_bind (hp_lift (hp_wp (wp_require fun dvd => hp_bind (hp_lift (hp_ghost (hp_bind (hp_modifyGet (hp_pure ⟨rfl, ?_, e₂⟩))))))))
    have hx₂ := hx.grown (g₅.after.grown g₅.sure)
    obtain ⟨g₆, d, has⟩ := g₅.fill (w := foldedRows.V x.oracle.code a b true) m₅ (key.trans (by rw [all₅, all₄])) (foldedRows_area f₂.state.2.1 whole
      (of_decide_eq_true dvd) sa sb aa ab ⟨le_self_add, size₄ ▸ le', le_self_add⟩) size₅.ge
      (fun _ i u _ w => by have := ((g₃.sure.sheets _ y my).2.pending (key ▸ pending)).2 _ (key ▸ w); simp at this; omega) (fun z k e => by
        obtain ⟨i, k⟩ := Array.getElem?_of_mem k; obtain ⟨z', k', e', u⟩ := g₂.after.sheets i z k
        cases key_apart f₂ k' my (.head _) (by rw [e', e.trans key]; exact .head _); cases Option.mem_unique k' my; exact u.trans le)
      (hx₂.1.2.2.map fun v l => foldOf [⟨0, x.oracle.rows, mix⟩] l[1]! (v [l[0]!, ·]))
    have l₆ := g₆.sure.lists
    refine g₆.lists ⟨l₆.1, l₆.2, List.forall_mem_append.2 ⟨l₆.3, List.forall_mem_singleton.2
      ⟨(hx₂.grown d).imp_right fun k h D μ u => (k h D μ u).imp_left fun z => { z with }, g₆.after.fixed _ fixed, ⟨foldedRows_linear pa pb, even⟩,
      fun h D μ u => ⟨fun f hf e he => ?_, by simp [Option.isNone_iff_eq_none.1 closed]⟩⟩⟩⟩ fun μ u w => ?_
    · rw [Oracle.V.value, hx₂.1.2.1.rows (d.allows u)]
      exact has h D μ u _ (by simpa [foldedRows.V, sa] using ⟨he, hf⟩)
    · rw [← List.append_assoc]; exact List.forall_mem_append.2 ⟨w, List.forall_mem_singleton.2 (u x (List.mem_append_left _ m))⟩
  · refine hp_bind (hp_get (hp_then (hp_for (fun _ q L' => Runs o s L L' q ∧ q.2.pending = s.pending) ⟨g₁.trans g₂.1, g₂.2⟩ fun _ i _ q _ _ g => ?_)
      fun _ _ _ g => hp_pure ⟨g.1, g.1.ending, g.2⟩))
    exact hp_then (g.1.step serves_foldStack fun _ _ _ _ h => by rw [h.1]) fun _ _ _ h => hp_pure ⟨rfl, h.1, h.2.2.trans g.2⟩

theorem serves_openColumns : Serves A openColumns.V o s L 0 0 fun _ o' s' L' => o' = { o with folded := o'.folded } ∧ o.Light s L o' s' L' ∧
    s'.pending = s.pending ∧ ∀ x ∈ o'.folded, x.columns.isSome := Runs.serves fun sure => by
  let := A.judge
  obtain ⟨D, μ, fine⟩ := sure.shape
  unfold openColumns.V
  simp only [List.partition_eq_filter_filter]
  refine hp_bind (hp_get (hp_bind (hp_of (wp_for (fun _ p => ∃ s₁, p = (o, s₁) ∧ Gains s s₁ 0) ⟨_, rfl, .refl fine.state.1⟩
    fun _ x _ _ _ ⟨s₁, e, g⟩ => e ▸ wp_bind (wp_lift (wp_mono (wp_fixed g.fine) fun _ _ q => wp_pure ⟨rfl, _, rfl, by simpa using g.trans q.1⟩))) ?_)))
  rintro _ _ ⟨s₁, rfl, g₁⟩
  have r₁ := (Runs.refl sure).gains g₁ fun _ _ _ _ _ _ => rfl
  refine hp_bind (hp_lift (hp_mono (hp_openEach r₁.sure (List.forall_mem_map.2 fun y m => have m := (List.mem_filter.1 m).1
    ⟨(sure.lists.3 y m).1.1, D, (fine.openings.1 y (by simp [m])).oracle.1⟩)) fun columns s₂ L₂ ⟨g₂, ⟨a, b, d, light⟩, shown⟩ => hp_modifyGet ?_))
  have r₂ := (r₁.next (q := (_, s₁)) a b d rfl fun _ _ _ _ _ _ _ => id).gains g₂ fun _ _ _ _ _ _ => rfl
  have l := r₂.sure.lists
  generalize hn : List.zipWith _ _ columns = new
  have mem z (m : z ∈ new) : ∃ y ∈ o.folded, ∃ v, z = { y with columns := some v } ∧ ∀ h (D : Decoding) μ, L₂.Allows h D μ → y.oracle.Shown v := by
    rw [← hn, ← List.map_uncurry_zip_eq_zipWith] at m
    obtain ⟨⟨y, v⟩, k, rfl⟩ := List.mem_map.1 m
    exact ⟨y, (List.mem_filter.1 (List.of_mem_zip k).1).1, v, rfl, List.forall₂_zip (List.forall₂_map_left_iff.1 shown) k⟩
  refine ⟨r₂.lists ⟨l.1, l.2, List.forall_mem_append.2 ⟨fun y m => l.3 y (List.mem_filter.1 m).1, fun z m => ?_⟩⟩ fun μ u _ => ?_, rfl,
    light_trans (sure_gains sure g₁).2.2.2 (light_trans light (sure_gains a g₂).2.2.2), g₂.pending.trans g₁.pending,
    List.forall_mem_append.2 ⟨fun y m => (List.mem_filter.1 m).2, fun z m => by obtain ⟨_, -, _, rfl, -⟩ := mem z m; rfl⟩⟩
  · obtain ⟨y, n, v, rfl, e⟩ := mem z m; obtain ⟨k, f, laid⟩ := l.3 y n
    exact ⟨k.imp_right fun k h D μ u => (k h D μ u).imp_left fun z => { z with }, f, laid.1, fun h D μ u => ⟨(laid.2 h D μ u).1, by rintro _ ⟨⟩; exact e h D μ u⟩⟩
  · simp only [List.forall_mem_append] at u ⊢
    exact ⟨u.1, fun y m => u.2 y (List.mem_filter.1 m).1, fun z m => by obtain ⟨y, n, _, rfl, -⟩ := mem z m; exact u.2 y n⟩

theorem atValues_zero [Decoding] {μ f} (h : x.Fine) (fold : x.oracle.Folds x.blocks folds (x.folded.at μ)) (valued : x.Valued μ) (hf : f < folds) :
    x.atValues μ f = 0 := by
  obtain ⟨g, hg⟩ := h.b
  have : foldOf x.blocks f (x.gap μ) = 0 := by rw [Opening.V.foldOf_blocks]; exact sum_eq_zero fun r m => by rw [valued r (mem_range.1 m), mul_zero]
  rw [← this]; symm
  simp only [Opening.V.atValues, Opening.V.foldOf_blocks, Opening.V.gap, Opening.V.rowValue, mul_sub, sum_sub_distrib, hg, mul_sum]
  congr 1
  rw [sum_comm]; refine sum_congr rfl fun card hc => ?_
  rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
  have := share_lt h.oracle.2.1 (mem_range.1 hi) (mem_range.1 hc)
  rw [fold f hf _ (show _ < x.oracle.code.randomness + x.oracle.code.length by omega), Opening.V.foldOf_blocks, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [Oracle.V.share]; ring
theorem wp_finish_zero [Judge] (fine : s.Fine) (pos : 0 < folds) (some : ∃ h, L.path h) (sure : x.Sure L) (laid : x.Laid L) (opened : x.columns.isSome) :
    wp (Opening.finish.V x) s fun _ s' => ∃ δ, Gains s s' δ ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → x.Valued μ → δ μ = 0 := by
  obtain ⟨h₀, p⟩ := some; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 opened
  let := L.decoding h₀
  have f := (sure.2 _ _ _ (L.allows p)).1
  have pad := f.oracle.1.code.2.1
  have within : ∀ b ∈ x.blocks, b.first + b.count ≤ x.oracle.rows := by simp [Opening.V.blocks]
  refine wp_bind (wp_coins_all fun k _ _ _ _ => wp_bind (wp_coins_all fun k' _ _ _ _ => wp_bind (wp_pure (wp_bind (wp_coins_all fun rho u v size _ => ?_)))))
  obtain ⟨δ, test, zero⟩ := test_zero (k := k) (k' := k') (rho := rho) (fine.at u v) pad ⟨_, (laid.2 _ _ _ (L.allows p)).2 y hy⟩ laid.1.1 within
  refine wp_then (wp_testOpening laid.1.1 f (by rw [hy]; exact test)) fun _ s₁ g₁ => ?_
  have z₁ h (D : Decoding) μ (a : L.Allows h D μ) (w : x.Valued μ) : δ μ + ∑ f ∈ range folds, rho f * x.atValues μ f = 0 := by
    have ⟨b, d, _⟩ := sure.2 h D μ a; have ⟨e, g⟩ := laid.2 h D μ a
    rw [zero μ d (g y hy) (size ▸ e), sum_eq_zero fun f m => by rw [atValues_zero b e w (mem_range.1 m), mul_zero], add_zero]
  have linear := f.values.2.2.1; have rest h D μ a := (sure.2 h D μ a).2.2
  generalize x.rest = u at rest linear ⊢
  cases u with
  | none => exact wp_bind (wp_pure (wp_pure ⟨_, g₁.at.at.at, z₁⟩))
  | some a =>
    rw [Option.toList_some, List.forIn_cons]
    refine wp_bind (wp_bind (wp_bind (wp_coins_all fun k'' _ _ _ _ => wp_then (wp_testRest (by exact g₁.fine) laid.1.1 (linear a rfl).1) fun _ s₂ g₂ =>
      wp_pure (wp_pure (wp_pure ⟨_, g₁.at.at.at.trans g₂.at, fun h D μ b w => ?_⟩)))))
    rw [Pi.add_apply, z₁ h D μ b w, zero_add]
    refine sum_eq_zero fun z m => ?_
    rw [Opening.V.atRest, folds_eval within (laid.2 h D μ b).1 pos (pad.trans le_self_add) (rest h D μ b a rfl z (mem_range.1 m))]; simp

theorem serves_openFolded : Serves A openFolded.V o s L 0 0 fun _ o' s' _ => o'.ending = o.ending ∧ s.pending ⊆ s'.pending := Runs.serves fun sure => by
  let := A.judge
  unfold openFolded.V
  refine hp_then ((Runs.refl sure).step serves_openColumns fun _ _ _ _ h => by rw [h.1]) fun _ p L₁ ⟨g₁, _, _, e₁, opened⟩ => hp_bind (hp_get ?_)
  refine hp_then (hp_for (fun _ q L' => Runs o s L L' q ∧ q.1.folded = p.1.folded ∧ q.2.pending = s.pending) ⟨g₁, rfl, e₁⟩ fun _ i _ q _ _ g =>
    hp_then (g.1.step serves_testStack fun _ _ _ _ h => by rw [h.1]) fun _ _ _ h => hp_pure ⟨rfl, h.1, by rw [h.2.1]; exact g.2.1, h.2.2.trans g.2.2⟩)
    fun _ ⟨o₂, s₂⟩ L₂ ⟨g₂, same, e₂⟩ => ?_
  have l := g₂.sure.lists
  have start := (Runs.refl g₂.sure).lists (folded := []) ⟨l.1, l.2, List.forall_mem_nil _⟩ fun _ _ u x m => u x (List.mem_append_left _ (by simpa using m))
  refine hp_bind (hp_modifyGet ?_)
  refine hp_then (hp_for (fun _ q L' => L' = L₂ ∧ Runs o₂ s₂ L₂ L₂ q ∧ q.2.pending = s.pending) ⟨rfl, start, e₂⟩ ?_) ?_
  · rintro done x _ ⟨o₃, s₃⟩ _ split ⟨rfl, g₃, e₃⟩
    have m : x ∈ o₂.folded := by simp [show o₂.folded = _ from split]
    obtain ⟨D, μ, f⟩ := g₃.sure.shape
    exact hp_bind (hp_lift (hp_of (wp_finish_zero f.state.1 (by have := f.state.2.2; simp at this; omega) g₃.sure.some (l.3 x m).1 (l.3 x m).2.2 (opened x (same ▸ m)))
      fun _ _ ⟨_, g, zero⟩ => hp_pure ⟨rfl, rfl, g₃.gains g fun h D μ a _ w => zero h D μ a (w.2.1 x (List.mem_append_right _ m)), g.pending.trans e₃⟩))
  · rintro _ q _ ⟨rfl, g₃, e₃⟩
    exact hp_mono ((g₂.trans g₃).step serves_testBits fun _ _ _ _ h => by rw [h.2.2]) fun _ _ _ h => ⟨h.1, h.1.ending, e₃ ▸ h.2.2.1.pending⟩
end Readable.Direct
