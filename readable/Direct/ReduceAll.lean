-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The first step of all openings. -/
import Direct.ReduceSheet
import Direct.ReduceWords
import Direct.StackReduce
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet} {x : Opening.V}
local notation "c" => cardCount

abbrev Step := List Summand.V × (List Reduced.V → StateT Oracles.V V Unit)
structure Plan where
  (step : Step) (Y : ℕ → ℕ → Values) (alive handed : Bool) (back : List Reduced.V → F) (extra : F)
abbrev Plan.Steps (q : Plan) (μ o s) := Sumcheck.Steps q.step q.Y q.alive μ o s q.back
theorem Steps.later {step Y alive back μ' o' s'} (h : Steps step Y alive μ o s back) (l : o.Later μ s μ' o' s') : Steps step Y alive μ' o' s' back :=
  ⟨h.lively, fun _ _ _ k => h.after _ _ _ (later_trans l k)⟩
/-- What a list of actions has made so far. -/
structure Made (G : Prop) {α} (l : List α) (P : α → Plan → Prop) (J : Meanings → Oracles.V → State → Prop) (μ o s r r') (steps : List Step) (μ' o' s') (qs : List Plan) : Prop where
  (steps : steps = qs.map (·.step)) (later : Oracles.V.Later μ o s μ' o' s') (fine : o'.Fine μ' s') (kept : J μ' o' s')
  (each : ∀ q ∈ qs, q.Steps μ' o' s') (plans : List.Forall₂ P l qs)
  back : G → o'.Holds μ' s' (r' + (qs.map fun q => valueAll q.step.1 q.Y - q.extra).sum) → o.Holds μ s r
theorem phase (G : Prop) {α} {l : List α} {f : α → StateT Oracles.V V Step} {P J} (taken : α → F) (r) (fine : o.Fine μ s) (start : J μ o s)
    (each : ∀ a ∈ l, ∀ μ o s r, J μ o s → Oracles.V.Fine μ o s → wp (f a) (o, s) fun step p => ∃ μ' q, Made G [a] P J μ o s (r + taken a) r [step] μ' p.1 p.2 [q]) :
    wp (l.mapM f) (o, s) fun steps p => ∃ μ' qs, Made G l P J μ o s (r + (l.map taken).sum) r steps μ' p.1 p.2 qs := by
  induction l generalizing μ o s r with
  | nil => exact wp_pure ⟨μ, [], rfl, later_refl, fine, start, nofun, .nil, fun _ => id⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine wp_then (each a (by simp) _ _ _ (r + (l.map taken).sum) start fine) fun step p ⟨μ', q, h⟩ =>
      wp_then (ih (r + (valueAll q.step.1 q.Y - q.extra)) h.fine h.kept fun a m => each a (by simp [m])) fun steps _ ⟨μ'', qs, g⟩ => wp_pure
      ⟨μ'', q :: qs, congrArg₂ (· ++ ·) h.steps g.steps, later_trans h.later g.later, g.fine, g.kept,
        List.forall_mem_cons.2 ⟨(h.each q (by simp)).later g.later, g.each⟩, List.rel_append h.plans g.plans, fun t k => ?_⟩
    convert h.back t (by convert g.back t (by convert k using 1; simp; ring) using 1; simp; ring) using 1; simp; ring
theorem get_append {α} [Inhabited α] (l l' : List α) {n} (h : l.length = n) (i) : (l ++ l')[n + i]! = l'[i]! := by simp [← h, List.getElem?_append_right]
theorem get_left {α} [Inhabited α] (l l' : List α) {i} (h : i < l.length) : (l ++ l')[i]! = l[i]! := by simp [List.getElem?_append_left h]
/-- One move for all steps and the summands beside. -/
theorem gather {beside : List Summand.V} (Y) : ∀ qs : List Plan, (∀ q ∈ qs, q.alive → q.step.1 ≠ [] ∧ Lively q.step.1[0]!) →
    let all := qs.map (·.step.1) ++ beside.map ([·])
    ∃ (Z : ℕ → ℕ → Values) (I : List ℕ), I.length ≤ qs.countP (·.alive) ∧ (∀ n ∈ I, n < all.flatten.length ∧ Lively all.flatten[n]!) ∧
      valueAll all.flatten Z = (qs.map fun q => valueAll q.step.1 q.Y).sum + valueAll beside Y ∧
      ∀ k left, Moved all.flatten k left → (∀ n ∈ I, Reduced.coef.V left[n]! 0 ≠ 0) → ∃ own rest, (all.map List.length).splitLengths left = own ++ rest ∧
        List.Forall₂ (fun q y => Moved q.step.1 k y ∧ (q.alive → Reduced.coef.V y[0]! 0 ≠ 0)) qs own ∧ Moved beside k rest.flatten ∧
        owedAll all.flatten Z left = ((qs.zip own).map fun z => owedAll z.1.step.1 z.1.Y z.2).sum + owedAll beside Y rest.flatten
  | [], _ => by
    have e : (beside.map ([·])).flatten = beside := by induction beside <;> simp [*]
    simp only [List.map_nil, List.nil_append, e]
    refine ⟨Y, [], le_rfl, nofun, by simp, fun k left h _ => ⟨[], _, rfl, .nil, ?_⟩⟩
    rw [List.flatten_splitLengths _ _ (by rw [← List.length_flatten, e, h.left.length_eq])]; exact ⟨h, by simp⟩
  | q :: qs, h => by
    obtain ⟨Z, I, few, lively, value, after⟩ := gather Y qs fun x m => h x (by simp [m])
    simp only [List.map_cons, List.cons_append, List.flatten_cons]
    generalize qs.map (·.step.1) ++ beside.map ([·]) = all at *
    let n := q.step.1.length
    refine ⟨fun i => if i < n then q.Y i else Z (i - n), (if q.alive then [0] else []) ++ I.map (n + ·), by rw [List.countP_cons]; split <;> simp <;> omega,
      List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 fun i m => ?_⟩, ?_, fun k left moved alive => ?_⟩
    · split; swap; · nofun
      have := h q (by simp) ‹_›; have pos := List.length_pos_iff.2 this.1
      exact List.forall_mem_singleton.2 ⟨by simp [pos], by rw [get_left _ _ pos]; exact this.2⟩
    · rw [get_append _ _ rfl, List.length_append]; exact (lively i m).imp_left (by omega)
    · rw [List.sum_cons, add_assoc, ← value, valueAll, List.length_append, sum_range_add]
      exact congrArg₂ _ (sum_congr rfl fun i m => by rw [get_left _ _ (mem_range.1 m), if_pos (mem_range.1 m)]) (sum_congr rfl fun i _ => by rw [get_append _ _ rfl]; simp [n])
    have a := List.forall₂_take n moved.left; have b := List.forall₂_drop n moved.left
    rw [List.take_left' rfl] at a; rw [List.drop_left' rfl] at b
    have len : (left.take n).length = n := a.length_eq.symm
    rw [← List.take_append_drop n left] at alive
    obtain ⟨own, rest, e, each, side, owed⟩ := after k _ ⟨moved.drawn, b⟩ fun i m => by
      simpa only [get_append _ _ len] using alive _ (List.mem_append_right _ (List.mem_map_of_mem m))
    refine ⟨left.take n :: own, rest, by rw [List.splitLengths_cons, e]; rfl, .cons ⟨⟨moved.drawn, a⟩, fun t => ?_⟩ each, side, ?_⟩
    · simpa only [get_left _ _ ((List.length_pos_iff.2 (h q (by simp) t).1).trans_eq len.symm)] using alive 0 (by simp [t])
    · rw [List.zip_cons_cons, List.map_cons, List.sum_cons, add_assoc, ← owed, owedAll, List.length_append, sum_range_add]
      conv_lhs => rw [← List.take_append_drop n left]
      exact congrArg₂ _ (sum_congr rfl fun i m => by rw [get_left _ _ (mem_range.1 m), get_left _ _ ((mem_range.1 m).trans_eq len.symm), if_pos (mem_range.1 m)])
        (sum_congr rfl fun i _ => by rw [get_append _ _ rfl, get_append _ _ len]; simp [n])
/-- The steps after the move. -/
theorem after {k} (r) {qs : List Plan} {own} (rest) (h : List.Forall₂ (fun q y => Moved q.step.1 k y ∧ (q.alive → Reduced.coef.V y[0]! 0 ≠ 0)) qs own)
    (fine : o.Fine μ s) (each : ∀ q ∈ qs, q.Steps μ o s) :
    wp (forIn ((qs.map (·.step)).zip (own ++ rest)) PUnit.unit fun (z : Step × _) _ => z.1.2 z.2 >>= fun _ => pure (.yield PUnit.unit)) (o, s) fun _ p =>
      o.Later μ s μ p.1 p.2 ∧ p.1.Fine μ p.2 ∧ (p.1.ending = o.ending ∧ p.1.closing = o.closing) ∧ (p.1.Holds μ p.2 (r + ((qs.zip own).map fun z => z.1.back z.2).sum) →
        o.Holds μ s (r + ((qs.zip own).map fun z => owedAll z.1.step.1 z.1.Y z.2).sum)) := by
  induction h generalizing o s r with
  | nil => exact wp_pure ⟨later_refl, fine, ⟨rfl, rfl⟩, id⟩
  | @cons q y qs own a _ ih =>
    rw [List.map_cons, List.cons_append, List.zip_cons_cons, List.forIn_cons]
    refine wp_bind (wp_bind (((each q (by simp)).after _ _ _ later_refl _ _ a.1 a.2).use (r + ((qs.zip own).map fun z => owedAll z.1.step.1 z.1.Y z.2).sum) fine ?_))
    rintro _ _ _ _ l f ⟨rfl, quiet⟩ back
    refine wp_pure (wp_mono (ih (r + q.back y) f fun x m => (each x (by simp [m])).later l) fun _ _ ⟨l', f', e, back'⟩ =>
      ⟨later_trans l l', f', ⟨e.1.trans quiet.2.2.1, e.2.trans quiet.1⟩, fun g => ?_⟩)
    convert (back (by convert back' (by convert g using 1; simp; ring) using 1; ring)).1 using 1; simp; ring
theorem flagged {q₁ q₂ : List Plan} {handed} {own rest : List (List Reduced.V)} (no : ∀ q ∈ q₂, !q.handed) (e : handed = q₁.map (·.handed))
    (len : (q₁ ++ q₂).length = own.length) :
    ((handed.zip (own ++ rest)).filter (·.1)).map (·.2) = (((q₁ ++ q₂).zip own).filter (·.1.handed)).map (·.2) := by
  subst e
  induction q₁ generalizing own with
  | nil => simpa using fun q _ m => by simpa using no q (List.of_mem_zip m).1
  | cons q l ih => cases own; cases len; cases h : q.handed <;> simpa [h] using ih (by simpa using len)
theorem handedBack {net : List Reduced.V → F} {For : List Reduced.V → Prop} {qs : List Plan} {own}
    (h : List.Forall₂ (fun q y => q.back y - q.extra = (if q.handed then net y else 0) ∧ (q.handed → For y)) qs own) :
    let l := ((qs.zip own).filter (·.1.handed)).map (·.2)
    ((qs.zip own).map fun z => z.1.back z.2).sum - (qs.map (·.extra)).sum = (l.map net).sum ∧ ∀ y ∈ l, For y := by
  induction h with
  | nil => simp
  | @cons q y _ _ a _ ih =>
    cases h : q.handed <;> simp only [h, List.zip_cons_cons, List.filter_cons, List.map_cons, List.sum_cons, Bool.false_eq_true, if_true, if_false] at a ⊢
    exacts [⟨by linear_combination a.1 + ih.1, ih.2⟩, ⟨by linear_combination a.1 + ih.1, List.forall_mem_cons.2 ⟨a.2 trivial, ih.2⟩⟩]
/-- Y are the operands of the summands beside, and H the masked weights on the sheet of masked, which has them up to the power p. -/
theorem wp_firstStep {wordsOnly beside masked} (Y : ℕ → ℕ → Values) (H : ℕ → Values) (p : ℕ)
    (power : ∀ y ∈ o.sheets, ∀ u ∈ masked, SecretV.key u = y.all.key → y.maskedWeights = p) (r) (fine : Oracles.V.Fine μ { o with closing := [] } s)
    (fits : ∀ k ∈ o.closing, Tiles.Fits (Kept.tiles.V k)) : wp (reduce.V sheet wordsOnly beside masked) (o, s) fun all z => let n := all.length - beside.length
      ∃ μ', o.Later μ s μ' z.1 z.2 ∧ z.1.Fine μ' z.2 ∧ (z.1.ending = o.ending ∧ z.1.closing = [] ∧ (∃ k, Moved beside k (all.drop n).flatten) ∧
      ∀ left ∈ all.take n, ∃ y ∈ o.sheets, s.Fixed y.all.key ∧ 0 < y.maskedWeights ∧ HandedFor y masked left) ∧ ((∀ k ∈ o.closing, k.Tame) →
      z.1.Holds μ' z.2 (r + (((all.take n).map (hiddenNet H (μ (masked.elim 0 (·.key))) p)).sum + owedAll beside Y (all.drop n).flatten)) → o.Holds μ s (r + valueAll beside Y)) := by
  let net := hiddenNet H (μ (masked.elim 0 (·.key))) p
  let For left := ∃ y ∈ o.sheets, s.Fixed y.all.key ∧ 0 < y.maskedWeights ∧ HandedFor y masked left
  let Good (q : Plan) := ∀ k left, Moved q.step.1 k left → q.back left - q.extra = (if q.handed then net left else 0) ∧ (q.handed → For left)
  let T (q : Oracle.V × List Words) := (q.2.map fun w => (o.words[w.number]!.1.toList.map (·.worth μ w)).sum).sum
  refine wp_bind (wp_modifyGet ?_)
  simp only [List.partition_eq_filter_filter]
  generalize hs : List.filter (not ∘ _) o.openSheets = sheets
  generalize hw : (fun q : Oracle.V × List Words => q.2.all _) = ready
  generalize ho : Oracles.V.mk .. = o₁
  have same : o₁.sheets = o.sheets ∧ o₁.words = o.words ∧ o₁.ending = o.ending ∧ o₁.closing = [] := ho ▸ ⟨rfl, rfl, rfl, rfl⟩
  have f₁ : o₁.Fine μ s := ho ▸ { fine with
    sheets := ⟨fine.sheets.1, fun x m => fine.sheets.2 x (List.mem_of_mem_filter m)⟩, claims := ⟨nofun, fine.claims.2⟩
    words := ⟨fine.words.1.sublist (List.filter_sublist.flatMap _), fun q m => fine.words.2 q (List.mem_of_mem_filter m)⟩ }
  have l₁ : o.Later μ s μ o₁ s := ho ▸ later_of .refl
  have b₁ t (h : o₁.Holds μ s (t + ((o.openWords.filter ready).map T).sum)) : o.Holds μ s t := by
    subst ho; refine ⟨?_, { h.2 with }⟩
    rw [← h.1, Oracles.V.worth, Oracles.V.worth, ← ((List.filter_append_perm ready o.openWords).map _).sum_eq, List.map_append, List.sum_append]
    simp only [T, Function.comp_def]; ring
  refine wp_then (wp_mapM_each (· = (o₁, s)) (fun x b => b = decide (o.sheets[x.number]!.maskedWeights > 0)) rfl fun x _ _ e => by
    subst e; exact wp_bind (wp_state_of fun y _ e => wp_pure ⟨by rw [← same.1, e], rfl⟩)) ?_
  rintro handed _ ⟨flags, rfl⟩
  let J μ' o' (s' : State) := μ' = μ ∧ Grown s o₁ o' ∧ ∀ k, s.Fixed k → s'.Fixed k
  have next {o' s' o'' s''} (h : J μ o' s') (l : o'.Later μ s' μ o'' s'') (g : Grown s' o' o'') : J μ o'' s'' :=
    ⟨rfl, h.2.1.trans ⟨g.1, fun i y m f => g.2 i y m (h.2.2 _ f)⟩, fun k f => (l.keeps k (h.2.2 k f)).1⟩
  refine wp_then (phase True (J := J) (P := fun x q => !q.alive ∧ q.handed = decide (o.sheets[x.number]!.maskedWeights > 0) ∧ Good q) 0
    (r + valueAll beside Y + ((o.openWords.filter ready).map T).sum) f₁ ⟨rfl, ⟨rfl, fun _ y m _ => ⟨_, m⟩⟩, fun _ => id⟩ ?_) ?_
  · rintro x m _ o' s' t j f
    obtain ⟨e, grown, keeps⟩ := id j; obtain rfl := e.symm
    obtain ⟨y, hy, fixed, last, points⟩ := fine.sheets.2 x (List.mem_of_mem_filter (hs ▸ m))
    obtain ⟨d, e⟩ := grown.2 _ y (same.1 ▸ hy) fixed
    have mem := Array.mem_of_getElem? hy; have g := (fine.sheets.1 y mem).committed fixed
    simp only [SheetState.V.answered, show y.last = false by simpa using last, Bool.false_eq_true, if_false] at g
    refine wp_bind (wp_state_of fun z hz _ => ?_); cases e.symm.trans hz
    refine wp_bind ((spec_startOpening ⟨g.1, ⟨_, g.2.2.2.1⟩, points⟩).use t f ?_)
    rintro a ν o₂ z l f₂ ⟨_, _, oracle, started, grown'⟩ back; subst ν z
    obtain ⟨d', e'⟩ := grown'.2 _ _ e (keeps _ fixed)
    refine wp_mono (hands_reduceSheet H e' (keeps _ fixed) last oracle started t f₂) fun step z ⟨Z, bk, extra, l', f', grown'', steps, back', after⟩ =>
      ⟨_, ⟨step, Z, false, decide (y.maskedWeights > 0), bk, extra⟩, rfl, later_trans l l', f', next (next j l grown') l' grown'', by simpa using steps,
        .cons ⟨rfl, by rw [getElem!_def, show o.sheets[x.number]? = _ from hy], fun k left moved => ?_⟩ .nil, fun _ h => (back (back' (by simpa using h))).1⟩
    obtain ⟨a, b⟩ := after k left moved
    refine ⟨a.trans ?_, fun h => ⟨y, mem, fixed, of_decide_eq_true h, b (of_decide_eq_true h)⟩⟩
    dsimp only; split <;> rename_i h
    · obtain ⟨⟨u, ⟨⟩, key, -⟩, -⟩ := b (of_decide_eq_true h)
      exact congrArg₂ (hiddenNet H · · left) (congrArg μ key.symm) (power y mem u rfl key)
    · simp [hiddenNet, show y.maskedWeights = 0 by simpa using h]
  rintro _ ⟨o₂, s₂⟩ ⟨_, q₁, rfl, l₂, f₂, j₂, e₂, p₂, b₂⟩
  obtain rfl := j₂.1.symm
  refine wp_then (phase True (J := J) (P := fun _ q => !q.alive ∧ !q.handed ∧ Good q) T
    (r + valueAll beside Y + (q₁.map fun q => valueAll q.step.1 q.Y - q.extra).sum) f₂ j₂ ?_) ?_
  · rintro x m _ o' s' t j f
    obtain ⟨e, grown, keeps⟩ := id j; obtain rfl := e.symm
    obtain ⟨a, b, d, each⟩ := fine.words.2 x (List.mem_of_mem_filter m)
    refine wp_bind ((spec_startOpening ⟨a, b, d⟩).use (t + T x) f ?_)
    rintro a ν o₂ z l f₂ ⟨_, _, oracle, started, grown'⟩ back; subst ν z
    have words : o₂.words = o.words := by rw [grown'.1, grown.1]; exact same.2.1
    exact wp_mono (hands_reduceWords started (fun w k => let ⟨_, a, _, _, b⟩ := each w k; oracle ▸ words ▸ ⟨a, b⟩) t f₂)
      fun step z ⟨Z, bk, extra, l', f', grown'', steps, back', after⟩ =>
      ⟨_, ⟨step, Z, false, false, bk, extra⟩, rfl, later_trans l l', f', next (next j l grown') l' grown'', by simpa using steps,
        .cons ⟨rfl, rfl, fun k left moved => ⟨(after k left moved).1, nofun⟩⟩ .nil,
        fun _ h => by simpa using (back (by simpa [words] using back' (by simpa using h))).1⟩
  rintro _ ⟨o₃, s₃⟩ ⟨_, q₂, rfl, l₃, f₃, ⟨e, j₃, -⟩, e₃, p₃, b₃⟩
  obtain rfl := e.symm
  refine wp_then (phase (∀ k ∈ o.closing, k.Tame) (J := fun _ o' _ => o'.ending = o.ending ∧ o'.closing = []) (P := fun _ q => !q.handed ∧ Good q) 0
    (r + valueAll beside Y + ((q₁ ++ q₂).map fun q => valueAll q.step.1 q.Y - q.extra).sum) f₃ (by rw [show o₃ = _ from j₃.1]; exact same.2.2) ?_) ?_
  · exact fun i _ μ' o' s' t j f => wp_mono (makes_reduceStack (fun k m => ⟨by simpa using (List.mem_filter.1 m).2,
      fits k (List.mem_of_mem_filter m)⟩) t f) fun step z ⟨_, Z, alive, l, f', e, steps, back⟩ => ⟨_, ⟨step, Z, alive, false, 0, 0⟩, rfl, l, f',
        ⟨e.1.trans j.1, e.2.trans j.2⟩, by simpa using steps, .cons ⟨rfl, fun _ _ _ => ⟨sub_zero _, nofun⟩⟩ .nil, fun g h => by
        simpa using back (fun k m => g k (List.mem_of_mem_filter m)) (by simpa using h)⟩
  rintro _ ⟨o₄, s₄⟩ ⟨μ₄, q₃, rfl, l₄, f₄, j₄, e₄, p₄, b₄⟩
  rw [← List.map_append, ← List.map_append]
  have l := later_trans (later_trans l₁ l₂) (later_trans l₃ l₄)
  have of {α} {l : List α} {P : α → Plan → Prop} {qs} (h : List.Forall₂ P l qs) : ∀ q ∈ qs, ∃ a, P a q := by induction h <;> simp_all; exact ⟨_, ‹_›⟩
  have each : ∀ q ∈ q₁ ++ q₂ ++ q₃, q.Steps μ₄ o₄ s₄ ∧ Good q := List.forall_mem_append.2 ⟨List.forall_mem_append.2
    ⟨fun q m => ⟨(e₂ q m).later (later_trans l₃ l₄), (of p₂ q m).elim fun _ h => h.2.2⟩, fun q m => ⟨(e₃ q m).later l₄, (of p₃ q m).elim fun _ h => h.2.2⟩⟩,
    fun q m => ⟨e₄ q m, (of p₄ q m).elim fun _ h => h.2⟩⟩
  have few : (q₁ ++ q₂ ++ q₃).countP (·.alive) ≤ q₃.length := by
    rw [List.countP_append, List.countP_eq_zero.2 (List.forall_mem_append.2 ⟨fun q m => (of p₂ q m).elim fun _ h => by simpa using h.1,
      fun q m => (of p₃ q m).elim fun _ h => by simpa using h.1⟩), zero_add]; exact List.countP_le_length
  have flag own rest (len : (q₁ ++ q₂ ++ q₃).length = List.length own) : ((handed.zip (own ++ rest)).filter (·.1)).map (·.2) =
      (((q₁ ++ q₂ ++ q₃).zip own).filter (·.1.handed)).map fun z : Plan × List Reduced.V => z.2 := by
    rw [List.append_assoc] at len ⊢
    refine flagged (List.forall_mem_append.2 ⟨fun q m => (of p₃ q m).elim fun _ h => h.2.1, fun q m => (of p₄ q m).elim fun _ h => h.1⟩) ?_ len
    clear * - flags p₂; induction flags generalizing q₁ <;> cases p₂; rfl
    rename_i a _ ih _ _ b d; exact congrArg₂ _ (a.trans b.2.1.symm) (ih _ d)
  have back (g : ∀ k ∈ o.closing, k.Tame) (h : o₄.Holds μ₄ s₄ (r + valueAll beside Y + ((q₁ ++ q₂ ++ q₃).map fun q => valueAll q.step.1 q.Y - q.extra).sum)) :
      o.Holds μ s (r + valueAll beside Y) := by
    have zero {α : Type} (l : List α) : (l.map (0 : α → F)).sum = 0 := List.sum_map_zero
    simp only [zero, add_zero, List.map_append, List.sum_append, add_assoc] at h b₂ b₃ b₄
    exact b₁ _ (add_assoc r _ _ ▸ b₂ trivial (add_comm (List.sum _ : F) _ ▸ b₃ trivial (b₄ g h)))
  rw [p₄.length_eq]; generalize q₁ ++ q₂ ++ q₃ = qs at *
  refine wp_bind (wp_lift (wp_ghost (wp_ite (fun e => ?_) fun _ => ?_)))
  · obtain ⟨rfl, rfl⟩ : qs = [] ∧ beside = [] := by simpa using e
    exact wp_pure ⟨_, l, f₄, ⟨j₄.1, j₄.2, ⟨[], nofun, .nil⟩, nofun⟩, fun g h => back g (by simpa [valueAll, owedAll] using h)⟩
  obtain ⟨Z, I, count, lively, value, moved⟩ := gather (beside := beside) Y qs fun q m => (each q m).1.lively
  rw [List.map_map]
  refine wp_bind ((spec_moveAlive Z I (count.trans few) lively).use (r - (qs.map (·.extra)).sum) f₄ fun out μ₅ o₅ s₅ l₅ f₅ ⟨still, _, m, alive⟩ b₅ => ?_)
  obtain ⟨own, rest, e, parts, side, owed⟩ := moved _ _ m alive
  have len : rest.length = beside.length := by simpa [parts.length_eq] using (congrArg List.length e).symm
  erw [e]
  refine wp_then (after (r - (qs.map (·.extra)).sum + owedAll beside Y rest.flatten) rest parts f₅ fun q m => (each q m).1.later l₅)
    fun _ z ⟨l₆, f₆, j₆, b₆⟩ => wp_pure ?_
  obtain ⟨total, known⟩ := handedBack (net := net) (For := For) (List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 parts).imp_right
    fun h q y m => (each q (List.of_mem_zip m).1).2 _ _ (h m).1))
  simp only [flag own rest parts.length_eq, List.drop_left' (parts.length_eq.symm.trans (List.length_map _).symm), List.length_append, len,
    Nat.add_sub_cancel, List.take_left, List.drop_left]
  refine ⟨_, later_trans l (later_trans l₅ l₆), f₆, ⟨j₆.1.trans (still.1.2.2.1.trans j₄.1), j₆.2.trans (still.1.1.trans j₄.2), ⟨_, side⟩, known⟩,
    fun g h => back g ?_⟩
  convert (b₅ (by convert b₆ (by convert h using 1; rw [← total]; ring) using 1; rw [owed]; ring)).1 using 1
  rw [value]; clear * -; induction qs <;> simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]; ring
  rename_i ih; linear_combination ih
theorem spec_reduce {wordsOnly beside masked} (Y : ℕ → ℕ → Values) (H : ℕ → Values) (p : ℕ)
    (power : ∀ y ∈ o.sheets, ∀ u ∈ masked, SecretV.key u = y.all.key → y.maskedWeights = p) :
    Spec (reduce.V sheet wordsOnly beside masked) μ o s (valueAll beside Y) (fun all _ => let n := all.length - beside.length
      ((all.take n).map (hiddenNet H (μ (masked.elim 0 (·.key))) p)).sum + owedAll beside Y (all.drop n).flatten)
    fun all _ o' _ => let n := all.length - beside.length
      o'.ending = o.ending ∧ o'.closing = [] ∧ (∃ k, Moved beside k (all.drop n).flatten) ∧
      ∀ left ∈ all.take n, ∃ y ∈ o.sheets, s.Fixed y.all.key ∧ 0 < y.maskedWeights ∧ HandedFor y masked left := fun r fine =>
  wp_mono (wp_firstStep Y H p power r { fine with claims := ⟨nofun, fine.claims.2⟩ } fun k m => (fine.claims.1 k m).1)
    fun _ _ => .imp fun _ ⟨a, b, d, e⟩ => ⟨a, b, d, fun h => ⟨e fine.claims.1 h, trivial⟩⟩
theorem _root_.Readable.Direct.spec_reducePlain {wordsOnly} : Spec (reducePlain.V sheet wordsOnly) μ o s 0 0 fun _ _ o' _ => o'.ending = o.ending ∧ o'.closing = [] := fun r fine =>
  wp_bind ((spec_reduce (beside := []) (masked := none) 0 0 0 nofun).use r fine fun all μ' _ _ l f e back => wp_lift (wp_require fun h =>
    ⟨μ', l, f, ⟨e.1, e.2.1⟩, by simpa [List.isEmpty_iff.1 h, valueAll, owedAll] using back⟩))
end Readable.Direct.Sumcheck
