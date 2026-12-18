-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the first step of an opening. -/
import Direct.HonestPieces
import Direct.HonestReduceSheet
import Direct.HonestReduceWords
import Direct.HonestStackReduce
import Direct.HonestMove
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {sheet : Sheet} {x : Opening.V}
local notation "c" => cardCount

theorem SecretV.Area.wider {x : SecretV} {lo lo' hi} (h : x.Area lo hi) (le : lo' ≤ lo) : x.Area lo' hi :=
  h.imp fun _ => .imp_right fun a i m => (a i m).imp_right (.imp_left le.trans)
theorem hp_startOpening {oracle : Oracle.V} (sure : o.Sure s L) : hp A (startOpening.V oracle sheet) (o, s) L fun x p L' => L' = L ∧ p.2 = s ∧
    Runs o s L L p ∧ Grown s o p.1 ∧ x.oracle = oracle ∧ (∃ y ∈ o.sheets[sheet.number]?, x.values.key = y.all.key ∧ ∃ hi, Room p.1 x y.size hi ∧
      Unfilled p.1 s L y.all.key y.size hi) ∧ ∀ [Decoding], oracle.Fine ∧ c ∣ oracle.code.length ∧ (2 < oracle.code.points ↔ Setting.parameters.folds = 1) → Started x s := by
  let _ := A.judge
  have grown {o : Oracles.V} {y : SheetState.V} {n} (m : y ∈ o.sheets[sheet.number]?) (no : ¬ s.Fixed y.all.key) :
      Grown s o { o with sheets := o.sheets.modify sheet.number ({ · with size := n }) } := ⟨rfl, fun i z k f => ⟨z.dealt, by
    rw [Array.getElem?_modify, if_neg (by rintro rfl; cases Option.mem_unique m k; exact no f)]; exact k⟩⟩
  refine hp_bind (hp_lift (hp_pure (hp_then ((Runs.refl sure).step serves_add ?_) ?_))); · rintro _ _ _ _ ⟨-, -, -, -, -, -, -, _, -, _, -, -, -, rfl, -⟩; rfl
  rintro v ⟨_, _⟩ _ ⟨g, e₁, e₂, picks, even, named, no, shape, y, m, first, le, -, rfl, e₃, area, -⟩
  cases e₁; cases e₂; cases e₃
  have free {o' hi z} (k : z ∈ (Oracles.V.sheets o')[sheet.number]?) (e : z.all.key = y.all.key ∧ hi ≤ z.size) : Unfilled o' s L y.all.key y.size hi :=
    .inr ⟨not_not.1 fun n => no ⟨named, n⟩, ⟨_, z, k, e⟩, fun card i a _ w => by have := ((sure.sheets _ y m).2.pending no).2 _ w; simp at this; omega⟩
  obtain ⟨_, _, f⟩ := sure.shape; have pos := f.state.2.1
  have m' := modified m ({ · with size := first + [oracle.rows].prod })
  refine hp_ite (fun two => hp_pure ⟨rfl, rfl, g, grown m no, rfl, ⟨y, m, rfl, _, ⟨⟨_, _, m', rfl, le_rfl⟩, _, le_add_right le, le_rfl, area.wider le, shape, nofun⟩,
    free m' ⟨rfl, le_rfl⟩⟩, fun h => ⟨h, ⟨picks, even, nofun, by simp [two]⟩, rfl, named⟩⟩) fun two => hp_then (g.step serves_add ?_) ?_
  · rintro _ _ _ _ ⟨-, -, -, -, -, -, -, _, -, _, -, -, -, rfl, -⟩; rfl
  rintro a ⟨_, _⟩ _ ⟨g', e₁, e₂, ⟨ι, picks'⟩, -, -, no', shape', y', k, first', le', -, e, e₃, ⟨κ, inj, area'⟩, -⟩
  cases e₁; cases e₂; cases e₃; cases Option.mem_unique m' k
  have m'' := modified k ({ · with size := first' + [ceilDiv oracle.rows c, oracle.code.points].prod })
  refine hp_pure ⟨rfl, rfl, g', (grown m no).trans (grown m' no), rfl, ⟨y, m, rfl, _, ⟨⟨_, _, m'', rfl, le_rfl⟩, _, le_add_right le, le_add_right le',
    area.wider le, shape, ?_⟩, free m'' ⟨rfl, le_rfl⟩⟩, fun h => ⟨h, ⟨picks, even, ?_, by simp [two]⟩, rfl, named⟩⟩ <;> rintro _ ⟨⟩
  · have big : oracle.rows ≤ c * ceilDiv oracle.rows c := by
      rw [ceilDiv]; have := Nat.div_add_mod (oracle.rows + c - 1) c; have := Nat.mod_lt (oracle.rows + c - 1) pos; omega
    generalize ceilDiv oracle.rows c = n at *
    have box {z row} (u : z < oracle.code.points) (w : row < oracle.rows) : InBox [row / n, row % n, z] a.shape := by
      have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
      simpa [shape', u, Nat.mod_lt _ this] using Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    refine ⟨⟨fun l => κ [l[1]! / n, l[1]! % n, l[0]!], ?_, ?_⟩, rfl⟩
    · rintro _ (_ | ⟨u, _ | ⟨w, ⟨⟩⟩⟩) _ (_ | ⟨u', _ | ⟨w', ⟨⟩⟩⟩) e
      have := inj (box u w) (box u' w') e
      simp only [List.cons.injEq] at this ⊢; exact ⟨this.2.2.1, Nat.ext_div_mod this.1 this.2.1, trivial⟩
    · rintro _ (_ | @⟨z, _, _, _, u, _ | @⟨row, _, _, _, w, ⟨⟩⟩⟩)
      obtain ⟨b₁, b₂, b₃, b₄⟩ := area' _ (box u w)
      refine ⟨b₁, le'.trans b₂, b₃, fun x => (b₄ x ▸ ?_ : _ = _)⟩
      have := box u w; simp only [shape', List.forall₂_cons] at this
      refine (sum_eq_single_of_mem _ (mem_range.2 this.1) fun k _ ne => sum_eq_zero fun i v => ?_).trans
        ((sum_eq_single_of_mem _ (mem_range.2 this.2.1) fun i v ne => ?_).trans (by simp [Nat.div_add_mod]))
      all_goals rw [if_neg fun e => ?_, zero_mul]; have := (digit_eq this.2.1 (mem_range.1 v)).1 ((Nat.div_add_mod ..).trans e); omega
  · exact ⟨⟨fun _ _ => funext fun _ => by simp only [Secret.view.V, picks', Pi.add_apply, mul_add, sum_add_distrib],
      fun _ _ => funext fun _ => by simp only [Secret.view.V, picks', Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]⟩, by rw [e]; rfl⟩
theorem handed_back {k} {net : List Reduced.V → Hid → Meanings → F} {For : _ → Prop} {handed} {q₁ q₂ : List StepPiece} (rest) (no : ∀ q ∈ q₂, q.net = 0)
    (h : List.Forall₂ (fun (b : Bool) q => ∀ k y, Moved q.step.1 k y → q.net y = (if b then net y else 0) ∧ (b → For y)) handed q₁) {own}
    (moved : List.Forall₂ (fun q y => Moved q.step.1 k y) (q₁ ++ q₂) own) : let l := ((handed.zip (own ++ rest)).filter (·.1)).map (·.2)
    (∀ y ∈ l, For y) ∧ ∀ h μ, (((q₁ ++ q₂).zip own).map fun z => z.1.net z.2 h μ).sum = (l.map (net · h μ)).sum := by
  induction h generalizing own with
  | nil => exact ⟨nofun, fun h μ => List.sum_eq_zero (List.forall_mem_map.2 fun z m => by rw [no _ (List.of_mem_zip m).1]; rfl)⟩
  | @cons b q _ _ a _ ih =>
    obtain _ | ⟨u, v⟩ := moved; obtain ⟨a₁, a₂⟩ := a _ _ u; obtain ⟨i₁, i₂⟩ := ih v
    cases b <;> simp only [List.cons_append, List.zip_cons_cons, List.filter_cons, List.map_cons, List.sum_cons, a₁, i₂, Bool.false_eq_true, if_true, if_false]
    exacts [⟨i₁, by simp⟩, ⟨List.forall_mem_cons.2 ⟨a₂ rfl, i₁⟩, by simp⟩]
/-- The operands of the summands beside, and the masked weights on the sheet of masked, lie in registers. -/
theorem serves_reduce {wordsOnly} {beside : List Summand.V} {masked} (p : ℕ) (power : ∀ y ∈ o.sheets, ∀ u ∈ masked, SecretV.key u = y.all.key → y.maskedWeights = p)
    (operands : ∀ n < beside.length, ∀ i, L.Settled (L.mind.beside n i)) (weights : masked.isSome → ∀ n, L.Settled (L.mind.maskedWeights n)) :
    Serves A (reduce.V sheet wordsOnly beside masked) o s L (fun h _ => valueAll beside (L.mind.beside · · h)) (fun all h μ => let n := all.length - beside.length
      ((all.take n).map (hiddenNet (L.mind.maskedWeights · h) (μ (masked.elim 0 (·.key))) p)).sum + owedAll beside (L.mind.beside · · h) (all.drop n).flatten)
    fun all o' s' _ => let n := all.length - beside.length
      s.pending ⊆ s'.pending ∧ o'.ending = o.ending ∧ o'.closing = [] ∧ (∃ k, Moved beside k (all.drop n).flatten) ∧
      ∀ left ∈ all.take n, ∃ y ∈ o.sheets, s.Fixed y.all.key ∧ 0 < y.maskedWeights ∧ HandedFor y masked left := by
  let _ := A.judge
  intro sure
  obtain ⟨D₀, μ₀, fine⟩ := sure.shape
  let net left h (μ : Meanings) := hiddenNet (L.mind.maskedWeights · h) (μ (masked.elim 0 (·.key))) p left
  let For left := ∃ y ∈ o.sheets, s.Fixed y.all.key ∧ 0 < y.maskedWeights ∧ HandedFor y masked left
  let T (q : Oracle.V × List Words) μ := (q.2.map fun w => (o.words[w.number]!.1.toList.map (·.worth μ w)).sum).sum
  refine hp_bind (hp_modifyGet ?_)
  simp only [List.partition_eq_filter_filter]
  generalize hs : List.filter (not ∘ _) o.openSheets = sheets
  generalize hw : (fun q : Oracle.V × List Words => q.2.all _) = ready
  generalize ho : Oracles.V.mk .. = o₁
  have same : o₁.sheets = o.sheets ∧ o₁.words = o.words ∧ o₁.ending = o.ending ∧ o₁.closing = [] := ho ▸ ⟨rfl, rfl, rfl, rfl⟩
  have s₁ : o₁.Sure s L := ho ▸ { sure with
    fine := fun h D μ a => let ⟨f, r⟩ := sure.fine h D μ a; ⟨{ f with
      sheets := ⟨f.sheets.1, fun x m => f.sheets.2 x (List.mem_of_mem_filter m)⟩, claims := ⟨nofun, f.claims.2⟩
      words := ⟨f.words.1.sublist (List.filter_sublist.flatMap _), fun q m => f.words.2 q (List.mem_of_mem_filter m)⟩ },
      { r with answered := ⟨r.answered.1, fun q m => r.answered.2.1 q (List.mem_of_mem_filter m), r.answered.2.2⟩ }⟩
    opening := ⟨fun x m => sure.opening.1 x ((List.filter_sublist.map _).append_right _ |>.subset m), sure.opening.2⟩
    words := fun x m => sure.words x ((List.filter_sublist.flatMap _).append_right _ |>.subset m) }
  have a₁ : o.After s L o₁ s L ∧ o.Frame L o₁ s L := have ⟨a, b, _⟩ := after_refl (o := o) (s := s) (L := L)
    ho ▸ ⟨{ a with allows := fun g D μ u => ⟨u, { (a.allows g D μ u).2 with }⟩ }, b⟩
  have b₁ [Decoding] μ t (h : o.Holds μ s t) : o₁.Holds μ s (t + ((o.openWords.filter ready).map (T · μ)).sum) := by
    subst ho; refine ⟨?_, { h.2 with }⟩
    rw [← h.1, Oracles.V.worth, Oracles.V.worth, ← ((List.filter_append_perm ready o.openWords).map _).sum_eq, List.map_append, List.sum_append]
    simp only [T, Function.comp_def]; ring
  refine hp_bind (hp_of (wp_mapM_each (· = (o₁, s)) (fun x b => b = decide (o.sheets[x.number]!.maskedWeights > 0)) rfl fun x _ _ e =>
    by subst e; exact wp_bind (wp_state_of fun y _ e => wp_pure ⟨by rw [← same.1, e], rfl⟩)) ?_)
  rintro handed _ ⟨flags, rfl⟩
  obtain rfl : sheets.map (fun x => decide (o.sheets[x.number]!.maskedWeights > 0)) = handed :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (flags.imp fun _ _ => .symm)
  let J o' s' L' := Grown s o₁ o' ∧ Advances o₁ o' s s' L L' ∧ key o' sheet = key o sheet
  have start {o' s' L' oracle} {m : Opening.V → _} {t : [Decoding] → _} {net handed} (j : J o' s' L') (sure : o'.Sure s' L') (h : ∀ x o'' lo hi, Grown s' o' o'' →
      x.oracle = oracle → Room o'' x lo hi → (∀ [Decoding], oracle.Fine ∧ c ∣ oracle.code.length ∧ (2 < oracle.code.points ↔ Setting.parameters.folds = 1) → Started x s') →
      YieldsStep A o'' s' L' (m x) x.values.key lo hi @t net handed (Grown s' o'')) : hp A (startOpening.V oracle sheet >>= m) (o', s') L' fun step p L'' =>
      ∃ q, Piled A o' p.1 s' p.2 L' L'' (key o sheet) @t [q] ∧ q.step = step ∧ (q.net = net ∧ ∀ k y, Moved q.step.1 k y → handed y) ∧ J p.1 p.2 L'' := by
    refine hp_then (hp_startOpening sure) ?_
    rintro x ⟨o'', _⟩ _ ⟨e₁, e₂, g, grown, e, ⟨y, m, k, hi, room, free⟩, started⟩; cases e₁; cases e₂
    have is : key o sheet = y.all.key := by rw [← j.2.2, key, getElem!_def, m]
    obtain ⟨_, _, f⟩ := sure.shape
    refine hp_mono ((k ▸ h x _ _ _ grown e room started).piled g.sure free (.quiet g fun _ => id) (.inr fun z u v => ?_)) ?_; swap
    · obtain ⟨i, u⟩ := Array.getElem?_of_mem u; cases key_apart f u m (.head _) (v ▸ .head _); cases Option.mem_unique u m; rfl
    rintro _ p _ ⟨q, a, rfl, b, d, e⟩
    obtain ⟨y', m', same, -⟩ := a.onward.sheets _ y m; have d := grown.trans d
    exact ⟨q, is ▸ a, rfl, ⟨b, e⟩, j.1.trans ⟨d.1, fun i y m f => d.2 i y m (j.2.1.fixed _ f)⟩, j.2.1.trans a.onward, by rw [is, key, getElem!_def, m', ← same]⟩
  refine hp_then (hp_phase (key := key o sheet) (J := J) (P := fun x q => ∀ k y, Moved q.step.1 k y →
    q.net y = (if decide (o.sheets[x.number]!.maskedWeights > 0) then net y else 0) ∧ (decide (o.sheets[x.number]!.maskedWeights > 0) → For y)) 0 s₁
    ⟨⟨rfl, fun _ y m _ => ⟨_, m⟩⟩, after_refl.1.onward fun _ => id, by rw [key, same.1, key]⟩ ?_) ?_
  · rintro x m o' s' L' j sure'
    rw [← hs, List.mem_filter] at m
    obtain ⟨y, hy, fixed, last, points⟩ := fine.sheets.2 x m.1
    obtain ⟨d, e⟩ := j.1.2 _ y (same.1 ▸ hy) fixed
    have mem := Array.mem_of_getElem? hy; have is : o.sheets[x.number]! = y := by rw [getElem!_def, hy]
    have H : L'.mind.maskedWeights = L.mind.maskedWeights := j.2.1.registers "masked weights" (by simp)
    refine hp_bind (hp_wp (wp_state_of fun z hz _ => ?_)); cases e.symm.trans hz
    refine hp_mono (start (t := 0) (net := fun left h μ => hiddenNet (L.mind.maskedWeights · h) (μ y.all.key) y.maskedWeights left)
      (handed := fun left => 0 < y.maskedWeights → HandedFor y masked left) j sure' fun a o₂ lo hi grown oracle room started => ?_) ?_
    · obtain ⟨d', e'⟩ := grown.2 _ _ e (j.2.1.fixed _ fixed)
      refine H ▸ yields_reduceSheet (y := { y with dealt := d' }) e' last (by have := m.2; simp [is] at this; simp [this]) oracle room (fun h D μ u => started ?_)
        fun u n => H ▸ (weights u n).mono j.2.1.le
      have g := ((sure.fine h D μ (j.2.1.allows h D μ u).1).1.sheets.1 y mem).committed fixed
      simp only [SheetState.V.answered, show y.last = false by simpa using last, Bool.false_eq_true, if_false] at g
      exact ⟨g.1, ⟨_, g.2.2.2.1⟩, points⟩
    refine fun _ _ _ ⟨q, a, b, ⟨d, g⟩, j⟩ => ⟨q, a, b, fun k left moved => ?_, j⟩
    rw [is, d]; refine ⟨?_, fun h => ⟨y, mem, fixed, of_decide_eq_true h, g _ _ moved (of_decide_eq_true h)⟩⟩
    split <;> rename_i h
    · obtain ⟨⟨u, ⟨⟩, key, -⟩, -⟩ := g _ _ moved (of_decide_eq_true h)
      rw [power y mem u rfl key, ← key]; rfl
    · funext; simp [hiddenNet, show y.maskedWeights = 0 by simpa using h]
  rintro _ ⟨o₂, s₂⟩ L₂ ⟨q₁, g₂, rfl, p₂, j₂⟩
  refine hp_then (hp_phase (key := key o sheet) (J := J) (P := fun _ q => q.net = 0) T g₂.sure j₂ ?_) ?_
  · rintro x m o' s' L' j sure'
    have m := List.mem_of_mem_filter m
    refine hp_mono (start (net := 0) (handed := fun _ => True) j sure' fun a o₂ lo hi grown oracle room started => ?_) fun _ _ _ ⟨q, a, b, d, j⟩ => ⟨q, a, b, d.1, j⟩
    have words : o₂.words = o.words := by rw [grown.1, j.1.1]; exact same.2.1
    refine fun u => hp_mono (yields_reduceWords (oracle ▸ (j.2.1.grown sure').keeps (sure.opening.1 _ (List.mem_append_left _ (List.mem_map_of_mem m)))) room
      (fun h D μ u => ?_) u) fun _ _ _ ⟨_, _, _, _, a, b, d, e, f, g, k⟩ => ⟨_, _, _, _, a, b, d, e, f, g ▸ ⟨rfl, fun _ y m _ => ⟨_, m⟩⟩, words ▸ k⟩
    obtain ⟨f, r⟩ := sure.fine h D μ (j.2.1.allows h D μ u).1; obtain ⟨a, b, d, each⟩ := f.words.2 x m
    exact ⟨⟨started ⟨a, b, d⟩, oracle ▸ r.answered.2.1 x m⟩, fun w k => let ⟨_, a, _, _, b⟩ := each w k; oracle ▸ words ▸ ⟨a, b⟩⟩
  rintro _ ⟨o₃, s₃⟩ L₃ ⟨q₂, g₃, rfl, p₃, j₃, -⟩
  refine hp_then (hp_phase (key := key o sheet) (J := fun o' _ _ => o'.ending = o.ending ∧ o'.closing = []) (P := fun _ q => q.net = 0) 0 g₃.sure
    (by rw [show o₃ = _ from j₃.1]; exact same.2.2) fun i _ o' s' L' j sure' => hp_mono ((begins_reduceStack fun k m => ⟨by simpa using (List.mem_filter.1 m).2,
      fine.claims.1 k (List.mem_of_mem_filter m)⟩).yields.piled sure' (.inl rfl) (.quiet (.refl sure') fun _ => id) (.inl rfl))
      fun _ _ _ ⟨q, a, b, d, e, _⟩ => ⟨q, a, b, d, e.1.trans j.1, e.2.trans j.2⟩) ?_
  rintro _ ⟨o₄, s₄⟩ L₄ ⟨q₃, g₄, rfl, p₄, j₄⟩
  have g := g₂.append (g₃.append g₄)
  have of {α} {l : List α} {qs} (h : List.Forall₂ (fun _ (q : StepPiece) => q.net = 0) l qs) : ∀ q ∈ qs, q.net = 0 := by
    induction h; exacts [nofun, List.forall_mem_cons.2 ⟨‹_›, ‹_›⟩]
  have hand k rest own := handed_back (k := k) (own := own) (net := net) (For := For) (q₁ := q₁) rest (List.forall_mem_append.2 ⟨of p₃, of p₄⟩)
    (List.forall₂_map_left_iff.2 p₂)
  rw [List.append_assoc, ← List.map_append, ← List.map_append]
  generalize q₁ ++ (q₂ ++ q₃) = qs at *
  refine hp_bind (hp_lift (hp_ghost ?_))
  rw [List.map_map, List.map_map]
  generalize hL : L₄.think _ = L₅
  have B : L₄.mind.beside = L.mind.beside := congrArg (fun u n i => u (Nat.pair n i)) (g.onward.registers "beside" (by simp))
  have Y : L₅.mind.operand = joinedOf L.mind.beside qs := by
    rw [← hL, ← B, ← gathered_eq g.queue]; funext n i; simp [Ledger.think, Mind.gather, Mind.queue, Mind.operand, Mind.operands, Nat.unpaired, Function.comp_def]
  obtain ⟨s₅, on, f₅⟩ : o₄.Sure s₄ L₅ ∧ Advances o₄ o₄ s₄ s₄ L₄ L₅ ∧ o₄.Frame L₄ o₄ s₄ L₅ := by
    obtain ⟨a, b, d, -⟩ := sure_keeps (f := fun m => m.operands (m.gathered (qs.map (·.step.1.length)))) g.sure fun n _ u => Function.update_of_ne u ..
    obtain ⟨a', -, d', -⟩ := sure_think (f := fun m => m.queue (L₄.mind.queued <| · + (qs.map (·.step.1.length)).length)) a
      fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..
    exact hL ▸ ⟨a', (b.onward fun _ => id).trans onward_queue, d⟩
  have a₅ : o₁.After s L o₄ s₄ L₅ := (g.onward.trans on).after (by
    rw [← hL, ← queue_self (L := L)]; simp only [Ledger.think, Mind.gather, g.queue, List.length_map, stackOf_add, Mind.queue, Function.update_self])
  have frame : o₁.Frame L o₄ s₄ L₅ := fun i y m y' m' => (g.frame.trans f₅.but g.onward.sheets (fun _ => id) i y m y' m').imp_left fun u p a b => u p a b (by omega)
  have holds h (D : Decoding) μ (u : L₅.Allows h D μ) (v : L₅.valid h) r (w : o.Holds μ s r) := g.holds h D μ (on.allows h D μ u).1 (valid_of on.le u v) r
    (by simpa using b₁ μ r w)
  refine hp_ite (fun e => ?_) fun _ => ?_
  · obtain ⟨rfl, rfl⟩ : qs = [] ∧ beside = [] := by simpa using e
    exact hp_pure ⟨s₅, after_trans a₁.1 a₅, frame_trans a₁.1 a₅ a₁.2 frame, ⟨g.onward.pending, j₄.1, j₄.2, ⟨[], nofun, .nil⟩, nofun⟩,
      fun h D μ u v r w => by simpa [owedAll, valueAll] using holds h D μ u v _ w⟩
  obtain ⟨settled, value, split⟩ := joined (beside := beside) L.mind.beside qs
  refine hp_then (serves_moveAlive (fun h h' e n m i _ l _ => Y ▸ congrFun (settled (∀ i, L₅.Settled <| · i) (fun q u n i => ((g.each q u).1.settled n i).mono on.le)
    (fun n u i => (operands n u i).mono a₅.le) n m i h h' e) l) s₅) ?_
  rintro out ⟨o₆, s₆⟩ L₆ ⟨s₆', a₆, f₆, ⟨still, gentle, -, moved⟩, h₆⟩
  obtain ⟨own, rest, cut, size, each, side, owed⟩ := split _ _ moved
  obtain ⟨handedFor, nets⟩ := hand _ rest _ each
  have on := on.trans (a₆.onward gentle.pending)
  erw [cut]
  refine hp_then (hp_after rest each s₆' (after_trans a₅ a₆) (frame_trans a₅ a₆ frame f₆) (fun q m => (g.each q m).imp_left
    (·.later on (f₅.but.trans (f₆.but (lo := 0) (hi := 0)) (fun _ y m => ⟨y, m, rfl, le_rfl⟩) a₆.fixed) (.inr zero_le))) g.apart) ?_
  rintro _ z L₇ ⟨s₇, a₇, f₇, pending, quiet, h₇⟩
  have a := after_trans (after_trans a₅ a₆) a₇
  rw [List.length_map, each.length_eq, List.drop_left]
  generalize List.map _ (List.filter _ (List.zip _ (own ++ rest))) = l at *
  refine hp_pure ⟨s₇, after_trans a₁.1 a, frame_trans a₁.1 a a₁.2 f₇, ?_⟩
  simp only [List.length_append, size, Nat.add_sub_cancel, List.take_left, List.drop_left]
  refine ⟨⟨List.Subset.trans (g.onward.trans on).pending pending, quiet.2.2.1.trans (still.1.2.2.1.trans j₄.1), quiet.1.trans (still.1.1.trans j₄.2), ⟨_, side⟩, handedFor⟩,
    fun h D μ u v r w => ?_⟩
  have u₆ := (a₇.allows h D μ u).1; have v₆ := valid_of a₇.le u v
  have extra : ((qs.zip own).map fun z => z.1.back z.2 h).sum - (qs.map (·.extra h)).sum = (l.map (net · h μ)).sum := by
    have : ∀ q ∈ qs, ∀ y, Moved q.step.1 out.point y → q.back y h - q.extra h = q.net y h μ := fun q m => (g.each q m).1.net h D μ (on.allows h D μ u₆).1 _
    rw [← nets]; clear * - each this
    induction each with
    | nil => simp
    | cons a _ ih => rw [List.forall_mem_cons] at this; simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; linear_combination this.1 _ a + ih this.2
  have := h₆ h D μ u₆ v₆ (r - (qs.map (·.extra h)).sum) (by
    convert holds h D μ (a₆.allows h D μ u₆).1 (valid_of a₆.le u₆ v₆) _ w using 1
    simp only [Y, value, sub_eq_add_neg, List.sum_map_add, List.sum_neg, List.map_map, Function.comp_def]; ring)
  simp only [Y, Function.comp_def, owed] at this
  convert h₇ h D μ u v _ (by rwa [← add_assoc, add_right_comm] at this) using 1
  linear_combination -extra
theorem serves_reducePlain {wordsOnly} : Serves A (reducePlain.V sheet wordsOnly) o s L 0 0 fun _ o' s' _ =>
    o'.ending = o.ending ∧ o'.closing = [] ∧ s.pending ⊆ s'.pending := fun sure =>
  by let _ := A.judge; exact hp_then (serves_reduce 0 nofun nofun nofun sure) fun all _ _ ⟨a, b, d, e, f⟩ => hp_lift (hp_wp (wp_require fun g => ⟨a, b, d, ⟨e.2.1, e.2.2.1, e.1⟩, by
    obtain rfl : all = [] := by simpa using g
    simpa [owedAll, valueAll] using f⟩))
end Readable.Direct
