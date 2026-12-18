-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The last step of the page Last. -/
import Direct.Sheet
import Direct.LastMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
theorem wp_sheet [Judge] {Q} (h : Q o.sheets[sheet.number]! (o, s)) : wp (Sheet.state.V sheet) (o, s) Q := by unfold Sheet.state.V; wp_steps; exact h
theorem holds_of_empty {r} (empty : Oracles.empty.V o) (h : s.worth μ + r = 0) : o.Holds μ s r := by
  simp only [Oracles.empty.V, decide_eq_true_eq, List.isEmpty_iff, List.append_eq_nil_iff, Array.all_eq_true', Option.isNone_iff_eq_none] at empty
  obtain ⟨-, a, -, ⟨⟨b, d⟩, e⟩, g, t, k, stack⟩ := empty
  refine ⟨?_, by simp [d, e], fun z m => ?_, by simp [k]⟩
  · rw [Oracles.V.worth, List.sum_eq_zero (l := o.stack.toList.map _) (List.forall_mem_map.2 fun z m => by
      simp [Stack.V.worth, stack z (Array.mem_def.2 m)])]
    simpa [a, b, g, t] using h
  · obtain ⟨-, u, -, -, v, w⟩ := stack z m
    exact ⟨by simp [u], by simp [v], fun t row lt => by rcases w with w | w <;> simp_all⟩
def undealt (y : SheetState.V) : SheetState.V := { y with dealt := [] }
/-- The inner product of weights and sheet. -/
def weighedSheet (μ : Meanings) (y : SheetState.V) (W : ArrV) : F := ∑ card ∈ range c, ∑ i ∈ range y.size, W [card, i] * μ y.all.key [card, i]
theorem wp_weighAll {last : List Sheet} (fine : o.Fine μ s) : wpS (last.mapM (Sheet.weights.V ·)) o s fun W o' s' =>
    let ys := last.map (o'.sheets[·.number]!)
    o'.Fine μ s' ∧ Oracles.empty.V o' = Oracles.empty.V o ∧ W.length = last.length ∧ (∀ y ∈ ys, s'.Fixed y.all.key) ∧
      (o'.Holds μ s' (ys.zipWith (weighedSheet μ) W).sum → o.Holds μ s 0) := by
  refine wp_mapM (fun (l : List Sheet) W (p : Oracles.V × State) => let ys := l.map (p.1.sheets[·.number]!); p.1.Fine μ p.2 ∧ Oracles.empty.V p.1 = Oracles.empty.V o ∧
    W.length = l.length ∧ (∀ y ∈ ys, p.2.Fixed y.all.key) ∧ (p.1.Holds μ p.2 (ys.zipWith (weighedSheet μ) W).sum → o.Holds μ s 0))
    ⟨fine, rfl, rfl, nofun, id⟩ ?_
  rintro done x - W ⟨o₁, s₁⟩ - ⟨fine, e, len, fixed, back⟩
  refine wp_mono (spec_weights ((done.map (o₁.sheets[·.number]!)).zipWith (weighedSheet μ) W).sum fine) ?_
  rintro w ⟨o₂, s₂⟩ ⟨μ₂, later, fine', ⟨k, -, fix, e'⟩, back'⟩; obtain rfl : μ = μ₂ := k.symm
  have same (i : ℕ) : undealt o₂.sheets[i]! = undealt o₁.sheets[i]! := by
    dsimp only at e'; rw [e']; simp only [getElem!_def, Array.getElem?_modify]
    split_ifs <;> cases o₁.sheets[i]? <;> rfl
  have keys (i : ℕ) : o₂.sheets[i]!.all.key = o₁.sheets[i]!.all.key := congrArg (·.all.key) (same i)
  have worth (i : ℕ) : weighedSheet μ o₂.sheets[i]! = weighedSheet μ o₁.sheets[i]! := (congrArg (weighedSheet μ) (same i) :)
  refine ⟨fine', (congrArg Oracles.empty.V e').trans e, by simp [len], ?_, fun k => back ?_⟩
  · simp only [List.map_append, List.forall_mem_append, List.forall_mem_map, List.map_cons, List.map_nil, List.forall_mem_singleton, keys] at fixed ⊢
    exact ⟨fun y m => (later.keeps _ (fixed y m)).1, fix⟩
  · rw [add_zero] at back'; refine (back' ?_).1
    simp only [List.zipWith_map_left, worth] at k ⊢
    rw [List.zipWith_append len.symm] at k; simp at k; exact k
theorem wp_states [Judge] {γ} {last : List Sheet} {g : Sheet → StateT Oracles.V V γ} (out : SheetState.V → γ)
    (h : ∀ x Q, Q (out o.sheets[x.number]!) (o, s) → wp (g x) (o, s) Q) {Q} (q : Q ((last.map (o.sheets[·.number]!)).map out) (o, s)) : wp (last.mapM g) (o, s) Q := by
  refine wp_mono (wp_mapM (fun l b p => b = (l.map (o.sheets[·.number]!)).map out ∧ p = (o, s)) ⟨rfl, rfl⟩ ?_) fun _ _ ⟨a, b⟩ => a ▸ b ▸ q
  rintro _ x - _ _ - ⟨rfl, rfl⟩; exact h _ _ ⟨by simp, rfl⟩
theorem sum_zip {A B C D : Type} {R : A → C → Prop} {g : A → D} {u : D × B × C → F} {u' : A → B → F} (h : ∀ y W v, R y v → u (g y, W, v) = u' y W)
    {ys vs} (r : List.Forall₂ R ys vs) : ∀ Ws, (((ys.map g).zip (Ws.zip vs)).map u).sum = (ys.zipWith u' Ws).sum := by
  induction r with
  | nil => simp
  | cons a _ ih => intro Ws; cases Ws <;> simp [h _ _ _ a, ← ih]
theorem sum_zipWith {A B : Type} (u u' : A → B → F) (a : F) : ∀ (l : List A) (l' : List B),
    (l.zipWith (fun y W => u y W + a * u' y W) l').sum = (l.zipWith u l').sum + a * (l.zipWith u' l').sum
  | [], _ | _ :: _, [] => by simp
  | _ :: l, _ :: l' => by simp only [List.zipWith_cons_cons, List.sum_cons, sum_zipWith u u' a l l']; ring
theorem wp_conclude {last} (fine : o.Fine μ s) (empty : Oracles.empty.V o) : wp (conclude.V last) (o, s) fun _ _ => o.Holds μ s 0 := by
  unfold conclude.V
  wp_use wp_weighAll fine
  rintro W ⟨o, s⟩ ⟨fine, same, len, fixed, back⟩
  refine wp_bind (wp_states (·.oracle) (fun _ _ h => wp_bind (wp_sheet (wp_pure h))) (wp_bind (wp_states id (fun _ _ => wp_sheet) ?_)))
  generalize hy : last.map (o.sheets[·.number]!) = ys at *
  refine wp_bind (wp_lift (wp_require fun all => wp_bind (wp_lift (wp_absorb fun known _ hk => wp_bind (wp_lift (wp_noTermsLeft fun none =>
    wp_bind (wp_lift (wp_ghost (wp_bind (wp_lift (wp_sendSealed fun masked hm => ?_)))))))))))
  have good : ∀ y ∈ ys, y.last ∧ y.answered.Fine ∧ μ y.all.key = y.value ∧ y.oracle.code.length = y.size ∧ 3 * c ≤ y.oracle.rows ∧
      y.oracle.code.points = 2 := fun y m => by
    have l : y.last := by simpa using List.all_eq_true.1 (of_decide_eq_true all).1 y (by simpa using m)
    have : y ∈ o.sheets := by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hy ▸ m)
      by_cases k : x.number < o.sheets.size
      · simp [k]
      · rw [getElem!_neg o.sheets _ k] at l; cases l
    obtain ⟨a, -, b, d⟩ := (fine.sheets.1 y this).committed (fixed y m)
    exact ⟨l, a, b, by simpa [l] using d⟩
  let row (k : ℕ) (y : SheetState.V) (W : ArrV) := ∑ card ∈ range c, ∑ i ∈ range y.size, W [card, i] * y.answered.value [y.oracle.code.randomness + i, k + card]
  have code : ∀ y : SheetState.V, y.answered.code = y.oracle.code ∧ y.answered.rows = y.oracle.rows ∧ y.answered.word = y.oracle.word ∧
    y.answered.points = y.oracle.points := fun y => by unfold SheetState.V.answered; split <;> simp
  have luck := luck_lasts (all := ys.map (·.answered)) (List.forall_mem_map.2 fun y m => ⟨(good y m).2.1, (code y).2.1 ▸ (good y m).2.2.2.2.1⟩)
    ((ys.zipWith (row c) W).sum - masked.entry [0]) (s.known + (ys.zipWith (row 0) W).sum)
  refine wp_bind (wp_lift (wp_coins (fun x => let e := fun i => coinOf prime (x i); (_ + e 0 * _ = 0 → _) ∧ ∀ y ∈ _, Unmasks y e)
    (fun _ => luck.trans_eq (by simp only [List.map_map, Function.comp_def, code])) fun x _ _ ⟨lin, unmasks⟩ => ?_))
  have he : CoinV.entry { size := 2, raw := x } = fun i => coinOf prime (x i) := funext fun i => by simp [CoinV.entry]
  rw [← he] at lin unmasks; generalize CoinV.entry { size := 2, raw := x } = e at *
  refine wp_then (wp_mapM_each (fun p : Oracles.V × State => o = p.1) (fun _ _ => True) rfl fun _ _ ⟨_, _⟩ k =>
    wp_bind (wp_lift (wp_ghost (wp_lift (wp_send fun _ _ _ => ⟨trivial, k⟩))))) ?_
  rintro shown ⟨o₁, s₁⟩ ⟨hs, k⟩; obtain rfl : o = o₁ := k
  have hs : shown.length = ys.length := by simpa using hs.length_eq.symm
  refine wp_bind (wp_lift (wp_mono (wp_openSealed (List.forall_mem_map.2 fun y m => ?_) fun i => ShowsAt ys[i]!.answered e shown[i]!) ?_))
  · have := (good y m).2.1; simpa only [code, Worded] using And.intro this.word.1 (And.intro this.word.2.1 this.code.1)
  rintro columns s₂ ⟨hc, place, opened, near⟩
  refine wp_bind (wp_lift (wp_define fun totals _ ht => wp_bind (wp_lift (wp_reveal (wp_bind (wp_lift (wp_check fun total => ?_)))))))
  rw [List.length_map] at hc opened near
  have hl : last.length = ys.length := by simp [← hy]
  refine wp_then (wp_for (fun done (p : Oracles.V × State) => o = p.1 ∧ ∀ i < done.length, (∀ q < ys[i]!.oracle.code.t, ShowsAt ys[i]!.answered e shown[i]! (place i q)) ∧
    ShowsAnswers ys[i]!.answered e shown[i]!) ⟨rfl, nofun⟩ ?_) fun _ _ ⟨_, shows⟩ => wp_pure (back (holds_of_empty (same.trans empty) ?_))
  · rintro done a rest ⟨o₃, s₃⟩ cut ⟨k, old⟩; obtain rfl : o = o₃ := k
    have hi : done.length < ys.length := by have := congrArg List.length cut; simp [hl, hs, hc] at this; omega
    obtain rfl : a = (last[done.length]!, ys[done.length]!.oracle, shown[done.length]!, columns[done.length]!) := by
      have := congrArg (·[done.length]?) cut; simpa [hi, hl, hs, hc, List.getElem?_eq_getElem, eq_comm] using this
    obtain ⟨i, at'⟩ : ∃ i, done.length = i := ⟨_, rfl⟩
    rw [at'] at hi old ⊢
    have m : ys[i]! ∈ ys := by simp [hi]
    have st : o.sheets[last[i]!.number]! = ys[i]! := by simp [← hy, hl ▸ hi]
    obtain ⟨shape, opened⟩ := opened i hi
    rw [show (ys.map (·.oracle))[i]! = ys[i]!.oracle by simp [hi]] at shape opened
    obtain ⟨l, ok, -, -, rows, two⟩ := good _ m
    have ans : ys[i]!.answered.answers.toArrV = ys[i]!.answers.toArrV := by rw [SheetState.V.answered, if_pos l]
    have shape' : ys[i]!.answers.shape = [2, ys[i]!.oracle.rows] := by simpa only [code, two, ans] using ok.word.2.2
    have box {n q f card} (hq : q < n) (hf : f < 2) (hc : card < c) : In [q, f, card] (tops [n, 2, c]) :=
      InBox.in (.cons hq (.cons hf (.cons hc .nil)))
    refine wp_bind (wp_bind (wp_lift (wp_coins_all fun _ _ _ _ _ => wp_pure (wp_bind (wp_bind (wp_lift (wp_coins_all fun _ _ _ _ _ => wp_pure ?_)))))))
    refine wp_bind (wp_lift (wp_reveal (wp_bind (wp_lift (wp_check fun inside => wp_bind (wp_sheet ?_))))))
    rw [st]
    refine wp_bind (wp_lift (wp_reveal (wp_bind (wp_lift (wp_check fun outside => wp_pure ⟨rfl, rfl, fun j hj => ?_⟩)))))
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < i + 1 by simpa [at'] using hj) with lt | rfl; · exact old j lt
    dsimp only at shape opened inside outside
    simp only [shape, shape', List.getElem!_cons_zero] at inside outside
    refine ⟨fun q hq card hc f hf => ?_, fun z hz card hc f hf => ?_⟩
    · obtain ⟨lt, hot, value, -⟩ := opened q hq
      have far : place j q ≤ 2 ^ 35 - 1 := by
        have : ys[j]!.oracle.code.n ≤ 2 ^ 35 := (CodesKit.exact_iff.1 (CodesKit.johnson_iff.1 ((code _).1 ▸ ok.code.1)).1).2.2
        omega
      have := inside _ (box hq hf hc)
      simp only [onFirst, onNone, hot, sum_tied lt, value _ (show card < _ by omega), value _ (show c * (1 + f) + card < _ by nlinarith),
        domainV, domLeaf, clip_cons_le far, clip_nil, List.headD_cons, zero_add, Nat.sub_zero] at this
      simp only [masking, evalF, Oracle.V.rowsWord, code, mul_comm (shown[j]!.entry _)] at this ⊢
      exact eq_add_of_sub_eq' (sub_eq_zero.1 this)
    · have := outside _ (box hz hf hc)
      simp only [masking, pastF, code, ans, onFirst, onNone, mul_comm (shown[j]!.entry _)] at this ⊢
      exact eq_add_of_sub_eq' (sub_eq_zero.1 this)
  · simp only [List.length_zip, List.length_map, hl, hs, hc, min_self] at shows
    have at' (i) (hi : i < ys.length) : (ys.map (·.oracle))[i]! = ys[i]!.oracle := by simp [hi]
    have near := near fun i hi q hq => (shows i hi).1 q (at' i hi ▸ hq)
    have rel : List.Forall₂ (fun y (v : LeafV) => y ∈ ys ∧ ∀ card < c, ∀ i < y.answered.code.length,
        v [card, 0, y.answered.code.randomness + i] = masking e y.answered.value (y.answered.code.randomness + i) card 0) ys shown :=
      List.forall₂_iff_get.2 ⟨hs.symm, fun i hi hi' => ⟨List.get_mem .., by
        have := unmasks _ (List.mem_map_of_mem (show ys[i]! ∈ ys by simp [hi])) _ (by simpa only [at' i hi, code] using near i hi) (shows i hi).2
        rwa [getElem!_pos ys i hi, getElem!_pos shown i hi'] at this⟩⟩
    have := total [0] (by simp [tops])
    simp only [onFirst, onNone, ht [0] (by simp), hk] at this
    rw [sum_zip (u' := fun y W => row c y W + e 0 * row 0 y W) (fun y W v ⟨m, k⟩ => ?_) rel, sum_zipWith] at this
    · rw [s.worth_of_none none, ← lin (by linear_combination this), add_right_inj]
      refine congrArg _ (List.ext_getElem (by simp) fun i hi _ => ?_)
      simp only [List.getElem_zipWith]
      obtain ⟨l, -, k, -⟩ := good _ (List.getElem_mem (l := ys) (n := i) (by simp at hi; omega))
      exact sum_congr rfl fun _ a => sum_congr rfl fun _ b => by simp [k, SheetState.V.value, l, mem_range.1 a, mem_range.1 b]
    · simp only [row, mul_sum, ← sum_add_distrib, ← (good y m).2.2.2.1, code, masking] at k ⊢
      exact sum_congr rfl fun _ a => sum_congr rfl fun _ b => by rw [k _ (mem_range.1 a) _ (mem_range.1 b)]; ring_nf
end Readable.Direct
