-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prime's stage. -/
import Chain.Priming
import Chain.OnCells
import Chain.Between
import Chain.BetweenHonest
import Floats.Refs
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Direct Finset Model Stand
twin primeStage
variable [Setting] [Unclassed] [M : Far] {T : Tiling} {y : Folds.V} {P : Tabs Direct.F → Pairs} {held : List ℕ} {lo K : ℕ → Prop} {s : Floats.V} {d : Descent.V}
local notation "c" => cardCount
local notation "𝔽" => Direct.F
/-- The folds read only R. -/
structure Folds.V.On (y : Folds.V) (P : Tabs 𝔽 → Pairs) (R : List ℕ) : Prop where
  (lows : y.lows = (P · |>.lows)) (pairs : ∀ θ θ', (∀ j ∈ R, θ j = θ' j) → P θ = P θ')
  keys : ∀ z ∈ y.all, z.1.Good ∧ Dy.Tensor.reads.V z.1 ⊆ R ∧ z.1.axes ⊆ tokens ++ Bfloat.heads
def Folds.V.Summed (y : Folds.V) (P : Pairs) (Θ : Tabs Dya) (v : Integers) : Prop := ∀ z ∈ y.all.zipIdx, z.1.2.Summed P z.2 (z.1.1.val Θ) v
theorem Folds.V.On.summed (on : y.On P held) {Q Θ Θ' v} (e : ∀ i ∈ held, Θ i = Θ' i) (h : y.Summed Q Θ v) : y.Summed Q Θ' v := fun z m =>
  let ⟨good, sub, _⟩ := on.keys _ (List.fst_mem_of_mem_zipIdx m)
  (show z.1.1.val Θ = z.1.1.val Θ' from funext fun η => good.val_reads fun j v => e j (sub v)) ▸ h z m
omit M in
theorem bare {w} (low : ∀ i, i ∈ held ∨ (d.commitments i).isSome → lo i) : Due.V.Fine ⟨[], [], [], [], [], [], [], [], [], (· ∈ held)⟩ lo d w :=
  ⟨rfl, nofun, nofun, fun _ _ _ a b e _ => ⟨a, nofun, nofun, b, e, nofun⟩, fun i m => ⟨low i (by simpa using m), nofun⟩⟩
abbrev onU (b : ℕ → 𝔽) (U : SecretV) : Ride :=
  ⟨Summand.dense.V ⟨[c, page / c], onFirst fun card => onFirst fun i => onNone (b (page / c * card + i))⟩ 1, .inr (.inr (.inr U))⟩
section
variable (h : Folded y P held) (tiles : T.Tiles) {x : LateClaim.V} {cells : Cells} (post : Primed T y x.rest) {θ : Tabs 𝔽}
include h
theorem fit_onU {b U} (u : U.entry = id ∧ U.shape = [page]) :
    (onU b U).Fit [U] [] ∧ ∀ θ μ, riding [onU b U] θ μ = ∑ j ∈ range page, b j * U.at μ 1 [j] := by
  have e := Nat.mul_div_cancel' (show c ∣ page by rw [h.cards, h.framed.cards]; decide)
  refine (fit_shared u.1 (e.symm ▸ u.2)).imp_right fun k θ μ => ((add_zero _).trans (k θ μ)).trans ?_
  generalize page / c = n at *; rw [← e, KL.sum_range_mul]; rfl
include post
theorem pending_eq : x.pending cells θ = ∑ j ∈ range page, cells.head!.2 j * x.folded cells θ [j] := by
  have : List.Forall₂ (fun _ z => z.2.1.shape.prod = page) _ x.cells := post.cells.imp fun _ _ e => by rw [e.2.1, List.prod_singleton]
  unfold LateSum.V.pending LateSum.V.folded; revert this; generalize T.lots = a, x.cells = b, page = N; rintro (_ | ⟨rfl, -⟩) <;> simp
include tiles
theorem folded_eq {U sheet} (j) : x.folded cells θ [j] = OnCells.V.fold ⟨x.left.head!, U, fun a b k n => ArrV.held ⟨[c, units, 3, T.pages],
    onFirst fun card => onFirst fun unit => onFirst fun k => onFirst fun n => onNone (T.lots.zipIdx.map fun q => ∑ i ∈ range q.1.pages,
      (if n = q.1.first + i then 1 else 0) * cells[q.2]!.1 (digits.V [(card, c), (unit, units), (k, 3), (i, q.1.pages)])).sum⟩ [a, b, k, n], sheet⟩
    T (P (onlyBits θ)) j := by
  have all : List.Forall₂ _ _ x.cells := post.cells; have ll := all.length_eq
  rw [OnCells.V.fold, Tiling.fold, tiles.ok.rows, LateSum.V.folded, show x.unseen = _ from post.unseen]
  refine congrArg _ (List.ext_getElem (by simp [ll]) fun k a b => ?_); rw [List.length_map] at b
  have := sum_rows (T := T) (low := (P (onlyBits θ)).low) (limbs := x.left.head!) (lot := k) cells[k]!.1 (· j)
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, show x.cells[k].1.shape = _ from (all.get b _).1, uOfLots, h.lows, lowOf_lows,
    getElem!_pos T.lots k b, cell_eq] at this ⊢
  refine this.trans (sum_congr rfl fun card u => sum_congr rfl fun unit v => sum_congr rfl fun l z => sum_congr rfl fun i o => congrArg (· * _) ?_)
  rw [mem_range] at u v z o; have := (tiles.ok.apart.1 _ (List.getElem_mem b)).2
  refine .trans ?_ (KL.clip_in _ (by simp [tops, KL.In, Tiling.pages, h.cards]; omega)).symm
  refine (along_eq (l := T.lots.zipIdx) (q := (T.lots[k], k)) (f := fun q i => cells[q.2]!.1 (q.1.pages * (3 * (units * card + unit) + l) + i)) o
    (by simpa using show EndToEnd 0 _ from tiles.ok) (by simp [List.mem_zipIdx_iff_getElem?])).symm.trans (congrArg List.sum (List.map_congr_left fun q _ => ?_))
  dsimp only; split
  · rw [sum_eq_single_of_mem (T.lots[k].first + i - q.1.first) (mem_range.2 (by omega)) fun _ _ _ => by rw [if_neg (by omega), zero_mul], if_pos (by omega)]
    simp [digits.V]
  · exact (sum_eq_zero fun _ m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul]).symm
end
variable (f : Framed) (cards : c = M.cards) (tiles : T.Tiles) (on : y.On P held)
include f cards tiles on
theorem wp_primeStage {γ w} (h : AtRest lo K γ s d w) (far : Distant) (bits : ∀ i ∈ held, K i ∧ onlyBits γ.θ i = γ.θ i)
    (fixed : ∀ n ∈ y.all.flatMap (·.2.words), w.2.s.Fixed (Number.words.V n c).key) :
    wp (primeStage.V T y held) (s, d, w) fun x p => ∃ γ' s' l v, p.1 = { s' with riders := l } ∧ p.2.1.commitments = d.commitments ∧
      AtRest lo K γ' s' p.2.1 p.2.2 ∧ w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p.2.2.2 ∧ (∀ i, lo i → γ'.θ i = γ.θ i) ∧ Direct.Lasting l v γ'.μ p.2.2.2.s ∧
      (s.carried = [] ∧ s'.carried = [] ∧ y.all.length = layers) ∧ (∀ k ∈ p.2.2.1.copies, k.source = none) ∧ x.Fine p.2.2.2.s ∧
      (γ'.Holds p.2.2 (p.2.1.owed γ'.θ + v) → x.Right T (P γ.θ) γ'.μ → γ.Holds w (d.owed γ.θ) ∧
        (∀ n ∈ y.all.flatMap (·.2.words), n.Ranged γ.μ) ∧ y.Summed (P γ.θ) (up [] γ.θ) (numbersOf γ.μ)) := by
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_get (wp_bind (wp_lift (wp_lift (wp_fromP (wp_require fun u => ?_))))))))))
  obtain ⟨len, none, plain⟩ := of_decide_eq_true u; rw [List.isEmpty_iff] at none
  have F : Folded y P held := { on with framed := f, cards, length := len }
  have low i (m : i ∈ held ∨ _) := m.elim (bits i · |>.1) (h.weights i)
  let _ := nothing; let _ := strictWalk; rw [show s = { s with riders := [] } by rw [← h.riders]]
  refine wp_then (h.wide far (x := ⟨[], [], [], [], [], [], [], [], [], (· ∈ held)⟩) (named := []) (ref := fun _ => γ.θ) (r := 0) ⟨nofun, nofun, fun _ _ => ⟨nofun, fun _ _ => rfl⟩⟩
    (bare fun i m => h.hard i (low i m)) subset_rfl (fun _ i m l => ?_) lasting_nil fixed (fun _ _ _ => True) (fun _ _ _ => True)
    (fun γ₁ _ _ _ a => .pure ⟨γ₁, .refl, .refl, trivial, a.mono (⟨·, trivial⟩)⟩) (does_priming F tiles)) ?_
  · rw [← (bits i (of_decide_eq_true m)).2, onlyBits]; split; exacts [.inr rfl, .inl rfl]
  rintro ⟨_ | _, ⟨_, _ | ⟨late, cells⟩⟩, sheet, _ | ⟨U, _ | _⟩⟩ ⟨s', d', w'⟩ ⟨γ', Ω, μ, _, R, -, -, back⟩ <;> try exact wp_lift (wp_lift (wp_fromP wp_fail))
  obtain _ | ⟨⟨entry, even, shape⟩, -⟩ := R.further; have rest := R.rest; have post := (R.late _ rfl).1
  obtain ⟨fit, ride⟩ := fit_onU F (b := cells.head!.2) ⟨entry, shape⟩
  have same i m := (R.crossed.refs i m).2 nofun; have held i m := same i (h.hard i (bits i m).1)
  have pairs : P (onlyBits γ'.θ) = P γ.θ := on.pairs _ _ fun i m => (onlyBits_congr (held i m)).trans (bits i m).2
  have raised : onlyBits (up [] γ'.θ) = onlyBits γ'.θ := (onlyBits_exactly ..).trans (funext fun _ => onlyBits_iff fun _ e => by rw [bitsOnly]; split <;> simp_all)
  have empty : s'.carried = [] := List.eq_nil_iff_forall_not_mem.2 fun z m => by simpa [none] using (R.carried z m).1
  let v := riding [onU cells.head!.2 U] 0 γ'.μ
  refine wp_bind (wp_lift (wp_lift (wp_fromP (wp_pure (wp_bind (wp_lift (wp_lift (wp_fromP (wp_mono (wp_fixed rest.fine.low.o.state.1)
    fun _ u ⟨gain, fix⟩ => ?_)))))))))
  have step := rest.fine.gains gain (d'.owed γ'.θ + v)
  refine wp_bind (wp_lift (wp_lift (wp_mono (step.fine.spec spec_hold (d'.owed γ'.θ + v)) ?_)))
  rintro _ _ ⟨_, o, _, rfl, ⟨rfl, rfl, -⟩, step'⟩
  simp only [Pi.zero_apply, add_zero] at step step'; have both := step.trans step'
  refine wp_bind (wp_modifyGet (wp_bind (wp_lift (wp_lift (wp_fromP (wp_pure (wp_pure ⟨γ', s', [onU cells.head!.2 U], v, by rw [rest.riders]; rfl, R.same,
    (rest.later both.later both.fine .refl rest.terms rest.alone rest.reads fun _ _ m => .inr ⟨_, m⟩).widen (fun i m => ⟨rest.low i m, fun x k e =>
      (rest.paged.made x k).2.1 (e ▸ m)⟩) h.hard fun i m => low i (by simpa using m), R.crossed.past.later both.later.low, same,
    ⟨⟨[U], by simpa using ⟨_, fit⟩, by simpa using ⟨fix, even⟩⟩, fun _ ν e => by simp only [v, ride, SecretV.at, e _ even fix]⟩, ⟨none, empty, len⟩,
    fun k m => by simpa using List.filter_eq_nil_iff.1 R.copies.symm k m, ⟨⟨entry, even, shape, fix⟩, post.small⟩, fun holds right => ?_⟩)))))))
  obtain ⟨B, -, -, -, -, last⟩ := back (by
    rw [zero_add, Option.elim, pending_eq F post, sum_congr rfl fun j m => congrArg _ ((folded_eq F tiles post j).trans (pairs ▸ right j (mem_range.1 m)).symm), ← ride 0]
    exact (both.holds holds).1) (by simp [Limbed, weightsOf]) (by simp [Floats.V.Owes, empty]) (by rintro _ ⟨⟩; exact ⟨nofun, fun _ _ _ => raised ▸ (post.at F ..).1⟩)
  refine ⟨by simpa using B.holds fun k m e => absurd e (by simpa using List.all_eq_true.1 plain k m), (last rfl).1,
    on.summed (fun i m => Dy.up_congr (held i m)) fun z m => ?_⟩
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
  simpa only [e, raised, pairs, Fold.V.Summed] using (sub_eq_zero.1 ((last rfl).2 _ (List.mem_mapIdx.2 ⟨_, lt, rfl⟩))).symm
end Readable.Chain
