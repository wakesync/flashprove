-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16PackedTotal.lean: the exact function is total under any layout. After ModelPackedTotal. -/
import KL.Bf16TotalTop
import KL.Bf16Packed
namespace KL.Bf16.Whole
open Finset Function Spec Ends
open Model hiding planes Fed textAt ideal strewn view said early table Spread ideal_le ideal_at tableKeys storeKeys Laid honest table_bits verdict_lt packsTotal
abbrev keptKeys : List String := tableKeys ++ storeKeys
section
variable (X : Whole) (S : Model) (P : Starts) (w g : Tensors) (r : Request) (texts : List (List ℕ × List ℕ))
def ideal (key : String) (i : ℕ) (l : List ℕ) : ℤ := let x := if key ∈ tableKeys then X.table S w g (fun _ _ => r) key i l.tail (l.headD 0) else S.store w (X.logits w) g (fun _ _ => r) key i l; if |x| ≤ 2 ^ 126 then x else 0
abbrev runs (c s f : ℕ) : Request := (X.ends.lone P c s f).served (X.ends.textAt texts c s f)
/-- The verdict at a number is that of the run in which it lies. -/
noncomputable def said (i : ℕ) : ℕ := let S := X.ends; let c := i / S.spans % S.cards; let s := i / S.spans / S.cards; let f := S.toBatch.first P c s (i % S.spans)
  (X.honest (S.lone P c s f)).verdict w g (S.textAt texts c s f)
def strewn (key : String) (i : ℕ) (l : List ℕ) : ℤ := let d := if key ∈ tableKeys then 1 else 0; let c := l.getD d 0; let t := l.getD (d + 2) 0
  let s := (if key ∈ ["score", "noise", "noise#stored"] then X.ends.first i else 0) + l.getD (d + 1) 0; let f := X.ends.toBatch.first P c s (t / 32)
  X.ideal (X.ends.lone P c s f) w g (X.runs P texts c s f) key i (if key = "safeguard/words" then l else l.set (d + 2) (t - 32 * f))
def view (W : World) (c s f j : ℕ) (mine : Bool) : World := fun n l => if n.kind = .cell ∧ n.key ∈ keptKeys then
  X.ideal (X.ends.lone P c s f) W.weights W.guard (X.runs P texts c s f) n.key n.layer l else if n.kind = .own ∧ !mine then 0 else X.ends.moved W c s f j n l
theorem ideal_le (key i l) : |X.ideal S w g r key i l| ≤ 2 ^ 126 := by unfold ideal; dsimp only; split_ifs <;> first | assumption | simp
end
variable {X : Whole} {S : Model} {P : Starts} {W V : World} {texts : List (List ℕ × List ℕ)} {c s f j u t : ℕ} {e : Env} {r : Request}
theorem ideal_at {w g key i i' p x y x' y' l} (h : key ≠ "safeguard/words") : (key ∈ tableKeys → X.ideal S w g r key i (p :: x :: y :: t :: l) = X.ideal S w g r key i' (p :: x' :: y' :: t :: l)) ∧
    (key ∉ tableKeys → X.ideal S w g r key i (x :: y :: t :: l) = X.ideal S w g r key i' (x' :: y' :: t :: l)) := ⟨fun m => by simp [ideal, m, table, early, excessOf, watchedAt, Model.endedOf, common, h], fun m => by simp [ideal, m, store, bentAt]⟩
/-- A lone slot with its tables. -/
structure Lone (X : Whole) (S : Model) (V : World) (r : Request) : Prop extends Common S V (fun _ _ => r) (X.logits V.weights) 0 where
  laidOut : X.Laid S V.weights V.guard (fun _ _ => r) V
theorem Lone.turn {i k} (F : Lone X (X.ends.alone k) V r) (ok : X.ok ∧ X.Format V.weights) (M : Mine (X.ends.alone k) V (fun _ _ => r) (X.logits V.weights)) (hi : i < (X.ends.alone k).turns) : let S := X.ends.alone k
    Rules.Hold ⟨S.scoring i (S.noiseValue i - S.freed i), [(S.score i, 55), (S.noise i, 15)], []⟩ V ∧ (S.question ≠ 0 → (S.turnGuard i 100).Hold V) :=
  have p := (F.laidOut.turns F.toCommon ok.1 ok.2 ⟨rfl, rfl, rfl, rfl, rfl⟩).2 i hi M
  ⟨fun e he => ⟨p.1 e he, List.forall_mem_cons.2 ⟨F.bits _ _ _, List.forall_mem_singleton.2 (F.bits _ _ _)⟩, nofun⟩, p.2 _⟩
structure Spread (X : Whole) (P : Starts) (W : World) (texts : List (List ℕ × List ℕ)) : Prop extends Shared X.ends P W where
  shaped : X.ends.Shaped W.guard
  cells : ∀ key ∈ keptKeys, ∀ i l, W (cell key i) l = X.strewn P W.weights W.guard texts key i l
namespace Spread
variable (A : Spread X P W texts)
include A
theorem some : 0 < X.ends.lines := let ⟨_, a, b, c, d, _⟩ := A.ok.cuts.1; lt_of_lt_of_eq (by positivity) d
theorem seen (hc : c < X.ends.cards) (hj : j < X.ends.turns ∧ X.ends.first j ≤ s ∧ s < X.ends.first (j + 1) ∧ X.ends.first (j + 1) ≤ X.ends.slots) (hu : u < X.ends.spans) (h : X.ends.toBatch.first P c s u = f) (mine) :
    let V := X.view P texts W c s f j mine; Run X.ends P W V c s f (extent X.ends.toBatch P c s f) j ∧ Lone X (X.ends.lone P c s f) V (X.runs P texts c s f) := by
  intro V
  obtain ⟨-, room, run⟩ := A.run hu h
  have M : Sees X.ends W _ c s f (extent X.ends.toBatch P c s f) j := sees (by simp [apart, ends, rowTables]) A.data.1
  have at' {t} (ht : t < 32 * extent X.ends.toBatch P c s f) := (run ((32 * f + t) / 32) (by omega)).2 (by omega)
  have own (key) (m : key ∈ keptKeys) (i l) : V (cell key i) l = _ := if_pos ⟨rfl, m⟩
  have other (key) (m : key ∉ keptKeys) (i l) : V (cell key i) l = X.ends.moved W c s f j (cell key i) l := by simp [V, view, m]
  have B : Run X.ends P W V c s f (extent X.ends.toBatch P c s f) j := by
    refine ⟨A.toShared, ⟨fun n l => ?_, M.fixed, fun key m i x y t l ht => funext fun p => ?_, fun key m i x y t l ht => funext fun p => ?_, fun l => funext fun p => ?_, fun i x y t l ht => ?_, fun key m x y t l ht => ?_,
      fun n m x y t d => .trans ?_ (M.handed n m x y t d), fun i x y t => (other _ (by decide) ..).trans (M.capped i x y t), fun i x y t l ht => (other _ (by decide) ..).trans (M.counts i x y t l ht)⟩, hc, hj, room, run⟩
    · simp only [V, view]; split_ifs; exacts [(mul_le_mul_of_nonneg_left (ideal_le ..) two_pos.le).trans_lt (by decide), by decide, M.small ..]
    · by_cases n : key ∈ keptKeys; swap; · exact (other _ n ..).trans (congrFun (M.tables key m i x y t l ht) p)
      have k : key ∈ tableKeys ∧ key ∉ ["score", "noise", "noise#stored"] ∧ key ≠ "safeguard/words" := by clear * - m n; revert key; decide
      simp only [Model.planes, own _ n, A.cells _ n, strewn, k]; simp [at' ht]; exact (ideal_at k.2.2).1 k.1
    · by_cases n : key ∈ keptKeys; swap; · exact (other _ n ..).trans (congrFun (M.scores key m i x y t l ht) p)
      have k : key ∈ tableKeys ∧ key ∈ ["score", "noise", "noise#stored"] ∧ key ≠ "safeguard/words" := by clear * - m n; revert key; decide
      simp only [Model.planes, own _ n, A.cells _ n, strewn, k]; simp [at' ht, hj.2.1]; exact (ideal_at k.2.2).1 k.1
    · simp [Model.planes, own, A.cells, strewn, ideal, tableKeys, commonKeys, table, early, common]
    · rw [own _ (by decide), A.cells _ (by decide)]; simp [strewn, tableKeys, commonKeys, at' ht, hj.2.1]; exact (ideal_at (p := 0) (by simp)).2 (by decide)
    · by_cases n : key ∈ keptKeys; swap; · exact (other _ n ..).trans (M.stores key m x y t l ht)
      have k : key ∉ tableKeys ∧ key ∉ ["score", "noise", "noise#stored"] ∧ key ≠ "safeguard/words" := by clear * - m n; revert key; decide
      simp only [own _ n, A.cells _ n, strewn, k]; simp [at' ht]; exact (ideal_at (p := 0) k.2.2).2 k.1
    · obtain rfl : n = cell "" := by simpa [ends] using m
      exact other _ (by decide) ..
  have T : X.Laid _ V.weights V.guard (fun _ _ => X.runs P texts c s f) V := ⟨fun key m i l => funext fun p => (own _ (List.mem_append_left _ m) ..).trans (by simp only [ideal, m, if_true]; exact if_pos (AllBits.small (X.table_bits _ _ _ _ key i) ..)),
    fun key m i l k => (own _ (List.mem_append_right _ m) ..).trans (by simp only [ideal, show key ∉ tableKeys by clear * - m; revert key; decide, if_false]; exact if_pos k)⟩
  exact ⟨B, T.common B.fine A.some A.shaped B.based fun _ _ => by unfold runs served; split; exacts [.inl ‹_›, .inr rfl], T⟩
/-- A rule holds if it comes back from every run. -/
theorem back {R : Rules} {z : ℕ → Var} (he : Ok e) (hj : j < X.ends.turns ∧ X.ends.first j ≤ s ∧ s < X.ends.first (j + 1) ∧ X.ends.first (j + 1) ≤ X.ends.slots) (hz : z j = X.ends.slot ∧ e X.ends.slot = s ∨ z j = X.ends.its j ∧ X.ends.first j + e (X.ends.its j) = s)
    (h : ∀ {V f k r}, Run X.ends P W V (e X.ends.card) s f k j → Lone X (X.ends.alone k) V r → Mine (X.ends.alone k) V (fun _ _ => r) (X.logits V.weights) →
      ∀ e' x, Ok e' → Ok x → (∀ v, X.ends.Live (z j) v → X.ends.lift (e X.ends.card) s f k j x v = e' v) → R.At W e') : R.At W e := by
  have := A.sizes; have := he X.ends.card; have := he X.ends.row
  obtain ⟨B, F⟩ := A.seen (c := e X.ends.card) (u := e X.ends.row / 32) (by simp only at *; omega) hj (by simp only at *; omega) rfl false
  obtain ⟨x, p, -, q⟩ := B.lies (z := z j) he ⟨rfl, by rcases hz with z | z <;> simp [z.1, lift] <;> omega, rfl⟩ (by rcases hz with z | z <;> simp [z.1])
  exact h B F (fun _ _ _ => .inl (by simp [view])) e x he p q
theorem onSlots {R : Model → Rules} (h : ∀ {V c s f k j r}, Run X.ends P W V c s f k j → Lone X (X.ends.alone k) V r → Twins X.ends W V c s f k j True True X.ends.slot (R (X.ends.alone k)) (R X.ends) ∧ (R (X.ends.alone k)).Hold V) :
    (R X.ends).Hold W := fun e he => let ⟨_, k⟩ := turn_of A.ok.2.2.2.1.2.2 (S := X.ends) (s := e X.ends.slot) (Nat.lt_of_le_sub_one A.sizes.2.1 (he _))
  A.back (z := fun _ => X.ends.slot) he k (.inl ⟨rfl, rfl⟩) fun B F _ => (h B F).1.2 trivial (h B F).2
theorem hots : (X.ends.hotRules X.ends.byCard "token0" "token1" "token2" "token3").Hold W ∧ (X.ends.hotRules X.ends.cut "next0" "next1" "next2" "next3").Hold W :=
  ⟨A.onSlots (R := fun S => S.hotRules S.byCard _ _ _ _) fun B F => ⟨B.hots.1, fun _ o => (F.tokens (self_here o)).1.1⟩, A.onSlots (R := fun S => S.hotRules S.cut _ _ _ _) fun B F => ⟨B.hots.2, fun _ o => (F.tokens (self_here o)).2.1⟩⟩
omit A in
theorem text_eq (g c s t) : let R c s t := X.runs P texts c s (X.ends.toBatch.first P c s (t / 32))
    X.textAt P (fun c s t => X.ends.tokenAt g (R c s t) (t - X.B.start P c s t)) c s t = X.ends.upTo g (R c s t) (t - X.B.start P c s t) := List.map_congr_left fun k m => by
  have := List.mem_range.1 m; have : X.B.start P c s t ≤ t := start_le; have p : X.B.start P c s (X.B.start P c s t + k) = X.B.start P c s t := start_between (by omega) (by omega)
  simp only [p, Nat.add_sub_cancel_left, show X.ends.toBatch.first P c s ((X.B.start P c s t + k) / 32) = X.ends.toBatch.first P c s (t / 32) from Nat.eq_of_mul_eq_mul_left (by omega) p]
theorem rowed : let S := X.ends; let Λ := X.logits W.weights; let R c s t := X.runs P texts c s (S.toBatch.first P c s (t / 32)); let o := X.B.start P
    Rowed X P W (fun c s t => S.tokenAt W.guard (R c s t) (t - o c s t)) (fun c s t => S.nextAt Λ W.guard (R c s t) (t - o c s t)) (fun c s t => S.noised Λ W.guard (R c s t) (t - o c s t)) fun c s t => S.best Λ W.guard (R c s t) (t - o c s t) := by
  intro S Λ R o
  have z := A.sizes; have r0 : 0 < X.ends.rows := by omega
  have run {c s t e j} (h : Here S c s t e) (hj : j < S.turns ∧ S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots) : ∃ V f k, Run S P W V c s f k j ∧ Lone X (S.alone k) V (R c s t) ∧ t - o c s t < 32 * k ∧ 32 * f + (t - o c s t) = t := by
    have l : t / 32 < X.ends.spans := by have : t < X.ends.rows := row_lt h r0; omega
    obtain ⟨B, F⟩ := A.seen (h.card ▸ Nat.lt_of_le_sub_one z.1 (h.ok S.card) : c < _) hj l rfl false
    have := (B.run _ l).1 rfl
    exact ⟨_, _, _, B, F, by change t - 32 * X.ends.toBatch.first P c s (t / 32) < _; omega, by change _ + (t - 32 * X.ends.toBatch.first P c s (t / 32)) = _; omega⟩
  have any {c s t e} (h : Here S c s t e) := (turn_of A.ok.2.2.2.1.2.2 (S := S) (h.slot ▸ Nat.lt_of_le_sub_one z.2.1 (h.ok _) : s < _)).imp fun _ => run h
  refine ⟨A.hots, fun {c s t e} h => ?_, fun j hj c s t e h g => ?_, fun {c s t e} h => ?_, fun q => ⟨A.onSlots (R := markRules) fun B F => ⟨B.markRules, F.markRules q⟩, fun {c s t e} h => ?_⟩, A.onSlots (R := ordering) fun B F => ⟨B.ranks.1, ordered F.toCommon⟩⟩
  · obtain ⟨j, V, f, k, B, F, l, p⟩ := any h
    obtain ⟨x, y, K, -⟩ := spelt (S := S) A.ok.cuts A.data A.hots.1 A.hots.2 B.card (B.turn.2.2.1.trans_le B.turn.2.2.2) r0
    obtain ⟨e', h'⟩ := Model.here (S := S.alone k) B.card one_pos l
    have u := K.token (p ▸ B.here h'); have v := F.tokens h'
    rw [(K.token h).1, (K.token h).2.1, ← u.1, ← u.2.1, ← B.spelt.1 _ h'.ok, ← B.spelt.2 _ h'.ok, v.1.2.1, v.2.2.1, B.secrets.1, B.secrets.2]; exact ⟨rfl, rfl⟩
  · obtain ⟨V, f, k, B, F, l, p⟩ := run h ⟨hj, g ▸ Nat.le_add_right .., g ▸ (turn_lt z.2.1 A.ok.2.2.2.1.2.2 hj h.ok).1, first_le hj⟩
    obtain ⟨e', h'⟩ := Model.here (S := S.alone k) B.card one_pos l
    replace h' := (h'.set (v := (S.alone k).its 0) (Nat.zero_le _)).set (v := S.word) (h.ok _)
    have := B.tight (tight F.toCommon h' (j := 0) (by simp [Model.first_zero])) h' (p.symm ▸ h) g (by simp)
    rw [B.secrets.1, B.secrets.2, show update _ S.word _ (S.alone k).word = _ from update_self ..] at this; rw [text_eq]; exact this
  · obtain ⟨j, V, f, k, B, F, -⟩ := any h
    have n := F.noised c s (t - o c s t); rw [B.secrets.1, B.secrets.2] at n
    rw [text_eq]; exact ⟨n, fun v => le_largest _, _, (first_spec ..).1 A.some, rfl⟩
  · obtain ⟨j, V, f, k, B, F, l, p⟩ := any h
    have u (key) (m : key ∈ rowTables) (n : key ∈ tableKeys) := (B.tables key m 0 0 0 _ [] l).symm.trans (F.laidOut.1 key n ..)
    rw [p, B.secrets.1, B.secrets.2] at u
    rw [text_eq, u _ (by decide) (by decide), u _ (by decide) (by decide)]; exact ⟨rfl, rfl⟩
theorem untold (h : ∀ e, Ok e → (X.ends.mine j).val W e = 0 ∧ (X.ends.picked j (.sum (X.ends.spanAt 64) X.ends.numbered)).val W e = 0) : ∀ a ∈ X.ends.tells j, ∀ e, Ok e → prime ∣ a.val W e :=
  List.forall_mem_append.2 ⟨fun a m => A.toShared.untold h a (List.mem_of_mem_take m), List.forall_mem_cons.2 ⟨A.silent h (.inl rfl), fun a m => A.toShared.untold h a (List.mem_of_mem_drop m)⟩⟩
theorem client (ok : X.ok ∧ X.Format W.weights) (hc : c < X.ends.cards) (hf : f < X.ends.spans) (e : r = request (X.ends.textAt texts c s f).1 (X.ends.textAt texts c s f).2) (v : r.Valid X.ends.toTerms ∧ r.Scored X.ends.vocabulary (X.logits W.weights))
    (h : let u := f + (r.length + X.ends.question - 1) / 32; u < X.ends.spans ∧ X.ends.toBatch.first P c s u = f) (O : Owns X.ends.toTerms W (r.ownAt X.ends.toTerms X.ends.spans (X.ends.spans * (X.ends.cards * s + c) + f))) (j) (hj : j < X.ends.turns) :
    ∀ a ∈ X.ends.tells j, ∀ e, Ok e → prime ∣ a.val W e := by
  have N (i) : W ⟨.own, 0, "number"⟩ [i] = if i = X.ends.spans * (X.ends.cards * s + c) + f then 1 else 0 :=
    eq_of_small (by simpa [Request.own, Request.ownAt] using O "number" (by unfold Terms.keys; split <;> simp) [i]) (A.data.1 ..) (by split_ifs <;> simp)
  have a0 : 0 < X.ends.atOnce := A.ok.2.2.2.1.2.2
  by_cases g : X.ends.first j ≤ s ∧ s < X.ends.first (j + 1)
  swap; · exact A.untold fun e o => by have := turn_lt A.sizes.2.1 a0 hj o; simp only [A.mine o hc hf hj N]; split_ifs <;> omega
  obtain ⟨B, F⟩ := A.seen hc ⟨hj, g.1, g.2, first_le hj⟩ h.1 h.2 true
  have := (B.run _ h.1).1 h.2; have := B.room; have := A.sizes
  obtain ⟨⟨p0, p1, p2, p3, p4, -, p5⟩, sc⟩ := v
  have fit (n) (h : r.length + X.ends.question ≤ n) : r.Valid { X.ends.toTerms with rows := n } := ⟨p0, p1, p2, p3, ⟨p4.1, fun n m => (p4.2 n m).trans (A.toShared.prompt m le_rfl)⟩, h.trans (Nat.le_add_right ..), p5⟩
  rw [runs, served, ← e, if_pos (fit _ (by omega))] at F
  have z : 0 < (X.ends.lone P c s f).turns := Nat.div_pos (by simp only; omega) a0
  have T := F.turn (B.secrets.1 ▸ ok) (fun x hx y => by
    by_cases k : X.ends.cards * y + x = X.ends.cards * 0 + c
    exacts [.inr ⟨⟨fit _ (by omega), sc⟩, k ▸ owns_moved (j := j) (fit _ (by omega)) ⟨hf, O⟩⟩, .inl (by simp [view, Model.moved, if_neg (show _ ≠ c by simpa using k)])]) z
  intro a m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have t := B.tells ⟨N, fun _ => rfl⟩ z
  refine (t.get (t.length_eq ▸ hi) hi).2 (fun key m n t l out => ?_) fun x o => ?_
  · have := O key m (t :: l); have z (t) (k : r.length ≤ t) : r.token t = 0 := List.getD_eq_default _ _ k
    have := z (t - 32 * f); have := z (t - 32 * f + 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    rwa [show Request.ownAt .. = 0 by simp [Request.ownAt, Request.own, n, Nat.mod_eq_of_lt hf]; intro; split_ifs <;> omega, sub_zero] at *
  · refine (List.mem_append.1 ((congrArg (_ ∈ ·) (tells_eq _ _ 100)).mp (List.get_mem ((X.ends.lone P c s f).tells 0) _))).elim (fun m => (T.1 x o).zero _ (List.mem_of_mem_drop m)) fun m => ?_
    split_ifs at m with q; exacts [(nomatch m), (T.2 q x o).zero _ (List.mem_of_mem_drop m)]
theorem rules (ok : X.ok ∧ X.Format W.weights) (told : ∀ j < X.ends.turns, ∀ a ∈ X.ends.tells j, ∀ e, Ok e → prime ∣ a.val W e) (G : X.question ≠ 0 → X.ends.unveilRule.Hold W) (K : X.question ≠ 0 → X.verdictRules.Hold W) : X.rules.Hold W := by
  have a0 : 0 < X.ends.atOnce := A.ok.2.2.2.1.2.2
  have turn {e j} (hj : j < X.ends.turns) (he : Ok e) : j < X.ends.turns ∧ X.ends.first j ≤ X.ends.first j + e (X.ends.its j) ∧ _ ∧ X.ends.first (j + 1) ≤ X.ends.slots := ⟨hj, Nat.le_add_right .., (turn_lt A.sizes.2.1 a0 hj he).1, first_le hj⟩
  have z (k) : 0 < (X.ends.alone k).turns := Nat.div_pos (by simp only; omega) a0
  refine .all ?_
  simp only [List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨A.hots.1, A.hots.2, fun j hj e he => A.back (z := X.ends.its) he (turn hj he) (.inr ⟨rfl, rfl⟩) fun B F M => (B.scoring (n := 0) (z _)).1.2 (told j hj) (F.turn (B.secrets.1 ▸ ok) M (z _)).1, ?_⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  exact ⟨(A.rowed.guard q).1, A.onSlots (R := patternRules) fun B F => ⟨B.patternRules, F.patternRules q⟩, K q, G q, A.onSlots (R := forcing) fun B F => ⟨B.ranks.2, (F.laidOut.turns F.toCommon ok.1 (B.secrets.1 ▸ ok.2) ⟨rfl, rfl, rfl, rfl, rfl⟩).1⟩,
    fun j hj e he => A.back (z := X.ends.its) he (turn hj he) (.inr ⟨rfl, rfl⟩) fun B F M => ((B.scoring (z _)).2 q).2 (told j hj) ((F.turn (B.secrets.1 ▸ ok) M (z _)).2 q)⟩
theorem verdict {L} (rd : let R c s t := X.runs P texts c s (X.ends.toBatch.first P c s (t / 32)); let x c s t := X.ends.tokenAt W.guard (R c s t) (t - X.B.start P c s t)
      ∀ {c s t e}, Here X.ends c s t e → Fed X P W L c s ∧ Read X W L c s (x c s) (fun t => X.ends.nextAt (X.logits W.weights) W.guard (R c s t) (t - X.B.start P c s t)) (X.textAt P x c s))
    (E : X.Says W L) (G : X.verdictRules.Hold W) (q : X.question ≠ 0) (hc : c < X.ends.cards) (hs : s < X.ends.slots) (hu : u < X.ends.spans) :
    ∑ b ∈ range X.ends.flags, 2 ^ b * Model.planes W (cell "safeguard/verdict") [c, s, 32 * u, b] X.ends.verdictBits = X.said P W.weights W.guard texts (X.ends.spans * (X.ends.cards * s + c) + u) := by
  obtain ⟨j, hj⟩ := turn_of A.ok.2.2.2.1.2.2 (S := X.ends) hs
  obtain ⟨B, F⟩ := A.seen hc hj hu rfl false
  have r := (B.run u hu).1 rfl
  simp only [said, Nat.mul_add_div (Nat.zero_lt_of_lt hu), Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hc, add_zero]
  generalize X.ends.toBatch.first P c s u = f at *
  simp only [honest, Nat.cast_sum]
  refine sum_congr rfl fun b m => ?_
  generalize X.view P texts W c s f j false = V at *
  rw [show 32 * u = 32 * f + 32 * (u - f) by omega, ← B.tables _ (by decide) _ c 0 _ _ (by omega), show Model.planes V _ _ = Model.planes V (cell "safeguard/verdict") [c, 0, 0, b] by simp [F.laidOut.1, tableKeys, table]]
  by_cases k : (request (X.ends.textAt texts c s f).1 (X.ends.textAt texts c s f).2).Valid (X.ends.lone P c s f).toTerms
  swap; · rw [show Model.planes V _ _ X.ends.verdictBits = _ from F.laidOut.blank F.toCommon q (if_neg k) b, B.secrets.1, B.secrets.2]; simp only [k, if_false]; split <;> simp
  have n : X.runs P texts c s f = _ := if_pos k
  have w {t} (l : t < 32 * extent X.ends.toBatch P c s f) := by
    have := B.room.2; have := A.rows; have p := (B.run ((32 * f + t) / 32) (by omega)).2 (by omega)
    have h := (Model.here hc hs (show 32 * f + t < _ by omega)).choose_spec
    have a := And.intro ((rd h).1.hit E G (rd h).2 q (t := 32 * f + t) (by omega) (A.rowed.guard q).1) ((rd h).1.answer E G (rd h).2 q (t := 32 * f + t) (by omega))
    rw [text_eq, ← B.tables _ (by decide) _ c 0 _ _ l, ← B.tables _ (by decide) _ c 0 _ _ l, show X.B.start P c s _ = 32 * f from congrArg _ p, Nat.add_sub_cancel_left, ← B.secrets.1, ← B.secrets.2] at a
    beta_reduce at a; rw [p] at a
    exact a
  rw [show Model.planes V _ _ X.ends.verdictBits = _ from (Marked.verdict ⟨⟨F.ok, F.data, hc, one_pos⟩, fun q => ⟨F.markRules q, F.patternRules q⟩⟩ ⟨fun t _ => F.lt c 0 t, fun h => ⟨(F.tokens h).1.2.1, (F.tokens h).2.2.1, (F.tokens h).1.2.2⟩⟩
    q (n ▸ k) (F.seen q c 0 100) (Hit := X.ends.Passes V.guard 0 (X.ends.hitting 0).2 (X.ends.hitting 0).1 (2 ^ 32 * X.level V.weights V.guard ·)) (Cap := fun _ => False) (F.laidOut.verdict F.toCommon q) (fun l => ⟨(w l).1, by simp [alarmAt]⟩) (fun l => (w l).2) (mem_range.1 m)).trans (X.flag_eq V.weights V.guard _ b), n, B.secrets.1, B.secrets.2]
  by_cases y : X.Flag W.weights W.guard (request (X.ends.textAt texts c s f).1 (X.ends.textAt texts c s f).2) b
  exacts [by rw [if_pos y, if_pos ((if_pos k).mpr y)]; simp, by rw [if_neg y, if_neg (mt (if_pos k).mp y)]; simp]
end Spread
/-- The ordinary tables under a layout, beside any that give what the exact rules say. -/
theorem packs_by (ok : X.ok) (p : X.B.packed) {names : Nm → Prop} {In Out : World → World → Prop} {P w g texts} (ad : X.B.admits P) (sh : X.ends.Shaped g) (pl : X.B.places P X.ends.toTerms texts) (apart : ∀ n, names n → ¬ Keyed (tableKeys ++ storeKeys) n)
    (fill : ∀ x y ν C, Fill names fun L => ∀ W, In W L → Based (X.late.data ++ X.B.layout P) W → W.weights = w → W.guard = g → Rowed X P W x y ν C →
      (∀ {c s t e}, Here X.ends c s t e → Fed X P W L c s ∧ Read X W L c s (x c s) (y c s) (X.textAt P x c s)) ∧ X.Says W L ∧ Out W L ∧ (X.question ≠ 0 → let S := X.ends
      (Model.lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)).Hold W →
      (Model.lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits)).Hold W → X.verdictRules.Hold W)) :
    Fill (fun n => names n ∨ Keyed (tableKeys ++ storeKeys) n) fun L => ∀ W, In W L → Beside X.late.longData W L → Based (X.late.data ++ X.B.layout P) W → W.weights = w → W.guard = g → ∀ own,
      (own = 0 ∨ (∃ i, ∃ text ∈ texts[i]?, X.claim w text.1 text.2 ∧ own = (request text.1 text.2).ownAt X.ends.toTerms X.B.spans i) ∨ ∃ i < X.B.cards * X.B.slots * X.B.spans, own = unveilOwn i (X.said P w g texts i)) →
      Spec.Owns X.ends.toTerms W own → X.late.rules.Hold W ∧ Out W L := by
  let R c s t := X.runs P texts c s (X.ends.toBatch.first P c s (t / 32)); let o := X.B.start P
  refine ((fill (fun c s t => X.ends.tokenAt g (R c s t) (t - o c s t)) (fun c s t => X.ends.nextAt (X.logits w) g (R c s t) (t - o c s t)) (fun c s t => X.ends.noised (X.logits w) g (R c s t) (t - o c s t))
    fun c s t => X.ends.best (X.logits w) g (R c s t) (t - o c s t)).and (fills_keys keptKeys (X.strewn P w g texts)).fill apart).mono (fun _ => id) fun L ⟨E, l⟩ W b' b D hw hg own ask O => ?_
  subst hw hg
  have A : Spread X P W texts := ⟨⟨ok.1, ok.2.2.1, ad, rfl, p, (based_append (based_append D).1).2, (based_append D).2, rfl, ok.2.2.2 p⟩, sh, fun key m i x => (congrFun (b.same _ (by simp)) _).symm.trans (l key m i x (ideal_le ..))⟩
  obtain ⟨U, E, M, K⟩ := E W b' D rfl rfl A.rowed
  replace K := fun q => K q (A.onSlots (R := fun S => lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)) fun B F => ⟨B.named, F.named⟩)
    (A.onSlots (R := fun S => lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits)) fun B F => ⟨B.verdict, F.laidOut.verdict F.toCommon q⟩)
  have no {key} (m : key ∈ X.ends.keys) (k : ∀ l, own key l = 0) (l) : W ⟨.own, 0, key⟩ l = 0 := eq_of_small (k l ▸ O key m l) (D.1 ..) (by simp)
  have num (k : ∀ l, own "number" l = 0) (j) (_ : j < X.ends.turns) := A.untold (j := j) fun e _ => by simp [mine, Model.picked, Model.atRow, Ex.sums, no (show "number" ∈ X.ends.keys by unfold Terms.keys; split <;> simp) k]
  have rd (k : ∀ l, own "reveal" l = 0) (q : X.ends.question ≠ 0) : X.ends.unveilRule.Hold W := fun e _ => at_iff.2 ⟨by simp [A.packed, Model.atRow, Ex.sums, no (show "reveal" ∈ X.ends.keys by simp [Terms.keys, q]) k], nofun⟩
  refine ⟨?_, M⟩; have fo := And.intro ok (U (self_here ok_zero)).1.format
  rcases ask with rfl | ⟨n, text, m, cl, rfl⟩ | ⟨n, hn, rfl⟩
  · exact A.rules fo (num fun _ => rfl) (rd fun _ => rfl) K
  · replace cl := cl.imp_left (·.more (n := X.ends.rows) (min_le_left ..))
    obtain ⟨hn, k⟩ := pl n text m cl.1
    obtain ⟨c, hc, s, -, f, hf, rfl⟩ := placed (S := X.ends) A.batch hn
    change X.ends.toBatch.holds .. at k
    simp only [Batch.holds, Nat.mul_add_div (Nat.zero_lt_of_lt hf), Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hc, add_zero] at k
    exact A.rules fo (A.client fo hc hf (by simp only [Model.textAt, List.getD_eq_getElem?_getD, Option.mem_def.1 m, Option.getD_some]) cl k O) (rd (by simp [Request.ownAt, Request.own])) K
  obtain ⟨c, hc, s, hs, u, hu, rfl⟩ := placed (S := X.ends) A.batch hn
  refine A.rules fo (num (by simp [unveilOwn])) (fun (q : X.ends.question ≠ 0) e he => at_iff.2 ⟨fun a m => ?_, nofun⟩) K
  rw [A.unveil he hc hu hs (fun i => eq_of_small (by simpa [unveilOwn] using O "reveal" (by simp [Terms.keys, q]) [i]) (D.1 ..) (by split_ifs <;> simp)) a m, A.verdict U E (K q) q hc hs hu]
  exact dvd_sub_comm.1 (O "verdict" (by simp [Terms.keys, q]) [])
/-- **The exact function is total under any layout.** -/
theorem packsTotal (ok : X.ok) (few : X.Z.sources < 2 ^ 100) (p : X.B.packed) : X.late.PacksTotal X.honest X.more X.said X.B X.ends.toTerms (2 ^ X.ends.flags) := by
  refine ⟨fun _ h => h, fun _ h => Format.once_fills h, fun P w g texts ad F sh pl => ?_, fun _ _ _ _ _ => X.verdict_lt ..⟩
  refine (packs_by ok p (w := w) (In := Beside X.late.longData) (Out := fun _ L => X.exact.Hold L ∧ X.more.Hold L) ad sh pl (fun n a b => (tags_apart _ a).elim (·.2 b.2) fun c => by simp [b.1] at c) fun x y ν C =>
    (exact_fill ok few ad F g x y ν C).mono (fun _ => id) fun L h W b D p q H => have z := h W b D p q H; ⟨z.1, says_of ok b z.2.1, ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩).mono ?_ fun L h W b D p q own a o =>
      have z := h W b b D p q own a o; ⟨z.1, fun _ _ => ⟨nofun, nofun, nofun⟩, z.2.1, z.2.2⟩
  rintro n (a | a); swap; · exact .inl a.1
  exact (tags_apart _ a).imp (·.1) (And.imp_right (mt (long_keys n)))
end KL.Bf16.Whole
