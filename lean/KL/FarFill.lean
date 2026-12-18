-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarFill.lean: the exact rules of the far ends can always be met. After KL/Bf16TotalOnce, Bf16FillEnds. -/
import KL.FarTop
import KL.FarFitted
import KL.Bf16FillEnds
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Ends Nemotron Dy Bf16
open Model (Here fed planes is)
open Bf16.Whole (worded worded_val counted plainWord trimmed_le rowTags turnTags)
/-- No head hears a source, and q = k = 0. -/
def Hushed (n : ℕ) (T : Tensors) : Prop := ∀ i < n, ∀ key ∈ ["heard", "q", "k"], T i key = 0
namespace Whole
section
variable (X : Whole) (w g : Tensors) (text : List ℕ)
abbrev headOf (ρ : ℕ → ℕ → ℚ) (v : ℕ) : ℚ := Bf16.line X.Z.width (ρ X.Z.layers) (numbers w 0 "head/lines") [v]
def logitOf (ρ : ℕ → ℕ → ℚ) (v : ℕ) : ℚ := X.headOf w ρ v - 2 ^ 272 * numbers w 0 "head/unused" [v] + 1 / 2 ^ 10 - 1 / 2 ^ 554
def windowOf (ρ : ℕ → ℕ → ℚ) (k : ℕ) : ℤ := X.way * (spell (pack (worded 20 416 (X.levelOf g ρ (X.Z.layers + 1)))) (32 * k) 32 - (if k = 19 then 2 ^ 31 else 0) - if k = 12 then X.bar g else 0)
def leadOf (ρ : ℕ → ℕ → ℚ) (y k : ℕ) : ℤ := let limb v := spell (pack (worded 28 554 (X.logitOf w ρ v))) (32 * k) 32; if 17 ≤ k then limb y - limb X.S.clear - if k = 17 then 1 - X.tie y else 0 else 0
/-- What the probes read of these streams. -/
def probing (x : ℕ → ℕ → ℚ) (i : ℕ) : ℕ → ℚ := let n := normed X.Z
  if i < X.Z.layers then n (numbers w i "numbers1") (numbers w i "gain1") (x i) else n (numbers w 0 "last/numbers") (numbers w 0 "last/gain") (x i)
def marginMore (j : ℕ) : Both := .all [(X.margins j).strict 0 marginEntry.second.width, (X.margins j).tights]
def more : Both := .all (bodyMore X.K X.Z X.B :: { exact := { sized := [((Bf16.Whole.unused (.on [X.S.word]) : Dy), 1)] } } :: (List.range X.turns).map X.marginMore)
def streamEx (i : ℕ) : Dy := Bf16.streamEx X.Z X.B.toBatch i
def marginTags : Tags := plateTags "margins" ++ siteTags marginEntry "margins" "margin"
def allTags : Tags := bodyTags ++ (rowTags ++ ([(.cell, "safeguard/sums")] ++ ([(.cell, "ceiling")] ++ marginTags)))
/-- The text up to row t of a slot. -/
def textAt (P : Plan) (x : ℕ → ℕ → ℕ → ℕ) (c s t : ℕ) : List ℕ := let f := X.B.request P c s; fed (fun r => x (X.cardAt f r) (X.slotAt f r) (r % X.B.rows)) (X.B.part P c s * X.B.rows + t)
/-- What the probes read at each row. -/
noncomputable def rowsAt (P : Plan) (x : ℕ → ℕ → ℕ → ℕ) (c s t : ℕ) := X.probing w (streams X.K X.Z X.B P (allowed w) (fun c s t d => trimmed w 0 "embedding/lines" [x c s t, d]) · c s t)
abbrev blank : Blank := X.near.blank
end
variable {X : Whole} {P : Plan} {W L : World} {e : Env} {w g : Tensors} {x y : ℕ → ℕ → ℕ → ℕ} {ν : ℕ → ℕ → ℕ → ℕ → ℤ} {C : ℕ → ℕ → ℕ → ℤ} {i : ℕ}
namespace Format
variable (F : X.Format w)
include F
theorem lines_short (ok : X.ok) {key} (k : key = "embedding/lines" ∨ key = "head/lines") {v c} (hv : v < X.S.lines) (hc : c < X.Z.width) : Short (numbers w 0 key [v, c]) := ⟨⟨_, rfl⟩, by
  have := Bf16.Whole.among_le (X := X.near) ok.width.2 (F.last (s := (key, each [X.S.word, X.Z.d])) (by rcases k with rfl | rfl <;> simp [Bf16.Whole.endShapes, show X.near.Z = X.Z from rfl]))
    ((ok_zero.update (v := X.S.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hc))
  rcases k with rfl | rfl <;> simpa using this⟩
theorem probing_le (ok : X.ok) (x i) {u : ℕ → ℚ} {A} (hu : ∀ c < X.Z.width, |u c| ≤ A) : |∑ c ∈ range X.Z.width, X.probing w x i c * u c| ≤ 2 ^ 142 * A := by
  have p : 0 ≤ A := (abs_nonneg _).trans (hu 0 ok.width.1); have : (X.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast ok.width.2.le
  have k {i key gain} (h) (m : (X.near.among i (gain, each [X.Z.d])).Holds w) (g : gain ∉ ["turn_q", "turn_k"]) (x) : |∑ c ∈ range X.Z.width, normed X.Z (numbers w i key) (numbers w i gain) x c * u c| ≤ 2 ^ 142 * A :=
    have n := F.norms ok.width.2 h
    (normed_le (u := fun l => u (l.headD 0)) (l := []) (A := 2 ^ 128 * A) ⟨zero_le_one.trans n.1, n.2.1.trans (by have := ok.width.1; norm_cast; omega), le_trans (by positivity) n.2.2.1⟩ (by positivity) fun d hd =>
      mul_le (by simpa [g, -List.mem_cons] using Bf16.Whole.among_le (X := X.near) ok.width.2 m (ok_zero.update (v := X.Z.d) (Nat.le_sub_one_of_lt hd))) (hu d hd)).trans (by nlinarith)
  unfold probing; split_ifs with c
  exacts [k (gain := "gain1") (.inl ⟨c, .inl rfl⟩) (F.layer c (s := ("gain1", each [X.Z.d])) (by simp [Bf16.shapes])) (by simp) _, k (.inr ⟨rfl, rfl⟩) (F.last (.tail _ (.head _))) (by simp) _]
theorem head_le (ok : X.ok) (x) {v} (hv : v < X.S.lines) : |X.headOf w (X.probing w x) v| ≤ 2 ^ 270 :=
  (F.probing_le ok x _ (A := 2 ^ 128) fun _ hc => by exact_mod_cast (F.lines_short ok (.inr rfl) hv hc).2).trans (by norm_num)
theorem once_fills : Fills (·.kind = .cell) fun W => Based X.near.onceData W → W.weights = w → X.once.Hold W := Bf16.Whole.Format.once_fills (X := X.near) F
end Format
theorem probing_grid {x} (h : ∀ i c, Grid 133 (x i c)) (i c) : Grid 414 (X.probing w x i c) := by
  unfold probing; split_ifs <;> exact ((h ..).mul (q := 148) ⟨(_ : ℕ), rfl⟩).mul (q := 133) ⟨_, rfl⟩
theorem Fed.probing (A : Fed X P W L) (body : X.body.Hold L) {str : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (streams : ∀ i ≤ X.Z.layers, ∀ a s t e, Ints.Here X.B.toBatch a s t e → (X.streamEx i).val L e = str i a s t (e X.Z.d))
    {c s t} (h : Here X.S c s t e) (i) (hi : i ≤ X.Z.layers) : (X.atRow i).val L e = X.probing W.weights (str · c s t) i (e X.Z.d) := by
  have ht : t < 32 * X.B.spans := Bf16.row_lt h A.seats.rows_pos
  have o := (h.ok.update (v := X.B.span) (i := t / 32) (by simp; omega)).update (v := pos) (i := t % 32) (by simp; omega)
  have H : Ints.Here X.B.toBatch c s t (update (update e X.B.span (t / 32)) pos (t % 32)) := ⟨o, by simp; exact h.card, by simp; exact h.slot, by simp [Nemotron.row, Nat.div_add_mod]⟩
  have b : Beside X.bodyLong W L := ⟨A.beside.same, fun q m => A.beside.data q (List.mem_append_left _ m)⟩
  have this : (X.probedEx i).val L (update (update e X.B.span (t / 32)) pos (t % 32)) = X.probing W.weights (str · c s t) i (e X.Z.d) := by
    rw [show e X.Z.d = update (update e X.B.span (t / 32)) pos (t % 32) X.Z.d by simp]
    unfold Whole.body at body; unfold bodyLong at b; unfold Whole.streamEx at streams; unfold Whole.probedEx Whole.probing Bf16.probedEx
    have b' : Beside (Bf16.longData X.Z X.B.toBatch) W L := ⟨b.same, fun q m => b.data q (List.mem_append_left _ (List.mem_append_left _ m))⟩
    split_ifs with k
    · have lay {R} (m) := (body.of_all (.tail _ (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 k, rfl⟩)))).of_all (R := R) m
      exact normed_forced b' A.ok.width.1 (lay (.tail _ (.head _))) (streams i hi c s t) (spelled_out b (lay (.head _)) ("numbers1", _) (by simp [Far.shapes, Bf16.shapes, each])) (spelled_out b (lay (.head _)) ("gain1", _) (by simp [Far.shapes, Bf16.shapes, each])) _ H
    · obtain rfl : i = X.Z.layers := by omega
      exact normed_forced b' A.ok.width.1 (body.of_all (.tail _ (.head _))) (streams _ hi c s t) (spelled_out b (body.of_all (.head _)) _ (.head _)) (spelled_out b (body.of_all (.head _)) _ (.tail _ (.head _))) _ H
  simp only [atRow, sums_cons, sums_nil, val_sum, val_mul, val_whole, Ex.val_tie, row_eq]
  rw [sum_eq_single_of_mem (t / 32) (by simp; omega) fun a _ m => sum_eq_zero fun b n => by rw [if_neg (by simp [Nemotron.row, h.row] at n ⊢; omega)]; simp,
    sum_eq_single_of_mem (t % 32) (by simp; omega) fun b n m => by rw [if_neg (by simp [Nemotron.row, h.row] at n ⊢; omega)]; simp, this, H.row]
  simp [h.row]
theorem margin_fill (j) (H B : List ℕ → ℚ) : FillAt j marginTags fun L => ∀ e l, vals e (X.noise j).ixs = l → (X.turnSum j).val L e = H l → (X.bounds j).val L e = B l →
    |H l| ≤ 2 ^ 270 → H l ≤ B l ∧ B l ≤ 2 ^ 273 → (X.marginRules j).At L e ∧ (X.marginMore j).At L e := by
  refine (single_fill (ixs := (X.noise j).ixs) (by simp [Bf16.entries]) (fun l => B l - H l) fun _ => false).imp fun L a e l hl h b k c => ?_
  have a := a e; rw [hl] at a
  have p : 0 ≤ B l - H l ∧ B l - H l ≤ 2 ^ 274 := by constructor <;> linarith [abs_le.1 k]
  have d := a (X.marginSum j) (show max 10 (0 + (X.probedEx _).point + 133) ≤ 547 by rw [show Dy.point _ = 414 by rw [Whole.probedEx, Bf16.probedEx, if_neg (lt_irrefl _)]; cases X.Z.layers <;> rfl]; omega)
    (by rw [marginSum, val_sub, h, b]) ⟨(abs_of_nonneg p.1).trans_le p.2, fun _ => .inr p.1⟩
  exact ⟨d.1, both_of d.2.1 d.tights⟩
def Within (X : Whole) (w : Tensors) (P : Plan) (u : ℕ → ℕ → ℕ → ℕ → ℚ) : Prop := X.K.total = false → ∀ i < X.Z.layers, Far.Within X.K X.Z X.B P (allowed w i) (streams X.K X.Z X.B P (allowed w) u i)
theorem within_hushed (tot : X.K.total ∨ Hushed X.Z.layers w) (u) : X.Within w P u := fun t i hi =>
  have q : Quiet (allowed w i) := fun key m l => by simp [allowed, numbers, tot.resolve_left (by simp [t]) i hi key m]
  ⟨fun _ _ _ _ => q.narrow .., by simp [q.source]⟩
theorem body_any (ok : X.ok) {u : ℕ → ℕ → ℕ → ℕ → ℚ} (tot : X.Within w P u) (a : X.B.admits P) (F : X.Format w) (hu : ∀ a s t c, Short (u a s t c)) :
    let R := streams X.K X.Z X.B P (allowed w) u; (∀ i a s t d, Short (R i a s t d)) ∧ Fill (Tagged bodyTags) fun L =>
    ∀ W, Based (bodyData X.K X.B ++ seatData X.K X.B P) W → Beside X.bodyLong W L → W.weights = w → (∀ a s t e, Ints.Here X.B.toBatch a s t e → (Bf16.streamEx X.Z X.B.toBatch 0).val L e = u a s t (e X.Z.d)) →
      (X.body.Hold L ∧ (bodyMore X.K X.Z X.B).Hold L) ∧ ∀ i ≤ X.Z.layers, ∀ a s t e, Ints.Here X.B.toBatch a s t e → (X.streamEx i).val L e = R i a s t (e X.Z.d) :=
  body_fill ok.2.1 a (F.fitted ok.2.1) hu tot
/-- The ordinary tables hold tokens x and next tokens y. -/
structure Spoken (X : Whole) (W : World) (x y : ℕ → ℕ → ℕ → ℕ) : Prop where
  hot : (X.S.hotRules X.S.byCard "token0" "token1" "token2" "token3").Hold W ∧ (X.S.hotRules X.S.cut "next0" "next1" "next2" "next3").Hold W
  tokens : ∀ {c s t e}, Here X.S c s t e → X.S.token.val W e = x c s t ∧ X.S.next.val W e = y c s t
/-- And noise ν; C is the largest noisy logit of the rows ρ. -/
structure Scaled (X : Whole) (W : World) (ρ : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (y : ℕ → ℕ → ℕ → ℕ) (ν : ℕ → ℕ → ℕ → ℕ → ℤ) (C : ℕ → ℕ → ℕ → ℤ) : Prop where
  turn : ∀ j < X.turns, ∀ {c s t e}, Ok e → Here X.S c s t (X.moved j e) → ((X.noise j).number 0 15).val W e = ν c s t (e X.S.word) ∧
    ((X.sign j 0).val W e = 0 ∧ X.S.closing.val W (X.moved j e) = 0 ∨ C c s t = X.logitsOf W.weights (ρ c s t X.Z.layers) (y c s t) + (X.ownNoise j + X.nearBy j).val W e)
  top : ∀ {c s t e}, Here X.S c s t e → let f v := X.logitsOf W.weights (ρ c s t X.Z.layers) v + ν c s t v; (∀ v, 0 ≤ ν c s t v ∧ ν c s t v < 2 ^ 15) ∧ (∀ v < X.S.lines, f v ≤ C c s t) ∧ ∃ v < X.S.lines, f v = C c s t
  guard : X.question ≠ 0 → (∀ i ≤ X.Z.layers + 1, ∀ d < X.Z.width, W.guard 0 "safeguard/words" [i, d] = spell (planes W (Model.cell "safeguard/words") [i, d]) 0 16 - 32896 ∧ |W.guard 0 "safeguard/words" [i, d]| ≤ 2 ^ 16) ∧
    |X.bar W.guard| ≤ 2 ^ 84 ∧ ∀ {c s t e}, Here X.S c s t e → planes W (Model.cell "safeguard/hits") [c, s, t] = bit (carried (X.windowOf W.guard (ρ c s t)) 19 + 2 ^ 100) ∧
    planes W (Model.cell "safeguard/answer") [c, s, t] = bit (carried (X.leadOf W.weights (ρ c s t) (y c s t)) 27 + 2 ^ 100) ∧ X.Sooner W c s t (y c s t)
attribute [local irreducible] worded carried
set_option maxHeartbeats 1000000 in
theorem rows_fill (ok : X.ok) {x : ℕ → ℕ → ℕ → ℕ} (tot : X.Within w P fun c s t d => trimmed w 0 "embedding/lines" [x c s t, d]) (a : X.B.admits P) (F : X.Format w) : let τ := X.rowsAt w P x; ∀ g y ν C, Fill (Tagged allTags) fun L => ∀ W, Beside X.late.longData W L → Based (X.data ++ X.layout P) W →
    W.weights = w → W.guard = g → Spoken X W x y → (∀ {c s t e}, Here X.S c s t e → (Fed X P W L ∧ Read X W L c s (x c s) (y c s) (τ c s)) ∧
      (X.B.Holds P (X.B.request P c s) (X.B.part P c s * X.B.rows + t + 1) → ∀ i ≤ X.Z.layers, ∀ d < X.Z.width, τ c s t i d = X.seen W.weights (X.textAt P x c s t) i d)) ∧
      (Scaled X W τ y ν C → X.exact.Hold L ∧ X.more.Hold L ∧ (X.question ≠ 0 → (Rules.all X.signRules).Hold W)) := by
  obtain ⟨short, fill⟩ := body_any ok tot a F fun c s t d => (trimmed_le (w := w) (i := 0) "embedding/lines" [x c s t, d]).1
  intro τ
  have hτ c s t : τ c s t = X.probing w (streams X.K X.Z X.B P (allowed w) (fun c s t d => trimmed w 0 "embedding/lines" [x c s t, d]) · c s t) := rfl
  clear_value τ
  generalize streams X.K X.Z X.B P (allowed w) _ = str at short fill hτ
  have head c s t {v} (m : v < X.S.lines) : |X.headOf w (τ c s t) v| ≤ 2 ^ 270 := hτ .. ▸ F.head_le ok _ m
  have grid {c s t i d} : Grid 414 (τ c s t i d) := hτ .. ▸ probing_grid (fun _ _ => (short ..).1) ..
  have small' c s t i {u : ℕ → ℚ} {A} (hu : ∀ d < X.Z.width, |u d| ≤ A) : |∑ d ∈ range X.Z.width, τ c s t i d * u d| ≤ 2 ^ 142 * A := hτ .. ▸ F.probing_le ok _ i hu
  intro g y ν C
  let line (key v d) : ℤ := Spec.limbed fun h => w 0 key ([v, d] ++ [h]); let Y := X.near
  let G (c s t v) := (1 - numbers w 0 "head/unused" [v]) * (C c s t - ν c s t v) / 2 ^ 10
  let σ (j l : ℕ) := (j * X.piece + l) / X.B.rows; let θ (j l : ℕ) := (j * X.piece + l) % X.B.rows
  have small (A : ℕ → ℕ → ℕ → ℕ → ℤ) := AllBits.small (b := fun l => bit (carried (A (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0) + 2 ^ 99)) fun _ => bit_bits _
  refine (fill.append ((FillAt.fill (i := 0) (k := rowTags) ((weights_fill w Y.endShapes).and
    ((long_fill _ 0 (numbers w 0 "head/unused")).and ((FillAt.long _ fun | [c, s, t, d] => line "embedding/lines" (x c s t) d | _ => 0).and ((FillAt.long _ fun | [c, s, t, d] => line "head/lines" (y c s t) d | _ => 0).and
    (((Y.logitWords "ends/chosen").fill (fun | [c, s, t] => worded 28 554 (X.logitOf w (τ c s t) (y c s t)) | _ => []) (by simp [Bf16.Whole.logitWords]) (by simp [Bf16.Whole.logitWords])).and
    (((Y.logitWords "ends/clear").fill (fun | [c, s, t] => worded 28 554 (X.logitOf w (τ c s t) X.S.clear) | _ => []) (by simp [Bf16.Whole.logitWords]) (by simp [Bf16.Whole.logitWords])).and
    ((FillAt.table _ (small fun c s t => X.windowOf g (τ c s t))).and (.table _ (small fun c s t => X.leadOf w (τ c s t) (y c s t)))))))))) (by decide +kernel)).append (FillAt.layers (k := [(.cell, "safeguard/sums")] ++ ([(.cell, "ceiling")] ++ marginTags)) (fun j =>
    FillAt.and (i := j) ((Y.sums j).fill (fun | [c, s, t] => worded 20 416 (X.levelOf g (τ c s t) (j + 1)) | _ => []) (by simp [Bf16.Whole.sums]) (by simp [Bf16.Whole.sums]))
    (FillAt.and (i := j) ((X.ceiling j).fill (fun | [c, l] => worded 12 10 (C c (σ j l) (θ j l) / 2 ^ 10) | _ => []) (by simp [ceiling]) (by simp [ceiling]))
    (margin_fill (X := X) j (fun | [c, l, v] => X.headOf w (τ c (σ j l) (θ j l)) v | _ => 0) (fun | [c, l, v] => G c (σ j l) (θ j l) v | _ => 0)))) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)).mono (fun _ => id) ?_
  rintro L ⟨body, ⟨sp, un, em, ol, ch, cl, wi, le⟩, turn⟩ W b D rfl rfl H₀
  have Z : X.near.Z = X.Z := rfl
  have B : Laid X P W := ⟨ok, a, D⟩
  have r0 : 0 < X.S.rows := B.seats.rows_pos
  have at' {c s t e} (h : Here X.S c s t e) : c < X.B.cards ∧ s < X.B.slots ∧ t < X.S.rows ∧ vals e Y.here = [c, s, t] :=
    ⟨h.card ▸ (B.spot h.ok 0).1, h.slot ▸ (B.spot h.ok 0).2.1, Bf16.row_lt h r0, by simp [Y, h.card, h.slot, h.row]⟩
  have xy {c s x' y'} (R : Model.Spelt X.S W c s x' y') {t e} (h : Here X.S c s t e) : x' t = x c s t ∧ y' t = y c s t :=
    ⟨Nat.cast_injective ((R.token h).1.symm.trans (H₀.tokens h).1), Nat.cast_injective ((R.token h).2.1.symm.trans (H₀.tokens h).2)⟩
  have pick {c s t e} (h : Here X.S c s t e) : (x c s t < X.S.lines ∧ y c s t < X.S.lines) ∧ (∀ a, Model.Reads W a → (X.S.atToken a).val W e = (a (.num (x c s t))).val W e) ∧
      ∀ a, Model.Reads L a → (X.S.atToken a).val L e = (a (.num (x c s t))).val L e ∧ (X.S.atNext a).val L e = (a (.num (y c s t))).val L e := by
    obtain ⟨x', y', R, p⟩ := Bf16.spelt (S := X.S) (cuts ok) B.known H₀.hot.1 H₀.hot.2 (at' h).1 (at' h).2.1 r0
    exact (xy R h).1 ▸ (xy R h).2 ▸ ⟨R.lt t (at' h).2.2.1, (R.token h).2.2, p L (fun _ => b.same _ (by simp)) h⟩
  replace sp := sp (funext₂ fun _ _ => b.same _ (by simp))
  have dl {e} (he : Ok e) : e X.Z.d < X.Z.width := Nat.lt_of_le_sub_one ok.width.1 (he _)
  have wl {e} (he : Ok e) : e X.S.word < X.S.lines := Nat.lt_of_le_sub_one (Nat.zero_lt_of_lt (pick (Model.self_here he)).1.1) (he _)
  replace body := body W (D.mono fun q m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (List.mem_append_left _ m)) fun m => List.mem_append_right _ (List.mem_append_left _ m))
      ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩ rfl fun c s t e h => by
    have := h.ok X.B.span; have := h.ok pos; have := h.row; have := ok.2.2.1.2.2.2.1; simp only [Nemotron.row, span_top, pos_top] at *
    obtain ⟨e', g⟩ := Model.here (S := X.S) (h.card ▸ (B.spot h.ok 0).1 : c < _) (h.slot ▸ (B.spot h.ok 0).2.1 : s < _) (show t < 32 * X.B.spans by omega)
    rw [Bf16.streamEx, val_long, h.tok, em]; exact (if_pos (F.lines_short ok (.inl rfl) (pick g).1.1 (dl h.ok)).2).symm
  have looked : (Bf16.exactly Y.lookups).Hold L := fun e he => exactly_of <| by
    have p := pick (Model.self_here he)
    have l (v) (m : v < X.S.lines) := (sp _ (he.update (v := X.S.word) (Nat.le_sub_one_of_lt m))).exact.limbs
    have same (key) : L ⟨.weight, 0, key⟩ = W.weights 0 key := b.same _ (by simp)
    have u := un [e X.S.word] (by rcases F.unused.2 _ (wl he) with u | ⟨u, -⟩ <;> rw [u]; exacts [.int 0, .int 1])
    simp only [Y, Bf16.Whole.lookups, List.forall_mem_cons, val_sub, spelled_out b sp _ (.tail _ (.tail _ (.head _))) e he]
    simp only [Dy.val, Ex.val_sub, fun key => p.2.2 (X.near.lineOf key) (by intro K e i j k l; simp)]
    simp [spelledOut, Y, Bf16.Whole.endShapes, same] at l u
    simp [Dy.whole, u, em, ol, l _ p.1.1, l _ p.1.2, line, Spec.limbed]
  have A : Fed X P W L := ⟨B, F, b, H₀.hot, sp, looked⟩
  obtain ⟨body, streams⟩ := body
  have bd := body.1
  have R {c s t e} (h : Here X.S c s t e) : Read X W L c s (x c s) (y c s) (τ c s) :=
    ⟨⟨fun t m => let ⟨_, h⟩ := Model.here (S := X.S) (at' h).1 (at' h).2.1 m; (pick h).1, fun g => ⟨(H₀.tokens g).1, (H₀.tokens g).2, (pick g).2.1⟩⟩, fun g a m => ((pick g).2.2 a m).2, fun g => hτ .. ▸ A.probing bd streams g⟩
  refine ⟨fun {c s t e} h => ⟨⟨A, R h⟩, fun all i hi d hd => ?_⟩, fun H => ?_⟩
  · have g := h.set (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
    have := ((R g).row g i hi).symm.trans (A.seen (x := fun r => x (X.cardAt (X.B.request P c s) r) (X.slotAt (X.B.request P c s) r) (r % X.B.rows)) (body_of ok A.beside bd) g rfl all (Nat.lt_succ_self _) (fun r m d hd => ?_) i hi)
    · rwa [update_self] at this
    have q := B.seats.seat_lt (all r (by omega)).1; obtain ⟨_, g⟩ := Model.here (S := X.S) q.1 q.2 (Nat.mod_lt r r0)
    rw [Seats.at', List.cons_append, List.cons_append, List.cons_append, List.nil_append, em]; exact (if_pos (pick g).1.1).symm
  have words {T : Words} (n : T.fields = []) : powers 31 :: T.data ⊆ X.late.longData := by simp [Words.data, n, longs.1]
  have logit {key l lost} {v : ℕ → ℕ → ℕ → ℕ} (T : (Y.logitWords ("ends/" ++ key)).rules.Hold L)
      (h : ∀ {c s t e}, Here X.S c s t e → (Y.logitWords ("ends/" ++ key)).bit L e = pack (worded 28 554 (X.logitOf W.weights (τ c s t) (v c s t))) ∧ v c s t < X.S.lines ∧
      (∀ d < X.Z.width, l.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [v c s t, d]) ∧ lost.val L e = L ⟨.long, 0, "head/unused/bit"⟩ [v c s t]) : (X.logitRule key l lost).Hold L := fun e he => by
    have g := Model.self_here (S := X.S) he; obtain ⟨p, m, q, u⟩ := h g
    have z := abs_le.1 (head (e X.S.card) (e X.S.slot) (e X.S.row) m)
    have gu : Grid 554 (2 ^ 272 * numbers W.weights 0 "head/unused" [v (e X.S.card) (e X.S.slot) (e X.S.row)]) := ((show Grid 0 (2 ^ 272) from ⟨2 ^ 272, by norm_num⟩).mul ⟨_, rfl⟩).mono
    have k : ((Y.logitWords ("ends/" ++ key)).value (-554)).val L e = X.logitOf _ _ _ := worded_val (p := 554) he b (A.bit .. ▸ p) (((((Grid.sum fun d m' => grid.mul ⟨_, rfl⟩).mono (q := 554)).sub gu).add (.mono (p := 10) ⟨1, by simp⟩)).sub ⟨1, by simp⟩)
      ((lt_div_iff₀ (by positivity)).1 (abs_lt.2 (by rcases F.unused.2 _ m with u | ⟨u, -⟩ <;> simp only [logitOf, headOf, u, Bf16.Whole.logitWords, Nat.reduceMul, Nat.reduceSub] at * <;> constructor <;> linarith [z.1, z.2])))
      (Nat.succ_pos _) ⟨longs.1, longs.2.2.1⟩ (by simp [Bf16.Whole.logitWords, Y])
    refine both_of (T e he) (exactly_of (List.forall_mem_singleton.2 ?_))
    reals [k, logitOf, u, Y, A.headSum (R g) g m q, (A.lines m ok.width.1).2.2, headOf]; ring
  have chosen := logit (key := "chosen") (ch.2.2 _ W b (words rfl)) fun h => ⟨(ch.1 _).trans (by rw [Bf16.Whole.logitWords, (at' h).2.2.2]), (pick h).1.2, A.ownLine (R h) h, ((pick h).2.2 Bf16.Whole.unused (by intro K e i j k l; simp)).2⟩
  have clear (q : X.question ≠ 0) := logit (key := "clear") (v := fun _ _ _ => X.S.clear) (l := Y.lineOf "head/lines" (.num X.S.clear)) (lost := Bf16.Whole.unused (.num X.S.clear)) (cl.2.2 _ W b (words rfl))
    fun h => ⟨(cl.1 _).trans (by rw [Bf16.Whole.logitWords, (at' h).2.2.2]), (ok.1.2.2.2.2.2.2 q).1, by simp [Z, Y], rfl⟩
  have turns (j) (hj : j < X.turns) (e) (he : Ok e) : (X.turnExact j).At L e ∧ (X.marginMore j).At L e := by
    obtain ⟨hs, ht, -, pk'⟩ := B.inPiece he hj
    have h : Here X.S (e X.S.card) (σ j (e X.line)) (θ j (e X.line)) (X.moved j e) := ⟨(he.update (v := X.S.slot) (Nat.le_sub_one_of_lt hs)).update (v := X.S.row) (Nat.le_sub_one_of_lt ht), by simp, by simp [σ], by simp [θ]⟩
    have pk (a) : (X.pickedDy j a).val L e = a.val L (X.moved j e) := congrArg (fun z : ℤ => (z : ℚ) / 2 ^ a.point) (pk' ..)
    have R := R h; obtain ⟨n, t⟩ := H.turn j hj he h; obtain ⟨nz, top, v, m, u⟩ := H.top h
    generalize hc : C (e X.S.card) (σ j (e X.line)) (θ j (e X.line)) = c at t top u
    have lg (v) (m : v < X.S.lines) := abs_le.1 (head (e X.S.card) (σ j (e X.line)) (θ j (e X.line)) m)
    have z : 0 ≤ numbers W.weights 0 "head/unused" [v] := by rcases F.unused.2 _ m with u | ⟨u, -⟩ <;> simp [u]
    have n0 := nz 0; have n1 := nz v; have n2 := nz (e X.S.word); have l0 := lg 0 (by omega); have l1 := lg _ (wl he); have l2 := lg v m
    have t0 := le_sub_iff_add_le.2 (top 0 (by omega)); have t1 := le_sub_iff_add_le.2 (top _ (wl he)); replace u := eq_sub_of_add_eq u
    simp only [← Int.cast_le (R := ℚ), ← Int.cast_lt (R := ℚ)] at n0 n1 n2; push_cast at n0 n1 n2
    have cs : (-2 ^ 281 ≤ (c : ℚ) ∧ (c : ℚ) ≤ 2 ^ 281) ∧ (numbers W.weights 0 "head/unused" [e X.S.word] = 0 → let H := X.headOf W.weights (τ (e X.S.card) (σ j (e X.line)) (θ j (e X.line))) (e X.S.word)
        let B : ℚ := (c - ν (e X.S.card) (σ j (e X.line)) (θ j (e X.line)) (e X.S.word)) / 2 ^ 10; H ≤ B) := by
      simp only [logitsOf, F.unused.1, headOf] at *
      have a := Int.ceil_le.1 t0; have a' := Int.ceil_le.1 t1; have b := Int.lt_ceil.1 ((sub_one_lt _).trans_eq u.symm)
      push_cast at a a' b; exact ⟨⟨by linarith [l0.1], by linarith [l2.2]⟩, fun x => by rw [x] at a'; linarith⟩
    subst hc
    have k : ((X.ceiling j).value (-10)).val L e = _ := worded_val (p := 10) he b (a := C (e X.S.card) (σ j (e X.line)) (θ j (e X.line)) / 2 ^ 10) (by rw [← A.bit, (turn j).2.1.1]; simp [ceiling]) ⟨_, rfl⟩
      ((lt_div_iff₀ (by positivity)).1 (abs_lt.2 (by simp only [ceiling, Nat.reduceMul, Nat.reduceSub]; constructor <;> linarith [cs.1]))) (Nat.succ_pos _) ⟨longs.1, longs.2.2.2.2⟩ (by simp [ceiling])
    have ix : vals e (X.noise j).ixs = [e X.S.card, e X.line, e X.S.word] := by simp
    have un := (A.lines (wl he) ok.width.1).2.2
    have d := (turn j).2.2 e _ ix ((pk _).trans (A.headSum R h (l := X.near.lineOf "head/lines" (.on [X.S.word])) (wl he) (by simp [Z]))) (by
      reals [Whole.bounds, k, G, ← un]; simp at n; simp [A.tables, n]; ring) (abs_le.2 l1) (by
      rcases F.unused.2 _ (wl he) with z | ⟨z, z'⟩; swap
      · exact ⟨(sum_eq_zero fun d m => mul_eq_zero_of_right _ (by exact z' d (mem_range.1 m))).trans_le (by simp [G, z]), by simp [G, z]⟩
      have := cs.2 z; have := cs.1.2
      simp only [G, z, sub_zero, one_mul] at *; exact ⟨by assumption, by linarith⟩)
    refine ⟨.all (List.forall_mem_cons.2 ⟨(turn j).2.1.2.2 _ W b (words rfl) e he, List.forall_mem_cons.2 ⟨d.1, List.forall_mem_singleton.2 (exactly_of (List.forall_mem_singleton.2 ((val_mul ..).trans (mul_eq_zero.2 (t.imp ?_ ?_)))))⟩⟩), d.2⟩
    · rw [val_whole, Ex.val_add, Model.val_ite, pk', cleared, Model.closing]; split_ifs <;> simp +contextual [A.tables]
    intro t
    rw [← (A.logit R h (logit_of chosen) (pick h).1.2 (A.ownLine R h) (R.next h _ (by intro K e i j k l; simp))).2] at t
    rw [val_sub, val_sub, k, pk, Words.value_is h.ok (by simp [Bf16.Whole.logitWords]) b (show 17 < (X.near.logitWords "ends/chosen").n from (by omega : 17 < 28)) ⟨longs.1, longs.2.2.2.1⟩, t]
    simp [A.tables, show (X.near.logitWords "ends/chosen").n = 28 from rfl]; ring
  have level (q : X.question ≠ 0) {c s t e} (h : Here X.S c s t e) (i) (hi : i ≤ X.Z.layers + 1) : (Y.levels i).val L e = X.levelOf W.guard (τ c s t) i := by
    cases i; · exact val_zero
    refine worded_val (p := 416) h.ok b (by rw [← A.bit, (turn _).1.1, Bf16.Whole.sums, (at' h).2.2.2]) (.sum fun _ _ => .sum fun _ _ => (grid.mul (.int _)).mono) ((lt_div_iff₀ (by positivity)).1 ((sum_le (fun k m =>
      small' _ _ _ _ (A := 2 ^ 16) fun d m' => ?_) (hi.trans (ok.1.2.2.2.2.2.2 q).2.2.2.2.2.1)).trans_lt (by norm_num [Bf16.Whole.sums]))) (Nat.succ_pos _) ⟨longs.1, longs.2.1⟩ (by simp [Bf16.Whole.sums, Y])
    exact_mod_cast ((H.guard q).1 k (by omega) d m').2
  refine ⟨.all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨bd, List.forall_mem_cons.2 ⟨.all (by simp [sp, chosen, looked, Y]), List.forall_mem_map.2 fun j m e he => (turns j (List.mem_range.1 m) e he).1⟩⟩, ?_⟩),
    .all (List.forall_mem_cons.2 ⟨body.2, List.forall_mem_cons.2 ⟨fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_singleton.2 ?_, nofun⟩,
      List.forall_mem_map.2 fun j m e he => (turns j (List.mem_range.1 m) e he).2⟩⟩), fun q e he => ?_⟩
  · split_ifs with q; · nofun
    refine List.forall_mem_cons.2 ⟨clear q,
      List.forall_mem_map.2 fun i m e he => both_of ((turn i).1.2.2 _ W b (words rfl) e he) (exactly_of (List.forall_mem_singleton.2 ?_))⟩
    have h := Model.self_here (S := X.S) he; have m := List.mem_range.1 m
    rw [val_sub, val_sub, level q h _ m, level q h _ m.le, levelOf, levelOf, sum_range_succ, add_sub_cancel_left, sub_eq_zero, val_sum, Frame.d_top, Nat.sub_add_cancel ok.width.1]
    refine sum_congr rfl fun d l => ?_
    have l := mem_range.1 l
    rw [val_mul, (R h).row (h.set (Nat.le_sub_one_of_lt l)) _ (by omega), update_self, ((H.guard q).1 i (by omega) d l).1]; simp [A.tables]
  · rw [val_whole, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, (A.lines (wl he) ok.width.1).2.2]; rcases F.unused.2 _ (wl he) with u | ⟨u, -⟩ <;> simp [u]
  have h := Model.self_here (S := X.S) he; have G := (H.guard q).2.2 h
  have bits (l k) := Bits.spell (fun k _ => pack_bit l k) (32 * k) 32 le_rfl
  have l {T : Words} {x} (p : T.bit L e = x) (free : ∀ k j, vals (update (update e (word T.n) k) Bf16.lane j) T.ixs = vals e T.ixs) := by have := Words.limbs_is (T := T) (W := W) (e := e) free (e (word T.n)); rw [update_eq_self, ← A.bit, p] at this; exact this
  have z := abs_le.1 (H.guard q).2.1
  have u (a p) := carries_of (X := Y) (total := "safeguard/windows") (a := a) (n := 19) h (fun k _ => by rw [windowOf]; generalize worded .. = l; have := bits l k; rw [abs_le, way]; split_ifs <;> omega) p (fun k => (A.tables ..).symm.trans (by have := wi [.num (e X.S.card), .num (e X.S.slot), .num (e X.S.row), .num k] e; simp only [vals_cons, vals_nil, Ix.val_num, List.getD_cons_zero, List.getD_cons_succ] at this; exact this)) G.1
  have u' (a p) := carries_of (X := Y) (total := "safeguard/lead") (a := a) (n := 27) h (fun k _ => by
    simp only [leadOf, tie]; generalize worded .. = l, worded .. = l'; have := bits l k; have := bits l' k; rw [abs_le]; omega) p (fun k => (A.tables ..).symm.trans (by have := le [.num (e X.S.card), .num (e X.S.slot), .num (e X.S.row), .num k] e; simp only [vals_cons, vals_nil, Ix.val_num, List.getD_cons_zero, List.getD_cons_succ] at this; exact this)) G.2.1
  simp only [signRules, Model.all_at, List.forall_mem_cons]
  refine ⟨(u _ ?_).1, (u (.num _) rfl).2, (u' _ ?_).1, (u' (.num _) rfl).2, nofun⟩
  · rw [sense_val, Ex.val_sub, l ((turn _).1.1 e) (by simp [Bf16.Whole.sums, Y])]; simp [barEx_val, windowOf, Bf16.Whole.sums, Y]
  rw [G.2.2.val h, Ex.val_sub, Ex.val_mul, Ex.val_sub, l (ch.1 e) (by simp [Bf16.Whole.logitWords, Y]), l (cl.1 e) (by simp [Bf16.Whole.logitWords, Y])]
  simp only [Ex.val_upTo, Ex.val_tie, val_var, val_num, Bf16.Whole.logitWords, (at' h).2.2.2, leadOf, Nat.reduceAdd,
    (show ∀ k ≤ 27, ∑ i ∈ range 11, (if k = 17 + i then (1 : ℤ) else 0) = if 17 ≤ k then 1 else 0 by decide +kernel) _ (he (word 28))]
  generalize X.tie _ = n; split_ifs <;> omega
theorem rows_congr {ρ ρ' : ℕ → ℕ → ℚ} (h : ∀ i ≤ X.Z.layers, ∀ d < X.Z.width, ρ i d = ρ' i d) : X.logitsOf w (ρ X.Z.layers) = X.logitsOf w (ρ' X.Z.layers) ∧ X.windowOf g ρ = X.windowOf g ρ' ∧ X.leadOf w ρ = X.leadOf w ρ' := by
  have a (v) : X.headOf w ρ v = X.headOf w ρ' v := sum_congr rfl fun d m => by rw [h _ le_rfl d (mem_range.1 m)]
  have b : X.levelOf g ρ (X.Z.layers + 1) = X.levelOf g ρ' (X.Z.layers + 1) := sum_congr rfl fun i k => sum_congr rfl fun d m => by rw [h i (Nat.le_of_lt_succ (mem_range.1 k)) d (mem_range.1 m)]
  exact ⟨funext fun v => by simp only [logitsOf, show Bf16.line .. = _ from a v], funext fun k => by rw [windowOf, b, windowOf], funext₂ fun y k => by simp only [leadOf, logitOf, a]⟩
structure Rowed (X : Whole) (P : Plan) (W : World) (x y : ℕ → ℕ → ℕ → ℕ) (ν : ℕ → ℕ → ℕ → ℕ → ℤ) (C : ℕ → ℕ → ℕ → ℤ) : Prop extends Spoken X W x y, Scaled X W (fun c s t => X.seen W.weights (X.textAt P x c s t)) y ν C where
  whole : ∀ {c s t e}, Here X.S c s t e → X.B.Holds P (X.B.request P c s) (X.B.part P c s * X.B.rows + t + 1)
theorem exact_fill (ok : X.ok) {x : ℕ → ℕ → ℕ → ℕ} (tot : X.Within w P fun c s t d => trimmed w 0 "embedding/lines" [x c s t, d]) (a : X.B.admits P) (F : X.Format w) (g y ν C) : Fill (Tagged allTags) fun L => ∀ W, Beside X.late.longData W L → Based (X.data ++ X.layout P) W →
    W.weights = w → W.guard = g → Rowed X P W x y ν C → (∀ {c s t e}, Here X.S c s t e → Fed X P W L ∧ Read X W L c s (x c s) (y c s) fun t => X.seen W.weights (X.textAt P x c s t)) ∧ X.exact.Hold L ∧ X.more.Hold L ∧
      (X.question ≠ 0 → (Rules.all X.signRules).Hold W) := by
  refine (rows_fill ok tot a F g y ν C).mono (fun _ => id) fun L k W b D p q H => ?_
  obtain ⟨r, k⟩ := k W b D p q H.toSpoken
  have same {c s t e} (h : Here X.S c s t e) := rows_congr (w := W.weights) (g := W.guard) ((r h).2 (H.whole h))
  exact ⟨fun h => ⟨(r h).1.1, (r h).1.2.toSpelt, (r h).1.2.next, fun g i hi => ((r h).1.2.row g i hi).trans ((r g).2 (H.whole g) i hi _ (Nat.lt_of_le_sub_one ok.width.1 (g.ok _)))⟩,
    k ⟨fun j hj _ _ _ _ he h => (same h).1 ▸ H.turn j hj he h, fun h => (same h).1 ▸ H.top h, fun q => ⟨(H.guard q).1, (H.guard q).2.1, fun h => (same h).2.1 ▸ (same h).2.2 ▸ (H.guard q).2.2 h⟩⟩⟩
end Whole
end KL.Far
