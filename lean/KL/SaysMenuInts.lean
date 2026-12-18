-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysMenuInts.lean: the integer family of a class is the meaning of a program. -/
import KL.SaysMenu
namespace KL.Says.Menu.Sized
open Finset Spec KL.Ints Ints KL.Sized
open StatementLanguage hiding Model
open KL.Ends (Model)
open KL.Llama (Dial turnBits soft attended)
open KL.Menu (Depth depth layers)
/-- The format of KL/SaysInts, with a gain on the logits. The last block also tells of a cap in the last norm. -/
def rules : Rules := { Ints.rules with
  supports a := a.logitGain ∈ [.one, .scalar] ∧ supports { a with logitGain := .one }
  raises a N site X left := Ints.rules.raises a N site X left ∨ site = ⟨a.layers.length - 1, 1⟩ ∧ (Ints.rules.finish a N left).capped ≠ 0
  halves _ _ _ _ _ _ _ := false }
theorem two {a N l i f g t} (h : a.layers.getD i [] = [f, g]) : let X t := Ints.rules.enter a N ⟨i, 0⟩ f (rules.before a N l i t).1; let z := rules.before a N l (i + 1) t
    z.1 = after a N ⟨i, 1⟩ g (fun t => Ints.rules.enter a N ⟨i, 1⟩ g (after a N ⟨i, 0⟩ f X t)) t ∧ (z.2 ↔ ((rules.before a N l i t).2 ∨ (X t).capped ≠ 0) ∨ i = a.layers.length - 1 ∧ (Ints.rules.finish a N z.1).capped ≠ 0) := by
  rw [Rules.before, h]; exact ⟨rfl, by simp [Rules.block, rules, Ints.rules]⟩
theorem opens {a N i A X t k} (h : (X t).behind = 0) : (after a N ⟨i, 0⟩ (Ints.block [.attention A]) X t).V k = (X t).carry * (X t).x k + (N.layer i).gain 0 * (Ints.attention A a.width N i X t).sum k := by
  simp [after, Ints.rules, Ints.block, h]
section
variable [D : Dial] [Reach]
section
variable [Z : Shape] (live : ℕ) (x : KL.Ints.Layer)
def mixer (turns : Bool) : Attention := { forties (if turns then .table false 1 .position else .none) with heads := (Z.h + 1) * (Z.g + 1), keyHeads := Z.h + 1 }
def shared : Experts := { Ints.routed (Llama.neurons (Z.r + 1)) with router.experts := 8 * live }
def second (routes : Bool) := Ints.block (.dense (Llama.neurons (Z.n + 1)) :: if routes then [.experts (shared live)] else [])
def turns : Bool := word x "words/turns" = 1
def routes : Bool := x "mask/ints/experts" [0] = 1
def layer (opening : Scale) : Ints.Layer := let key name n e k := x name ([n, e % 2, e / 2] ++ k); let G := Z.g + 1; let pair j := if turns x then j else j / 2
  { norm b := if b = 0 then opening else worded inner x .fine, keep := word x "words/keep", gain b := if b = 0 then word x "words/weight" else 1
    heads := { q n e k := x "q" ([n % G, n / G, e % 2, e / 2] ++ k), k := key "k", v := key "v", firstKey := (key "first_k" · · []), firstValue := (key "first_v" · · [])
               qScale n j := x "words/q" [n % G, n / G, pair j], kScale n j := x "words/k" [n, pair j], qShift := turnBits, kShift := turnBits, shift := 40 + Reach.more, fine := false, value := ⟨8, 15, 6, 0, 0⟩
               boost := word x "words/boost", near := 1, curve := D.cells.elim power (soft · 0 |>.weight), scale n := x "words/o" [n % G, n / G], out c n e := x "o" [c, n % G, n / G, e % 2, e / 2] }
    half k := if k = 0 then Llama.lines x "" fun _ => [] else Llama.lines x "routed_" ([placed live ·]), route := { route x with lines e c := x "router" [placed live e, c] } }
variable {live x} {m : KL.Ints.Layer} {N : Numbers} {i t : ℕ} {o : Scale} (F : Facts m x) (hN : N.layer i = layer live x o)
omit D in
theorem coded : Ints.line .finest (Z.c + 1) .none = KL.Sized.line codeFinest ∧ Ints.line .fine (Z.c + 1) .none = KL.Sized.line codeFine := by
  constructor <;> funext n w <;> simp [Ints.line, KL.Sized.line, feature, columns, biased, KL.Ten.Coding.parts] <;> rfl
omit D in
theorem adds {G name under n e} : (Llama.lines x name under).adds (Llama.neurons G) (KL.Sized.line codeFine n) e = half x name G (under e) n :=
  funext fun _ => split _ 128 fun g j => x _ [g] * neuron x name g (KL.Sized.line _ n fun k => x _ (_ ++ g :: j :: k)) (KL.Sized.line _ n fun k => x _ (_ ++ g :: j :: k)) * x _ (_ ++ [_, g, j])
include F hN
theorem attends {c} {X : ℕ → Input} (angles : N.cos 0 0 = (m "words/cos" [·, ·]) ∧ N.sin 0 0 = (m "words/sin" [·, ·])) (h : ∀ t, (X t).coding = .finest ∧ (X t).less = 0) :
    (X t).carry * (X t).x c + word x "words/weight" * (Ints.attention (mixer (turns x)) (Z.c + 1) N i X t).sum c = middle m x (X · |>.toRow) t c := by
  have l (r) : (X r).line (Z.c + 1) .none = KL.Sized.line codeFinest ((X r).code · / 8) := by rw [Input.line, (h r).1, coded.1]
  have g (n) : Ints.group (mixer (turns x)) n = n / (Z.g + 1) := by simp [Ints.group, mixer, forties, Grouping.group]
  have turn (t n : ℕ) (y : ℕ → ℕ → ℤ) (e) : Ints.turned (mixer (turns x)) N i t n (fun e => y (e % 2) (e / 2)) e = rotated m x t (y · (e / 2)) (e % 2) (e / 2) ∧
      (if turns x then (paired (mixer (turns x)).position e).1 else (paired (mixer (turns x)).position e).1 / 2) = e / 2 := by
    rcases F.turns with k | k <;> simp [Ints.turned, rotated, mixer, forties, turns, k, paired, tableOf, Nat.mod_one, angles]
    split_ifs <;> first | omega | rw [show (e - 1) % 2 = 0 by omega, show (e - 1) / 2 = e / 2 by omega] | rw [show (e + 1) % 2 = 1 by omega, show (e + 1) / 2 = e / 2 by omega]
  have s (r n e) : let Y := (X · |>.toRow); querySum (mixer (turns x)) (Z.c + 1) N i X r n e = KL.Sized.sums x Y "q" r [n % (Z.g + 1), n / (Z.g + 1), e % 2, e / 2] ∧
      keySum (mixer (turns x)) (Z.c + 1) N i X r n e = opened x Y "k" r [n, e % 2, e / 2] ∧ Ints.valueSum (mixer (turns x)) (Z.c + 1) N i X r n e = opened x Y "v" r [n, e % 2, e / 2] := by
    simp only [querySum, keySum, Ints.valueSum, hN, KL.Sized.sums, opened, ← l]; cases r <;> exact ⟨rfl, rfl, rfl⟩
  have sc (n) : Ints.score (mixer (turns x)) (Z.c + 1) N i X t n = KL.Sized.score m x (X · |>.toRow) t (n % (Z.g + 1)) (n / (Z.g + 1)) := funext fun r => by
    rw [KL.Sized.score, ← pairs, Ints.score, hN]; refine (sub_zero _).trans (congrArg (word x "words/boost" * ·) (sum_congr rfl fun e _ => ?_))
    rw [g, KL.Sized.query, KL.Sized.key, ← (turn t n (KL.Sized.sums _ _ "q" t [_, _, ·, ·]) e).1, ← (turn r (n / (Z.g + 1)) (opened _ _ "k" r [_, ·, ·]) e).1]
    simp only [Ints.query, Ints.key, hN, s, layer, (turn 0 0 0 e).2]; rfl
  rw [middle, sum_comm, ← split, Input.x, (h t).1, (h t).2, ← steps]
  simp only [Ints.attention]; refine congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun n _ => ?_))
  rw [← pairs]; simp only [Ints.mixed, sc, s, g, hN]
  rcases D with ⟨_ | _⟩ <;> simp only [layer, one_mul] <;> simp only [attended, Option.elim, KL.Ten.Soft.attend, KL.Ten.Soft.near, soft, one_mul, Bool.false_eq_true, if_false] <;> rfl
omit hN in
theorem best (r : x "mask/ints/experts" [0] = 1) (h : (0 < live ∧ live ≤ 64) ∧ ∀ k < 512, m "live/experts" [k] = if k % 64 < live then 1 else 0) (V) : let code := inner.code x V
    let f e := ∑ c ∈ range (Z.c + 1), sixteenths (code c) * x "router" [placed live e, c]; first (logit m x code) 511 = placed live (first f (8 * live - 1)) ∧ largest (logit m x code) 511 = f (first f (8 * live - 1)) := by
  intro code f
  have on (e) (lt : e < 8 * live) : placed live e < 512 ∧ logit m x code (placed live e) = f e := have k := (placed_iff h.1).2 ⟨e, lt, rfl⟩; ⟨k.1, by rw [logit, h.2 _ k.1, if_pos k.2, if_pos rfl]⟩
  obtain ⟨a, b, c⟩ := first_is f (8 * live - 1); rw [largest] at b c ⊢; generalize first f _ = j at *
  have o := on j (by omega); have z := F.ok.1
  have low : |f j| ≤ (Z.c + 1 : ℕ) * (2 ^ 15 * 2 ^ 15) := abs_sum_le fun c k => abs_mul_le (by have := Norm.code_range (w := x) (V := V) (roomy 0).2 c; simp only [sixteenths, code, abs_le]; omega) ((F.routed r _ o.1).1 c k)
  have k (k) (lt : k ≤ 511) : logit m x code k ≤ f j ∧ (k < placed live j → logit m x code k < f j) := by
    by_cases y : k % 64 < live
    · obtain ⟨e, he, rfl⟩ := (placed_iff h.1).1 ⟨by omega, y⟩; rw [(on e he).2, placed_lt h.1]; exact ⟨b e (by omega), c e⟩
    · rw [logit, h.2 k (by omega), if_neg y, if_neg zero_ne_one]; rw [abs_le] at low; omega
  rw [first_eq (by omega) (fun y p => o.2 ▸ (k y p).1) fun y p => o.2 ▸ (k y (by omega)).2 p]; exact ⟨rfl, o.2⟩
theorem ended {a : Architecture} {s : ℕ → Stream} (wide : a.width = Z.c + 1) (h : (s t).behind = 0) (L : x "mask/ints/experts" [0] = 1 → (0 < live ∧ live ≤ 64) ∧ ∀ k < 512, m "live/experts" [k] = if k % 64 < live then 1 else 0) :
    let b := second live (routes x); (after a N ⟨i, 1⟩ b (fun t => Ints.rules.enter a N ⟨i, 1⟩ b (s t)) t).V = ending m x (s t).V := funext fun c => by
  obtain ⟨X, e⟩ : ∃ X, normed (Ints.norm false) (Z.c + 1) (worded inner x .fine) (s t) = X := ⟨_, rfl⟩
  have k : X.code = inner.code x (s t).V ∧ X.coding = .fine ∧ X.less = 0 ∧ X.V = (s t).V ∧ X.behind = 0 := e ▸ ⟨congrArg (·.code) (worded_row rfl rfl rfl), rfl, rfl, rfl, h⟩
  rw [ending, second, routes]; unfold KL.Sized.shared
  rcases F.kind with ⟨-, r⟩ | ⟨-, r⟩; on_goal 2 => rw [(best F r (L r) _).1, (best F r (L r) _).2]
  all_goals simp [r, after, Ints.rules, Ints.block, hN, layer, wide, e, k, experts, shared, Ints.routed, Input.line, Route.sum, route, show ∀ G, (Llama.neurons G).inputBias = .none from fun _ => rfl, coded, adds, add_assoc]
  unfold Route.logit Input.x; simp only [k, KL.Ten.Coding.bits, steps]; rfl
end
end
attribute [local irreducible] KL.Menu.Mask.live
attribute [local instance] Depth.reach
variable [Dial] [Depth] (M : Model) (w : Tensors)
def live : ℕ := expertMask.live w - 1 + 1
def blocks (i : ℕ) : StatementLanguage.Block × StatementLanguage.Block := letI := KL.Sized.shape (i + 1) w; (Ints.block [.attention (mixer (turns (w (i + 1))))], second (live w) (routes (w (i + 1))))
def program (v : Tensors) : Architecture := shape M w fun i => [(blocks v i).1, (blocks v i).2]
def opening (i : ℕ) : Scale := worded (@outer rooms i) (w i) .finest
/-- A model that fills the room of a class without a pattern leaves no probe to count the last cap. -/
def numbers (v : Tensors) : Numbers :=
  { ends M w with layer i := layer (Z := KL.Sized.shape (i + 1) v) (live v) (v (i + 1)) (opening v i), cos _ _ := (v 0 "words/cos" [·, ·]), sin _ _ := (v 0 "words/sin" [·, ·])
                  last := { opening v (depth w) with spill := if depth w < layers ∨ KL.Menu.tallied (depth w) then (opening v (depth w)).spill else 0 }, fine := true }
variable {w}
theorem means {fs X G v B B' q low} (c : fits B') (C : KL.Menu.Chosen fs w G) (S : Sees G w family v) (f : family.Format v) (flat : KL.Menu.capped w = 0) : let M := classed fs X B q low; Means M w (rules.meaning (program M w v) (numbers M w v)) G := by
  intro M; rw [Means, S.x, S.code]; set a := program M w v; set N := numbers M w v
  have T := S.tidy; have deep := C.deep.1; have wide (i) : width w = (KL.Sized.shape i v).c + 1 := S.wide ▸ (Nat.sub_add_cancel T.width.2).symm
  have len : a.layers.length = depth w := by simp [a, program, shape]
  have at' (i) (h : i < depth w) : a.layers.getD i [] = [(blocks v i).1, (blocks v i).2] := layer_at h
  have row (i s) : (normed (Ints.norm false) (width w) (opening v i) s).toRow = (@outer (KL.Sized.shape i v) i).row (v i) s.V := worded_row (N := @outer (KL.Sized.shape i v) i) rfl (by cases i <;> rfl) (wide i).symm
  have last (s) : (Ints.rules.finish a N s).capped = if depth w < layers ∨ KL.Menu.tallied (depth w) then (normed (Ints.norm false) (width w) (opening v (depth w)) s).capped else 0 := by simp only [Ints.rules, N, numbers]; split <;> rfl
  have all (l i) (h : i ≤ depth w) (t) : let R := (rows v (M.embed w l) · t); ((normed (Ints.norm false) (width w) (opening v i) (rules.before a N l i t).1).toRow = R i ∧ (rules.before a N l i t).1.behind = 0) ∧
      ((rules.before a N l i t).2 ↔ (∃ j < i, (R j).capped ≠ 0) ∨ (i ≠ 0 ∧ i = depth w ∧ (i < layers ∨ KL.Menu.tallied i)) ∧ (R i).capped ≠ 0) := by
    induction i generalizing t with
    | zero => exact ⟨⟨row 0 _, rfl⟩, by simp [Rules.before]⟩
    | succ i ih =>
      replace h : i < _ := h; replace ih := ih h.le; dsimp only at ih ⊢
      let := KL.Sized.shape (i + 1) v
      have F := (facts c T f (h.trans_le deep) ((S.deep.2 _ (h.trans_le deep)).trans (if_pos h))).2 i.succ_ne_zero
      have next : (normed (Ints.norm false) (width w) (opening v (i + 1)) (rules.before a N l (i + 1) t).1).toRow = rows v (M.embed w l) (i + 1) t := by
        rw [row, (two (at' i h)).1, rows, KL.Sized.step]
        refine congrArg ((outer 1).row _) ((ended (N := N) (a := a) (i := i) (live := live v) (o := opening v i) (s := after a N ⟨i, 0⟩ (blocks v i).1 fun t => Ints.rules.enter a N ⟨i, 0⟩ (blocks v i).1 (rules.before a N l i t).1) F rfl (wide _) rfl fun r => ?_).trans
          (congrArg (ending _ _) (funext fun k => ?_)))
        · have := T.needs i (h.trans_le deep) ("experts", expertMask) (by simp [family]) ((on_is "experts").trans r); have : expertMask.live v ≤ 64 := Super.Hybrid.live_le expertMask
          obtain ⟨W, hW, rfl, o⟩ := f; rw [live, Nat.sub_add_cancel ‹_›]; exact ⟨⟨‹_›, ‹_›⟩, fun _ => live_is hW T o⟩
        rw [← funext fun t => (ih t).1.1, ← attends (N := N) (i := i) (live := live v) (o := opening v i) F rfl ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩, ← wide]
        exact opens (a := a) (X := fun t => normed (Ints.norm false) (width w) (opening v i) (rules.before a N l i t).1) (ih t).1.2
      refine ⟨⟨next, by rw [(two (at' i h)).1]; rfl⟩, ?_⟩
      have z : (rules.before a N l (i + 1) t).2 ↔ ((rules.before a N l i t).2 ∨ (rows v (M.embed w l) i t).capped ≠ 0) ∨ i = depth w - 1 ∧ (Ints.rules.finish a N (rules.before a N l (i + 1) t).1).capped ≠ 0 := by
        rw [← (ih t).1.1, ← len]; exact (two (at' i h)).2
      rw [z, (ih t).2, last, Nat.exists_lt_succ_right]
      by_cases e : i + 1 = depth w
      · rw [← e, show (normed ..).capped = _ from congrArg (·.capped) next]; simp
      · simp [e, h.ne, show i ≠ depth w - 1 by omega]
  have form (l i t k) : let y := (rows v (M.embed w l) i t).code k; family.x.of y = sixteenths y ∧ KL.Menu.Form.of (-2049, 0 :: 1 :: (List.range 12).map (2 ^ ·)) y = (sixteenths y + 3) / 8 := by
    have : 0 ≤ (rows v (M.embed w l) i t).code k ∧ (rows v (M.embed w l) i t).code k < 2 ^ 14 := rows_eq .. ▸ Norm.code_range (@roomy (KL.Sized.shape i v) _ _ i).1 k
    generalize Row.code _ k = y at *
    have p := spell_bit (y / 2 ^ 2) 12; have r := spell_bit y 14; simp only [Spec.spell, zero_add] at p r
    simp only [family, KL.Menu.Form.of, weigh, weigh_range, zero_add, Nat.reduceAdd, ← bit_div y 2, p, show ∀ k, (2 : ℤ) ^ (k + 1) * bit y k = 2 * (2 ^ k * bit y k) from fun _ => by ring, ← mul_sum, r]
    rw [bit, bit, sixteenths]; omega
  refine Rules.agrees (a := a) (blocks v · |>.1) (fun i h => ⟨_, at' i (len ▸ h)⟩) fun l => ⟨fun _ => ?_, fun i h => funext fun k => ?_, funext fun k => ?_, ?_⟩ <;> simp only [len] at *
  · rw [← logit_eq C (n := 1) (x := fun _ k => (sixteenths ((rows v (M.embed w l) (depth w) (l.length - 1)).code k) + 3) / 8) flat (by omega) fun j k => by rw [S.input, S.code]; cases j; exacts [(form ..).2, rfl], ← (all l _ le_rfl _).1.1, one_mul]
    exact congrArg (fun s : ℤ => (((_ * s - _) / _ : ℤ) : ℚ)) (sum_congr rfl fun k m => by simp only [Nat.mod_eq_of_lt (show k < width w from mem_range.1 m), ← steps]; rfl)
  · exact congrArg Int.cast ((steps _).trans (.trans (by rw [← (all l i h.le _).1.1]; rfl) (form ..).1.symm))
  · exact congrArg Int.cast ((steps _).trans (.trans (by rw [← (all l _ le_rfl _).1.1]; rfl) (form ..).1.symm))
  · rw [(all l _ le_rfl _).2, show M.Capped w l ↔ _ from capped_iff C, S.now, S.later]; simp only [family]
    refine .trans (by simp) (KL.Menu.tally (c := fun i => (rows v (M.embed w l) i (l.length - 1)).capped) (fun i => by rw [rows_eq]; exact KL.Ints.Norm.capped_nonneg ..) deep)
end KL.Says.Menu.Sized
