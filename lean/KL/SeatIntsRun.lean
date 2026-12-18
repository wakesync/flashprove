-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatIntsRun.lean: the network of the family ints runs as the family's program. -/
import KL.SeatInts
import KL.ReachNear
import KL.MemberIntsBounds
import KL.CardsSaysMenu
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Says Spec
open Ints (word)
open Says.Menu.Sized (turns routes live)
open KL.Sized (family shape Sound Closes)
open KL.Menu (Depth depth layers tokens)
local notation "Mixer" => StatementLanguage.Attention
attribute [-instance] KL.Menu.Depth.plain Reach.short Llama.Dial.plain
attribute [local instance] dial Depth.reach
attribute [local irreducible] KL.Menu.Mask.live
variable [P : Depth] {M : Ends.Model} {w v : Tensors}
/-- What the format gives of the family's view v. -/
structure Seen (M : Ends.Model) (w v : Tensors) : Prop where
  (fits : KL.Sized.fits Menu.lone ∧ KL.Sized.tame) (tidy : family.Tidy v) (format : family.Format v) (deep : family.Deep v (depth w)) (wide : Menu.width v = Menu.width w) (layered : depth w ≠ 0)
  sizes : M.lines = tokens ∧ M.vocabulary = tokens ∧ M.channels = 8192 ∧ M.low = 11 ∧ M.width = 32
  ends : ∀ t < tokens, (w 0 "head/unused" [t] = 0 ∨ w 0 "head/unused" [t] = 1) ∧ ∀ c < 8192, |w 0 "embedding/lines" [t, c]| ≤ Menu.most
  table : ∀ t < 32 * Reach.spans, ∀ p < 64, ∀ T, angles T ((sharedOf v).turn p) ((sharedOf v).amplitude p) t = (v 0 "words/cos" [t, p], v 0 "words/sin" [t, p])
  suits : Llama.suits cells
  long : Depth.context ≤ 1024 ↔ ¬Reach.long
namespace Seen
variable (h : Seen M w v)
include h
theorem sound {i} (hi : i < depth w) : @Sound (shape (i + 1) v) _ _ (v 0) (v (i + 1)) := have lt := hi.trans_le h.deep.1; KL.Sized.sound h.fits.1 h.fits.2 lt h.tidy h.format ((h.deep.2 _ lt).trans (if_pos hi)) i.succ_ne_zero
theorem width (i) : Menu.width w = (shape i v).c + 1 := h.wide ▸ (Nat.sub_add_cancel h.tidy.width.2).symm
theorem counts {i} (hi : i < depth w) : let Z := shape (i + 1) v; ((sharedOf v).kvHeads = Z.h + 1 ∧ (sharedOf v).ratio = Z.g + 1) ∧ (KL.Sized.denseMask (i + 1)).live v = Z.n + 1 ∧
    (routes (v (i + 1)) → ((sharedOf v).experts = 8 * live v ∧ 0 < live v ∧ (sharedOf v).expertGroups = Z.r + 1) ∧ (0 < live v ∧ live v ≤ 64) ∧ ∀ k < 512, v 0 "live/experts" [k] = if k % 64 < live v then 1 else 0) := by
  have lt := hi.trans_le h.deep.1; have up := (h.deep.2 _ lt).trans (if_pos hi)
  have n (q : String × Menu.Mask) (m) (k : family.on (i + 1) v q.1 = 1) := Nat.sub_add_cancel (h.tidy.needs i lt q m k)
  refine ⟨⟨(n ("block", KL.Sized.headMask) (by simp [family, KL.Sized.whole]) up).symm, (n ("block", KL.Sized.queryMask) (by simp [family, KL.Sized.whole]) up).symm⟩, (n ("block", KL.Sized.denseMask _) (by simp [family, KL.Sized.whole]) up).symm, fun r => ?_⟩
  have r := (KL.Sized.on_is "experts").trans (of_decide_eq_true r); have a := n ("experts", KL.Sized.expertMask) (by simp [family]) r; have : KL.Sized.expertMask.live v ≤ 64 := Super.Hybrid.live_le _
  refine ⟨⟨congrArg (8 * ·) a.symm, Nat.succ_pos _, (n ("experts", KL.Sized.groupMask) (by simp [family]) r).symm⟩, ⟨Nat.succ_pos _, a.trans_le this⟩, ?_⟩
  obtain ⟨W, hW, rfl, o⟩ := h.format; rw [live, a]; exact fun _ => KL.Sized.live_is hW h.tidy o
theorem rope {context t T p} (hp : p < 64) {E} : let u := if context ≤ 8192 then t else t % 8192; u < 32 * Reach.spans → ((sharedOf v).rope context).angles E T p t = (v 0 "words/cos" [u, p], v 0 "words/sin" [u, p]) := by
  intro u lt; rw [← h.table u lt p hp T]
  simp only [Shared.rope, RoPE.angles, mat_get, vec_get, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp, Option.map_some, Option.getD_some]
  congr 1
  · split_ifs with k; exacts [congrArg _ (k p (mem_range.2 hp)).symm, by simp [hp]]
  · simp only [u]; split <;> rfl
theorem runs {T num att sup} {K : T} {rows} (A : ℕ → Mixer) (Y : ℕ → Way) : let N : Says.Ints.Numbers := num K; let d := depth w; let D := Menu.width w
    (∀ i, N.layer i = Menu.Sized.layer (Z := shape (i + 1) v) (live v) (v (i + 1)) (Menu.Sized.opening v i)) → N.toEnds = Menu.ends M w → N.fine = true →
    N.last = { Menu.Sized.opening v d with spill := if d < layers then (Menu.Sized.opening v d).spill else 0 } →
    (∀ i < d, AttnIs false rows (attentionOf (sharedOf v) Depth.context (v (i + 1))) (projectionsOf (sharedOf v) D (v (i + 1))) (endsOf w v) (A i) N i (Y i) (sharedOf v).ratio across ∧ (∀ X t, (att (A i) D K i X t).sum = (Y i).attention (A i) D N i X t) ∧
      ∀ X : ℕ → Says.Ints.Input, (∀ t, (X t).coding = .finest ∧ (X t).less = 0) → ∀ t < rows, @KL.Sized.Good (shape (i + 1) v) (v 0) (X t).toRow → let b := word (v (i + 1)) "words/middle"
        0 ≤ b ∧ ∑ c ∈ range D, ((X t).carry * (X t).x c + word (v (i + 1)) "words/weight" * (Y i).attention (A i) D N i X t c) ^ 2 ≤ b ^ 2) →
    Same ((readAs w v).run layers) ((variant num att true sup).meaning (Menu.shape M w fun i => [Says.Ints.block [.attention (A i)], Menu.Sized.second (Z := shape (i + 1) v) (live v) (routes (v (i + 1)))]) K) rows := by
  intro N d D lay ends fine last each
  let S := sharedOf v; let L i : ℤ := if i = 0 then v 0 "model/wide" [0] * Menu.most else word (v i) "words/end"
  have closes (i) (le : i ≤ d) : @Closes (shape i v) (v i) i (L i) := by
    rcases i with _ | i; swap; · exact @KL.Sized.Sound.outer (shape (i + 1) v) _ _ _ _ (h.sound le)
    obtain ⟨f, T, up⟩ := And.intro h.format (And.intro h.tidy ((h.deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))); obtain ⟨W, hW, rfl, o⟩ := f
    let _ := shape 0 W.weights; exact KL.Sized.closes h.fits.1 h.fits.2 hW T o (Nat.zero_le _) up (List.subset_cons_self ..) (fun _ => mul_comm ..) (mul_nonneg (show 0 ≤ W.weights 0 "model/wide" [0] from (KL.Sized.roots T 0).2.1.1) (by decide))
  have fit (i) (le : i ≤ d) (V) (k : ∑ c ∈ range D, V c ^ 2 ≤ L i ^ 2) := @Closes.fits (shape i v) _ _ _ _ _ V _ (closes i le) (KL.Sized.roots h.tidy i) (h.width i ▸ k)
  have o (i) (le : i ≤ d) : ∃ n, opening N d i = { Menu.Sized.opening v i with spill := n } ∧ (i < layers ∨ i < d → n = (Menu.Sized.opening v i).spill) := by
    unfold opening; split; · exact ⟨_, by rw [lay]; rfl, fun _ => rfl⟩
    obtain rfl : i = d := by omega
    exact ⟨_, last, fun k => if_pos (by omega)⟩
  have norm (i) (le : i ≤ d) : NormIs false (outerNorm (if i = 0 then 24 else 37) (word (v i) "words/outer_eps") (word (v i) "words/gain")) (opening N d i) ∧ some (word (v i) "words/gain") = some (opening N d i).gain := by
    obtain ⟨n, e, -⟩ := o i le; rw [e]; have := framed_norm (Z := KL.Sized.rooms) (x := v i) (j := i) rfl; exact ⟨⟨this.1, this.2, this.3, this.4, this.5, this.6, this.7, this.8⟩, rfl⟩
  refine same (G := S.ratio) (π := across) (d := d) (fun i => ⟨attentionOf S Depth.context (v (i + 1)), projectionsOf S D (v (i + 1)), feedOf S (v (i + 1)) ((KL.Sized.denseMask (i + 1)).live v), linesOf D (v (i + 1)) "" [] ((KL.Sized.denseMask (i + 1)).live v),
      ⟨S.experts, fun e => ⟨D, (v (i + 1) "router" [place S e, ·])⟩⟩, ⟨S.experts, fun e => linesOf D (v (i + 1)) "routed_" [place S e] S.expertGroups⟩, A i, Llama.neurons ((shape (i + 1) v).n + 1),
      if routes (v (i + 1)) then some (Menu.Sized.shared (Z := shape (i + 1) v) (live v)) else none, Y i⟩)
    (fun i V => ∑ c ∈ range D, V c ^ 2 ≤ L i ^ 2) (fun i V => let b := word (v (i + 1)) "words/middle"; 0 ≤ b ∧ ∑ c ∈ range D, V c ^ 2 ≤ b ^ 2) (Nat.pos_of_ne_zero h.layered) rfl
    (List.map_congr_left fun i _ => by unfold Layer.program second Menu.Sized.second; dsimp only; split <;> rfl) ⟨rfl, rfl, h.sizes.2.1, rfl⟩ nofun (fun _ le => by rw [show N.last = _ from last]; exact if_neg (by omega))
    ⟨(norm 0 (Nat.zero_le _)).1, (norm 0 (Nat.zero_le _)).2, fun t => ?_⟩ (fun i hi => ?_) (fun i le k V inv => ?_) (fun t lt => ?_) ⟨by rw [show N.fine = _ from fine]; rfl, by rw [show N.gain = _ from congrArg (·.gain) ends]; rfl, by rw [show N.low = _ from congrArg (·.low) ends]; exact h.sizes.2.2.2.1.symm⟩
  · have e : N.embedding t = fun c => if t < tokens ∧ c < 8192 then w 0 "embedding/lines" [t, c] else 0 := by rw [show N.embedding = _ from congrArg (·.embedding) ends]; funext c; simp only [Menu.ends, Says.endsOf, Ends.Model.looked, h.sizes]
    refine ⟨e.symm, ?_⟩; have r := (KL.Sized.roots h.tidy 0).2.1
    rw [e, show D = _ from h.width 0]; exact Ints.entries_short (fun c _ => by split; exacts [(h.ends t (And.left ‹_›)).2 c (And.right ‹_›), by simp]) r.2
  · obtain ⟨a, b, c⟩ := each i hi; let Z := shape (i + 1) v; have F := h.sound hi; obtain ⟨-, n, r⟩ := h.counts hi
    refine ⟨⟨a, by rw [show N.layer i = _ from lay i]; exact ⟨rfl, by norm_num [attentionOf, Menu.Sized.layer, Says.worded, KL.Sized.inner, Llama.inner], rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩,
      ⟨by dsimp only; rw [n]; exact framed_feed (lay i) F fun u => (r u).1, (norm (i + 1) hi).1, (norm (i + 1) hi).2⟩, b, fun z t lt k => ?_, fun z t b k => ?_⟩
    · have e : opening N d i = Menu.Sized.opening v i := by rw [opening, if_pos hi, lay]; rfl
      have := c (fun r => Says.Ints.normed (Says.Ints.norm false) D (Menu.Sized.opening v i) (z r)) (fun _ => ⟨rfl, rfl⟩) t lt (by
        rw [show (Says.Ints.normed (Says.Ints.norm false) D (Menu.Sized.opening v i) (z t)).toRow = (@KL.Sized.outer (shape i v) i).row (v i) (z t).V from worded_row (N := @KL.Sized.outer (shape i v) i) rfl (by cases i <;> rfl) (h.width i).symm]; exact (fit i hi.le _ (k t le_rfl).1).2.2)
      dsimp only; rw [show opening (num K) d i = _ from e, show (num K).layer i = _ from lay i]; exact this
    · have := Menu.Sized.ended (N := N) (i := i) (s := z) (t := t) (a := Menu.shape M w fun i => [Says.Ints.block [.attention (A i)], Menu.Sized.second (Z := shape (i + 1) v) (live v) (routes (v (i + 1)))]) F.facts (lay i) (h.width _) b fun u => (r (decide_eq_true u)).2
      have e := F.ending (V := (z t).V) (h.width (i + 1) ▸ k); rw [← this, ← h.width] at e
      have s (D b) (E) : second D (if b = true then some E else none) = Says.Ints.block (.dense D :: if b = true then [.experts E] else []) := by cases b <;> rfl
      dsimp only; rw [s]; exact e
  · obtain ⟨n, e, k'⟩ := o i le; have := (fit i le V inv).2.1.2; rw [show opening (num K) d i = _ from e, k' k]
    refine lt_of_eq_of_lt ?_ this
    have p (x y : ℤ) : max (Int.sqrt x + 1) 0 = Int.sqrt x + 1 := max_eq_left (by have := Int.sqrt_nonneg x; omega)
    rw [Ints.Norm.length, show (@KL.Sized.outer (shape i v) i).floored = false by cases i <;> rfl, if_neg Bool.false_ne_true, p _ 0, show (@KL.Sized.outer (shape i v) i).width = D from (h.width i).symm]; cases i <;> rfl
  · replace lt : t < tokens := lt; have b := (h.ends t lt).1
    have u : WeightedEnds.unused (readAs w v).ends t = decide (w 0 "head/unused" [t] ≠ 0) := unused_of rfl rfl lt
    have e : (num K).toEnds = Menu.ends M w := ends
    rw [u, show (num K).fine = true from fine]; refine ⟨?_, ?_, fun k lt => ?_⟩
    · simp [Rules.meaning, StatementLanguage.NumberFormat.meaning, variant, Menu.shape, h.sizes, lt, Says.Ints.rules, e, Menu.ends, Says.endsOf]
    · simp only [Says.Ends.loss, Menu.shape, e, Menu.ends, Says.endsOf, h.sizes]; rcases b with b | b <;> simp [b, readAs, endsOf]
    · replace lt : k < Menu.width w := lt; simp [e, Menu.ends, readAs, endsOf, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
/-- **Up to 8K.** -/
theorem near (short : Depth.context ≤ 8192) {rows} (few : rows ≤ 32 * Reach.spans) : Same ((readAs w v).run layers) (Menu.Sized.rules.meaning (Menu.Sized.program M w v) (Menu.Sized.numbers M w v)) rows := by
  have : Llama.Dial.Sound := ⟨by rintro _ ⟨⟩; exact h.suits⟩
  have e : Menu.Sized.rules.part = (variant id Says.Ints.attention true Menu.Sized.rules.supports).part := by funext a N s k o X t; cases o <;> rfl
  have := h.runs (num := id) (att := Says.Ints.attention) (sup := Menu.Sized.rules.supports) (K := Menu.Sized.numbers M w v) (rows := rows) (fun i => Menu.Sized.mixer (Z := shape (i + 1) v) (turns (v (i + 1)))) (fun _ => plain) (fun _ => rfl) rfl rfl
    (by simp [Menu.Sized.numbers, Menu.tallied]) fun i hi => ?_
  · show Same _ (({ Menu.Sized.rules with part := Menu.Sized.rules.part } : Says.Rules).meaning _ _) _; rw [e]; exact this
  let Z := shape (i + 1) v; have F := h.sound hi; obtain ⟨s, -⟩ := h.counts hi
  have p {D X t} : (Says.Ints.attention (Menu.Sized.mixer (turns (v (i + 1)))) D (Menu.Sized.numbers M w v) i X t).sum = _ := plain_eq rfl ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  refine ⟨s.2 ▸ framed_attn (q := .position) rfl rfl s rfl h.long rfl (fun _ t lt T p hp => ?_) (fun t _ => ?_) (fun t => ?_) (fun t _ => ?_) (fun _ _ _ => nofun), fun _ _ => p, fun X c t lt G => ?_⟩
  · have := h.rope (context := Depth.context) (t := t) (T := T) hp (E := (endsOf w v).nearestAngles); simp only [short, if_true] at this; exact this (lt.trans_le few)
  iterate 3 simp [attentionOf, short, short.not_gt, plain]
  have m := F.middle (X := (X · |>.toRow)) G (lt.trans_le few)
  simp only [id, ← p, h.width (i + 1), Menu.Sized.attends (N := Menu.Sized.numbers M w v) (i := i) F.facts rfl ⟨rfl, rfl⟩ c]; exact m
open Menu.Chunks in
/-- **Past 8K.** -/
theorem far [Reach.Deal] (y : Depth.far) (long : 8192 < Depth.context) (fair : Reach.Int.fair cells) (f : (Reach.Int.family cells).Format v) {rows} (few : rows ≤ 2 ^ 17) :
    Same ((readAs w v).run layers) (rules.meaning (program M w v) (numbers cells M w v)) rows := by
  obtain ⟨_ | _ | _ | ⟨z, s⟩⟩ := P <;> cases y
  let P : Depth := ⟨.far z s⟩
  refine h.runs (num := Numbers.toNumbers) (att := fun A D N l X t => { sum := attention A D N l X t }) (sup := rules.supports) (K := numbers cells M w v) (rows := rows)
    (fun i => @mixer (shape (i + 1) v) (turns (v (i + 1))) (Reach.Int.isFar (v (i + 1))) (heats v)) (fun i => chunks (@mixer (shape (i + 1) v) (turns (v (i + 1))) (Reach.Int.isFar (v (i + 1))) (heats v)) (numbers cells M w v)) (fun _ => rfl) rfl rfl rfl fun i hi => ?_
  let Z := shape (i + 1) v; have F := h.sound hi; obtain ⟨s, -⟩ := h.counts hi; have lt := hi.trans_le h.deep.1; have ap := Menu.Chunks.apart f lt
  have up := (h.deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)); have warm j := warm_is f up (j := j)
  have mk : (mixer (turns (v (i + 1))) (Reach.Int.isFar (v (i + 1))) (heats v)).mask = { span := if Reach.Int.isFar (v (i + 1)) then .all else .chunk 8192 } := by simp only [mixer]; revert ap; cases Reach.Int.isFar _ <;> simp
  have p {D X t} : attention (mixer (turns (v (i + 1))) (Reach.Int.isFar (v (i + 1))) (heats v)) D (numbers cells M w v) i X t = _ := chunks_eq rfl _ mk (by simp only [mixer]; cases turns _ <;> simp)
  refine ⟨s.2 ▸ framed_attn (q := .modulo 8192) rfl rfl s rfl h.long rfl (fun _ t _ T p hp => ?_) (fun t k => ?_) (fun t => ?_) (fun t _ => ?_) (fun C m t _ => ?_), fun _ _ => p, fun X c t k G => ?_⟩
  · have := h.rope (context := Depth.context) (t := t) (T := T) hp (E := (endsOf w v).nearestAngles); simp only [long.not_ge, if_false] at this; exact this (Nat.mod_lt _ (by omega))
  · have m : (t + 1) / 8192 < 32 := by omega
    simp only [attentionOf, long, true_and, chunks, mixer, sharedOf, heats, turns, decide_eq_true_eq, and_comm]; split; swap; · rfl
    rename_i u; simp only [Option.elim, late, numbers, Nat.mod_eq_of_lt m, warm _ m, heats, LogPosition.at]
    rw [if_pos (decide_eq_true u.1)]; exact congrArg (·, 11) ((by decide : ∀ j < 32, (Reach.Int.warmth ++ [2764]).getD j 0 = Reach.Int.warmth.getD j 0) _ m)
  · simp only [chunks, mk]; simp only [attentionOf, long.not_ge, false_or, Reach.Int.isFar, decide_eq_true_eq]; split <;> simp
  · simp only [attentionOf, long.not_ge, if_false, chunks, Option.filter]; exact (show ∀ (b : Bool) (x : Blockwise), (if b = true then some x else none).isSome = b from fun b _ => by cases b <;> rfl) _ _
  · simp only [attentionOf, long.not_ge, if_false, Option.mem_def, Option.some.injEq] at m; subst m; exact ⟨rfl, rfl, rfl, rfl⟩
  have m := Reach.Int.middle_le (X := (X · |>.toRow)) F fair G (k.trans_le few)
  simp only [← p, h.width (i + 1), attends (N := numbers cells M w v) (i := i) F.facts rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ap (fun u j m => (warm j m).trans (if_neg u)) c]; exact m
end Seen
end KL.Eval.Transformer
