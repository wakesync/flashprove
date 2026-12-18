-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberInts.lean: each member of int_transformer under commit_proof has tensors in the format of a frame that takes it, with its own function. -/
import KL.MemberIntsThin
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Allow.DenseEq KL.Menu Allow.ClassFormat
open Ints (Layer word)
open Spec (Tensors Reach)
open Conditions (live)
set_option linter.unusedSectionVars false
open Sized (queryMask headMask groupMask expertMask denseMask)
attribute [local instance] Depth.reach
variable [Depth]
namespace Plan
variable {Z : Plan} (ok : Z.Ok) {w : Tensors} {x : Layer}
omit [Depth] in
theorem masks_are {n far} (h : Holds (Z.first n far) x) : let S := Z.S; (x "mask/query*" = leading S.ratio ∧ x "mask/query" = leading S.ratio ∧ x "mask/head0*" = leading S.kvHeads ∧ x "mask/head0" = leading (S.kvHeads / 4) ∧
    x "mask/routed0*" = leading S.expertGroups ∧ x "mask/routed0" = leading S.expertGroups ∧ x "mask/expert0*" = leading (S.experts / 8) ∧ x "mask/expert0" = leading (S.experts / 8 / 4)) ∧ x "mask/ints/family" [0] = 1 ∧
    (∀ e < 512, x "live/experts" [e] = if e % 64 < S.experts / 8 then 1 else 0) ∧ (far → x "model/ints/heats" [0] = (if S.late then 1 else 0) ∧ ∀ j < 32, x "words/warm" [j] = if S.late then Reach.Int.warmth.getD j 0 else 2048) := by
  simp only [first, holds_append] at h; obtain ⟨-, -, a, b⟩ := h; simp only [Holds, masks, List.forall_mem_cons, run_val] at a
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, c, d, -⟩ := a
  refine ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩, (congrFun c _).trans lone_val, fun e l => (congrFun d _).trans (if_pos (by simpa)), ?_⟩
  rintro rfl; exact ⟨(congrFun (b _ (.tail _ (.head _))) _).trans lone_val, fun j l => (congrFun (b _ (.head _)) _).trans (if_pos (by simpa))⟩
theorem lays {far} (h : Holds (Z.first Reach.spans far) (w 0)) {p} (l : p < 64) : LaysTurn "" w [p] (Z.S.turn p) (Z.S.amplitude p) := by
  simp only [first, holds_append] at h; replace h := h.2.1; simp only [Holds, turnItems, pair, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend] at h
  simp +contextual [LaysTurn, Lays, Menu.pairOf, h, Item.val, l, Nat.lt_succ_iff (n := 31)]
variable (a : Has w .all Z.outer.tensors) (h : Has w .ints Z.own)
include h in
theorem raw_first : Holds (Z.first Reach.spans Depth.far) (w 0) := fun q m => (raw h (Nat.zero_le _) ⟨(of_decide_eq_true ((static 0).2 q m)).2.1,
  (by cases Depth.far <;> exact of_decide_eq_true (by computes) : ∀ k ∈ (Z.first Reach.spans Depth.far).map (·.slot.1), (spots.lookup k).all (·.2 ≠ 255)) _ (List.mem_map_of_mem m)⟩).trans (holds_table (static 0).1 q m)
include ok h
theorem Ok.switched {i} (hi : i < layers) (k) (m : k ∈ ["block", "plain", "experts", "near", "far"]) (D) : w (i + 1) ("mask/ints/" ++ k) = (K D).seen w (i + 1) ("mask/ints/" ++ k) ∧ (¬i < Z.depth → w (i + 1) ("mask/ints/" ++ k) = 0) :=
  ⟨(plain D w _ _ (by revert k; decide)).symm, fun n => by rw [raw h hi (by revert k; decide +kernel), Plan.items, if_neg n]; rfl⟩
theorem Ok.lives (D) : let v := (K D).seen w; queryMask.live v = Z.S.ratio ∧ headMask.live v = Z.S.kvHeads ∧ groupMask.live v = Z.S.expertGroups ∧ expertMask.live v = Z.S.experts / 8 ∧ ∀ i < Z.depth, (denseMask (i + 1)).live v = (Z.part i).P * (Z.part i).G := by
  have m := (masks_are (ok.model h D)).1; have s := ok.shared.1; simp only [mem_Icc] at s
  have k {n} (M : Mask) (e : (K D).seen w M.layer M.name.key = leading n) (l : n ≤ M.axis.top + 1) : M.live ((K D).seen w) = n := by rw [← live_is, e, live_leading l]
  refine ⟨k _ m.1 s.2.2.1.2, k _ m.2.2.1 s.1.2, k _ m.2.2.2.2.1 (s.2.2.2.2.2.trans (by decide)), k _ m.2.2.2.2.2.2.1 (show _ ≤ 64 by omega), fun i l => ?_⟩
  have d := ok.dense h (l.trans_le ok.outer.depth.2); have f := ok.few (i + 1); rw [dense_live, d.1, d.2.2.1, live_leading f.1, live_leading f.2, parts, if_pos l]
theorem Ok.starts (D) : ∀ s ∈ closing Z.ε Z.g Z.L, let x := (K D).seen w 0; Conditions.IsSingle x s.1 s.2.1 ∧ x ("words/" ++ s.1) [0] = s.2.2 ∧ word x ("words/" ++ s.1) = s.2.2 := fun s m =>
  single_is (fun q k => ok.model h D q (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, m, k⟩))) (ok.start.types (by decide) s m)
theorem Ok.heated (D : Llama.Dial) (f : Depth.far) : Reach.Int.Heated w := by
  refine Reach.Int.Heated.congr (w := (K D).seen w) ?_ fun k m i => (plain D w i k (by revert k; decide)).symm
  obtain ⟨-, u, -, m⟩ := masks_are (ok.model h D); replace m := m f; have c := ok.context ▸ ok.spanned.1 f
  have z {i} (hi : i < layers) (n : ¬i < Z.depth) k p := ((ok.switched h hi k p D).1.symm.trans ((ok.switched h hi k p D).2 n))
  have up {i} (hi : i < layers) k p (e : (K D).seen w (i + 1) ("mask/ints/" ++ k) [0] = 1) : i < Z.depth := by_contra fun n => by rw [z hi n k p] at e; cases e
  have L {i} (l : i < Z.depth) := Part.lit (ok.layer h D l)
  have T {i} (l : i < Z.depth) : word ((K D).seen w (i + 1)) "words/turns" = if (Z.part i).A.pos.isSome then 1 else 0 := (Part.singles_are (ok.layer h D l) (ok.part i l) _ (List.mem_append_right _ (.head _))).2.2
  refine ⟨fun j l => ?_, by rw [m.1]; split <;> simp, fun i hi => ?_, fun i hi e => ?_, fun g hg e => ?_, fun i hi => ?_⟩
  · have := Reach.Int.few_warmth j l; rw [m.2 j l, m.1]; cases Z.S.late <;> simp; simp at this; omega
  · by_cases l : i < Z.depth
    · simp only [(L l).1, (L l).2 f]; cases (Z.part i).A.mask <;> simp
    · have z := z hi l; simp only [List.forall_mem_cons, String.reduceAppend] at z; simp [z]
  · have l := up hi "far" (by simp) e; have p := (ok.part i l).form.2.2.2.2.2; rw [((L l).2 f).2] at e; rw [if_neg c.not_ge] at p; rw [T l]
    rcases p with p | ⟨-, p⟩ <;> simp_all
  · have l := up (i := 4 * g + 3) (by omega) "block" (by simp) e; obtain ⟨j, b, p⟩ := ok.causal f g (by omega)
    exact ⟨3 - j, by omega, by rw [show 4 * g + 4 - (3 - j) = 4 * g + j + 1 by omega, ((L (by omega)).2 f).2, p]; rfl⟩
  · intro x e t g b j l; have d := up hi "block" (by simp) e; rw [(ok.lives h D).1] at b; rw [(ok.lives h D).2.1] at l; have Q := Part.queries_are (ok.layer h D d) b l
    have := (((ok.part i d).heads.2.2.2 _ ((ok.part i d).form.2.2.1.2 ▸ below l b)).2 c (by simpa [x, T d] using t))
    exact ⟨fun c y => by simp only [x, Q.2.1 c y]; exact this.2 c y, by simpa only [x, Q.2.2.2] using this.1⟩
include a
theorem Ok.based (D) : Part.Based ((K D).seen w) Z.S Z.E.dModel := by
  have l := ok.lives h D
  refine ⟨⟨?_, (live_is headMask _).trans l.2.1, (live_is queryMask _).trans l.1⟩, ?_⟩ <;> simp (disch := decide) only [Allow.DenseEq.plain]
  exacts [(live_is Menu.wide w).trans (a.width ok.outer.width.2), ⟨a.word (.head _), a.word (.tail _ (.head _)), a.word (.tail _ (.tail _ (.head _)))⟩]
theorem Ok.lit (D) : Lit (Menu.ints D) w True Z.depth := by
  obtain ⟨m, u, -⟩ := masks_are (raw_first h); have s := ok.shared.1; simp only [mem_Icc] at s
  let R : Mask := ⟨0, "mask/routed0", ⟨63, 16⟩, 1⟩
  have g : Gives w queryMask Z.S.ratio ∧ Gives w headMask Z.S.kvHeads ∧ Gives w R Z.S.expertGroups ∧ Gives w expertMask (Z.S.experts / 8) :=
    ⟨gives_run one_pos s.2.2.1.2 (one_dvd _) m.1 (by simpa [queryMask] using m.2.1), gives_run four_pos s.1.2 s.2.1 m.2.2.1 m.2.2.2.1, gives_run one_pos s.2.2.2.2.2 (one_dvd _) m.2.2.2.2.1 (by simpa [R] using m.2.2.2.2.2.1),
      gives_run four_pos (show _ ≤ 64 by omega) (show 4 ∣ _ by omega) m.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2⟩
  have p i (hi : i ≤ layers) : Gives w ((K D).parts i) (Z.parts i).1 ∧ Gives w ((K D).groups i) (Z.parts i).2 := have d := ok.dense h hi
    ⟨gives_run one_pos (ok.few i).1 (one_dvd _) d.1 (d.2.1.trans (congrArg _ (Nat.div_one _).symm)), gives_run one_pos (ok.few i).2 (one_dvd _) d.2.2.1 (d.2.2.2.trans (congrArg _ (Nat.div_one _).symm))⟩
  have L i (hi : i < layers) : let s k := (Menu.ints D).on (i + 1) w k; let r := (Z.part i).B.routed; if i < Z.depth then s "block" = 1 ∧ s "plain" = (if r.isNone then 1 else 0) ∧ s "experts" = if r.isSome then 1 else 0 else s "block" = 0 ∧ s "plain" = 0 ∧ s "experts" = 0 := by
    have z k m := ok.switched h hi k m D; simp only [List.forall_mem_cons] at z; intro s r; split
    · have y := (Part.lit (ok.layer h D ‹_›)).1; exact ⟨(congrFun z.1.1 _).trans y.1, (congrFun z.2.1.1 _).trans y.2.1, (congrFun z.2.2.1.1 _).trans y.2.2⟩
    · exact ⟨congrFun (z.1.2 ‹_›) _, congrFun (z.2.1.2 ‹_›) _, congrFun (z.2.2.1.2 ‹_›) _⟩
  refine ⟨?_, ?_, ?_, fun i hi => List.forall_mem_singleton.2 ?_, fun i hi => ?_⟩
  · rintro (_ | i) hi
    · rw [show (Menu.ints D).masks 0 = [queryMask, headMask, R, expertMask] by computes]; simp only [List.forall_mem_cons]; exact ⟨⟨_, g.1⟩, ⟨_, g.2.1⟩, ⟨_, g.2.2.1⟩, ⟨_, g.2.2.2⟩, nofun⟩
    · rw [show (Menu.ints D).masks (i + 1) = [(K D).parts (i + 1), (K D).groups (i + 1)] by computes]; simp only [List.forall_mem_cons]; exact ⟨⟨_, (p _ hi).1⟩, ⟨_, (p _ hi).2⟩, nofun⟩
  · rintro (_ | i) hi ⟨-, l⟩; exacts [u, ((if_pos l).mp (L i hi)).1]
  · rintro (_ | i) hi l; exacts [by simp at l, ((if_neg (by simpa using l)).mp (L i hi)).1]
  · have := L i hi; dsimp only at this; split at this <;> simp [this]; cases (Z.part i).B.routed <;> simp
  · rw [show (Menu.ints D).needs (i + 1) = [("block", Menu.wide), ("block", queryMask), ("block", headMask), ("block", (K D).parts (i + 1)), ("block", (K D).groups (i + 1)), ("experts", expertMask), ("experts", R)] by computes]
    have := L i hi; dsimp only at this; split at this <;> simp only [List.forall_mem_cons, this]; swap; · simp
    rw [g.1.live, g.2.1.live, g.2.2.1.live, g.2.2.2.live, (p _ hi).1.live, (p _ hi).2.live, (a.wide ok.outer.width.2).live, parts, if_pos ‹_›]
    have o := ok.part i ‹_›; have q := o.parts; simp only [mem_Icc] at q
    refine ⟨fun _ => ok.outer.width.1, fun _ => s.2.2.1.1, fun _ => s.1.1, fun _ => q.1.1, fun _ => q.2.1, ?_⟩
    cases r : (Z.part i).B.routed; · simp
    have := (o.routed _ r).1.2.2; exact ⟨fun _ => by omega, fun _ => this.2, nofun⟩
theorem Ok.own_seen (d) : Own layers (Ints.exp16 17 d) ((K (dialOf d)).seen w) := by
  have b := ok.based a h (dialOf d); have m := masks_are (ok.model h (dialOf d)); have t := ok.starts h (dialOf d); simp only [closing, List.forall_mem_cons, String.reduceAppend] at t
  have r i (hi : i < layers) : let x := (K (dialOf d)).seen w (i + 1); (∀ s ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56)], Conditions.IsSingle x s.1 s.2) ∧ Conditions.Dense.LayerInRange x ∧ Conditions.NeuronsInRange x "" [] 256 ∧ Conditions.NeuronsInRange x "routed_" [512] 128 := by
    by_cases l : i < Z.depth; · exact Part.ranged (ok.layer h _ l) (ok.part i l) ok.shared ok.outer.width.2.1
    have z k (o : ownerOf k = .ints ∧ k ≠ "mask/dense*") : (K (dialOf d)).seen w (i + 1) k = 0 := by rw [ok.seen h hi _ o.1 o.2, Plan.items, if_neg l]; rfl
    simp (disch := decide +kernel) only [Conditions.Dense.LayerInRange, Conditions.NeuronsInRange, Conditions.IsSingle, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend, z]
    simp [Conditions.HasBits, Conditions.Unsigned, Conditions.Everywhere]
  have y p l := (lays (ok.model h (dialOf d)) (p := p) l).2.2.2; simp only [Menu.pairOf, String.reduceAppend, Prod.ext_iff] at y
  refine ⟨⟨?_, fun i hi => (r i hi).2, ?_, fun e l => by rw [m.2.2.1 e l, m.1.2.2.2.2.2.2.1]; rfl⟩, fun _ => ⟨fun s u p l => ?_, ?_⟩, fun i hi e => ?_⟩
  · rintro (_ | i) hi; exacts [by simp only [List.forall_mem_cons, t, true_and]; nofun, (r i hi).1]
  · simp only [List.forall_mem_cons, Conditions.HasBits, ev_cons, ev_nil, Allow.ClassKind.positions_eq]
    exact ⟨fun s u p l => (y p l s u).1 ▸ ((ok.turns p l).1.2.2 s u).1, fun s u p l => (y p l s u).2 ▸ ((ok.turns p l).1.2.2 s u).2, nofun⟩
  · rw [Allow.ClassKind.positions_eq] at u; rw [(y p l s u).1, (y p l s u).2, b.words.2.2]; exact (ok.turns p l).2 s u
  · simp only [Conditions.NormTakes, t, b.words]; exact ok.start.2
  · have l : i < Z.depth := by_contra fun n => by have := ok.switched h hi "block" (.head _) (dialOf d); cases e.symm.trans (congrFun (this.1.symm.trans (this.2 n)) _)
    rw [(ok.lives h _).2.2.1, (ok.lives h _).2.2.2.2 i l, ok.spanned.long, ← ok.context]; exact Part.fits (ok.layer h _ l) (ok.part i l) ok.shared b d
theorem Ok.read (D) : let N := readInts w D; N.ends.toEnds = Z.E.toEnds ∧ List.Forall₂ (Agree Z.E N.ends) Z.network.layers N.layers ∧ ∀ L, (Z.network.run L).Equivalent (N.run L) := by
  have l := ok.lives h D; have t := ok.starts h D; simp only [closing, List.forall_mem_cons, String.reduceAppend] at t
  have wd : Menu.width w = Z.E.dModel := a.width ok.outer.width.2; have vo : Z.E.vocab = tokens := by rw [ok.ends]
  have un v (m : v < tokens) : decide (w 0 "head/unused" [v] ≠ 0) = Z.E.unused v := by rw [(a.ends m).2.2]; simp [Plan.outer, Outer.of]
  have e : (readInts w D).ends.toEnds = Z.E.toEnds := by
    rw [ok.ends]; simp only [readInts, readAs, endsOf, wd, t, show w 0 "model/gain" [0] = Z.E.head.scale from a.word (k := "gain") (by simp [Plan.outer, Outer.of]), usedOf_congr un]
  have like : Part.Like (sharedOf ((K D).seen w)) Z.S Z.E.context := by
    have y p (m : p < 64) : (sharedOf ((K D).seen w)).turn p = Z.S.turn p ∧ (sharedOf ((K D).seen w)).amplitude p = Z.S.amplitude p :=
      have y := lays (ok.model h D) m; ⟨(y.1 1 (by decide)).trans turnPower_one, congrArg (·.1) (y.2.2.1 0 (by rcases Reach.is with p | p <;> omega))⟩
    refine ⟨⟨l.2.1, l.1, by have := ok.shared.1; show 8 * _ = _; omega, l.2.2.1⟩, ?_, fun c => ?_⟩
    · generalize sharedOf _ = T at y; unfold Shared.rope
      rw [(y 0 (by decide)).2, List.map_congr_left (f := T.turn) fun p m => (y p (List.mem_range.1 m)).1, List.map_congr_left (f := T.amplitude) fun p m => (y p (List.mem_range.1 m)).2]
      exact congrArg (RoPE.mk · _) (congrArg _ (if_congr (forall₂_congr fun p m => by rw [(y p (mem_range.1 m)).2]) rfl rfl))
    · show decide (_ = _) = _; rw [((masks_are (ok.model h D)).2.2.2 (ok.spanned.2 (ok.context ▸ c))).1]; cases Z.S.late <;> simp
  have f : List.Forall₂ (Agree Z.E (readInts w D).ends) Z.network.layers (readInts w D).layers := by
    generalize (readInts w D).ends = V
    simp only [readInts, readAs, network, listed, show Menu.depth w = Z.depth from a.depth ok.outer.depth.2, wd, ← ok.context]
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i m => ?_)); replace m := List.mem_range.1 m
    exact l.2.2.2.2 i m ▸ Part.read_back (ok.layer h D m) (ok.part i m) ok.shared like (fun c => ok.spanned.2 (ok.context ▸ c)) rfl (by rw [ok.ends]; rfl)
  have le : Z.E.dModel ≤ 8192 := ok.outer.width.2.1
  refine ⟨e, f, fun L => alike_of_agree e f (fun v m => (un v (vo ▸ m)).symm.trans (endsOf_unused (vo ▸ m)).symm) (fun v m c k => ?_) fun v m c k => ?_⟩ <;> replace m : v < tokens := vo ▸ m
  · exact ((if_pos ⟨m, k.trans_le le⟩).trans (((a.ends m).1 c).trans (if_pos k))).symm
  · replace k : c < Z.E.dModel := by rwa [show Z.network.ends.head.proj = .inr (.int 15) from congrArg (·.head.proj) ok.ends] at k
    have := (a.ends m).2.1 0 c (k.trans_le le); simp [Plan.outer, Outer.of, k] at this; exact this.symm
omit a h
theorem Ok.owed {d B} (c : suited (dialOf d) B) (y : Depth.parted) : Owed Z.outer (Menu.ints (dialOf d)) .ints Z.own := have s := of_decide_eq_true c
  ⟨ok.tiny, rfl, fun _ a h => ok.lit a h _, fun w small a h T => (format_own w _ s.2.2.2.1 (tame _ d) (suits_of c) (s.2.2.2.2.2.2.2.1 y).1 T small).2 (ok.own_seen a h d),
    fun w a => by rw [show Spec.Ex.val _ _ _ = _ from (squares_are _ (a.wide ok.outer.width.2).runs).1, show w 0 "model/wide" [0] = Z.S.ω from a.word (.head _)]; exact ok.outer,
    fun _ => ⟨fun p l => ⟨fun _ => evenly_of (h := "") (ok.turns p l).1 (lays (raw_first fun _ _ _ => rfl) l), nofun⟩, nofun⟩⟩
end Plan
variable {N : Network scheme} {parts : ℕ → ℕ}
/-- What the frame fixes. -/
structure Within (N : Network scheme) : Prop where
  ends : N.ends.keygen = false ∧ N.ends.vocab = tokens ∧ N.ends.context = Depth.context
  depth : N.layers.length ≤ layers
  causal : Depth.far → ∀ g < N.layers.length / 4, ∃ j < 4, ∀ A W l, N.layers[4 * g + j]? = some (.attention A W :: l) → A.mask = none
  steps : 512 ∣ N.ends.dModel ∧ ∀ x ∈ N.layers, ∀ A W B p q r, x = [.attention A W, .feedForward B p q r] → 4 ∣ A.kvHeads ∧ ∀ R ∈ B.routed, 32 ∣ R.experts
  cased : Level N.ends.context ∧ ∀ x ∈ N.layers, ∀ A W B p q r, x = [.attention A W, .feedForward B p q r] → A.Cased N.ends.context
omit [Depth] in
def Parted (N : Network scheme) (parts : ℕ → ℕ) : Prop := ∀ i x B m r e, N.layers[i]? = some [x, .feedForward B m r e] → parts i ≤ 4 ∧ ∃ g ≤ 64, B.mlp.hidden = 128 * (parts i * g)
omit [Depth] in
theorem InBounds.forms (b : InBounds N) : ∀ x ∈ N.layers, ∃ A W B p q r, x = [.attention A W, .feedForward B p q r] := fun x m => by
  unfold InBounds at b; dsimp only at b; split at b
  · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m; obtain ⟨_, _, _, _, _, _, e, -⟩ := b.1 i l; exact ⟨_, _, _, _, _, _, (List.getElem?_eq_some_iff.1 e).2⟩
  · obtain ⟨-, _, _, -, -, l⟩ := b; obtain ⟨_, _, _, _, _, _, _, e, -⟩ := l x m; exact ⟨_, _, _, _, _, _, e⟩
theorem plan_of (k : Spanned) (i : Within N) (b : InBounds N) (p : Parted N parts) : ∃ Z : Plan, Z.Ok ∧ Z.network = N ∧ ∀ j < Z.depth, (Z.part j).P = parts j := by
  obtain ⟨ne, S, ⟨f, four, many⟩, ⟨hd, e, ⟨ε, g, em, t⟩, us⟩, l⟩ : N.layers ≠ [] ∧ ∃ S : Shared, (S.Fits N.ends.toEnds ∧ 4 ∣ S.kvHeads ∧ 32 ∣ S.experts) ∧ N.ends.Fits S.ω ∧ ∀ layer ∈ N.layers, ∃ A W B mlp router experts, ∃ H : Helpers,
      layer = [.attention A W, .feedForward B mlp router experts] ∧ (A.Fixed N.ends.context ∧ A.Shaped ∧ A.Placed S N.ends.context) ∧ A.Fits W H S N.ends.toEnds ∧ B.Fits mlp router experts H S N.ends.dModel ∧ LengthsFit A B H S.ω := by
    obtain ⟨ne, S, f, e, l⟩ := CommitBounds.at i.cased.1 i.cased.2 ((if_neg (by simp [i.ends.1])).mp b)
    have four : 4 ∣ S.kvHeads := let ⟨x, m⟩ := List.exists_mem_of_ne_nil _ ne; let ⟨_, _, _, _, _, _, _, q, r, _⟩ := l x m; r.2.2.1.1 ▸ (i.steps.2 x m _ _ _ _ _ _ q).1
    by_cases c : 32 ∣ S.experts; · exact ⟨ne, S, ⟨f, four, c⟩, e, l⟩
    refine ⟨ne, { S with experts := 0 }, ⟨⟨⟨f.1.1, f.1.2.1, Nat.zero_le _, f.1.2.2.2⟩, f.2⟩, four, dvd_zero _⟩, e, fun x m => ?_⟩
    obtain ⟨A, W, B, p, r, z, H, q, a, b, u, v⟩ := l x m
    exact ⟨A, W, B, p, r, z, H, q, a, b, ⟨u.1, u.2.1, fun R k => absurd ((show R.experts = S.experts from congrArg (·.experts) (u.2.2 R k).1.1) ▸ (i.steps.2 x m _ _ _ _ _ _ q).2 R k) c⟩, v⟩
  replace f : S.Held N.ends.toEnds := ⟨⟨f.1.1, four, f.1.2.1, f.1.2.2.1, many, f.1.2.2.2⟩, f.2⟩
  obtain ⟨L, t⟩ := takes_of t; rw [i.ends.2.1] at e us
  obtain ⟨κ, o⟩ := EndsFit.fits (b := 1) (by rwa [one_mul]) f.2.1 f.2.2.1 ⟨List.length_pos_iff.2 ne, i.depth⟩ i.steps.1
  have x j (m : j < N.layers.length) : ∃ X : Part, N.layers[j]? = .some X.blocks ∧ X.P = parts j ∧ X.Ok S N.ends.toEnds := by
    obtain ⟨A, W, B, _, _, _, H, q, r, s, u, v⟩ := l _ (List.getElem_mem m); replace q := (List.getElem?_eq_getElem m).trans (congrArg _ q)
    obtain ⟨y, G, z, w⟩ := p _ _ _ _ _ _ q; obtain ⟨P', a, G', c, d⟩ := u.2.1.1
    have n : 0 < parts j * G := by have := Nat.mul_pos (mem_Icc.1 a).1 (mem_Icc.1 c).1; omega
    obtain ⟨X, a, c, d⟩ := Part.of r s u v ⟨⟨mem_Icc.2 ⟨Nat.pos_of_mul_pos_right n, y⟩, mem_Icc.2 ⟨Nat.pos_of_mul_pos_left n, z⟩⟩, w⟩
    exact ⟨X, a ▸ q, c.1, d⟩
  choose! X x using x
  refine ⟨⟨N.ends, S, N.layers.length, X, ε, g, L, κ⟩, ⟨k, ?_, f, o, t, fun j m => (x j m).2.2, fun y a c => (i.causal y a c).imp fun j q => ⟨q.1, q.2 _ _ _ (x _ (by have : a < N.layers.length / 4 := c; have := q.1; omega)).1⟩⟩,
    congrArg (Network.mk _) (listed_eq [] rfl fun j m => by simp [(x j m).1]), fun j m => (x j m).2.1⟩
  dsimp only; rw [← us, ← em, ← hd, ← i.ends.1, ← i.ends.2.1, ← i.ends.2.2]
/-- **Every member within the frame is laid.** More is whatever holds of all laid plans. -/
theorem seated_with {d} {More : Tensors → Prop} (s : fulfilled (dialOf d)) (y : Depth.parted) (k : Spanned) (i : Within N) (b : InBounds N) (p : Parted N parts)
    (more : ∀ Z : Plan, Z.Ok → Z.network = N → ∀ w, Has w .all Z.outer.tensors → Has w .ints Z.own → More w) : Seated (dialOf d) .ints (readInts · (dialOf d)) N parts More := by
  obtain ⟨Z, ok, rfl, q⟩ := plan_of k i b p
  refine ⟨Z.outer, Z.own, ok.owed (near_suited s).1 y, (listed_length ..).symm, fun w a h => ⟨⟨ok.thin y _ a h, fun f o => ⟨fun _ => ok.heated h (dialOf d) f, fun _ j l e => ?_⟩⟩, fun j l key m => ?_, ?_⟩⟩
  · have := layers_le; rw [o .super nofun nofun _ _ ((owner_low (by omega) _).trans (by decide +kernel))] at e; cases e
  · obtain rfl : key = "mask/dense" := by simpa using m
    refine (parts_is (dialOf d) w _).trans ?_; rw [(ok.dense h (l.trans_le ok.outer.depth.2)).1, Plan.live_leading (ok.few _).1, Plan.parts, if_pos (c := j < Z.depth) l]; exact q j l
  · obtain ⟨e, f, r⟩ := ok.read a h (dialOf d)
    refine ⟨⟨List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (f.flip.imp ?_)), congrArg Ends.fields e⟩, r, more Z ok rfl w a h⟩
    rintro _ _ ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl⟩, -⟩; rfl
theorem seated {d} (s : fulfilled (dialOf d)) (y : Depth.parted) (k : Spanned) (i : Within N) (b : InBounds N) (p : Parted N parts) : Seated (dialOf d) .ints (readInts · (dialOf d)) N parts :=
  seated_with s y k i b p fun _ _ _ _ _ _ => trivial
end KL.Eval.Transformer
