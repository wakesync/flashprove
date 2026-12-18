-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ends of a class are held to the common rules. -/
import Direct.ClassPieces
import Direct.ClassSwitches
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
local notation "up" m => StateT.lift (StateT.lift m)
variable [Setting] [Depth] (c : KL.Ints.Cells) (i : ℕ)
open KL.Menu (rooms broadPairs turnRooms turnRanges turning)
open KL.Llama (cA)
local notation "𝔽" => Direct.F
def Within (W : KL.Spec.World) (key : String) (n : ℕ) (least most : ℤ) : Prop := ∀ v < 2 ^ 18, ∀ j < n, least ≤ W ⟨.weight, 0, key⟩ [v, j] ∧ W ⟨.weight, 0, key⟩ [v, j] ≤ most
def EndsAt (W : KL.Spec.World) : Prop := let u := W ⟨.weight, 0, "head/unused"⟩; let _ := Depth.reach
  (∀ q ∈ rooms served, Roomy q W) ∧ Turning "" [cA] W ∧ Turning "wide/" broadPairs W ∧ Within W "embedding/lines" 8192 (-Menu.embedded) (2 ^ 22 + 32639) ∧
    Within W "head/lines" 24576 (-2 ^ 14) (2 ^ 14 - 1) ∧ (∀ v < 2 ^ 18, 0 ≤ u [v] ∧ u [v] ≤ 1) ∧ (u [0] : 𝔽) = 0
def CommonEnds (_ : KL.Ints.Cells) (w : Tensors) : Prop := EndsAt (ofWeights w)
/-- The format of a model, without that of its body. -/
def EndsFormat (S : KL.Ends.Model) : Tensors → Prop := { S with body := { S.body with Format _ := True } }.Format
theorem volumes : let C := boundedOf "d0" 16 :: channelTail; volume (bare C) = 8192 ∧ volume (bare (boundedOf "head_byte" 3 :: C)) = 24576 :=
  show volume (axis "d0" 16 :: channelTail) = _ ∧ volume (axis "head_byte" 3 :: axis "d0" 16 :: channelTail) = _ by decide +kernel
theorem every_holds {l W} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
theorem hold_parts {z l W} : Rules.Hold { zero := z, within := l } W ↔ (∀ a ∈ z, Nought a W) ∧ ∀ q ∈ l, Rules.Hold { within := [q] } W :=
  ⟨fun h => ⟨zeros_hold.1 fun e he => ⟨(h e he).1, nofun, nofun⟩, fun q m e he => ⟨nofun, nofun, List.forall_mem_singleton.2 ((h e he).3 q m)⟩⟩,
    fun h e he => ⟨(zeros_hold.2 h.1 e he).1, nofun, fun q m => (h.2 q m e he).3 q (.head _)⟩⟩
theorem hold_one {n ixs a b W} : Rules.Hold { within := [(n, ixs, a, b)] } W ↔ ∀ e, Ok e → a ≤ W n (vals e ixs) ∧ W n (vals e ixs) ≤ b :=
  forall₂_congr fun _ _ => ⟨(·.3 _ (.head _)), fun h => ⟨nofun, nofun, List.forall_mem_singleton.2 h⟩⟩
theorem all_one {A : Axes} {P : ℕ → Prop} (p : Proper A) : (∀ η, InRange η → P (index A η)) ↔ ∀ i < volume A, P i :=
  ⟨fun h i a => let ⟨η, r, _, e⟩ := exists_index p.1 .zero a; e ▸ h η r, fun h η r => h _ (index_lt r p.volume_pos)⟩
theorem all_both {A B : Axes} {P : ℕ → ℕ → Prop} (p : Proper (A ++ B)) : (∀ η, InRange η → P (index A η) (index B η)) ↔ ∀ i < volume A, ∀ j < volume B, P i j := by
  have v := Direct.volume_append ▸ p.volume_pos
  refine ⟨fun h i a j b => ?_, fun h η r => h _ (index_lt r (Nat.pos_of_mul_pos_right v)) _ (index_lt r (Nat.pos_of_mul_pos_left v))⟩
  obtain ⟨η, r, -, rfl⟩ := exists_index p.1.of_append_left .zero a; obtain ⟨ξ, s, e, rfl⟩ := exists_index p.1.of_append_right r b
  exact index_congr (fun a m => e a (List.disjoint_of_nodup_append p.1 m)) ▸ h ξ s
theorem Adds.flat [Outline] [Stating] {U α β γ N Q} {C : U → Prop} {m : GV α} {k : α → GV β} {l : β → GV γ} (h : Adds N (m >>= k >>= l) Q C) : Adds N (m >>= fun y => k y >>= l) Q C := h
theorem Weighs.ranged [Outline] [Stating] {N w name bits A n g least most} (h : Weighs N w name bits A n g) (big : ∀ v ∈ A, 1 < v.size ∨ v.masks = [])
    (e : weightRange name bits = (least, most)) (t : (-2 ^ 126 ≤ least ∧ least ≤ 0) ∧ 0 ≤ most ∧ most ≤ 2 ^ 126) :
    Says N (inRange.V w) fun W => ∀ η, InRange η → least ≤ W n (g.map (index · η)) ∧ W n (g.map (index · η)) ≤ most := by
  have s := h.bordered.2.1; rw [← h.name, ← h.bits] at e
  exact (Adds.inRange (φ := fun W η => W n (g.map (index · η))) (s ▸ h.bordered) h.fair (s ▸ big) h.other e ⟨t.1.2, t.2.1⟩ fun θ W o η r => by
    have := (h.val θ W o).2 η r; rw [e] at this; exact ⟨⟨this.1.1, fun d => by rw [this.1.2 (s ▸ d), Int.cast_zero]⟩, this.2⟩).congr
    fun θ W o => forall₂_congr fun η _ => among_small ((h.val θ W o).1 ..) t.1.1 t.2.2
variable {W : KL.Spec.World} (t : Told W.weights)
include t
theorem Told.numeral {key} (m : key ∈ modelNumbers) : Reads W ⟨.weight, 0, "model/" ++ key⟩ (.flat ("model/" ++ key) [1]) ∧ (Reading.flat ("model/" ++ key) [1]).Kept :=
  t.model (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))))
theorem Told.turns : ∀ q ∈ turns, ∀ part ∈ ["cos", "sin"], ∀ x ∈ [("words/" ++ q.1 ++ part, Reading.flat s!"model/{"ints"}/{q.1}{part}" (q.2 ++ [64])),
    ("wide/words/" ++ q.1 ++ part, .flat s!"model/{"wide"}/{q.1}{part}" (q.2 ++ [2, 2, 64]) (q.2 ≠ []))], Reads W ⟨.weight, 0, x.1⟩ x.2 ∧ x.2.Kept := fun _ a _ b _ m =>
  t.model (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, a, List.mem_flatMap.2 ⟨_, b, m⟩⟩)))
theorem width_eq (f : Filing) (e) : counted (boundedOf "d0" 16 :: channelTail) = KL.Menu.wide.entries.val W e ∧
    (KL.Menu.wide.entries.val W e : 𝔽) = (KL.Spec.Ex.sum KL.Menu.channel KL.Menu.wide.on).val W e := by
  have h := masking_model f t (.head _)
  have a : (KL.Menu.wide.entries.val W e : 𝔽) = ∑ j ∈ range 16, 512 * wordOf ("mask/" ++ "d0") j := by
    rw [← sum_congr rfl fun j m => congrArg (512 * ·) (h.raw j (mem_range.1 m))]
    simp [KL.Menu.Mask.entries, KL.Menu.Mask.raw, KL.Menu.Mask.coarse, KL.Menu.wide, mul_sum]
  rw [a]; constructor
  · rw [counted, List.map_cons, List.prod_cons, sum_congr (s₁ := range (boundedOf "d0" 16).size) rfl fun j m => h.bound.live (name := "d0") (mem_range.1 m), ← mul_sum, mul_comm]
    simp [channelTail, liveAt, axis, boundedOf]; norm_num
  simp only [Ex.val_sum, KL.Menu.Mask.on, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, Int.cast_sum, KL.Menu.wide, update_self]
  refine ((sum_congr rfl fun j m => h.star j (mem_range.1 m)).trans ?_).symm
  generalize 16 = n; induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ n, sum_congr (s₁ := range 512) rfl fun j m => by rw [show (n * 512 + j) / 512 = n by have := mem_range.1 m; omega]]; simp
omit t
variable [Fact Sane] [M : Outline] [Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {c i H weight} (r : Ready H weight c) {θ} (k : knows H [] θ W)
  (lt : i < KL.Menu.layers) {a : Tensor.V}
include r
theorem says_tables : let _ := Depth.reach
    Says (knows H []) (angles.V "ints" [] coordinate allSpans) (Turning "" [cA]) ∧ Says (knows H []) (angles.V "wide" [Broad.angles] pairs allSpans) (Turning "wide/" broadPairs) := by
  have reads q a := And.intro (fun p b θ W (k : knows H [] θ W) => (k.2.1.turns q a p b _ (.head _)).1) fun p b θ W (k : knows H [] θ W) => (k.2.1.turns q a p b _ (.tail _ (.head _))).1
  have e : allSpans = axis (if Depth.reach.long then "all_spans" else "span") longest := by
    obtain ⟨-, ⟨terms, slots, spans, rfl, u⟩, rfl, -⟩ := r; have := u.spans
    show (if Depth.reach.long then axis _ longest else axis _ spans) = _
    unfold longest; generalize Depth.reach = R at *; obtain ⟨_ | _⟩ := R; exacts [congrArg (axis _) (this rfl), rfl]
  rw [e]; clear e; simp only [turns, longest, List.forall_mem_cons (p := fun _ : _ × _ => _), String.reduceAppend] at reads ⊢; generalize Depth.reach = R at reads ⊢
  let D (s : Axis) : Dict := [(KL.Spec.pos, [Model.pos]), (KL.Menu.anySpan, [s]), (KL.Menu.placeBefore, [axis "pos_but_one" 31]),
    (KL.Menu.spanBefore, [axis (s.name ++ "_but_one") (s.size - 1)]), (KL.Broad.angles, [Broad.angles]), (KL.Wide.yA, [axis "head2" 2]), (cA, coordinate)]
  have s1 s : Spells (D s) (KL.Nemotron.each [cA]) [coordinate] := .one (by simp [D]) .nil
  have s2 s : Spells (D s) (KL.Nemotron.each broadPairs) [[Broad.angles], [axis "head2" 2], coordinate] := .one (by simp [D]) (.one (by simp [D]) (s1 s))
  have s3 s {l g} (h : Spells (D s) l g) : Spells (D s) (.on [KL.Spec.pos] :: l) ([Model.pos] :: g) ∧ Spells (D s) (.on [KL.Menu.anySpan] :: l) ([s] :: g) ∧
    Spells (D s) (.on [KL.Menu.anySpan, KL.Spec.pos] :: l) ([s, Model.pos] :: g) := ⟨.one (by simp [D]) h, .one (by simp [D]) h, .two (A := [_]) (by simp [D]) (by simp [D]) h⟩
  obtain ⟨a, b, c, d, -⟩ := reads
  obtain ⟨_ | _⟩ := R <;> constructor <;> refine says_angles (R := ⟨_⟩) (D := D _) ⟨by decide, by decide +kernel, by unfold Bare; decide +kernel, by decide +kernel⟩ (by decide)
    (List.subset_append_left _ [_, _, _]) ?_ <;> simp only [List.forall_mem_cons (p := fun _ : _ × _ => _), String.reduceAppend]
  map_tacs [let t := s1; let t := s2; let t := s1; let t := s2]
  map_tacs [(replace a := a.1; replace b := b.1; replace c := c.1; replace d := d.1); (replace a := a.2; replace b := b.2; replace c := c.2; replace d := d.2);
    (replace a := a.1; replace b := b.1; replace c := c.1; replace d := d.1); (replace a := a.2; replace b := b.2; replace c := c.2; replace d := d.2)]
  all_goals refine ⟨fun p m => makes_plain (b p m) ?_ ?_ ?_ (s3 _ (t _)).1, fun p m => makes_plain (d p m) ?_ ?_ ?_ (t _), fun p m => makes_plain (c p m) ?_ ?_ ?_ (s3 _ (t _)).2.1,
    fun p m => makes_plain (a p m) ?_ ?_ ?_ (s3 _ (t _)).2.2, by simp⟩
  all_goals revert p; (try unfold Bare); decide +kernel
theorem Ready.lines : (Proper (ownedLines ++ bare channels) ∧ Proper (embeddingLines ++ bare (boundedOf "head_byte" 3 :: channels))) ∧ (volume ownedLines = 2 ^ 18 ∧
    volume embeddingLines = 2 ^ 18) ∧ channels = boundedOf "d0" 16 :: channelTail ∧ KL.Menu.tokens = 2 ^ 18 := by
  obtain ⟨-, ⟨terms, slots, spans, rfl, u⟩, -⟩ := r
  let L := cutLines (2 ^ 18) 8 11; let O : Axes := { name := "v_owner", size := 8, isCard := true } :: L.tail; let C := axis "d0" 16 :: channelTail
  exact ⟨show Proper (O ++ C) ∧ Proper (L ++ axis "head_byte" 3 :: C) by unfold Proper Bare; decide +kernel, show volume O = _ ∧ volume L = _ by decide +kernel,
    rfl, by rw [KL.Menu.tokens, u.made.2.2]; rfl⟩
theorem states_ends : States H (ends.V weight) fun w => CommonEnds c w ∧ IntsTurn w ∧ IntsNorm w ∧ (Depth.far → Warm w) ∧ SuperStart w ∧ (Depth.far = false → WideStart w) := by
  refine Adds.pull (C' := fun W : KL.Spec.World => let w := W.weights; EndsAt W ∧ IntsTurn w ∧ IntsNorm w ∧ (Depth.far → Warm w) ∧ SuperStart w ∧ (Depth.far = false → WideStart w)) ?_
    (fun W U => U = ofWeights W.weights) (fun _ _ _ k e => e ▸ k.plain) (fun _ _ _ => ⟨_, rfl, id⟩) fun _ _ _ c => ⟨_, rfl, c⟩
  obtain ⟨⟨p1, p2⟩, ⟨v1, v2⟩, wide, all⟩ := r.lines; have f := r.filing
  have ends := r.ends; simp only [List.forall_mem_cons, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil] at ends; obtain ⟨emb, head, unused, -⟩ := ends
  set I := boundedOf "head_byte" 3 :: channels
  have u1 := (List.forall_mem_append.1 p1.2.1.unmasked).1; have u2 := (List.forall_mem_append.1 p2.2.1.unmasked).1; rw [Unmasked.bare u1] at emb; rw [Unmasked.bare u2] at head unused
  have big : ∀ v ∈ I, 1 < v.size ∨ v.masks = [] := by simp [I, wide, channelTail, boundedOf, axis]
  let D : Dict := [(KL.Menu.line, embeddingLines), (KL.Menu.inputs, bare I)]
  have V : D.Valid := ⟨by simp [D, KL.Menu.line, KL.Menu.inputs], by simpa [D, Dict.axes] using p2.1, by simpa [D, Dict.axes] using p2.2.1, by simp [D, v2, all, I, wide, volumes, -volume_bare, -bare_bounded]⟩
  have m1 : (_, _) ∈ D := .head _; have m2 : (_, _) ∈ D := .tail _ (.head _)
  have num {key} (m : key ∈ modelNumbers) (le : bitsOf (backwards ("model/" ++ key)) ≤ 48) : Makes (fitted.V ("model/" ++ key) []) fun a => Lone a (numberOf ("model/" ++ key)) ∧
    Seen (knows H []) D a fun W => (KL.Menu.word 0 ("model/" ++ key)).val W := makes_number.mono fun _ h => ⟨h, .lone h fun _ _ k e _ => (k.2.1.numeral m).1.one le e⟩
  have lit {x} (m : x ∈ ["ints", "super", "wide"]) : Makes (isOn.V (start x).switch) (Seen (knows H []) D · fun W _ => W ⟨.weight, 0, "mask/" ++ x ++ "/family"⟩ [0]) :=
    makes_isOn.mono fun _ h => .lone h fun _ _ k _ _ => by simpa [start, toString, String.append_assoc] using (switching_start f k.2.1 x m).1
  have free : Seen (knows H []) D (weight "head/unused") fun W e => W ⟨.weight, 0, "head/unused"⟩ [e KL.Menu.line] :=
    ⟨⟨unused.fair, fun v m k => Unmasked.bounds u2 (unused.bordered.bears.1 k)⟩, fun θ W k η e m => by simpa [m.get m1] using ((unused.val θ W k).2 η m.range).1.1⟩
  have squares : Seen (knows H []) D (Tensor.summed.V (weight "head/lines" * weight "head/lines") I) fun W => let l := KL.Menu.lines "head/lines" [KL.Menu.inputs]
      (KL.Spec.Ex.sum KL.Menu.inputs (l * l)).val W := by
    have q := Seen.proper V m2; have two θ := (Val.self (θ := θ) head.fair).mul' (.self head.fair) (.inr (.inr ⟨le_rfl, le_rfl⟩))
    have be v m (k : (weight "head/lines" * weight "head/lines" : Tensor.V).Bears v m) := head.bordered.bears.1 ((bears_mul head.fair head.fair k).elim id id)
    rw [summed_bare]
    refine ⟨⟨((two 0).summed q.1 q.2.1).1, fun v m k => ?_⟩, fun θ W k η e m => (((two θ).summed' q.1 q.2.1 fun ξ s v _ _ x y z => ?_).2 η m.range).trans
      (Seen.along V m2 m fun ξ e s => ?_)⟩
    · obtain ⟨k, o⟩ := (bears_summed q.2.1).1 k; obtain ⟨w, a, rfl, b⟩ := be v m k
      exact (List.mem_append.1 a).elim (fun a => by simp [u2 w a] at b) fun a => o (mem_bare a)
    · have := ((head.val θ W k).2 ξ s).1; rw [this.1, this.2 fun l => z (alive_iff.1 l _ _ (be _ _ y.1)), Int.cast_zero, mul_zero]
    · simp [((head.val θ W k).2 ξ s.range).1.1, KL.Menu.lines, s.get m1, s.get m2]
  have factor : Seen (knows H []) D (if Depth.far then 0 else 4096) fun _ _ => if Depth.far then (0 : ℕ) else (4096 : ℕ) := by split <;> exact .ofNat
  have unless' {k : Unit → GV Unit} {C a} (h : Lone a (numberOf "model/wide")) (g : Says (knows H []) (k ()) C) :
      Says (knows H []) (if Depth.far then k () else wideEnds.V a >>= k) fun W => (Depth.far = false → WideStart W.weights) ∧ C W := by
    split; exacts [g.congr (by simp [*]), .congr (.next (states_wideStart r (by simp_all) h) g) (by simp [*])]
  have sized : Sized channels := wide ▸ ⟨List.forall_mem_cons.2 ⟨(f.model _ (.head _)).sized.1 _ (.head _), Unmasked.fitted (by unfold Unmasked; decide)⟩, by simp [channelTail, axis, boundedOf]⟩
  rw [ends.V]
  refine .made (makes_entries sized) fun _ w => .made (num (key := "wide") (by simp [modelNumbers]) (by decide +kernel)) fun _ ⟨a, _⟩ =>
    .made (num (key := "half_root") (by simp [modelNumbers]) (by decide +kernel)) fun _ ⟨_, _⟩ => .made makes_number fun _ b =>
    .made (num (key := "head_cap") (by simp [modelNumbers]) (by decide +kernel)) fun _ ⟨_, _⟩ => .made (num (key := "gain") (by simp [modelNumbers]) (by decide +kernel)) fun _ ⟨_, _⟩ => ?_
  have : Seen (knows H []) D _ fun W => KL.Menu.wide.entries.val W := .lone w fun _ _ k e _ => wide ▸ (width_eq k.2.1 f e).1
  refine .congr (.next (Seen.spelled V (by seen_plain)) <| .next (Seen.spelled V (by seen_plain)) <| Adds.flat <| .next (states_intsTurn r b) <| .next (says_tables r).1 <| .next (says_tables r).2 <|
    .next (states_intsNorm r a) <| .when (states_warmth r) <| .next (states_superStart r w) <|
    .next (emb.ranged (List.forall_mem_append.2 ⟨fun v m => .inr (u1 v m), fun v m => big v (.tail _ m)⟩) (least := -Menu.embedded) (most := 2 ^ 22 + 32639) (by decide +kernel) (by decide)) <|
    .next (head.ranged (List.forall_mem_append.2 ⟨fun v m => .inr (u2 v m), big⟩) (least := -2 ^ 14) (most := 2 ^ 14 - 1) (by decide +kernel) (by decide)) <|
    .next (unused.ranged (fun v m => .inr (u2 v m)) (least := 0) (most := 1) (by decide +kernel) (by decide)) <|
    .next ((free.fix V (v := KL.Menu.line) (by rw [unused.bordered.1.1, Unmasked.bare u2]; exact m1) (Nat.zero_le _)).zero V).2 <| .is makes_headInputs <|
    .next (Seen.spelled V (by seen_plain)) <| unless' a <| .made (lit (by simp)) fun _ _ => .made (lit (by simp)) fun _ _ => .made (lit (by simp)) fun _ _ =>
    Seen.spelled V (by seen_plain)) fun _ W k => ?_
  simp only [List.map_cons, List.map_nil]
  rw [all_both (P := fun v j => _ ≤ W _ [v, j] ∧ W _ [v, j] ≤ _) p1, all_both (P := fun v j => _ ≤ W _ [v, j] ∧ W _ [v, j] ≤ _) p2,
    all_one (P := fun v => _ ≤ W _ [v] ∧ W _ [v] ≤ _) (Seen.proper V m1), v1, v2, show volume (bare channels) = 8192 from wide ▸ volumes.1, show volume (bare I) = 24576 from V.size _ m2]
  simp only [EndsAt, Within, rooms, List.forall_mem_cons, update_self, all_ok]
  have e {p q r s p' q' r' s' a b c d e f g h i j k n : Prop} (P : p ↔ p') (Q : q ↔ q') (R : r ↔ r') (S : s ↔ s') (N : n) :
    p ∧ q ∧ a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ r ∧ k ∧ s ↔ ((p' ∧ q' ∧ r' ∧ s' ∧ n) ∧ b ∧ c ∧ g ∧ h ∧ i ∧ j) ∧ a ∧ d ∧ e ∧ f ∧ k := by
    clear * - P Q R S N; tauto
  refine e ?_ ?_ ?_ ?_ (by simp) <;> refine forall₂_congr fun e _ => (congrArg₂ Spelled (by same_terms) ?_).to_iff
  on_goal 4 => have := (width_eq k.2.1 f e).2; cases far : Depth.far
  all_goals simp [KL.Ints.atMost, served, usual, lean, KL.Menu.byFamily, KL.Menu.Family.switch, KL.Menu.Family.key, KL.Menu.word, KL.Menu.logit, outerLength, -Ex.val_sum, -sub_right_inj, *]
  all_goals ring
end Readable.Menu.Said
