-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsSaysMenu.lean: card 13 for a class. The weights hold a program at the model's own sizes, which the class's statement admits. -/
import KL.SaysBroad
import KL.SaysReachLaw
import KL.SaysReachSuper
set_option compiler.extract_closed false
namespace KL.Says.Menu
open KL.Klv KL.Bridge KL.Ends
open KL.Menu (Depth depth families model layers capped tokens tokens_le)
open StatementLanguage hiding Model Meaning Term
open Spec (Tensors)
attribute [-instance] KL.Menu.Depth.plain
attribute [local instance] Depth.reach
open KL.Ints in
/-- The router's curves: the share on the experts' input, and the marks of ranks. -/
def Broad.Routes : Prop := IsSigmoid 11 (sigmoid.value share) ∧ IsSigmoid 11 ((sigmoid.finer 8).value (share.finer 8)) ∧ IsExp fun x => (exp.finer 18).value (coarse.finer 18) x * (exp.finer 18).value (KL.Ints.fine.finer 18) x
open KL.Ints in
def Broad.routerOk (_ : Unit) : Bool := sigmoidOk sigmoid share 11 && sigmoidOk (sigmoid.finer 8) (share.finer 8) 11 && curveOk (exp.finer 18) (coarse.finer 18) (KL.Ints.fine.finer 18)
theorem Broad.routes (h : routerOk ()) : Routes := have k := Bool.and_eq_true_iff.1 h; have l := Bool.and_eq_true_iff.1 k.1; ⟨sigmoid_of l.1, sigmoid_of l.2, curve_of k.2⟩
open KL.Ints in
def uncut [Spec.Reach] : KL.Ten.Soft := { (default : KL.Ten.Soft) with exp, coarse, fine := KL.Ints.fine, cells := none }
inductive Numbers | ints (N : Ints.Numbers) | hybrid (N : Hybrid.Numbers) | broad (N : Broad.Numbers) | chunks (N : Chunks.Numbers) | distant (N : Hybrid.Numbers)
def meaning (a : Architecture) : Numbers → Meant | .ints N => Sized.rules.meaning a N | .hybrid N => Mixed.rules.meaning a N | .broad N => Broad.rules.meaning a N | .chunks N => Chunks.rules.meaning a N | .distant N => Distant.rules.meaning a N
def supports : Numbers → Architecture → Bool | .ints _ => Sized.rules.supports | .hybrid _ => Mixed.rules.supports | .broad _ => Broad.rules.supports | .chunks _ => Chunks.rules.supports | .distant _ => Distant.rules.supports
/-- Marks of tokens and of layers with experts are bits; chunks also asks Chunks.Floored. -/
def Numbers.Lawful (a : Architecture) (_ : ℕ) : Numbers → Prop
  | ints N => N.Lawful a | hybrid N | distant N => N.Lawful a | chunks N => N.Lawful a ∧ Chunks.Floored a
  | broad N => N.Lawful a ∧ ∀ i < a.layers.length, let x := KL.Broad.lit (N.weights (i + 1)) "experts"; x = 0 ∨ x = 1
/-- Curves lie near the real functions; no key asks it. A cap is the gain times the curve's top, in nats of 2^(low + 10). Past 1,024 rows the attention of ints and wide is full as for ten bits (Ints.Full.keeps), and Super's as Hybrid.keeps says. Past a chunk, segments are joined (Joined.IsJoined, Reached.IsJoined). In the class far Mamba's decays and weights go further down (Distant.Lowered). -/
def Numbers.Near (a : Architecture) (rows : ℕ) : Numbers → Prop
  | ints N => N.Lawful a ∧ (Says.Numbers.ints N).Near a rows | hybrid N => (N.Lawful a ∧ Hybrid.Follows) ∧ (1024 < rows → IsExpToTheTail Super.Attention.falling) | broad N => N.Lawful a ∧ ((IsExp KL.Ints.power ∧ (1024 < rows → ∀ i < a.layers.length, Ints.Full (Broad.weighing N i) (2 * ((Broad.sizes a N i).p + 1)) rows)) ∧ Broad.Routes) ∧ ∀ i < a.layers.length, let x := KL.Broad.lit (N.weights (i + 1)) "experts"; x = 0 ∨ x = 1
  | chunks N => (N.Lawful a ∧ Chunks.Floored a) ∧ ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ q ∈ b.parts.zipIdx, Chunks.Follows N a i q.2 (Ints.rules.enter a N.toNumbers ⟨i, 1⟩ b) q.1.operation
  | distant N => ((N.Lawful a ∧ Hybrid.Follows) ∧ Distant.Lowered) ∧ IsExpToTheTail Super.Attention.falling ∧ Distant.Full rows
def Numbers.fine : Numbers → Numbers × ℕ × ℕ | ints N => (ints { N with low := 0 }, N.low, N.drop) | hybrid N => (hybrid { N with low := 0 }, N.low, N.drop) | broad N => (broad { N with low := 0 }, N.low, N.drop) | chunks N => (chunks { N with low := 0 }, N.low, N.drop) | distant N => (distant { N with low := 0 }, N.low, N.drop)
def Scores (a : Architecture) (N : Numbers) (d : ScoredRule) : Request → Prop := Scored d (meaning a N)
/-- The weights as a family has them. -/
def view [Depth] (K : KL.Menu.Parts) (w : Tensors) : Tensors := if Depth.parted then K.seen w else w
def heldNear [Depth] (D : KL.Llama.Dial) (M : Model) (w : Tensors) : Architecture × Numbers :=
  if Depth.ints ∧ KL.Sized.family.on 0 w "family" = 1 then let v := view (KL.Menu.intsParts D) w; (Sized.program M w v, .ints (Sized.numbers M w v))
  else if Depth.super ∧ Super.Hybrid.family.on 0 w "family" = 1 then let v := view KL.Menu.superParts (view KL.Menu.pickParts w); (Mixed.program M w v, .hybrid (Mixed.numbers M w v))
  else let v := KL.Menu.broadParts.seen w; (Broad.program M w v, .broad (Broad.numbers M w v))
def heldFar [Depth] (c : KL.Ints.Cells) (M : Model) (w : Tensors) : Architecture × Numbers :=
  if Depth.ints ∧ (@KL.Sized.family _ ⟨some c⟩ _).on 0 w "family" = 1 then let v := (KL.Reach.intsParts c).seen w; (Chunks.program M w v, .chunks (Chunks.numbers c M w v))
  else let v := KL.Reach.superParts.seen (KL.Reach.pickParts.seen w); (Distant.program M w v, .distant (Distant.numbers M w v))
/-- **The program and its numbers**, by the switches and masks among the weights. -/
def held [Depth] (D : KL.Llama.Dial) (M : Model) (w : Tensors) : Architecture × Numbers := (if Depth.far then D.cells else none).elim (heldNear D M w) (heldFar · M w)
theorem held_near [Depth] {D M w} (near : Depth.far = false) : held D M w = heldNear D M w := by simp only [held, near]; rfl
theorem context_le [P : Depth] : context ≤ P.rows := by unfold context KL.Menu.Depth.rows; split; exacts [le_rfl, min_le_left ..]
def third [Depth] : List Text := if Depth.broad then [Broad.pattern tokens] else []
def union : List Text → Text | [x] => x | l => .oneOf l
theorem union_admits {l values p t} (m : p ∈ l) (h : p.admits values t) : (union l).admits values t := by
  unfold union; split; exacts [List.mem_singleton.1 m ▸ h, (Term.admits_oneOf ..).trans (List.any_eq_true.2 ⟨p, m, h⟩)]
variable (T : Papers) (L : Setup) (D : KL.Llama.Dial)
abbrev whole [Depth] : Model := (KL.Menu.lined D oneSlot).at (unshared T L) T.terms.toManner
def bare : List UInt8 := T.model.frame
/-- With the frame and the patterns of the class itself. -/
def hosted [Depth] (S : Statement) : Statement := { S with frame := rooms.map fun x => ⟨x.1, 1, x.2⟩, architecture := union (owned tokens ++ third) }
def stated (text : String := "") : Statement := letI : Depth := match L.lineup with | .menu P _ => P | _ => ⟨.plain⟩
  hosted { Says.stated T L "" with format := (Says.stated T L text).format, clientLearns := learnt T L ++ toldIn text }
/-- Classes with at most 24 picks must hold their tables of positions. -/
def fits [Depth] : Bool := let q := T.terms; let M := whole T L D; let R := rows T L
  (M.ranked ∧ q.marked ∧ q.question ≠ 0 ∧ ((rule q R).maximumLength + q.added = q.upTo R ∧ q.upTo R ≤ context) ∧ ¬q.clamps ∧ M.differs = 0) ∧ (rule M.toTerms (min M.rows (32 * M.toBatch.longest)) = rule q R ∧ M.vocabulary ≤ M.lines ∧ (guards M).names.Nodup) ∧
    KL.Menu.fulfilled D ∧ ((¬Depth.plus ∧ q.upTo R ≤ Depth.context) ∧ (Depth.picks.2 ≤ 24 → Depth.ints ∨ Depth.broad → 1024 ≤ Depth.least)) ∧
    (Depth.far → KL.Menu.ok (families D))
/-- The tests of curves. They run outside klv (kld near). -/
def nearOk [Depth] : Bool := (Depth.broad → Broad.routerOk ()) ∧ superOk () ∧ (walkOk () ∧ shorterOk ()) ∧ (powerOk () ∧ (Spec.Reach.long → (tailOk uncut ∧ D.cells.all (tailOk <| KL.Llama.soft · 0)) ∧ fallingTail ())) ∧ D.cells.all (expOk <| KL.Llama.soft · 0) ∧ sigmoidOk KL.Ints.sigmoid KL.Ints.share 11 ∧
    (Depth.far → D.cells.all Chunks.joinOk ∧ Distant.joinOk ())
def Short (r : Request) : Prop := 0 < r.length ∧ r.length + T.terms.question ≤ T.terms.upTo (rows T L)
def suits : Bool := match L.lineup with | .menu P D => @fits T L D P | _ => false
/-- **The check** of a batch's text. -/
def states (text : String) : Bool := let S := stated T L text
  (text = printed S ∧ Keyed T S ∧ Names (bare T) (modelPart S) ∧ tied T L) && suits T L
/-- **The weights hold a program that the statement admits**, with lawful numbers and room for all requests. The probe reads the program's own layers, and g ↦ G g are the safeguard's numbers. -/
def Holds (w : List ℕ → ZMod HashCore.F128.p128) (Q : (Request → Prop) → Meant → Safeguards → (Tensors → SafeguardNumbers (ℕ → ℤ) ℚ) → Prop) : Prop := let S := stated T L
  ∃ (P : Depth) (D : _), L.lineup = .menu P D ∧ let (a, N) := held D (whole T L D) (L.at .weight w w); let E := short (whole T L D) a.layers.length; ∃ d, S.decoding = .scored d ∧ S.format.kind = .integers ∧
    (hosted S).Admits (supports N) ⟨a, guards E, none⟩ ∧ (N.Lawful a (d.maximumLength + E.added) ∧ Barred (meaning a N) (d.maximumLength + E.added)) ∧ d.maximumLength + E.added ≤ a.context ∧ Q (Scores a N d) (meaning a N) (guards E) (guardNumbers E <| joined a.layers.length ·)

variable {T L D} {text : String}
theorem taps [Depth] {M : Model} {values} {a : Architecture} (apart : (guards M).names.Nodup) : let G := guards (short M a.layers.length); (guarded M).admits values G.toTerm ∧ Rule.AllHold (G.rules a) := by
  have at' (i) : tap a.layers.length i = .output ∧ a.layers.length ≤ i ∨ tap a.layers.length i = .layer i ∧ i < a.layers.length := by unfold tap; split <;> simp [*]; omega
  have same (b) : detector (short M a.layers.length) b = if b < M.many then ((detector M b).1, .probe { probeOf M b with reads := (List.range (a.layers.length + 1)).map (tap a.layers.length) }) else detector M b := by
    unfold detector; by_cases z : b < M.many; exacts [by simp only [show (short M _).many = M.many from rfl, Model.polls, z, true_or, if_true]; rfl, by simp only [show (short M _).many = M.many from rfl, z, if_false]; rfl]
  simp only [guards, Safeguards.names, List.map_map, funext same, show (short M _).flags = M.flags from rfl, show (short M _).question = M.question from rfl] at apart ⊢; constructor
  · simp [guarded, guards, Term.listOf_eq, Term.admitsList_iff, questionTokens]; intro b _; split; swap; · simpa using detector_admits ‹_›
    simp [anywhere, Detector.toTerm, Term.listOf_eq]; intro i _; rcases at' i with h | h <;> simp [h.1]
  · simp [Safeguards.rules, Safeguards.names]; refine ⟨by convert apart using 2; funext b; dsimp only [Function.comp]; split <;> rfl, fun b _ => ?_⟩; split; swap; · exact detector_rules ‹_›
    simp [Detector.rules]
    exact ⟨fun i _ => by rcases at' i with h | h <;> simp [h, StatementLanguage.Tap.fits], .map_on (fun i x j y e => by
      have := List.mem_range.1 x; have := List.mem_range.1 y; rcases at' i with h | h <;> rcases at' j with k | k <;> rw [h.1, k.1] at e <;> first | omega | cases e; rfl | cases e) List.nodup_range⟩
theorem barred [P : Depth] (s : KL.Menu.fulfilled D) {w m G} (F : (whole T L D).Format w) (A : Means (whole T L D) w m G) (ans : ∀ v, m.answerable v ↔ v < tokens ∧ w 0 "head/unused" [v] = 0) (n : m.vocabulary = tokens) {R} (few : R ≤ context) : Barred m R := by
  have e : (whole T L D).lines = tokens := rfl
  have some := tokens_le.1
  refine ⟨fun _ => (ans 0).2 ⟨by omega, (F.2 0 (by omega)).1.2.1 rfl (.inl rfl)⟩, fun l hl y hy no v yes => ?_⟩
  rw [ans] at no yes; rw [A.logit, A.logit]; norm_cast
  have g := ((F.2 0 (by omega)).2.2 0 (Nat.succ_pos _)).2.2
  have p (v) (hv : v < tokens) : |(whole T L D).gain w * (whole T L D).bend w ((whole T L D).rawSum w l v)| ≤ if w 0 "head/unused" [v] = 1 then 0 else (KL.Menu.logit : ℤ) := by
    have k := KL.Menu.lined_reaches s rfl w ((whole T L D).embed w l) (l.length - 1) v F.1 ⟨fun t c => ?_, fun _ => ⟨_, rfl⟩⟩ (show l.length - 1 < 1024 ∨ Depth.far = true ∧ (true = true → l.length - 1 < 2 ^ 17) ∨ true = false ∨ Spec.Reach.long = true ∧ l.length - 1 < 2 ^ 13 by
      unfold context at few; split at few; · exact .inr (.inl ⟨‹_›, fun _ => by omega⟩)
      replace few : R ≤ 32 * Spec.Reach.spans := few.trans (min_le_left ..)
      rcases Spec.Reach.is with ⟨-, p, -⟩ | ⟨q, p, -⟩ <;> rw [p] at few; exacts [.inl (by omega), .inr (.inr (.inr ⟨q, by omega⟩))]) hv
    · change if Depth.plus then |(whole T L D).gain w * ((1 - (whole T L D).cap w) * (whole T L D).rawSum w l v)| ≤ (if true ∧ _ then _ else _) ∧ |(whole T L D).cap w * (whole T L D).rawSum w l v| ≤ (if true ∧ _ then _ else _) ∧ _
        else |(whole T L D).gain w * (whole T L D).rawSum w l v| ≤ if true ∧ _ then _ else _ at k
      rw [Model.bend, show (whole T L D).bent = Depth.plus from rfl]; generalize Model.rawSum .. = x, Model.gain .. = a, Model.cap .. = c at *
      split_ifs at k ⊢ <;> obtain rfl | rfl : c = 0 ∨ c = 1 := (by omega) <;> simp_all [Bent.value_zero, -abs_mul]
      exact (Spec.abs_mul_le (abs_le.2 ⟨by omega, g.2⟩) (Bent.value_le x)).trans (by decide)
    unfold Model.embed Model.looked; split_ifs with k; swap; · simp
    have : -(KL.Menu.most : ℤ) ≤ _ ∧ _ ≤ (2 ^ 22 + 127 * 257 : ℤ) := (F.2 _ k.1).2.1 c k.2
    show _ ≤ (KL.Menu.most : ℤ); rw [abs_le]; unfold KL.Menu.most at *; omega
  have u := (F.2 y (by omega)).1.1 rfl; have z : w 0 "head/unused" [y] = 1 := by have : _ ≠ _ := fun z => no ⟨n ▸ hy, z⟩; omega
  have p1 := p v yes.1; have p2 := p y (n ▸ hy); rw [yes.2, if_neg zero_ne_one, KL.Menu.logit, abs_le] at p1; rw [if_pos z, abs_le] at p2
  simp only [Model.logits, Model.headSum, show ∀ v, (whole T L D).loss w v = 2 ^ 31 * w 0 "head/unused" [v] from fun _ => if_neg (lt_irrefl tokens), show (whole T L D).low = 11 from rfl, z, yes.2]; omega
attribute [local irreducible] KL.Menu.Mask.live in
open KL.Menu Super.Hybrid in
theorem which [P : Depth] {B w G} (c : checked D B) (C : Chosen (families D) w G) (f : G.Format w) : let on (F : Family) := F.on 0 w "family"; let u := view (intsParts D) w; let v := view superParts (view pickParts w)
    (Depth.ints ∧ on KL.Sized.family = 1) ∧ (G.name = "ints" ∧ Sees G w KL.Sized.family u) ∧ KL.Sized.family.Format u ∧ (Depth.parted → KL.Sized.groupMask.live u ≤ 63 + 1) ∨ ¬(Depth.ints ∧ on KL.Sized.family = 1) ∧
    ((Depth.super ∧ on family = 1) ∧ (G.name = "super" ∧ Sees G w family v) ∧ family.Format v ∧ (Depth.parted → (shapeOf v).group ≤ 7 ∧ (shapeOf v).neuron ≤ 8191 ∧ (shapeOf v).shared ≤ 8191) ∨
      ¬(Depth.super ∧ on family = 1) ∧ Depth.broad ∧ G = broad) := by
  have k := (of_decide_eq_true c).2.2.2.2.2.2.2.1; have up := C.deep.2 0 (Nat.zero_le _)
  have mem := C.mem; have s0 := sees C
  have s1 {K F m a} (c : parted K F B) (e : G = F.inParts K m a) : Sees G w F (K.seen w) := by subst e; exact seen c C
  have off (H : Family) (m) (n : H.name ≠ G.name) : H.on 0 w "family" = 0 := (C.others H m).resolve_left fun e => n (e ▸ rfl)
  have lt {j t} (h) : min (((masks 0).getD j KL.Menu.wide).live (superParts.seen (pickParts.seen w)) - 1) ((masks 0).getD j KL.Menu.wide).axis.top ≤ t := (min_le_left ..).trans (Nat.sub_le_of_le_add (live_seen h))
  have lean := And.intro (lt (j := 1) ⟨rfl, fun h => absurd (show _ = "*" from (of_decide_eq_true h).2) (by decide)⟩) (And.intro ((lt (j := 7) ⟨rfl, fun h => absurd (show _ = "*" from (of_decide_eq_true h).2) (by decide)⟩).trans (Nat.sub_le_sub_right (Nat.div_mul_le_self 8192 _) 1)) (lt (j := 8) ⟨rfl, fun h => absurd (show _ = "*" from (of_decide_eq_true h).2) (by decide)⟩))
  have s2 {K F m a u} (c : parted K F B) (S : Sees G w (F.inParts K m a) u) : Sees G w F (K.seen u) :=
    ⟨tidy_seen c S.tidy, deep_seen c S.deep, (width_seen c).trans S.wide, S.x, S.code, S.now, S.later, S.input.trans (by unfold Family.input; rw [alive_seen c]; simp only [Family.inParts, Option.isSome_map])⟩
  have few := live_seen (K := intsParts D) (m := KL.Sized.groupMask) (w := w) ⟨rfl, show ¬(decide (_ ∧ "mask/routed0*" = "mask/dense*") = true) by simp⟩
  have a {x : String} (n : "ints" ≠ x) (e : G.name = x) : ¬(Depth.ints ∧ KL.Sized.family.on 0 w "family" = 1) := fun ⟨u, y⟩ => zero_ne_one <| Eq.trans (Eq.symm <| by
    by_cases p : Depth.parted; exacts [(off (KL.Menu.ints D) ((mem_near (checked.near c)).2 (.inl ⟨p, .inl ⟨u, rfl⟩⟩)) fun z => n ((show "ints" = _ from z).trans e) :), off KL.Sized.family ((mem_near (checked.near c)).2 (.inr ⟨p, .inl rfl⟩)) fun z => n ((show "ints" = _ from z).trans e)]) y
  have b {x : String} (n : "super" ≠ x) (e : G.name = x) : ¬(Depth.super ∧ family.on 0 w "family" = 1) := fun ⟨u, y⟩ => zero_ne_one <| Eq.trans (Eq.symm <| by
    by_cases p : Depth.parted; exacts [(off super ((mem_near (checked.near c)).2 (.inl ⟨p, .inr (.inl ⟨u, rfl⟩)⟩)) (e ▸ n) :), off family ((mem_near (checked.near c)).2 (.inr ⟨p, .inr rfl⟩)) (e ▸ n)]) y
  have a' := a (x := "super") (by decide)
  have both (p : ¬Depth.parted) : Depth.ints ∧ Depth.super := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl p
  have yes (p : Depth.parted) : view = KL.Menu.Parts.seen := funext₂ fun _ _ => if_pos p
  have not (p : ¬Depth.parted) : view = fun _ x => x := funext₂ fun _ _ => if_neg p
  obtain ⟨p, ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩⟩ | ⟨p, rfl | rfl⟩ := (mem_near (checked.near c)).1 mem <;> first | rw [yes p] | rw [not p]
  exacts [.inl ⟨⟨u, up⟩, ⟨rfl, s1 (k p).1 rfl⟩, f, fun _ => few⟩, .inr ⟨a' rfl, .inl ⟨⟨u, up⟩, ⟨rfl, s2 (k p).2.1 (s1 (k p).2.2 rfl)⟩, f, fun _ => lean⟩⟩,
    .inr ⟨a (x := "wide") (by decide) rfl, .inr ⟨b (x := "wide") (by decide) rfl, u, rfl⟩⟩, .inl ⟨⟨(both p).1, up⟩, ⟨rfl, s0⟩, f, (absurd · p)⟩, .inr ⟨a' rfl, .inl ⟨⟨(both p).2, up⟩, ⟨rfl, s0⟩, f, (absurd · p)⟩⟩]
/-- What the held program is. -/
def Chosen [Depth] (w : Tensors) (x : Architecture × Numbers) : Prop := let M := whole T L D; let m := meaning x.1 x.2
    ∃ R G, KL.Menu.Chosen (families D) w G ∧ (Means M w m G ∧ (x.2.fine.2 = (M.low, M.width - 1) ∧ Answers (meaning x.1 x.2.fine.1) M w) ∧ Means { M with low := 0 } w (meaning x.1 x.2.fine.1) G) ∧ Taken (owned tokens ++ third) R x.1 ∧ supports x.2 = R.supports ∧ (∀ n ≤ KL.Menu.Depth.rows ‹_›, x.2.Lawful x.1 n ∧ (nearOk D → x.2.Near x.1 n)) ∧
      (x.1.layers.length = depth w ∧ x.1.vocabulary = tokens ∧ x.1.context = context) ∧ (m.layers = x.1.layers.length ∧ m.vocabulary = M.vocabulary ∧ m.context = context) ∧ ∀ v, m.answerable v = (decide (v < tokens) && decide (w 0 "head/unused" [v] = 0))
attribute [local irreducible] KL.Menu.Mask.live in
theorem chosen_near [P : Depth] (near : Depth.far = false) (h : fits T L D) {w} (F : (whole T L D).Format w) : Chosen (T := T) (L := L) (D := D) w (heldNear D (whole T L D) w) := by
  unfold Chosen
  obtain ⟨q, e, ok, ⟨⟨g, -⟩, -⟩, -⟩ := of_decide_eq_true h; replace ok := KL.Menu.fulfilled.near ok near; have all := (of_decide_eq_true ok).1; have tame := (of_decide_eq_true ok).2.2
  let N := ((model (families D) oneSlot).narrowed (KL.Menu.more D)).at (unshared T L) T.terms.toManner
  have W : whole T L D = N := by rw [whole, KL.Menu.lined, (KL.Menu.laced_near near).2]
  rw [W] at F e ⊢
  have long {n} (k : 1024 < n) (le : n ≤ KL.Menu.Depth.rows P) : Spec.Reach.long ∧ n ≤ 8192 := by
    have : n ≤ 32 * Spec.Reach.spans := le.trans_eq (if_neg (by simp [near]))
    rcases Spec.Reach.is with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [b] at this; exacts [by omega, ⟨a, this⟩]
  have more {n : ℕ} {x top : ℤ} (le : n ≤ 8192) (p : 0 < top) (k : 18 * 8192 * top ≤ x) : 18 * n * top ≤ x := (mul_le_mul_of_nonneg_right (by omega) p.le).trans k
  replace ok := of_decide_eq_true all
  obtain ⟨G, C⟩ := KL.Menu.chosen ok.2.1 F.1.1.1
  have bit {a : Architecture} (n : a.vocabulary = tokens) : (ends N w).Lawful a := fun _ v hv => by have := (F.2 v ((hv.trans_eq n).trans_le e.2.1)).1.1 rfl; simp only [ends, endsOf]; omega
  have f := F.1.1.2 G C.mem; have len {f : ℕ → List StatementLanguage.Block} : ((List.range (depth w)).map f).length = depth w := by simp
  have word : (0 ≤ N.gain w ∧ N.gain w ≤ 127) ∧ 0 ≤ capped w ∧ capped w ≤ 1 := ((F.2 0 (Nat.zero_lt_of_lt (e.2.1.trans_lt' tokens_le.1))).2.2 0 (Nat.succ_pos _)).2.2
  have flat : capped w = 0 := if_neg g
  obtain ⟨up, ⟨n, S⟩, f, lean⟩ | ⟨no, ⟨up, ⟨n, S⟩, f, lean⟩ | ⟨no', u, rfl⟩⟩ := which all C f
  · intro M; rw [heldNear, if_pos up]
    refine ⟨Sized.rules, _, C, ⟨Sized.means ok.2.2.2.1 C S f flat, ⟨rfl, answers rfl (if_neg (lt_irrefl tokens)).symm fun _ => decide_eq_true_iff⟩, Sized.means (low := 0) ok.2.2.2.1 C S f flat⟩, Sized.taken (M := M) near S lean up.1, rfl, fun n le => ⟨bit rfl, fun tests => ⟨bit rfl, fun i hi => ?_⟩⟩, ⟨len, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
    obtain ⟨-, -, -, ⟨p, far⟩, c, s, -⟩ := of_decide_eq_true tests
    have x : IsExp (D.cells.elim KL.Ints.power (KL.Llama.soft · 0 |>.weight)) := by rcases D with ⟨_ | _⟩; exacts [power_of p, exp_of c]
    have hi' : i < depth w := hi.trans_eq len
    have full (k : 1024 < n) : let v := view (KL.Menu.intsParts D) w; let Z := KL.Sized.shape (i + 1) v; Ints.Full ((Sized.numbers M w v).layer i).heads ((Z.h + 1) * (Z.g + 1)) n := by
      refine ⟨(long k le).2, show IsExpToTheTail (D.cells.elim KL.Ints.power (KL.Llama.soft · 0 |>.weight)) by
        have := (far (long k le).1).1; rcases D with ⟨_ | _⟩; exacts [tail_of this.1, tail_of this.2], zero_le_one, fun j m => more (long k le).2 x.1 ?_⟩
      have := KL.Sized.floored ok.2.2.2.1 tame (hi'.trans_le C.deep.1) S.tidy f ((S.deep.2 _ (hi'.trans_le C.deep.1)).trans (if_pos hi')) i.succ_ne_zero (long k le).1 _ (Nat.mod_lt j (Nat.succ_pos _)) _ (Nat.div_lt_of_lt_mul (m.trans_eq (mul_comm ..)))
      rcases D with ⟨_ | _⟩ <;> exact this
    replace x := And.intro x full
    rw [show (Sized.program _ w _).layers.getD i [] = _ from layer_at (by simpa [Sized.program, shape] using hi), Sized.blocks]
    cases Sized.turns _ <;> cases Sized.routes _ <;> simp [-Prod.forall, Ints.block, Ints.Follows, Sized.mixer, Sized.second, Sized.shared, Ints.forties, Llama.neurons, Ints.routed, show ∀ n, ¬1024 < min n 1024 by omega]
    exacts [x, ⟨x, _, sigmoid_of s⟩, x, ⟨x, _, sigmoid_of s⟩]
  · intro M; rw [heldNear, if_neg no, if_pos up]
    exact ⟨Mixed.rules, _, C, ⟨Mixed.means C S flat, ⟨rfl, answers rfl (if_neg (lt_irrefl tokens)).symm fun _ => decide_eq_true_iff⟩, Mixed.means (low := 0) C S flat⟩, Mixed.taken (M := M) near S f lean up.1, rfl, fun _ le => ⟨bit rfl, fun tests => have ⟨_, z, y, ⟨_, far⟩, _⟩ := of_decide_eq_true tests; ⟨⟨bit rfl, Hybrid.follows z y.1 y.2⟩, fun k => falling_tail (far (long k le).1).2⟩⟩, ⟨len, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
  · intro M; rw [heldNear, if_neg no, if_neg no']
    have S := seen (ok.2.2.2.2.2.2.2.2 u).1 C; have wide := (C.tidy _ C.mem).width.2; have most := KL.Menu.width_le w; have k := Broad.heads_le (v := KL.Menu.broadParts.seen w)
    have t := Broad.taken (M := M) (values := fun k => if k = "W" then width w else if k = "A" then Broad.heads (KL.Menu.broadParts.seen w) else 1) C.deep.1 ⟨rfl, wide⟩ rfl
    have o low := Broad.own (X := KL.Menu.more D) (B := unshared T L) (q := T.terms.toManner) (low := low) C S.wide flat ⟨⟨S.x, S.code⟩, ⟨S.now, S.later⟩, S.input⟩
    refine ⟨Broad.rules, _, C, ⟨o 11, ⟨rfl, answers rfl (if_neg (lt_irrefl tokens)).symm fun _ => decide_eq_true_iff⟩, o 0⟩, ⟨⟨_, ?_, _, List.mem_append_right _ ?_, t.1⟩, t.2⟩, rfl, fun n le => ⟨⟨bit rfl, fun i h => KL.Broad.on_is (w := KL.Menu.broadParts.seen w) _ ▸ (KL.Broad.kind (W := Spec.ofWeights (KL.Menu.broadParts.seen w)) S.tidy ((h.trans_eq len).trans_le C.deep.1) i.succ_ne_zero).2.2.1⟩, fun tests => have ⟨g', _, _, ⟨p, far⟩, _⟩ := of_decide_eq_true tests; ⟨bit rfl, ⟨⟨power_of p, fun k i h => have hi : i < depth w := h.trans_eq len; have b := (ok.2.2.2.2.2.2.2.2 u).2; ⟨(long k le).2, tail_of (far (long k le).1).1.1, zero_le_one, fun j m => more (long k le).2 (power_of p).1 (by
      rw [Broad.sizes_eq (Z := KL.Broad.shape (i + 1) (KL.Menu.broadParts.seen w)) (layer_at hi) (by rw [Broad.across, show Architecture.width _ = width (KL.Menu.broadParts.seen w) from S.wide.symm]; rfl) rfl] at m
      exact KL.Broad.floored b.1 b.2.1 (hi.trans_le C.deep.1) S.tidy f ((S.deep.2 _ (hi.trans_le C.deep.1)).trans (if_pos hi)) i.succ_ne_zero (long k le).1 _ (by omega) _ (Nat.mod_lt j two_pos))⟩⟩, Broad.routes (g' u)⟩, fun i h => KL.Broad.on_is (w := KL.Menu.broadParts.seen w) _ ▸ (KL.Broad.kind (W := Spec.ofWeights (KL.Menu.broadParts.seen w)) S.tidy ((h.trans_eq len).trans_le C.deep.1) i.succ_ne_zero).2.2.1⟩⟩, ⟨len, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
    all_goals obtain ⟨_ | _ | _ | _⟩ := P <;> try cases u
    · simpa [rooms, Depth.parted, Depth.far, u, Depth.picks_pos] using ⟨⟨wide, most⟩, k⟩
    unfold third; rw [if_pos u]; exact .head _
attribute [local irreducible] KL.Menu.Mask.live in
open KL.Menu KL.Reach in
theorem chosen_far [P : Depth] (up : Depth.far) (h : fits T L D) {w} (F : (whole T L D).Format w) : ∃ c, D = ⟨some c⟩ ∧ Chosen (T := T) (L := L) (D := D) w (heldFar c (whole T L D) w) := by
  obtain ⟨q, e, ok, ⟨⟨plus, -⟩, -⟩, j⟩ := of_decide_eq_true h
  obtain ⟨x, rfl, k, same⟩ := reached.cells (fulfilled.far ok up).1
  refine ⟨x, rfl, ?_⟩; unfold Chosen
  let N := dealOf farthest; obtain ⟨⟨-, long, -⟩, f, pt, -⟩ := of_decide_eq_true k
  have fm : (body (@Reach.families _ x ⟨2⟩)).Format w := same ▸ format_is ▸ F.1.1
  obtain ⟨G, C⟩ := KL.Menu.chosen (fs := @Reach.families _ x ⟨2⟩) (same ▸ j up) fm.1
  have bit {a : Architecture} (n : a.vocabulary = tokens) : (ends (whole T L ⟨some x⟩) w).Lawful a := fun _ v hv => by have := (F.2 v ((hv.trans_eq n).trans_le e.2.1)).1.1 rfl; simp only [ends, endsOf]; omega
  have len {f : ℕ → List StatementLanguage.Block} : ((List.range (depth w)).map f).length = depth w := by simp
  have flat : capped w = 0 := if_neg plus
  have wide : context = 2 ^ 17 := if_pos up
  have on := C.deep.2 0 (Nat.zero_le _); have t := C.tidy G C.mem; have g := fm.2 G C.mem; have C' := same ▸ C
  have inp {K F u} (c : parted K F Reach.room) : (F.inParts K [] []).input u = F.input (K.seen u) := by unfold Family.input; rw [alive_seen c]; simp only [Family.inParts, Option.isSome_map]
  obtain ⟨has, rfl⟩ | m := (@mem_families _ x ⟨2⟩ _).1 C.mem
  · intro M; rw [heldFar, if_pos ⟨has, by exact on⟩]
    have S : Sees (@Reach.ints _ x ⟨2⟩) w (Int.family x) ((Reach.intsParts x).seen w) := ⟨tidy_seen (ms := []) (ax := []) pt.1 ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7⟩, deep_seen (ms := []) (ax := []) pt.1 C.deep, width_seen pt.1, rfl, rfl, rfl, rfl, (inp pt.1 :)⟩
    refine ⟨Chunks.rules, _, C', ⟨Chunks.means (X := more ⟨some x⟩) (B := unshared T L) (q := T.terms.toManner) f.2.1 C' S g flat, ⟨rfl, answers rfl (if_neg (lt_irrefl tokens)).symm fun _ => decide_eq_true_iff⟩, Chunks.means (X := more ⟨some x⟩) (B := unshared T L) (q := T.terms.toManner) (low := 0) f.2.1 C' S g flat⟩,
      Chunks.taken (M := M) up S (fun _ => live_seen ⟨rfl, show ¬(decide (_ ∧ "mask/routed0*" = "mask/dense*") = true) by simp⟩) has, rfl, fun n _ => ⟨⟨bit rfl, Chunks.floored S g⟩, fun tests => ⟨⟨bit rfl, Chunks.floored S g⟩, fun i hi => ?_⟩⟩, ⟨len, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
    obtain ⟨-, -, -, ⟨-, far⟩, c, s, j⟩ := of_decide_eq_true tests
    have hi' : i < depth w := hi.trans_eq len; have lt := hi'.trans_le C.deep.1; have awake := (S.deep.2 _ lt).trans (if_pos hi'); have k0 := of_decide_eq_true f.2.1
    let v := (Reach.intsParts x).seen w; let Z := KL.Sized.shape (i + 1) v
    have full : IsExp (KL.Llama.soft x 0).weight ∧ Ints.Full ((Chunks.numbers x M w v).layer i).heads ((Z.h + 1) * (Z.g + 1)) 8192 := ⟨exp_of c, le_rfl, by have := tail_of (far long).1.2; exact this, zero_le_one, fun j m =>
      @KL.Sized.floored .far (Int.dial x) _ _ _ _ k0.1 k0.2.1 lt (Int.tidy_old S.tidy) (Int.format_old g) awake i.succ_ne_zero rfl _ (Nat.mod_lt j (Nat.succ_pos _)) _ (Nat.div_lt_of_lt_mul (m.trans_eq (mul_comm ..)))⟩
    have joined : Joined.IsJoined ((Chunks.numbers x M w v).layer i).heads.curve (Chunks.numbers x M w v).step (Chunks.numbers x M w v).share 2048 ∧ (Chunks.numbers x M w v).share 0 = 2 ^ (Chunks.numbers x M w v).live ∧ context ≤ 8192 * 2 ^ (Chunks.numbers x M w v).finer :=
      ⟨(Joined.joined_of (n := 2048) (by omega) (j up).1 :), rfl, wide.trans_le (show 2 ^ 17 ≤ 8192 * 2 ^ 5 by omega)⟩
    rw [show (Chunks.program _ w _).layers.getD i [] = _ from layer_at (by simpa [Chunks.program, shape] using hi), Chunks.blocks]
    refine List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 ⟨⟨fun _ => ⟨full.1, fun _ => full.2⟩, ?_⟩, joined, Chunks.warm g on wide.le⟩, List.forall_mem_singleton.2 ?_⟩
    · cases Sized.turns _ <;> simp [Chunks.mixer, Sized.mixer, Ints.forties]
    cases Sized.routes _ <;> simp [-Prod.forall, Ints.block, Chunks.Follows, Ints.Follows, Sized.second, Sized.shared, Llama.neurons, Ints.routed]
    exact ⟨_, sigmoid_of s⟩
  have no : ¬(Depth.ints ∧ (@KL.Sized.family _ ⟨some x⟩ _).on 0 w "family" = 1) := fun ⟨u, y⟩ => by
    refine ne_of_eq_of_ne ((C.others _ ((@mem_families _ x ⟨2⟩ _).2 (.inl ⟨u, rfl⟩))).resolve_left fun e => ?_) zero_ne_one y
    have := congrArg Family.name e; obtain ⟨-, rfl⟩ | rfl := m; exacts [absurd this (show "ints" ≠ "super" by decide), absurd this (show "ints" ≠ "wide" by decide)]
  obtain ⟨has, rfl⟩ | rfl := m; swap
  · exact absurd ((off g).symm.trans on) (by simp)
  intro M; rw [heldFar, if_neg no]
  have S : Sees (@Reach.super _ ⟨2⟩) w Super.Hybrid.Far.family (Reach.superParts.seen (Reach.pickParts.seen w)) :=
    ⟨tidy_seen pt.2.1 (tidy_seen (ms := []) (ax := []) pt.2.2 ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7⟩), deep_seen pt.2.1 (deep_seen (ms := []) (ax := []) pt.2.2 C.deep), (width_seen pt.2.1).trans (width_seen pt.2.2), rfl, rfl, rfl, rfl, ((inp pt.2.2).trans (inp pt.2.1) :)⟩
  have lt {j t} (h) : min (((Super.Hybrid.Far.masks 0).getD j KL.Menu.wide).live (Reach.superParts.seen (Reach.pickParts.seen w)) - 1) ((Super.Hybrid.Far.masks 0).getD j KL.Menu.wide).axis.top ≤ t := (min_le_left ..).trans (Nat.sub_le_of_le_add (live_seen h))
  exact ⟨Distant.rules, _, C', ⟨Distant.means (X := more ⟨some x⟩) (B := unshared T L) (q := T.terms.toManner) C' S flat, ⟨rfl, answers rfl (if_neg (lt_irrefl tokens)).symm fun _ => decide_eq_true_iff⟩, Distant.means (X := more ⟨some x⟩) (B := unshared T L) (q := T.terms.toManner) (low := 0) C' S flat⟩,
    Distant.taken (M := M) up S g (fun _ => ⟨(lt (j := 7) ⟨rfl, fun h => absurd (show _ = "*" from (of_decide_eq_true h).2) (by decide)⟩).trans (Nat.sub_le_sub_right (Nat.div_mul_le_self 8192 _) 1), lt (j := 8) ⟨rfl, fun h => absurd (show _ = "*" from (of_decide_eq_true h).2) (by decide)⟩⟩) has,
    rfl, fun _ le => ⟨bit rfl, fun tests => have ⟨_, z, y, ⟨_, far⟩, _, _, j⟩ := of_decide_eq_true tests; ⟨⟨⟨bit rfl, Hybrid.follows z y.1 y.2⟩, Distant.lowered (Distant.low_of (j up).2) y.1⟩, falling_tail (far long).2, Distant.full (j up).2 (le.trans_eq (if_pos up))⟩⟩, ⟨len, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
theorem held_is [Depth] (h : fits T L D) {w} (F : (whole T L D).Format w) : let x := held D (whole T L D) w; Chosen (T := T) (L := L) (D := D) w x ∧
    (Depth.far = false ∧ x = heldNear D (whole T L D) w ∨ Depth.far ∧ ∃ c, x = heldFar c (whole T L D) w) := by
  cases u : Depth.far <;> simp only [held, u]
  · exact ⟨chosen_near u h F, .inl ⟨trivial, rfl⟩⟩
  obtain ⟨c, rfl, k⟩ := chosen_far u h F; exact ⟨k, .inr ⟨trivial, c, rfl⟩⟩
theorem chosen [Depth] (h : fits T L D) {w} (F : (whole T L D).Format w) : Chosen (T := T) (L := L) (D := D) w (held D (whole T L D) w) := (held_is h F).1
theorem pair_eq [P : Depth] (U : L.lineup = .menu P D) : pair T L = [(whole T L D).player] := by rw [pair, pairAt, Setup.members, U]; rfl
set_option maxRecDepth 100000 in
theorem whole_eq [Depth] {w F g} (C : KL.Menu.Chosen (families D) w F) : let M := whole T L D; let d := depth w; (short M d).figure (joined d g) = M.figure g ∧
    ∀ l j, M.level w g l j = ∑ i ∈ Finset.range (d + 1), ∑ c ∈ Finset.range (width w), F.x.of (F.code w (M.embed w l) i (l.length - 1) c) * joined d g 0 "safeguard/words" [i, 8192 * j + c] := by
  have := C.deep.1; let M := ((model (families D) oneSlot).narrowed (KL.Menu.more D)).at (unshared T L) T.terms.toManner
  have e : (whole T L D).embed w = M.embed w := by unfold Model.embed Model.looked; rw [show (whole T L D).lines = M.lines from rfl, show (whole T L D).channels = M.channels from rfl]
  refine ⟨funext fun j => ?_, fun l j => ?_⟩
  · simp only [Model.figure, short, joined, show depth w + 1 + (KL.Menu.layers - depth w) = KL.Menu.layers + 1 by omega, List.head?, Option.some.injEq, show KL.Menu.layers + 1 ≠ depth w by omega, and_false, if_false]; rfl
  rw [e, ← level_eq C, Model.level, Model.level, e, show (whole T L D).body.probed = M.body.probed from rfl, show (whole T L D).body.probes = M.body.probes from rfl, show (whole T L D).channels = M.channels from rfl]
theorem reads (h : suits T L) : ∀ w, (pairMeaning T L).Format w → Holds T L w fun Scores m G N => ((∀ P D, L.lineup = .menu P D → m.layers ≤ @KL.Menu.layers P) ∧ ∀ P D, L.lineup = .menu P D → m.vocabulary = @tokens P) ∧ (∀ prompt reply, (pairMeaning T L).claim w prompt reply ↔ Scores (request prompt reply)) ∧
      ∀ s prompt reply verdict, (pairMeaning T L).IsRight w s prompt reply verdict → Short T L (request prompt reply) → Told G m (N (L.at .guard w s)) (request prompt reply) verdict := by
  rintro w ⟨⟨⟨_, m, F⟩, _⟩, _⟩
  unfold suits at h; split at h; swap; · cases h
  rename_i P D U
  have one := pair_eq (T := T) U
  obtain rfl : _ = (whole T L D).player.branch := by simpa [one] using List.mem_of_getElem? m
  obtain ⟨R, G, C, ⟨A, cut, A'⟩, ⟨⟨values, low, p, mem, yes⟩, formed, takes⟩, sup, law, ⟨len, e⟩, size, ans⟩ := chosen h F
  obtain ⟨hq, k, ok, -⟩ := of_decide_eq_true h
  have bar := barred ok F A (by simp [ans]) size.2.1 hq.2.2.2.1.2; have deep := some_layer C F.1.1.1
  refine ⟨P, D, U, ?_⟩; generalize held D _ _ = x at *; obtain ⟨a, N⟩ := x; dsimp only at *
  have fill := hq.2.2.2.1.1; have room := hq.2.2.2.1.2
  have guard : (stated T L).safeguards = guarded (whole T L D) := by simp only [stated, Says.stated, one]; rfl
  refine ⟨rule T.terms (rows T L), by simp only [stated, hosted, Says.stated], by simp only [stated, Says.stated, U]; rfl, ⟨⟨values, List.forall_mem_map.2 low, union_admits mem yes, guard ▸ (taps k.2.2).1⟩,
    (Rule.allHold_append ..).2 ⟨(Rule.allHold_append ..).2 ⟨formed, (taps (values := values) k.2.2).2⟩, by simp [Policy.rules]⟩, by simp [Policy.rules, show (hosted (stated T L)).policy = none from rfl], sup ▸ takes⟩, ⟨(law _ (fill.trans_le (room.trans context_le))).1, fill.symm ▸ bar⟩, fill.trans_le (room.trans e.2.ge), ⟨fun _ _ k => by cases U.symm.trans k; exact size.1.trans_le (len.trans_le C.deep.1), fun _ _ k => by cases U.symm.trans k; exact size.2.1⟩, fun p r => ?_, fun s p r v ⟨_, n, y⟩ z => ?_⟩
  · refine .trans ⟨fun ⟨_, n, y⟩ => Option.mem_unique n m ▸ y, fun y => ⟨_, m, y⟩⟩ ?_
    have q : (whole T L D).question ≠ 0 := hq.2.2.1
    rw [← k.1]; show Model.claim (whole T L D) .. ↔ _; rw [Model.claim, Model.sampler, if_pos (.inl (Model.ranked_is hq.1).1)]; exact scored A q
  obtain rfl := Option.mem_unique n m
  have q : (short (whole T L D) _).withQuestion _ = (whole T L D).withQuestion (L.at .guard w s) := funext fun _ => by unfold Model.withQuestion Model.number; rw [(whole_eq C).1]; rfl
  have steps (g p l) : Model.Finds (joined (depth (L.at .weight w w)) g) p l ↔ Model.Finds g p l := by rw [← finds (whole T L D), ← finds (whole T L D)]; rfl
  rw [len] at size ⊢; replace y : Model.IsRight (whole T L D) .. := y; rw [Model.IsRight, Model.hearing_plain hq.2.2.2.2.2] at y
  refine told A (congrArg (· + 1) size.1.symm) size.2.1 (y hq.2.2.1) ⟨z.1, z.2.trans (room.trans size.2.2.ge)⟩ hq.1 (bar.imp_right fun b l k => b l (k.trans z.2)) (fun b => iff_of_eq ?_) hq.2.1
  simp only [Model.FlagOf, Model.Flag, q, steps, Option.elim]
  refine if_congr .rfl (if_congr .rfl (propext (fires_congr rfl (whole_eq C).1.symm (funext fun _ => by rw [(whole_eq C).2]; norm_cast))) (congrArg (Model.Reached (whole T L D) _ · _ _) (funext fun y => show (_ ∧ _) = (_ = true) by simp [ans, Model.loss, show (whole T L D).used = tokens from rfl, show (whole T L D).vocabulary = tokens from rfl, show (whole T L D).framed from rfl])))
    (if_congr .rfl rfl (if_congr .rfl ?_ rfl))
  simp [deep, Model.Clamped, Model.ticks, show ¬(whole T L D).clamps from hq.2.2.2.2.1]; rfl
theorem Holds.imp {w Q Q'} (h : Holds T L w Q) (k : ∀ d m G N, Q d m G N → Q' d m G N) : Holds T L w Q' := let ⟨_, _, a, _, b, e, f, g, i, j⟩ := h; ⟨_, _, a, _, b, e, f, g, i, k _ _ _ _ j⟩
/-- **13, for a class.** -/
theorem card (h : states T L text) : let S := stated T L text; (text = printed S ∧ Keyed T S ∧ Names (bare T) (modelPart S) ∧ tied T L) ∧
    ∀ w, (pairMeaning T L).Format w → Holds T L w fun Scores m G N => (∀ prompt reply, (pairMeaning T L).claim w prompt reply ↔ Scores (request prompt reply)) ∧
      ∀ s prompt reply verdict, (pairMeaning T L).IsRight w s prompt reply verdict → Short T L (request prompt reply) → Told G m (N (L.at .guard w s)) (request prompt reply) verdict :=
  have ⟨named, h⟩ := Bool.and_eq_true_iff.1 h; ⟨of_decide_eq_true named, fun w F => (reads h w F).imp fun _ _ _ _ => And.right⟩
end KL.Says.Menu
