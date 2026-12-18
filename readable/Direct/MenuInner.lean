-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The norm ahead of the neurons in a class. -/
import Direct.MenuNormParts
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron
open KL.Menu (channel)
variable [Setting] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (i : ℕ)
variable (Z : Zone) (K : Masks) [Usual K] (x : Site.V) [Kinded Z x.m] [Z.Marks channels] {H : Known}
/-- The curve of the experts' share, and their table. -/
abbrev sigmoidTo (reach : ℕ) : Ints.Placed := ⟨sigmoid, 0, reach, reach⟩
def routedOf (N : Ints.Norm) (reach : ℕ) : Tab := (N.inner B i ((sigmoidTo reach).form (Llama.shares B i) Ints.share)).as (KL.Sized.swap i)
/-- The rules that both inner tables have. -/
def innerRules (N : Ints.Norm) (c : Spec.Cell) : List Spec.Ex := clampRules c (N.shift + (14 - N.top)) N.top (N.shift + 14) N.excess ++
  [N.times B i * held i "middle" (tok B [channel]) - (c.number 0 N.shift + pow2 N.shift *
    (c.number N.shift 14 + pow2 (14 - N.top) * Ints.beyond c (N.shift + 14) N.excess - pow2 13 - 4))]
omit S M in
theorem as_form (g : Nm → Nm) (c : Spec.Cell) (cs : List ℤ) : ∀ k, (c.form k cs).as g = Cell.form ⟨g c.table, c.ixs⟩ k cs := by
  induction cs with
  | nil => intro; rfl
  | cons z cs ih => intro k; exact congrArg (Spec.Ex.add _) (ih _)
omit S M in
theorem routedOf_eq {N : Ints.Norm} (name : N.name = "inner") (reach) : let c := Ints.cell i "routed/inner" (tok B [channel]); let y := held i "inner/x" (tok B [channel])
    routedOf B i (fullWidth N) reach = tab c (N.shift + 14 + N.excess + 1 + 26) ["inner/x"] (innerRules B i N c ++ [y - (2 * c.number N.shift 14 - pow2 14 - 7),
      (sigmoidTo reach).form (Llama.shares B i) Ints.share * y + 2049 * pow2 14 - c.number (N.shift + 14 + N.excess + 1) 26]) := by
  have off {key} (h : key ≠ "inner" ∧ key ≠ "routed/inner") : KL.Sized.swap i ⟨.cell, i, key⟩ = ⟨.cell, i, key⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fun c => h.1 (congrArg Nm.key c)) fun c => h.2 (congrArg Nm.key c)
  have on : KL.Sized.swap i ⟨.cell, i, "inner"⟩ = ⟨.cell, i, "routed/inner"⟩ := Equiv.swap_apply_left ..
  have curve := Ex.as_off (g := KL.Sized.swap i) ((sigmoidTo reach).form (Llama.shares B i) Ints.share) fun n m => by
    have : n = ⟨.cell, i, "share"⟩ := by
      unfold Placed.form at m; generalize Ints.share.2 = l at m
      induction l with
      | nil => cases m
      | cons q l ih => exact (List.mem_cons.1 m).elim id ih
    exact this ▸ off (by simp)
  have add (a b : Spec.Ex) : (a + b).as (KL.Sized.swap i) = a.as (KL.Sized.swap i) + b.as (KL.Sized.swap i) := rfl
  have mul (a b : Spec.Ex) : (a * b).as (KL.Sized.swap i) = a.as (KL.Sized.swap i) * b.as (KL.Sized.swap i) := rfl
  have sub (a b : Spec.Ex) : (a - b).as (KL.Sized.swap i) = a.as (KL.Sized.swap i) - b.as (KL.Sized.swap i) := rfl
  have num (k : ℕ) : (OfNat.ofNat k : Spec.Ex).as (KL.Sized.swap i) = OfNat.ofNat k := rfl
  simp only [routedOf, Norm.inner, Tab.as, Rules.as, tab, innerRules, clampRules, Norm.table, Norm.times, Norm.scale, Norm.innerX, Ints.beyond, Cell.number, Cell.plane, held, Ints.cell,
    pow2, Option.elim, List.map, List.cons_append, List.nil_append, add, mul, sub, curve, as_form, name, String.reduceAppend, on,
    off (key := "inner/x") (by simp), off (key := "inner/scale") (by simp), off (key := "middle") (by simp), Ex.as]
  rfl
omit B [Kinded Z x.m] [Z.Marks channels] in
theorem Zone.Part.inside {B} [Classy B] {Y} (h : Y.Part Z) (m m' : Menu.View) [a : Inner Z m] [b : Inner Y m'] {D : Dict}
    (s : D ⊆ (Ints.two, [Menu.byte codeFine]) :: onChannels B) : Y.Inside Z D ∧ (Z.and Y.up).Inside Y D := by
  have key v (k : v ∈ D.axes) : v ∈ Readable.bare channels ∨ v.name = "two" ∨ v ∈ tokens := by
    obtain ⟨q, k, u⟩ := List.mem_flatMap.1 k
    obtain rfl | k := List.mem_cons.1 (s k); · exact .inr (.inl (List.mem_singleton.1 u ▸ rfl))
    obtain rfl | k := List.mem_cons.1 k; exacts [.inl u, .inr (.inr (tok_axes.subset (List.mem_flatMap.2 ⟨q, k, u⟩)))]
  have two (v : Axis) (e : v.name = "two") : v.name ∉ limited := by rw [e]; decide +kernel
  refine ⟨fun u => ⟨h.1 u, fun v k j _ l => ?_⟩, fun u => ⟨u.2, fun v k j _ l => ?_⟩⟩ <;> obtain k | k | k := key v k
  exacts [h.2 v k ▸ l, a.free v (two v k) j, tokens_free Z m v k j, h.2 v k ▸ l, b.free v (two v k) j, tokens_free Y m' v k j]
def innerKeys' := ["inner/length", "inner/scale", "inner", "routed/inner", "inner/features", "inner/x", "share", "routed/features"]
/-- The two kinds of a block, with their zones and masks. -/
structure InnerBranch (kind : String) (y : Site.V) (Y : Zone) (L : Masks) : Prop where
  made : Makes (Site.kind.V x kind x.layer) (· = y)
  same : ∃ m, y = { x with m }
  (kinded : Kinded Y y.m) (marks : Y.Marks channels) (usual : Usual L) (part : Y.Part Z)
set_option maxHeartbeats 1000000 in
/-- **The norm ahead of the neurons.** The router has an index e on the axes E; its weights have the masks of A. -/
theorem Does.innerNormOn {α} (N : Ints.Norm) (reach : ℕ) {a : Atom.V} {choose : Site.V → Tensor.V → Tensor.V → RV α} {p y Y Y' L L'}
    (P : InnerBranch Z x "plain" p Y L) (X : InnerBranch Z x "experts" y Y' L')
    (eps : WordAt i x "inner_eps" H) (floor : N.floored → WordAt i x "inner_floor" H) (ok : N.name = "inner" ∧ N.top ≤ 14 ∧ 0 < N.root ∧ 0 < N.top ∧ 0 < N.m)
    {e E A} (U : Dict.Valid ((channel, Readable.bare channels) :: (e, E) :: Seats.dict B))
    (router : Booked.on s!"{x.layer}/{x.toAxles.family}/{"router"}" ⟨.weight, i, "router"⟩ [E, Readable.bare channels] A ∧ (∀ u ∈ A, 1 < u.size ∨ u.masks = []) ∧
      Y'.Lights ((channel, Readable.bare channels) :: (e, E) :: Seats.dict B) (Bounds' A))
    {names R tabs} {post : α → Known} {Q : α → Prop}
    (chooses : ∀ sums best, Does (choose y sums best) fun r l => ((∀ v ∈ l, v.Inside) ∧ Q r) ∧ Tells (fun w => H w ∧
      Zoned Y' w ((e, E) :: Seats.dict B) sums ((L'.sums (.sum channel ((fullWidth N).innerX B i * Ints.weight i "router" (each [e, channel])))).val w.W) ∧
      Zoned Y' w (Seats.dict B) best (((sigmoidTo reach).argument (Llama.shares B i)).val w.W)) l names R tabs (post r))
    (sw : K.sums L.switch = L.switch ∧ K.sums L'.switch = L'.switch := by exact ⟨rfl, rfl⟩) :
    let on key := held i key (tok B [Ints.two, channel]); let last := x.last.isSome
    Does (Site.innerNorm.V x a N reach choose) fun r l => ∃ u w : Atom.V, ((∀ v ∈ l, v.Inside) ∧ Q r.2.2 ∧ r.1 = u ∧ r.2.1 = w) ∧
      Tells (fun z => H z ∧ Lasts x z ∧ (Fit' K Z z (onChannels B) ∧ Fit' L Y z (onChannels B) ∧ Fit' L' Y' z (onChannels B)) ∧
          NamedOn z (cellKey i "middle") (byChannel B) (x.m.tokens ++ channels) a) l (innerKeys'.map (cellKey i) ++ names)
        (fun z => (Dimmed K z ((fullWidth N).words B i "middle" 0) ∧ z.Zero (K.rule (on "inner/features" - bytesOf last
            (L.switch * codedAt B i "inner" (N.shift + 3) + L'.switch * codedAt B i "routed/inner" (N.shift + 3))))) ∧
          Dimmed L z ((fullWidth N).inner B i none).own ∧ (Dimmed L' z (routedOf B i (fullWidth N) reach).own ∧
          Dimmed L' z { bits := [(Llama.shares B i, (sigmoidTo reach).last)], zero := (on "routed/features" -
            bytesOf last (codedAt B i "routed/inner" (N.shift + 14 + N.excess + 1 + 15))) :: (sigmoidTo reach).rules (Llama.shares B i) }) ∧ R z)
        (L.tab ((fullWidth N).inner B i none) :: L'.tab (routedOf B i (fullWidth N) reach) :: tabs) fun z =>
          NamedOn z (cellKey i "inner/features") (byByte B (Menu.byte codeFine)) (x.m.tokens ++ Menu.coded codeFine) u ∧
          NamedOn z (cellKey i "routed/features") (byByte B (Menu.byte codeFine)) (y.m.tokens ++ Menu.coded codeFine) w ∧ post r.2.2 z := by
  intro on last; obtain ⟨name, top, root, low, some⟩ := ok
  have := P.kinded; have := P.marks; have := P.usual; have := X.kinded; have := X.marks; have := X.usual
  unfold Site.innerNorm.V
  refine (normWordsOn B i Z K x (H := H) N "middle" (name ▸ eps) (name ▸ floor) root).bind fun (s, d) l ⟨⟨k, F⟩, words⟩ => ?_
  dsimp -zeta only at words F ⊢; extract_lets cell inner
  have u := F.width; simp at u
  let D := onChannels B; have sub : Seats.dict B ⊆ D := List.subset_cons_self ..; have V := Dict.valid (Seats.dict B); have W := Dict.valid D
  have step (y : Site.V) (Y : Zone) (L : Masks) [Kinded Y y.m] [Y.Marks channels] [Usual L] (part : Y.Part Z) key further : let c := Ints.cell i key (tok B [channel])
      let pre w := Fit' L Y w D ∧ NamedOn w (cellKey i "middle") (byChannel B) (x.m.tokens ++ channels) a ∧ SitsOn Z w (Seats.dict B) s (N.scale B i)
      Does (inner y key further) fun t l => ∃ l', l = .table t (cellKey i key) (byChannel B) :: l' ∧ ((∀ v ∈ l', v.Inside) ∧
        Tabled t y.m channels ([("low", N.shift), ("code", 14), ("excess", N.excess + 1)] ++ further) false) ∧
        Tells (fun w => pre w ∧ SitsOn Y w D t c) l' [] (fun w => ∀ z ∈ innerRules B i N c, w.Zero (L.rule z)) [] (fun _ => True) ∧
        (∀ z ∈ c.plane 0 :: innerRules B i N c, ∀ v ∈ z.free, L.find v = none ∨ v ∈ D.vars) ∧ ∀ w η e, pre w → SitsOn Y w D t c → Match D η e → Y.In D η →
          (∀ v ∈ l', v.owner = t.table.id → v.At w η) → ∀ z ∈ innerRules B i N c, Spec.prime ∣ (L.sums z).val w.W e := by
    intro c pre; unfold inner
    refine .one (.siteTable Y y (cellKey i key) (byChannel B) (by rw [S.channels]; exact ⟨nofun, rfl⟩)) fun t ⟨T, _⟩ => ?_
    have w := T.width; simp at w; fields [F.field, T.field]; runs; rw [Nat.sub_sub_self top]
    refine (Does.clampOn (first := N.shift + 14) (n := N.excess) (by fields [T.field]) (by omega)).bind fun b j ⟨E, _, past⟩ =>
      .made (makes_own' (Z := Y)) fun o ho => .one .own fun _ _ => .pure ⟨_, rfl, ⟨List.forall_mem_append.2 ⟨E.inside, by simp [Event.Inside]⟩, T⟩, ?_⟩
    have q : Y.Spans D _ := spans_kind [(channel, _)] (by simp [Dict.axes]) T.sized
    have A : Exactly L D (varsOf (tok B [channel])) := Usual.exact L [(channel, _)]
    let z := (innerRules B i N c).getLast (by simp [innerRules])
    have exact : Exactly L D z.free := A.congr (by freed [z, c, innerRules, List.getLast_append_singleton, Norm.times, Norm.scale, Ints.beyond])
    have own w (h : pre w) (ht : SitsOn Y w D t c) : Zoned Y w D (Menu.View.here.V y.m (s.run 0 N.m) * o -
        (t.run 0 N.shift + 2 ^ N.shift * (t.run N.shift 14 + 2 ^ cell * b - middle.V 14))) ((L.sums z).val w.W) := by
      have m := (Zoned.run (first := 0) (k := N.m) (h.2.2.mono sub) (by omega)).inside (part.inside Z x.m y.m (List.subset_cons_self ..)).1
      have := Zoned.here (m := y.m) m.1 (m.2.mono (fun _ => id) fun _ _ k => k.2.1) fun v k e => by
        have := (F.axes' Z).subset k; simp [tokens, S.position, Readable.bare] at this
        rcases this with rfl | rfl | rfl | rfl <;> first | rfl | simp [card, cardAxis, span, Model.pos, axis] at e
      have := (h.2.1.eqs (Z := Y) (spells_channels B)).stores (ho _ _ h.2.1.bounded h.2.1.off.1 (.inr ⟨_, rfl, congrArg Axis.name (Inner.bare (Z := Z))⟩)
        (by rw [S.channels]; simp [boundedOf, channelTail, axis])) (lights_channels Y y.m (.head _))
      have := past _ _ _ _ ht; have := Zoned.centre (Z := Y) (y := w) (D := D) (b := 14)
      agree_on [z, cell, innerRules, Norm.times, Ints.beyond, held]
    have split {p : Spec.Ex → Prop} : (∀ y ∈ innerRules B i N c, p y) ↔ (∀ y ∈ clampRules c (N.shift + (14 - N.top)) N.top (N.shift + 14) N.excess, p y) ∧ p z := by
      simp [z, innerRules, or_imp, forall_and]
    refine ⟨(Tells.entries W E q entry_clamp A (fun _ h => ⟨h.1.1, h.2⟩) <| .ownK W z ⟨.add (Masks.head_number_mul some), exact⟩ T.fair q
      (fun w h => ⟨h.1.1, (own w h.1 h.2).1⟩) (.nil fun _ _ => trivial)).mono (fun _ => id) .rfl (fun _ _ => by rw [split, and_true]) fun _ => id,
      ?_, fun w η e h ht m j o => ?_⟩
    · rintro y (rfl | m); exacts [A.sub fun _ => id, split.2 ⟨fun z m => A.sub (entry_clamp z m).planar.free, exact.sub fun _ => id⟩ y m]
    simp only [List.forall_mem_cons, List.forall_mem_append] at o
    exact split.2 ⟨fun z u => (entry_clamp z u).planar.sums L |>.symm ▸ E.own ht m j o.1 z u, ((own w h ht).1.zero_at m j).1 (o.2.1 rfl)⟩
  obtain ⟨_, rfl⟩ := X.same
  refine .made X.made ?_; rintro y' rfl; refine .made P.made ?_; rintro p rfl
  generalize hy : ({ x with m := _ } : Site.V) = y at *
  refine (step p Y L P.part "inner" []).bind ?_; rintro r _ ⟨j, rfl, ⟨k₁, R₁⟩, t₁, f₁, o₁⟩
  refine (step y Y' L' X.part "routed/inner" [("routed", 26)]).bind ?_; rintro t _ ⟨j', rfl, ⟨k₂, T⟩, t₂, f₂, o₂⟩
  have v := R₁.width; have w := T.width; simp at v w; fields [R₁.field, T.field]; runs
  let b := Menu.byte codeFine; let G : Dict := [(Ints.two, [b]), (channel, Readable.bare channels)]
  have : Name b "two" := ⟨rfl, rfl, rfl⟩; have : Stands Ints.two [b] 8 := ⟨rfl, rfl⟩; have W' := Dict.valid (G ++ Seats.dict B)
  have free (Y : Zone) (m) [h : Inner Y m] : ∀ u ∈ [b], ∀ i, Y.live u i := fun u k => h.free u (by rw [List.mem_singleton.1 k]; decide +kernel)
  have marks (Y : Zone) (m) [Inner Y m] [Y.Marks channels] : Y.Marks (Menu.coded codeFine) :=
    have := Zone.Marks.bare Names.bare (free Y m); inferInstanceAs (Y.Marks ([b] ++ channels))
  have := marks Z x.m; have := marks Y' y.m
  refine .made (makes_features x codeFine [(r, true), (t, false)] (·.1.run (N.shift + 3) 11) ⟨nofun, rfl⟩) fun g ⟨_, hg⟩ =>
    .one (.siteStore Z x (cellKey i "inner/features") (byByte B b)) fun input st => .assoc <| .one (.siteStore Y' y (cellKey i "inner/x") (byChannel B)) fun X' sx => .pure_bind <|
    .one (.siteWords Y' y (cellKey i "share") (Seats.groups B ++ [])) fun c C => (Does.curveOn (c := sigmoidTo reach) C.curve.1 sigmoid_ok).bind fun (best, form) n ⟨curve, _, values⟩ =>
    .assoc <| .one .weight' fun G' ⟨nm, fair, _, _, booked⟩ => .pure_bind <| (chooses _ _).bind fun chosen m ⟨⟨k₃, q⟩, told⟩ => .one .own fun _ _ =>
    .made (makes_features x codeFine [()] (fun _ => t.run (N.shift + (14 + (N.excess + 1)) + 15) 11) ⟨nofun, rfl⟩) fun g' ⟨_, hg'⟩ =>
    .one (.siteStore Y' y (cellKey i "routed/features") (byByte B b)) fun routed sr => .pure ⟨input, routed, ⟨?_, q, rfl, rfl⟩, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨k, trivial, k₁, trivial, k₂, trivial, trivial, trivial, curve.inside, trivial, k₃, by simp [Event.Inside]⟩
  dsimp only at values told ⊢
  let c₁ := Ints.cell i "inner" (tok B [channel]); let c₂ := Ints.cell i "routed/inner" (tok B [channel]); let ex := held i "inner/x" (tok B [channel])
  let share := (sigmoidTo reach).form (Llama.shares B i) Ints.share; let I := routedOf B i (fullWidth N) reach
  let z₁ := 2 * c₂.number N.shift 14 - pow2 14 - 7; let z₂ := share * ex + 2049 * pow2 14 - c₂.number (N.shift + 14 + N.excess + 1) 26
  have eq : I = tab c₂ (N.shift + 14 + N.excess + 1 + 26) ["inner/x"] (innerRules B i N c₂ ++ [ex - z₁, z₂]) := routedOf_eq B i name reach
  have q₁ : Y.Spans D _ := spans_kind [(channel, _)] (by simp [Dict.axes]) R₁.sized; have q₂ : Y'.Spans D _ := spans_kind [(channel, _)] (by simp [Dict.axes]) T.sized
  have q₃ : Y'.Spans (Seats.dict B) _ := spans_kind (A := []) [] .nil C.sized
  have A₂ : Exactly L' D (varsOf (tok B [channel])) := Usual.exact L' [(channel, _)]
  have wide : D ⊆ G ++ Seats.dict B := List.subset_cons_self ..
  have coded {Y w t c first} (h : SitsOn Y w D t c) (le : first + 11 ≤ t.table.width) : ∀ q ∈ codeFine,
      Zoned Y w (G ++ Seats.dict B) (weighed.V q.2 (Tensor.bits.V (t.run first 11)) + q.1) fun e => weigh (c.bits w.W e) first q.2 + q.1 := fun q m =>
    (((h.mono wide).weighed le (by revert q; decide)).add .intCast).congr fun _ _ _ _ => by rw [Cell.val_form]
  have gated {Y L w t c first} (m) [Inner Y m] (part : Y.Part Z) (f : Fit' L Y w D) (u : Y.Spans D (Grid.sized.V t)) (h : SitsOn Y w D t c) (le : first + 11 ≤ t.table.width) : ∀ q ∈ codeFine,
      Eqs Z w (G ++ Seats.dict B) (weighed.V q.2 (Tensor.bits.V (t.run first 11)) + q.1) fun e => L.switch.val w.W e * (weigh (c.bits w.W e) first q.2 + q.1) := fun q k =>
    ((coded h le q k).1.inside (part.inside Z x.m m fun _ => id).2).switched (((((formOn_weighed (formOn_bits le)).2 (by revert q; decide)
      (by rw [bits_run le]; simp)).shift .intCast).1.off (coded h le q k).fair).mono fun η r o l => o ((u.live h.1.1 r).1 l).1) f.switch
  have fine w (f : SitsOn Y' w D t c₂) : Zoned Y' w D (2 * (t.run N.shift 14 - middle.V 14) + 1) ((L'.sums z₁).val w.W) := by
    have := Zoned.centre (Z := Y') (y := w) (D := D) (b := 14); agree_on [z₁]
  have scaled w (f : SitsOn Y' w D t c₂) (h : Zoned Y' w D X' (ex.val w.W)) (s : SitsOn Y' w (Seats.dict B) c (Llama.shares B i)) :
      Zoned Y' w D (form Ints.share * X' + 2049 * 2 ^ 14 - t.run (N.shift + (14 + (N.excess + 1))) 26) ((L'.sums z₂).val w.W) := by
    have := (values _ _ _ _ (s.mono sub)).2 Ints.share (by decide); have he : L'.sums share = share := Planar.curve.sums _
    lit_at η e m j; simp only [z₂, ex, Masks.sums_sub, Masks.sums_add, Masks.sums_mul, Masks.sums_held, Masks.sums_number, Masks.sums_pow2, Masks.sums_ofNat, he]
    simp [pow2, share, add_assoc]
  have exact : Exactly L' D z₂.free := A₂.congr fun v => by
    have := (Planar.curve (c := Llama.shares B i) (C := sigmoidTo reach) (f := Ints.share)).free (a := v); revert this; freed [z₂, ex, c₂, share, Llama.shares]
  have two (L) [h : Usual L] : L.find Ints.two = none := h.lacks.find
  have bytes (L L' : Masks) (z : Spec.Ex) (e : L.sums z = z) (s : z.free ⊆ varsOf (tok B G.vars)) : L.sums (bytesOf last z) = bytesOf last z ∧ (bytesOf last z).free ⊆ varsOf (tok B G.vars) := by
    unfold bytesOf; split; swap; · exact ⟨e, s⟩
    exact ⟨by simp [lastEx, e], fun v => by have := @s v; revert this; freed [lastEx, G, Dict.vars, List.map]⟩
  have plain (L : Masks) key first : L.sums (codedAt B i key first) = codedAt B i key first ∧ (codedAt B i key first).free ⊆ varsOf (tok B G.vars) :=
    ⟨by simp [codedAt, Code.rule], fun v => by freed [codedAt, Code.rule, G, Dict.vars, List.map]⟩
  let y₁ := L.switch * codedAt B i "inner" (N.shift + 3) + L'.switch * codedAt B i "routed/inner" (N.shift + 3)
  have b₁ := bytes K K y₁ (by simp [y₁, sw, plain]) (by simp only [y₁, Free.add, Free.mul, Usual.closed, List.nil_append, List.append_subset]; exact ⟨(plain K ..).2, (plain K ..).2⟩)
  have b₂ := bytes L' L' _ (plain L' "routed/inner" (N.shift + 14 + N.excess + 1 + 15)).1 (plain L' _ _).2
  have perm : (Readable.bare (Menu.coded codeFine)).Perm G.axes := by simp [G, Dict.axes]; rfl
  refine (Tells.append words (fun w h => ⟨h.1, h.2.2.1.1, .named B i Z x.m h.2.2.2⟩) (List.nil_subset _) <|
    .sited Y [(channel, _)] W (by simp [Dict.axes]) R₁ (w := ((fullWidth N).inner B i none).width) ⟨by simp [Norm.inner, tab]; omega, by simp [Norm.inner, tab]⟩ (by simp [Dict.vars])
      (fun _ h => h.1.2.2.1.2.1) (.append t₁ (fun _ h => ⟨⟨h.1.1.2.2.1.2.1, h.1.1.2.2.2, h.1.2.1⟩, h.2.2⟩) (List.nil_subset _) <|
      .sited Y' [(channel, _)] W (by simp [Dict.axes]) T (w := N.shift + 14 + N.excess + 1 + 26) ⟨by omega, by omega⟩ (by simp [Dict.vars])
        (fun _ h => h.1.1.1.2.2.1.2.2) (.append t₂ (fun _ h => ⟨⟨h.1.1.1.1.2.2.1.2.2, h.1.1.1.1.2.2.2, h.1.1.1.2.1⟩, h.2.2⟩) (List.nil_subset _) <|
        .stored Z (K := K) G W' perm (bytesOf last y₁) st ⟨Usual.stored i "inner/features" (by decide), b₁.2⟩ ?_ <|
        .stored Y' (K := L') [(channel, _)] W (by simp [Dict.axes]) z₁ sx ⟨Usual.stored i "inner/x" (by decide), by freed [z₁, c₂, Dict.vars, List.map]⟩
          (fun w h => ⟨h.1.1.1.1.1.1.2.2.1.2.2, (fine w h.1.1.2.2).1⟩) <|
        .sited Y' (on := []) [] V .nil C ⟨C.curve.2, by simp [Placed.last, Placed.place]⟩ nofun (fun _ h => h.1.1.1.1.1.1.1.2.2.1.2.2.mono sub)
          (.entries V curve q₃ entry_curve (Usual.exact L' []) (fun _ h => ⟨h.1.1.1.1.1.1.1.1.2.2.1.2.2.mono sub, h.2.2⟩) <|
          .weightOn fair (nm ▸ router.1) router.2.1 (booked _ _ _ router.1) <| .append told ?_ (fun _ m => .tail _ (.tail _ m)) <|
          .ownK W z₂ ⟨by loose, exact⟩ T.fair q₂ ?_ <|
          .stored Y' (K := L') G W' perm (bytesOf last _) sr ⟨Usual.stored i "routed/features" (by decide), b₂.2⟩ ?_ (.nil ?_)) (by simp [C.hashed]))
        fun _ => .masked (q := I) (.tail _ (.head _)) W T.fair q₂ (by rw [eq]; exact ⟨rfl, by simp [tab]; omega⟩) (by rw [eq]; exact spells_channels B) ?_ ?_)
      fun _ => .masked (q := (fullWidth N).inner B i none) (.head _) W R₁.fair q₁ ⟨rfl, by simp [Norm.inner, tab]; omega⟩ (spells_channels B) f₁ ?_).mono
    (fun _ => id) ?_ (fun w _ => ?_) fun _ => id
  · rintro w ⟨⟨⟨⟨⟨⟨-, hl, ⟨f, f', f''⟩, -⟩, -⟩, -, h⟩, -⟩, -, h'⟩, -⟩
    refine ⟨f.free (two K) (free Z x.m), b₁.1.symm ▸ (hg Z w _ Ints.two (fun q u e => (if q.2 then L else L').switch.val w.W e *
      (weigh ((if q.2 then c₁ else c₂).bits w.W e) (N.shift + 3) u.2 + u.1)) (lights_wide Z (.tail _ (.head _))) (.tail _ (.head _)) (.head _) hl
      (List.forall_mem_cons.2 ⟨gated (t := r) p.m P.part f' q₁ h (by omega), List.forall_mem_singleton.2 (gated (t := t) y.m X.part f'' q₂ h' (by omega))⟩)).congr fun η e m _ => ?_⟩
    have : e Ints.two ≤ 1 := m.ok _
    unfold last bytesOf; cases x.last.isSome <;> simp only [y₁, codedAt, Code.rule, is, Ex.val_upTo, Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_tie, Ex.val_num, val_var, val_num,
      Cell.val_form, Bool.false_eq_true, if_true, if_false] <;> generalize e Ints.two = j at * <;> interval_cases j <;>
      simp [Finset.sum_range_succ, codeFine, Code.feature, weigh, Spec.bit, c₁, c₂] <;> ring
  · rintro w ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h, -, ⟨-, -, f⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hX⟩, -, s⟩, hG⟩
    have := hX.on ((spells_channels B).mono (E := (channel, _) :: (e, E) :: Seats.dict B) (by simp)) (lights_channels Y' y.m (.head _))
    exact ⟨h, Zoned.sumsK (z := ex * Ints.weight i "router" (each [e, channel])) [(channel, _)] (this.mul (hG.on (.one (by simp) (.one (.head _) .nil)) router.2.2)) U (by simp [Dict.axes])
      ((hX.off.dark fun _ u => .inl (bare_append ▸ List.mem_append_right _ (by simpa [Dict.axes] using u))).left fair) (f.mono (by simp)), (values _ _ _ _ s).1⟩
  · rintro w ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -, ⟨-, -, f⟩, -⟩, -⟩, -⟩, -⟩, -, h⟩, -⟩, -⟩, hX⟩, -, s⟩, -⟩, -⟩
    exact ⟨f, (scaled w h (hX.on (spells_channels B) (lights_channels Y' y.m (.head _))) s).1⟩
  · rintro w ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hl, ⟨-, -, f⟩, -⟩, -⟩, -⟩, -⟩, -, h⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    refine ⟨f.free (two L') (free Y' y.m), b₂.1.symm ▸ (hg' Y' w _ Ints.two (fun _ u e => weigh (c₂.bits w.W e) (N.shift + (14 + (N.excess + 1)) + 15) u.2 + u.1)
      (lights_wide Y' (.tail _ (.head _))) (.tail _ (.head _)) (.head _) hl fun _ _ q m => (coded h (by omega) q m).1).congr fun η e m _ => ?_⟩
    have : e Ints.two ≤ 1 := m.ok _
    unfold last bytesOf; cases x.last.isSome <;> simp only [codedAt, Code.rule, is, Ex.val_upTo, Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_tie, Ex.val_num, val_var, val_num,
      Cell.val_form, Bool.false_eq_true, if_true, if_false, add_assoc] <;> generalize e Ints.two = j at * <;> interval_cases j <;>
      simp [Finset.sum_range_succ, codeFine, Code.feature, weigh, Spec.bit, c₂] <;> ring
  · rintro w ⟨⟨⟨⟨⟨⟨-, a⟩, -⟩, -⟩, -⟩, b⟩, c⟩; exact ⟨a, c, b⟩
  · rw [eq]; simp only [tab, ← List.cons_append, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨List.forall_mem_cons.1 f₂, A₂.sub (by freed [ex, z₁, c₂]), exact.sub fun _ => id, nofun⟩
  · rintro w ⟨⟨⟨⟨⟨-, -, ⟨-, -, f⟩, h⟩, hs, -⟩, -⟩, -⟩, given⟩; refine ⟨f, fun kept η e m j o => ?_⟩
    have ht := Spread.on (given _ (.head _)) T.fair (spells_channels B) q₂.1
    have hc := Spread.on (given (.table c (cellKey i "share") _) (by simp)) C.fair (spells_with [] rfl fun _ => id) q₃.1
    have hX := (fine w ht).1.stores sx (lights_channels Y' y.m (.head _))
    have hX' : Eqs Y' w D X' (ex.val w.W) := .called hX.fair (kept (.kept X' _ _) (by simp) _ rfl (by simp [eq, tab, c₂, Ints.cell])) (spells_channels B)
    simp only [List.forall_mem_cons, List.forall_mem_append] at o
    rw [eq]; refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 ((show t.table.width = N.shift + 14 + N.excess + 1 + 26 by omega) ▸ (ht.bits_at m j).1 (o.1 rfl) :), nofun⟩
    simp only [tab, List.forall_mem_map, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨o₂ w η e ⟨f, h, hs⟩ ht m j o.2.1, cast_zero.1 ?_, ((scaled w ht ⟨hX', hX.2⟩ hc).1.zero_at m j).1 (o.2.2.2.2.2.2.2.2.1 rfl), nofun⟩
    rw [Masks.sums_sub, Ex.val_sub, Int.cast_sub, ← hX.1.2 η e m j, sub_eq_zero]; exact (hX'.2 η e m j).symm
  · rintro w ⟨⟨⟨-, -, ⟨-, f, -⟩, h⟩, hs, -⟩, given⟩; refine ⟨f, fun _ η e m j o => ?_⟩
    have ht := Spread.on (given _ (.head _)) R₁.fair (spells_channels B) q₁.1
    simp only [List.forall_mem_cons, List.forall_mem_append] at o
    exact at_iff.2 ⟨List.forall_mem_map.2 (o₁ w η e ⟨f, h, hs⟩ ht m j o.2.1), List.forall_mem_singleton.2 (show Bits _ (N.shift + 14 + N.excess + 1) from (show r.table.width = N.shift + 14 + N.excess + 1 by omega) ▸ (ht.bits_at m j).1 (o.1 rfl) :), nofun⟩
  · rw [name]; simp only [innerKeys', List.map, List.cons_append, List.nil_append]; iterate 7 apply List.Perm.cons
    exact List.perm_append_singleton ..
  · rw [show routedOf B i (fullWidth N) reach = _ from eq, show ((fullWidth N).inner B i none).own = ⟨innerRules B i N c₁, [(c₁, ((fullWidth N).inner B i none).width)], []⟩ from rfl]
    simp only [tab, masked_iff (R := ⟨_, [_], _⟩), List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and]
    exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ => ⟨⟨a, f⟩, ⟨c, b⟩, ⟨⟨⟨e, g, k⟩, d⟩, ⟨l, i⟩, h⟩, j⟩,
      fun ⟨⟨a, f⟩, ⟨c, b⟩, ⟨⟨⟨e, g, k⟩, d⟩, ⟨l, i⟩, h⟩, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩⟩
end Readable.Direct
