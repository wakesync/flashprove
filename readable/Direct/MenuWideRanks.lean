-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ranked experts of the family wide are those of KL.Broad. -/
import Direct.MenuWideSyntax
import KL.IntsRange
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Broader
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron Function Finset KL.Broad
open KL.Menu (Depth)
open KL.Wide (leader fineSigmoid fineExp best ranks nears hot)
attribute [local instance] KL.Broad.aimed
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [Menu.Reach] {B : Batch} [S : Classy B] {layer : String} {i : ℕ} [Y : LayerNo layer i]
  {y : Site.V} {x : Both} {Z : Zone}
abbrev onExperts (B : Batch) [Classy B] (u : Axis) : Dict := (expert, dealt u) :: Seats.dict B
def gapOf (B : Batch) (j : ℕ) : Spec.Ex :=
  256 * (best B j - held j "logits" (tok B [expert])) + datum "wide/number" [expert] - (choice B j).number 0 8
def logitsOf (B : Batch) (j : ℕ) : Spec.Ex := .sum KL.Sized.channel (inner.innerX B j * weight j "router" (each [expert, KL.Sized.channel]))
def gapRules (B : Batch) (j : ℕ) : Rules := ⟨[held j "logits" (tok B [expert]) -
  (logitsOf B j + (weight j "words/bias" (each [expert]) - pow2 41))], [(choice B j, 8)], []⟩
include S in
theorem fit_share (h : WideWording x) [KindZone Z] [Z.Marks [ex]] {D} (f : Fit' (partK (i + 1)) Z x D) : Fit' (partK (i + 1)) Z x ((expert, dealt Menu.share) :: D) :=
  f.cons (.masked (h.gate_wideShare (B := B)))
theorem lights_dealt [KindZone Z] [Z.Marks [ex]] {D} (m : (expert, dealt Menu.share) ∈ D) : Z.Lights D (Bounds' [Menu.share, ex]) :=
  Zone.lights fun u k => .inl (List.mem_flatMap.2 ⟨_, m, (List.Perm.swap ..).subset k⟩)
include S Y in
theorem makes_dealt (a : At y layer "experts") (near : Depth.far = false) {key} (m : key ∈ ["bias", "bonus"]) :
    Makes (Site.word.V y key [Menu.share, ex]) fun w => ∀ x (Z : Zone) [KindZone Z] [Z.Marks [ex]] D, (expert, dealt Menu.share) ∈ D → WideWording x →
      Zoned Z x D w ((weight (i + 1) ("words/" ++ key) (each [expert])).val x.W) :=
  (makes_siteWords (Zone.Marks.sized (Z := zone layer "experts")).1 (by revert key; decide +kernel)).mono fun _ ⟨u, e, s⟩ x Z _ _ D k h =>
    e ▸ Zoned.dealt s (by have := h.dealt (layer := layer) near m; rwa [a.named, a.axles, show Menu.share.size = 8 from S.cards.2]) k (lights_dealt k)
omit O in
theorem cast_number {a b : ℕ} (h : b < 8) : ((32 * 1 * b + (1 * a + 0) : ℕ) : F) = (number (8 * 1 * a + (1 * b + 0)) : ℤ) := by
  rw [show number (8 * 1 * a + (1 * b + 0)) = (32 * 1 * b + (1 * a + 0) : ℕ) by unfold number; omega, Int.cast_natCast]
theorem Does.gaps (a : At y layer "experts") (near : Depth.far = false) (sums top) : let Z := zone layer "experts"; let K := partK (i + 1)
    Does (Menu.Broad.gaps.V y sums top) fun r l => ((∀ v ∈ l, v.Inside) ∧ r.1 = top) ∧ Tells (fun x => Given B x ∧
        Zoned Z x (onExperts B Menu.share) sums ((K.sums (logitsOf B (i + 1))).val x.W) ∧ Zoned Z x (Seats.dict B) top ((best B (i + 1)).val x.W)) l
      (["logits", "choice"].map (nm (i + 1))) (Dimmed K · (gapRules B (i + 1))) [] fun x =>
        Zoned Z x (Seats.dict B) top ((best B (i + 1)).val x.W) ∧ Zoned Z x (onExperts B Menu.share) r.2 ((gapOf B (i + 1)).val x.W) := by
  intro Z K
  have kind : Kinded Z y.m := a.m ▸ inferInstance
  have P : (List.take 3 y.m.tokens ++ [Menu.share, ex] ++ [Model.pos]).Perm (y.m.tokens ++ [Menu.share, ex]) := by
    simpa [View.tokens, S.position] using List.perm_append_singleton Model.pos [Menu.share, ex]
  have V := Dict.valid (onExperts B Menu.share); have sp := spells_with (D := onExperts B Menu.share) [(expert, dealt Menu.share)] rfl (.refl _)
  have span := spans_kind (Z := Z) (m := y.m) (A := [Menu.share, ex]) [(expert, dealt Menu.share)] (.swap ..) P
  unfold Menu.Broad.gaps.V; rw [show y.toAxles.experts = [ex] by rw [a.axles]; rfl]
  refine .made (makes_dealt a near (.head _)) fun bias hb => .assoc <| .one (.storedOn (nm (i + 1) "logits") (Seats.groups B ++ [dealt Menu.share])
    ((Inner.fitted Z).sub P.subset)) fun L hL => .pure_bind <| .one (.siteWords Z y (nm (i + 1) "choice") (Seats.groups B ++ [])) fun c C =>
    .made (showsOn_counting (Zone.Marks.sized (Z := Z)).1) fun n hn => .pure ⟨⟨by simp [Event.Inside], rfl⟩, ?_⟩
  have w : c.table.width = 8 := C.width
  refine (Tells.keptK (K := K) (n := nm (i + 1) "logits") V (logitsOf B (i + 1) + (weight (i + 1) "words/bias" (each [expert]) - pow2 41)) sp hL (covers_tok hL.1.1.2.1 ((P.map _).trans ?_)) span ⟨rfl, .tok (by simp [K, partK, Masks.Lacks]) [(expert, _)] fun _ => .rfl, ?_⟩
    (fun x k => ⟨fit_share k.1.1 (fit_part k.1.1 .rfl), ?_⟩) <| .table' Z [] (Dict.valid _) .rfl C ⟨w, by omega⟩ nofun
      (fun x k => fit_part k.1.1.1 .rfl) (.nil fun x k => ⟨k.1.1.2.2, ?_⟩) (by simp [C.hashed])).mono (fun _ => id) .rfl
      (fun x _ => by simp [masked_iff, gapRules]; rfl) fun _ => id
  · rw [← Readable.bare, Inner.bare_with Z]; exact .append_left _ (.swap ..)
  · unbound [logitsOf]
  · have := k.2.1; have := hb x Z (onExperts B Menu.share) (.head _) k.1.1; exact And.left (b := _) (by agreed [])
  · have := k.1.2.on sp span.1; have := k.1.1.2.2; have s := k.2.2
    have : Zoned Z x (onExperts B Menu.share) n ((datum "wide/number" [expert]).val x.W) := .shows hn (lights_dealt (.head _)) fun η e m _ => by
      have d := k.1.1.1.2.data _ (.head _) [e expert] (.cons (m.ok _) .nil); have := m.get (.head _)
      have s : Menu.share.size = 8 := S.cards.2
      have lt := m.range Menu.share (by omega); rw [s] at lt
      change _ = (Menu.share.size * 1) * η (axis "wide_expert" 32) + (1 * η Menu.share + 0) at this; rw [s] at this
      have v : (datum "wide/number" [expert]).val x.W e = number (e expert) := by simpa [datum, each] using d
      rw [v, this]; exact cast_number lt
    rw [show Grid.field.V c "expert" = c.run 0 8 from C.field _]; have := (Zoned.run s (first := 0) (k := 8) w.ge).mono (List.subset_cons_self (expert, dealt Menu.share) _)
    exact Zoned.congr (by lit) fun _ _ _ _ => by valued [gapOf]

theorem mask_expert {j a} : (partK j).masked expert a = .leaf (star 0 "mask/wide_expert*") [.on [expert]] * a := rfl
theorem bits_at {n W e v k} (h : 3 < Var.name v) : Cell.bits ⟨n, B.token ++ [.on [v]]⟩ W (update e v k) = Cell.bits ⟨n, B.token ++ [.num k]⟩ W e := by
  rw [bits_update h]; funext; simp [Cell.bits]
theorem eight_apart {D η e u v} {a : Axis} (m : Match D η e) (p : (u, [a]) ∈ D) (q : (v, [axis "other_rank" 8]) ∈ D) :
    index [a, axis "other_rank" 8] η / 8 = e u ∧ index [a, axis "other_rank" 8] η % 8 = e v := by
  have := m.range (axis "other_rank" 8) (by decide); simp only [m.get p, m.get q, index, volume_cons, volume_nil, axis] at *; omega
def rankRules (B : Batch) (j : ℕ) : Rules := let R := ranking B j; ⟨R.zero.take 7, R.bits.take 1 ++ R.bits.drop 3, []⟩
theorem unmasked {j v a} (h : Var.name v ∈ [176, 177, 178, 29] := by decide) : (partK j).masked v a = a := Masks.masked_none (Masks.Lacks.find Few.lacks h)
theorem nearer {r : ℕ} {f : ℕ → ℕ → ℤ} : (∑ l ∈ range 2, ∑ k ∈ range 8, (if r = l then 1 else 0) * (if l ≤ k then 1 else 0) * f l k) =
    ∑ l ∈ range 2, (if r = l then 1 else 0) * ∑ k ∈ range (8 - l), f l (l + k) := by
  simp only [sum_range_succ, sum_range_zero]; norm_num [-mul_ite, -ite_mul]; ring
theorem number_at {n W e v k a b} (h : 3 < Var.name v) :
    (Cell.number ⟨n, B.token ++ [.on [v]]⟩ a b).val W (update e v k) = (Cell.number ⟨n, B.token ++ [.num k]⟩ a b).val W e := by simp only [Cell.val_number, bits_at h]
theorem margins {W e j} (h : e rank ≤ 7) : (∑ k ∈ range (other.top + 1), (if update e other k rank ≤ update e other k other ∧ update e other k other < 7 then 1 else 0) *
      (((ranks B j (.on [other])).number 0 66).val W (update e other k) + 1)) =
    (Spec.Ex.upTo 7 fun o => Spec.Ex.upTo (o + 1) (is rank ·) * ((ranks B j (.num o)).number 0 66 + 1)).val W e := by
  have n : rank ≠ other := by simp [vars_eq]
  simp only [ranks, Ints.cell, number_at (v := other) (by decide), update_self, update_of_ne n, show other.top + 1 = 7 + 1 from rfl]
  rw [sum_range_succ, if_neg (by omega), zero_mul, add_zero, Ex.val_upTo]
  exact sum_congr rfl fun o m => by rw [Ex.val_mul, Ex.val_add, Ex.val_upTo]; simp [mem_range.1 m, Nat.lt_succ_iff]
theorem near_sum {W e j} : Spec.summed [leader, other] (fun e => (if e rank = e leader then 1 else 0) * (if e leader ≤ e other then 1 else 0) *
      ((nears B j (.on [leader]) (.on [other])).plane 80).val W e * ((ranks B j (.on [other])).number 109 23).val W e) e =
    (Spec.Ex.upTo 2 fun l => is rank l * Spec.Ex.upTo (8 - l) fun k => (nears B j (.num l) (.num (l + k))).plane 80 * (ranks B j (.num (l + k))).number 109 23).val W e := by
  have n : rank ≠ other ∧ rank ≠ leader ∧ leader ≠ other := by simp [vars_eq]
  have t {l} : vals (update e leader l) B.token = vals e B.token := vals_token (by decide)
  have a l k : ((nears B j (.on [leader]) (.on [other])).plane 80).val W (update (update e leader l) other k) = ((nears B j (.num l) (.num k)).plane 80).val W e := by
    simp only [nears, Ints.cell, Cell.plane, Ex.val_leaf, vals_cons, vals_append, vals_token (v := other) (by decide), t]; simp [update_of_ne n.2.2]
  have b l k : ((ranks B j (.on [other])).number 109 23).val W (update (update e leader l) other k) = ((ranks B j (.num k)).number 109 23).val W e := by
    simp only [ranks, Ints.cell, number_at (v := other) (by decide), Cell.val_number]; congr 1; funext; simp only [Cell.bits, vals_append, t]; rfl
  simp only [Spec.summed, a, b, update_self, update_of_ne n.1, update_of_ne n.2.1, update_of_ne n.2.2, Ex.val_upTo, Ex.val_mul, Ints.is, Ex.val_tie, mul_assoc]
  simp only [show ∀ k, Aff.val e (var rank) = Aff.val e (num k) ↔ e rank = k by simp, show leader.top + 1 = 2 from rfl, show other.top + 1 = 8 from rfl]
  simpa only [mul_assoc] using nearer (r := e rank) (f := fun l k => ((nears B j (.num l) (.num k)).plane 80).val W e * ((ranks B j (.num k)).number 109 23).val W e)
def rankNames : List String := ["picks", "lines", "ranks", "shares", "powers", "near", "given"]
/-- The one-hots by chosen rank, and the shares. -/
structure Ranked (B : Batch) [Classy B] (layer : String) (j : ℕ) (r : Tensor.V × Atom.V) (x : Both) : Prop where
  picked : ∀ u v, Dict.Valid ((v, dealt Menu.share) :: (u, ranks') :: Seats.dict B) → Zoned (zone layer "experts") x ((v, dealt owner) :: (u, ranks') :: Seats.dict B) r.1 ((picks B j u v).val x.W)
  shares : NamedOn x (nm j "given") (Seats.groups B ++ [ranks']) ((kindView layer "wide" "experts").tokens ++ [wideChosen layer]) r.2
set_option maxHeartbeats 1600000 in
theorem Does.ranked (a : At y layer "experts") (near : Depth.far = false) (top gap) : let Z := zone layer "experts"; let K := partK (i + 1)
    Does (Menu.Broad.ranked.V y top gap) fun r l => ∃ s : Atom.V, ((∀ v ∈ l, v.Inside) ∧ r.2 = s) ∧ Tells (fun x => Given B x ∧
        Zoned Z x (Seats.dict B) top ((best B (i + 1)).val x.W) ∧ Zoned Z x (onExperts B Menu.share) gap ((gapOf B (i + 1)).val x.W)) l
      (rankNames.map (nm (i + 1)))
      (fun x => Dimmed K x (lines B (i + 1)).own ∧ Dimmed K x (rankRules B (i + 1)) ∧ Dimmed K x (sharing B (i + 1)))
      [K.tab (lines B (i + 1))] (Ranked B layer (i + 1) (r.1, s)) := by
  intro Z K
  have kind : Kinded Z y.m := a.m ▸ inferInstance
  let Zr := Z.without ["wide_rank"]; let Zp := Zr.without ["wide_expert"]; let X := dealt Menu.share
  let later := axis "other_rank" 8; let lead := axis "leader" 2; let E := [Menu.share, ex]
  have m1 : Zr.Marks [ex] := .without (by simp [boundedOf, axis]); have f1 : ∀ u ∈ ranks', ∀ k, Zr.live u k := List.forall_mem_singleton.2 (Zone.without_free (.head _))
  have m2 : Zr.Marks ranks' := .bare Names.bare f1; have m3 : Zr.Marks [lead, later] := KindZone.marks _; have m4 : Zr.Marks [axis "eight" 8] := KindZone.marks _
  have m5 : Zr.Marks [later] := KindZone.marks _; have m6 : Zr.Marks [lead] := KindZone.marks _
  have f2 : ∀ u ∈ X, ∀ k, Zp.live u k := List.forall_mem_cons.2 ⟨Zone.without_free (.head _), KindZone.all [Menu.share]⟩
  have m7 : Zp.Marks (Menu.Broad.rank :: Readable.bare E) := .bare Names.bare (List.forall_mem_cons.2 ⟨fun k _ => f1 _ (.head _) k,
    fun u k => f2 u ((List.Perm.swap ..).subset k)⟩)
  let D := Seats.dict B; let De : Dict := (expert, X) :: D; let Dr : Dict := (rank, ranks') :: D; let Dre : Dict := (expert, X) :: Dr
  let Dn : Dict := (leader, [lead]) :: (KL.Broad.other, [later]) :: D
  have V := Dict.valid D; have Ve := Dict.valid De; have Vr := Dict.valid Dr; have Vre := Dict.valid Dre; have Vn := Dict.valid Dn
  have swap : (Readable.bare E).Perm X := .swap ..; have pe : (tokens ++ Readable.bare E).Nodup ∧ Proper (Readable.bare E) := ⟨Names.nodup _, (swap.nodup_iff.2 Ve.head), Names.bare, fun a m => Ve.proper.2.2 a (swap.subset m)⟩
  have fit {x} (h : Given B x) : Fit' K Zr x D := fit_part h.1 .rfl
  have fitR {x} (h : Given B x) : Fit' K Zr x Dr := (fit h).free rfl f1
  have fitN {x} (h : Given B x) : Fit' K Zr x Dn := ((fit h).plain _ _).plain _ _
  have gate {x} (h : Given B x) : Gate Zr expert X ((K.masked expert 1).val x.W) := .masked h.1.gate_wideShare
  have free {G : Dict} (h : ∀ u ∈ G.axes, ∀ k, Zr.live u k) : Zr.Spans (G ++ D) (y.m.tokens ++ []) := spans_tokens fun u => by
    by_cases c : u ∈ (G ++ D).axes; swap; · exact .inl (by simp [c, Readable.bare])
    rw [Dict.axes, List.flatMap_append, List.mem_append] at c; exact .inr (c.elim (h u) fun c => (KindZone.all tokens : ∀ u ∈ _, _) u (tok_axes.subset c))
  have single {key} m s := makes_single (y := y) (i := i) ⟨a.axles, a.named⟩ near (key := key) m s
  have sized {A} [Zr.Marks A] : Sized A := (Zone.Marks.sized (Z := Zr)).1
  unfold Menu.Broad.ranked.V; rw [show y.toAxles.experts = [ex] by rw [a.axles]; rfl]
  refine .one (.onSpans Zp (A := Menu.Broad.rank :: Readable.bare E) (nm (i + 1) "picks") (Seats.groups B ++ [ranks', X]) .rfl) fun p P => .one .ruled fun _ _ =>
    .made (makes_narrow sized) ?_
  rintro _ ⟨n, rfl, hn⟩; refine .one .ruled fun _ _ => .made (makes_narrow sized) ?_
  rintro _ ⟨n', rfl, hn'⟩
  refine .one (.onSpans Zr (A := E) (nm (i + 1) "lines") (Seats.groups B ++ [X]) (by simp [E])) fun t T => ?_
  obtain ⟨C, C', margin, w⟩ := T.curves
  have l1 : fineSigmoid.last = 114 := by decide +kernel
  have l2 : fineExp.last = 186 := by decide +kernel
  change CurveAt t fineSigmoid _ at C; change CurveAt t ⟨_, fineSigmoid.last, _, _⟩ _ at C'; rw [l1] at C'; change CurveAt t fineExp _ at C'
  replace margin : Grid.field.V t "margin" = t.run 186 66 := by rw [margin, ← l2, fineExp, ← l1]; rfl
  replace w : t.table.width = 252 := by rw [w, show 252 = 186 + 66 from rfl, ← l2, fineExp, ← l1]; rfl
  refine (Does.curveOn C finer_sigmoid_ok).bind fun ⟨logit, form⟩ c1 ⟨N, ⟨_, F⟩, sig⟩ => (Does.curveOn C' finer_exp_ok).bind fun ⟨arg, factor⟩ c2 ⟨N', ⟨_, F'⟩, exp⟩ =>
    .one (.siteWords Zr y (nm (i + 1) "ranks") (Seats.groups B ++ [ranks'])) fun r R => .one (.siteWords Zr y (nm (i + 1) "shares") (Seats.groups B ++ [ranks'])) fun s Q => ?_
  have rw : r.table.width = 156 := R.width; have sw : s.table.width = 128 := Q.width; have pw : p.table.width = 1 := P.width
  have e1 : Grid.field.V t "sigmoid_low" = t.run 0 40 := C.low; have e2 : Grid.field.V t "sigmoid_above" = t.run 40 1 := C.above
  have e3 : Grid.field.V t "sigmoid_below" = t.run 41 1 := C.below; have e4 : Grid.field.V t "sigmoid_over" = t.run 42 12 := C.far
  have e5 : Grid.field.V t "sigmoid_under" = t.run 54 12 := C.under; have e6 : Grid.field.V t "exp_low" = t.run 114 40 := C'.low
  have e7 : Grid.field.V t "exp_below" = t.run 155 1 := C'.below; have e8 : Grid.field.V p "on" = p.run 0 1 := P.field _
  have r1 : Grid.field.V r "step" = r.run 0 66 := R.field _; have r2 : Grid.field.V r "sigmoid" = r.run 66 12 := R.field _
  have r3 : Grid.field.V r "level" = r.run 78 31 := R.field _; have r4 : Grid.field.V r "power" = r.run 109 23 := R.field _
  have r5 : Grid.field.V r "score" = r.run 132 24 := R.field _; have s1 : Grid.field.V s "m" = s.run 0 16 := Q.field _
  have s2 : Grid.field.V s "rest" = s.run 16 56 := Q.field _; have s3 : Grid.field.V s "room" = s.run 72 56 := Q.field _
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, r1, r2, r3, r4, r5, s1, s2, s3, margin, from_run (show 0 + 40 ≤ t.table.width by omega),
    plane_run (show 186 + 66 ≤ t.table.width by omega) (show 65 < 66 by omega)]
  refine .one .own fun _ _ => .one .zeroProduct fun _ _ => .one .ruled fun _ _ => .made (single (key := "lift") (by simp [wideLayer]) (by decide +kernel)) fun lift ⟨_, hl⟩ =>
    .one .own fun _ _ => .made (single (key := "by_sigmoid") (by simp [wideLayer]) (by decide +kernel)) fun bs ⟨_, hs⟩ =>
    .made (makes_dealt a near (.tail _ (.head _))) fun bonus hb => .one .own fun _ _ => .assoc <| .made (makes_marking Names.bare) fun below hbl => .pure_bind <|
    .one .ruled fun _ _ => .one .ruled fun _ _ => .assoc ?_
  let c := Ints.cell (i + 1) "lines" (tok B [expert])
  have rd : (coarse.finer 18).reads 40 19 ∧ (fine.finer 18).reads 40 19 ∧ (Ints.share.finer 8).reads 40 48 := by decide +kernel
  have pow {x} (st : SitsOn Zr x De t c) := And.intro ((exp _ _ _ _ st).2 _ rd.1) ((exp _ _ _ _ st).2 _ rd.2.1)
  have spanT : Zr.Spans De (Grid.sized.V t) := spans_kind [(expert, X)] (by simpa [Dict.axes]) T.sized
  obtain ⟨Z0, x0, c0, s0⟩ := sitsOn_nowhere T.fair
  have u1 := ((exp _ _ _ _ s0).2 _ rd.1); have u2 := ((exp _ _ _ _ s0).2 _ rd.2.1)
  refine .one (.storedOn (nm (i + 1) "powers") (Seats.groups B ++ [X]) (u1.mul u2).fair.fitted) fun pw' hp => .pure_bind <| .one .ruled fun _ _ =>
    .one (.siteWords Zr y (nm (i + 1) "near") (Seats.groups B ++ [[lead], [later]])) fun nr NR => .assoc <|
    .made (makes_mapOf (A := [lead]) (B := ranks') Names.bare rfl) fun leads hd => .pure_bind ?_
  have nw : nr.table.width = 81 := NR.width
  have n1 : Grid.field.V nr "upper" = nr.run 0 40 := NR.field _; have n2 : Grid.field.V nr "lower" = nr.run 40 40 := NR.field _
  have n3 : Grid.field.V nr "on" = nr.run 80 1 := NR.field _
  simp only [n1, n2, n3, plane_run (show 0 + 40 ≤ nr.table.width by omega) (show 39 < 40 by omega),
    plane_run (show 40 + 40 ≤ nr.table.width by omega) (show 39 < 40 by omega)]
  refine .one .ruled fun _ _ => .one .ruled fun _ _ => .one .bit fun _ _ =>
    .made (makes_siteWords (A := [axis "eight" 8, Menu.Broad.rank]) sized (by decide +kernel)) ?_
  rintro _ ⟨ru, rfl, hr⟩
  refine .one .ruled fun _ _ => .made (makes_marking Names.bare) fun upto hu => .one .ruled fun _ _ => .one .ruled fun _ _ => .made makes_wideChosen ?_
  rintro _ rfl; rw [a.named]
  have sc : Sized [wideChosen layer] := (Zone.Marks.sized (Z := Z)).1
  refine .made (makes_narrow sc) ?_
  rintro _ ⟨n2, rfl, h2⟩; refine .one (.siteStore Z y (nm (i + 1) "given") (Seats.groups B ++ [ranks'])) fun g G => .made (makes_narrow sc) ?_
  rintro _ ⟨n3, rfl, h3⟩; refine .pure ⟨g, ⟨?_, rfl⟩, ?_⟩
  · simp only [List.forall_mem_cons, List.forall_mem_append]; simp [Event.Inside]; exact ⟨N.inside, N'.inside⟩
  obtain ⟨y1, y2, y3, y4⟩ := rank_syntax (B := B) (i + 1) ranks' [later]; replace y2 := (rank_syntax (B := B) (i + 1) X X).2.1
  replace y4 := (rank_syntax (B := B) (i + 1) [lead] [later]).2.2.2
  simp only [List.forall_mem_cons] at y1 y2 y4
  have pp : (Readable.bare (Menu.Broad.rank :: Readable.bare E)).Perm (Dict.axes [(rank, ranks'), (every, X)]) := (swap.cons _).trans (.of_eq (by simp [Dict.axes]; rfl))
  let q k := (ranking B (i + 1)).zero.getD k 0; let o k := (lines B (i + 1)).own.zero.getD k 0; let u k := (sharing B (i + 1)).zero.getD k 0
  -- Values
  have pick {x} v u (k : Spread x (nm (i + 1) "picks") (Seats.groups B ++ [ranks', X]) p) : Zoned Zr x ((v, X) :: (u, ranks') :: D) (p.run 0 1) ((picks B (i + 1) u v).val x.W) :=
    ((Zoned.ofPlane (P.sits Zp [(u, ranks'), (v, X)] k ((swap.cons _).trans (.of_eq (by simp [Dict.axes]; rfl))).subset) (by omega)).mono (List.Perm.swap ..).subset).inside Zone.inside_without
  have mark {x v G} {n : Atom.V} (h : ShowsOn n [ex] fun _ => 1) : Zoned Zr x ((v, X) :: G) n fun _ => 1 :=
    .shows h (Zone.lights fun u k => .inl (List.mem_append_left _ (List.cons_subset_cons _ (List.nil_subset _) k))) fun _ _ _ _ => rfl
  have dim {x a} {n : Atom.V} (h : ShowsOn n [ex] fun _ => 1) (G : Tensor.V.Fair a) : Dark Zr x (a * n) X := .right G ((Off.shows h).dark' 
    (List.forall_mem_cons.2 ⟨.inl (.head _), fun u m => .inr ((KindZone.all [Menu.share] : ∀ u ∈ _, _) u m)⟩))
  have sr {x} v (k : Spread x (nm (i + 1) "ranks") (Seats.groups B ++ [ranks']) r) : SitsOn Zr x ((v, ranks') :: D) r (ranks B (i + 1) (.on [v])) := R.sits Zr [(v, ranks')] k (.refl _)
  have moved {x a f} (h : Zoned Zr x ((KL.Broad.other, ranks') :: D) a f) : Zoned Zr x ((KL.Broad.other, [later]) :: D) (Tensor.rename.V a [Menu.Broad.rank] [later]) f :=
    Zoned.renameOne (A := []) h (Dict.valid ((KL.Broad.other, ranks') :: D)) Names.bare rfl fun k _ => f1 _ (.head _) k
  have sub {v A} {G : Dict} : G ⊆ (v, A) :: G := List.subset_cons_self ..
  have base {x} (h : Zoned Z x D top ((best B (i + 1)).val x.W) ∧ Zoned Z x De gap ((gapOf B (i + 1)).val x.W)) :
      Zoned Zr x De top ((best B (i + 1)).val x.W) ∧ Zoned Zr x De gap ((gapOf B (i + 1)).val x.W) :=
    have n : ∀ u ∈ De.axes, u.name ∉ ["wide_rank"] := by
      simp [De, D, X, Dict.axes, Seats.dict, Readable.bare, boundedOf, axis, Menu.share, slot, span, Model.card, cardAxis, Model.pos]
    ⟨(h.1.mono sub).inside (Zone.without_inside n), h.2.inside (Zone.without_inside n)⟩
  have own0 {x} (h : Zoned Z x D top ((best B (i + 1)).val x.W) ∧ Zoned Z x De gap ((gapOf B (i + 1)).val x.W)) (st : SitsOn Zr x De t c) : Zoned Zr x De (gap - arg) ((K.sums (o 0)).val x.W) := by
    have := (base h).2; have := (exp _ _ _ _ st).1; agreed [o, lines, tab, gapOf, best, KL.Wide.sigmoidAt, Planar.argument.sums, datum, c]
  have own2 {x} (h : Given B x) (h' : Zoned Z x D top ((best B (i + 1)).val x.W) ∧ Zoned Z x De gap ((gapOf B (i + 1)).val x.W)) (st : SitsOn Zr x De t c) : Zoned Zr x De (256 * (top - lift) - (arg + logit)) ((K.sums (o 2)).val x.W) := by
    have := (base h').1; have := (exp _ _ _ _ st).1; have := (sig _ _ _ _ st).1; have := hl x De h.1
    agreed [o, lines, tab, best, Planar.argument.sums, c, sums_wordOf]
  have own3 {x} (h : Given B x) (st : SitsOn Zr x De t c) (k : Spread x (nm (i + 1) "ranks") (Seats.groups B ++ [ranks']) r) : Zoned Zr x De
      ((bs * form (Ints.share.finer 8) + bonus) * 2 ^ 51 - Tensor.fix.V (r.run 0 66) [Menu.Broad.rank] 7 - (arg + t.run 186 66 - 2 ^ 51 - 2 ^ 65))
      ((K.sums (o 3)).val x.W) := by
    have := (exp _ _ _ _ st).1; have := (sig _ _ _ _ st).2 _ rd.2.2; have := hs x De h.1; have := hb x Zr De (.head _) h.1
    have := (Zoned.fix (A := ranks') (k := 7) rank (Zoned.run (sr rank k) (first := 0) (k := 66) (by omega)) Vr le_rfl (.free f1)).mono (sub (v := expert) (A := X))
    agreed [o, lines, tab, Planar.argument.sums, Planar.curve.sums, c, sums_wordOf, ranks, Ints.cell, number_at (v := rank) (by decide)]
  have f1' := F' (coarse.finer 18) (by decide); have f2' := F' (fine.finer 18) (by decide)
  have product {Z x D c} (s : SitsOn Z x D t c) := (((exp _ _ _ _ s).2 _ rd.1).mul ((exp _ _ _ _ s).2 _ rd.2.1)).spansProduct f1' f2' ⟨u1.fair, u2.fair⟩
  obtain ⟨powers, laid⟩ := product (Z := Zr) (x := ⟨0, 0, false, by simp [Spec.prime]⟩) (D := De) (c := c)
    ⟨⟨T.fair, spanT.1⟩, fun _ _ _ _ _ _ => by simp [Grid.V.at, Grid.V.bit, Cell.bits]⟩ spanT
  have dead {x} : Dark Zr x pw' X := .stores' hp (.left (T.dark Zr (f1'.off u1.fair) swap.symm.subset) u2.fair)
  have leading {x G} (a : (leader, [lead]) ∈ G) (b : (rank, ranks') ∈ G) : Is x G leads fun e => if e rank = e leader then 1 else 0 := .shows hd fun η e m => by
    have : e leader ≤ 1 := m.ok leader; rw [← m.get a, ← m.get b]; generalize e leader = l at *; interval_cases l <;> simp
  have levels {x} (k : Spread x (nm (i + 1) "ranks") (Seats.groups B ++ [ranks']) r) :
      Zoned Zr x Dn (Tensor.summed.V (leads * (r.run 78 31 - 2 ^ 30)) ranks') ((Spec.Ex.sum rank (.tie (var rank) (var leader) *
        ((ranks B (i + 1) (.on [rank])).number 78 31 - pow2 30))).val x.W) ∧
      Zoned Zr x Dn (Tensor.rename.V (r.run 78 31 - 2 ^ 30) ranks' [later]) (((ranks B (i + 1) (.on [KL.Broad.other])).number 78 31 - pow2 30).val x.W) :=
    have s v := (Zoned.run (sr v k) (first := 78) (k := 31) (by omega)).sub ((Zoned.ofNat (k := 2)).pow (k := 30))
    ⟨(((leading (.tail _ (.head _)) (.head _)).on.mul ((s rank).mono (List.cons_subset_cons _ (List.subset_append_right [_, _] _)))).over' (D := Dn) rank (Dict.valid _) .rfl f1).congr fun _ _ _ _ => by simp [pow2],
      ((moved (s _)).mono sub).congr fun _ _ _ _ => by simp [pow2]⟩
  have rule {x} (h : Given B x) (k) (le : k ≤ 7) : Zoned Zr x Dr (Tensor.fix.V ru [axis "eight" 8] k) ((weight (i + 1) "words/rule" [.num k, .on [rank]]).val x.W) :=
    (Zoned.fix (A := [axis "eight" 8]) (D := Dr) Ints.eight (.told hr (by rw [a.named, a.axles]; exact (h.1.wideLayer (layer := layer) near).arrays ([8, 8], ["rule"]) (by simp [wideLayer]) _ (.head _))
      (spells_each [(Ints.eight, [axis "eight" 8]), (rank, ranks')] rfl (List.subset_append_left [_, _] D)) ⟨rfl, fun _ _ => rfl⟩ (have : Zr.Marks [axis "eight" 8, Menu.Broad.rank] := inferInstance
        Zone.lights fun u k => .inl (List.mem_append_left D.axes k))) (Dict.valid ((Ints.eight, [axis "eight" 8]) :: Dr)) le (.free (KindZone.all _))).congr fun _ _ _ _ => by simp [weight, each, Dict.vars, vars_eq]
  have live {x v G} {n : Atom.V} (h : ShowsOn n [wideChosen layer] fun _ => 1) (m : (v, ranks') ∈ G) : Zoned Z x G n fun _ => 1 :=
    .shows h (Zone.lights fun u k => .inl (List.mem_flatMap.2 ⟨_, m, k⟩)) fun _ _ _ _ => rfl
  have ent : EntersOn t [.entry t [(t.run 155 1, 2 ^ 40 - 1 - t.run 114 40)]] fun c => [c.plane 155 * (pow2 40 - 1 - c.number 114 40)] :=
    .product fun Z x D c s => ⟨_, _, .ofPlane s (by omega), by lit, by simp [pow2]⟩
  have ent' : EntersOn nr [.entry nr [(2 * nr.run 80 1 - nr.run (0 + 39) 1 - nr.run (40 + 39) 1, 2 * nr.run 80 1 - nr.run (0 + 39) 1 - nr.run (40 + 39) 1 - 1)]]
      fun n => let e := 2 * n.plane 80 - n.plane 39 - n.plane 79; [e * (e - 1)] := .product fun Z x D c s =>
    have v := (((Zoned.ofNat (k := 2)).mul (Zoned.ofPlane s (k := 80) (by omega))).sub (Zoned.ofPlane s (k := 39) (by omega))).sub (Zoned.ofPlane s (k := 79) (by omega))
    ⟨_, _, v, v.sub (.ofNat (k := 1)), fun _ => by valued []⟩
  have ex1 : Exactly K De (cellVars c) := .tok (by simp [K, partK, Masks.Lacks]) [(expert, X)] fun _ => .rfl
  have sp := spells_with (D := De) [(expert, X)] rfl (.refl _)
  refine (Tells.table' (K := K) (H := fun x => Given B x ∧ Zoned Z x D top ((best B (i + 1)).val x.W) ∧ Zoned Z x De gap ((gapOf B (i + 1)).val x.W)) Zp [(rank, ranks'), (every, X)] (Dict.valid _) pp P ⟨pw, one_pos⟩ (by simp [Dict.vars])
      (fun x k => ((fit_part k.1.1 .rfl).free rfl f2).free rfl fun u m k _ => f1 u m k) (
    .ruleK (Z := Zr) Vr (q 0) y1.1 (free (G := [(rank, ranks')]) (by simpa [Dict.axes] using f1)) ?_ <|
    .ruleK (Z := Zr) Vr (q 1) y1.2.1 (free (G := [(rank, ranks')]) (by simpa [Dict.axes] using f1)) ?_ <|
    .table' Zr [(expert, X)] Ve (by simpa [Dict.axes]) T ⟨w, by omega⟩ (by simp [Dict.vars]) (fun x k => fit_share k.1.1.1 (fit k.1.1)) (
    .entries Ve N spanT entry_curve ex1 (fun x k => ⟨fit_share k.1.1.1.1 (fit k.1.1.1), k.2.2⟩) <|
    .entries Ve N' spanT entry_curve ex1 (fun x k => ⟨fit_share k.1.1.1.1 (fit k.1.1.1), k.2.2⟩) <|
    .table' Zr [(rank, ranks')] Vr .rfl R ⟨rw, by omega⟩ (by simp [Dict.vars]) (fun x k => fitR k.1.1.1) (
    .table' Zr [(rank, ranks')] Vr .rfl Q ⟨sw, by omega⟩ (by simp [Dict.vars]) (fun x k => fitR k.1.1.1.1) (
    .know (fun x => Given B x ∧ Fit' K Zr x De ∧ SitsOn Zr x De t c) (fun x k => ⟨k.1.1.1.1.1, fit_share k.1.1.1.1.1.1 (fit k.1.1.1.1.1), k.1.1.2.2⟩) <|
    .ownK Ve (o 0) y2.1 T.fair spanT (fun x k => ⟨k.2.2.1, (own0 k.1.1.1.1.1.2 k.2.2.2).1⟩) <|
    .entries (l := [_]) Ve ent spanT (List.forall_mem_singleton.2 (.mul (by simp) Touches.plane.left.2.1)) ex1 (fun x k => k.2.2) <|
    .ruleK (Z := Zr) V (q 2) y3 (free (G := []) nofun) ?_ <|
    .ownK Ve (o 2) y2.2.1 T.fair spanT (fun x k => ⟨k.2.2.1, (own2 k.2.1 k.1.1.1.1.1.2 k.2.2.2).1⟩) <|
    .ownK Ve (o 3) y2.2.2.1 T.fair spanT (fun x k => ⟨k.2.2.1, (own3 k.2.1 k.2.2.2 k.1.1.2.1.1).1⟩) <|
    .ruleK (Z := Zr) Ve (q 3) y2.2.2.2.1 spanT ?_ <|
    .ruleK (Z := Zr) Vr (q 4) y1.2.2.1 (spans_kind [(rank, ranks')] .rfl R.sized) ?_ <|
    .keptK (n := nm (i + 1) "powers") Ve (fineExp.form c (coarse.finer 18) * fineExp.form c (fine.finer 18)) sp hp ?_ ?_ ⟨rfl, ex1, (Planar.mul.2 ⟨.curve, .curve⟩).free⟩
      (fun x k => ⟨k.2.2.1, (Planar.mul.2 ⟨.curve, .curve⟩).sums K ▸ ((pow k.2.2.2).1.mul (pow k.2.2.2).2).1⟩) <|
    .ruleK (Z := Zr) Vr (q 6) y1.2.2.2.1 (spans_kind [(rank, ranks')] .rfl R.sized) ?_ <|
    .table' Zr [(leader, [lead]), (KL.Broad.other, [later])] Vn .rfl NR ⟨nw, by omega⟩ (by simp [Dict.vars]) (fun x k => fitN k.1.2.1) (
    .ruleK (Z := Zr) Vn (u 0) y4.1 (spans_kind [(leader, [lead]), (KL.Broad.other, [later])] .rfl NR.sized) ?_ <|
    .ruleK (Z := Zr) Vn (u 1) y4.2.1 (spans_kind [(leader, [lead]), (KL.Broad.other, [later])] .rfl NR.sized) ?_ <|
    .entries (l := [_]) Vn
      ent'
      (spans_kind [(leader, [lead]), (KL.Broad.other, [later])] .rfl NR.sized)
      (List.forall_mem_singleton.2 (.mul (by simp) Touches.plane.right.2.2.left.2.1))
      (.tok (by simp [K, partK, Masks.Lacks]) [_, _] fun _ => .rfl) (fun x k => ⟨fitN k.1.1.2.1, k.2.2⟩) <|
    .ruleK (Z := Zr) Vr (u 3) y1.2.2.2.2.1 (spans_kind [(rank, ranks')] .rfl R.sized) ?_ <|
    .ruleK (Z := Zr) Vr (u 4) y1.2.2.2.2.2.1 (spans_kind [(rank, ranks')] .rfl Q.sized) ?_ <|
    .ruleK (Z := Zr) Vr (u 5) y1.2.2.2.2.2.2.1 (spans_kind [(rank, ranks')] .rfl Q.sized) ?_ <|
    .keptK (Z := Z) (K := K) (n := nm (i + 1) "given") (Dict.valid ((chosen, ranks') :: D)) ((KL.Broad.parts B (i + 1) chosen).number 0 16) (spells_with [(chosen, ranks')] rfl (.refl _)) G (G.laid Z .rfl)
      (spans_kind [(chosen, ranks')] .rfl .rfl) ⟨rfl, .tok (by simp [K, partK, Masks.Lacks]) [_] fun _ => .rfl, Planar.number.free⟩ ?_ <| .nil ?_)
      (by simp [NR.hashed])) (by simp [Q.hashed])) (by simp [R.hashed])) fun _ => ?_) (by simp [P.hashed])).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · rintro x ⟨⟨h, -⟩, ⟨k, -⟩, -⟩
    have a := (Zoned.ofPlane (P.sits Zp [(rank, ranks'), (every, X)] k ((swap.cons _).trans (.of_eq (by simp [Dict.axes]; rfl))).subset) (k := 0) (by omega)).mono
      (E := (every, X) :: Dr) (List.Perm.swap ..).subset
    have := (a.over' every (Dict.valid _) swap f2).inside (Y := Zr) Zone.inside_without
    exact ⟨fitR h, (wears_summed Zp (P.wears Zp (.run P.fair)) pe).sub_left .ofNat, by agreed [q, ranking, picks, hot, unmasked]⟩
  · rintro x ⟨⟨h, -⟩, ⟨k, -⟩, -⟩
    have a := pick expert rank k; have := (a.mul (mark hn)).over expert Vre swap (dim hn a.fair) (gate h)
    exact ⟨fitR h, (wears_summed Zp ((P.wears Zp (.run P.fair)).mul_left (.shows hn) (.inl rfl) nofun) pe).sub_left .ofNat, by agreed [q, ranking, picks, K, mask_expert]⟩
  · rintro x ⟨-, h, -, st⟩
    have := (Zoned.ofPlane st (k := 155) (by omega)).over expert Ve swap (T.dark Zr (.run T.fair (by omega)) swap.symm.subset) (gate h)
    exact ⟨fit h, (wears_summed Zr (T.wears Zr (.run T.fair)) pe).sub_left .ofNat, by agreed [q, ranking, lines, tab, c, K, mask_expert]⟩
  · rintro x ⟨⟨⟨⟨⟨-, ⟨k, -⟩, -⟩, -⟩, -⟩, -⟩, h, f, st⟩
    have := (((pick expert rank k).mul (mark hn')).mono (E := (rank, ranks') :: De) (List.Perm.swap ..).subset).over' (A := ranks') rank (Dict.valid _) .rfl f1
    exact ⟨f, (this.subForm (.ofPlane st (by omega)) .run).imp_right (·.congr fun _ _ _ _ => by valued [q, ranking, lines, tab, c, picks, unmasked])⟩
  · rintro x ⟨⟨⟨⟨⟨-, ⟨k, -⟩, -⟩, -⟩, ⟨k', -⟩, sr'⟩, -⟩, h, f, st⟩
    have st' : SitsOn Zr x Dre t c := st.mono (List.cons_subset_cons _ sub)
    have := (sig _ _ _ _ st').2 _ rd.2.2; have a := (pick expert rank k).mul (mark hn')
    have ru f k (le : f + k ≤ 252) := Zoned.run st' (first := f) (k := k) (w ▸ le); have pl k (le : k < 252) := Zoned.ofPlane st' (k := k) (w ▸ le)
    have two k : Zoned Zr x Dre (2 ^ k) fun _ => ((2 : ℕ) : ℤ) ^ k := Zoned.ofNat.pow
    have b := (ru 186 66 (by omega)).add ((two 69).mul (this.add ((two 12).mul ((((ru 24 16 (by omega)).sub (two 15)).add (two 30)).add ((two 16).mul
      ((((pl 40 (by omega)).add (ru 42 12 (by omega))).sub (pl 41 (by omega))).sub (ru 54 12 (by omega))))))))
    have one := (a.mul b).over expert Vre swap (.left (dim hn' (pick expert rank k).fair) b.fair) (gate h)
    have step := (moved ((Zoned.run (sr _ k') (first := 0) (k := 66) (by omega)).add (.ofNat (k := 1)))).mono
      (E := (KL.Broad.other, [later]) :: Dr) (List.cons_subset_cons _ sub)
    have two' := ((Is.shows (g := fun e => if e rank ≤ e KL.Broad.other ∧ e KL.Broad.other < 7 then 1 else 0) hbl fun η e m => by
      simp [eight_apart m (.tail _ (.head _)) (.head _)]).on.mul step).over' (A := [later]) KL.Broad.other (Dict.valid _) .rfl (KindZone.all _) |>.congr
      fun _ e m _ => margins (m.ok rank)
    refine ⟨fitR h, ((one.sub (two'.add Zoned.ofNat.pow)).subForm (Zoned.ofNat.pow.mul ((Zoned.run sr' (by omega)).add (Zoned.ofNat.pow.mul (.run sr' (by omega)))))
      (by form_on)).imp_right (·.congr fun _ e m _ => ?_)⟩
    valued [q, ranking, lines, tab, c, picks, K, mask_expert, Planar.curve.sums, ranks, Ints.cell, Masks.sums_is, tok, each, Dict.vars, List.map, nm]
    simp only [show (8 * 2 ^ 66 : ℤ) = 2 ^ 69 by norm_num]; ring_nf
  · exact covers_tok hp.1.1.2.1 (laid.trans ((T.axes' Zr).trans (.append_left _ (by simpa using swap))))
  · exact powers
  · rintro x ⟨⟨⟨⟨⟨⟨-, ⟨k, -⟩, -⟩, -⟩, -, sr'⟩, -⟩, h, f, st⟩, hw⟩
    have a := (pick expert rank k).mul (mark hn'); have b := (hw.on sp powers.1).mono (E := Dre) (List.cons_subset_cons _ sub)
    have one := (a.mul b).over expert Vre swap (.left (dim hn' (pick expert rank k).fair) b.fair) (gate h)
    exact ⟨fitR h, (one.subForm (.run sr' (by omega)) .run).imp_right (·.congr fun _ _ _ _ => by valued [q, ranking, lines, tab, c, picks, K, mask_expert, held, ranks])⟩
  · rintro x ⟨⟨⟨⟨⟨-, ⟨k, -⟩, -⟩, -⟩, h, -⟩, -⟩, -, sn⟩
    obtain ⟨a, b⟩ := levels k
    exact ⟨fitN h, (Zoned.subForm (D := Dn) ((Zoned.ofNat.pow.add (Zoned.ofNat.mul b)).sub (Zoned.ofNat.mul a)) (.run sn (by omega)) .run).imp_right (·.congr fun _ _ _ _ => by valued [u, sharing, K, unmasked (v := rank), nears])⟩
  · rintro x ⟨⟨⟨⟨⟨-, ⟨k, -⟩, -⟩, -⟩, h, -⟩, -⟩, -, sn⟩
    obtain ⟨a, b⟩ := levels k
    exact ⟨fitN h, (Zoned.subForm (D := Dn) ((Zoned.ofNat.pow.add (Zoned.ofNat.mul b)).sub (Zoned.ofNat.mul a)) (.run sn (by omega)) .run).imp_right (·.congr fun _ _ _ _ => by valued [u, sharing, K, unmasked (v := rank), nears])⟩
  · rintro x ⟨⟨⟨⟨⟨-, -, sr'⟩, -⟩, h, -⟩, -⟩, -⟩
    exact ⟨fitR h, (Zoned.subForm (D := Dr) (((rule h 0 (by omega)).add ((rule h 1 (by omega)).mul (.run sr' (by omega)))).add ((rule h 2 (by omega)).mul (.run sr' (by omega))))
      (.run sr' (by omega)) .run).imp_right (·.congr fun _ _ _ _ => by valued [u, sharing, ranks])⟩
  · rintro x ⟨⟨⟨⟨⟨-, ⟨k, -⟩, sr'⟩, -, ss⟩, h, -, st⟩, hw⟩, ⟨kn, -⟩, -⟩
    have w3 := rule h 3 (by omega); have w4 := rule h 4 (by omega); have w5 := rule h 5 (by omega); have w6 := rule h 6 (by omega)
    have all := ((hw.on sp powers.1).over expert Ve swap dead (gate h)).mono (E := Dr) sub
    have scores := ((Zoned.run sr' (first := 132) (k := 24) (by omega)).over' (A := ranks') rank Vr .rfl f1).mono (E := Dr) sub
    let G : Dict := [(leader, [lead]), (KL.Broad.other, [later])]
    have near := Zoned.ofPlane (NR.sits Zr G kn (.refl _)) (k := 80) (by omega)
    have power := moved (Zoned.run (sr _ k) (first := 109) (k := 23) (by omega))
    have nearer := ((((leading (G := G ++ Dr) (.head _) (by simp [G, Dr])).on.mul (Is.shows (g := fun e => if e leader ≤ e KL.Broad.other then 1 else 0) hu fun η e m => by
      simp [eight_apart (a := axis "leader" 2) m (.head _) (.tail _ (.head _))]).on).mul (near.mono (by included [G, Dr, D]))).mul (power.mono (by included [G, Dr]))).sums' (A := [lead, later]) G
      (Dict.valid _) .rfl (KindZone.all [lead, later]) |>.congr fun _ _ _ _ => near_sum
    have total := ((Zoned.run ss (first := 16) (k := 56) (by omega)).add (.run ss (first := 72) (k := 56) (by omega))).add (.ofNat (k := 1))
    have first := ((w3.add (w4.mul all)).add (w5.mul scores)).subForm total (by form_on)
    refine ⟨fitR h, first.1.add_left (w6.mul nearer).fair, (first.2.add (w6.mul nearer)).congr fun _ e m _ => ?_⟩
    valued [u, sharing, KL.Broad.parts, K, mask_expert, unmasked (v := rank), held, ranks, Ints.cell, tok, each, Dict.vars, List.map, nm]
  · rintro x ⟨⟨⟨⟨⟨-, -, sr'⟩, -, ss⟩, h, -⟩, -⟩, -⟩
    have a := Zoned.run ss (first := 16) (k := 56) (by omega); have b := (Zoned.ofNat (k := 2)).pow (k := 32).mul (.run sr' (first := 132) (k := 24) (by omega))
    have d := (Zoned.run ss (first := 0) (k := 16) (by omega)).mul ((a.add (.run ss (first := 72) (k := 56) (by omega))).add (.ofNat (k := 1)))
    exact ⟨fitR h, ((Wears.run Q.fair).sub_left b.fair).add_right d.fair, (d.add (a.sub b)).congr fun _ _ _ _ => by valued [u, sharing, KL.Broad.parts, ranks, pow2]⟩
  · rintro x ⟨⟨⟨⟨-, ⟨k, -⟩, -⟩, h, -⟩, -⟩, -⟩
    have := (Zoned.run (Q.sits Zr [(chosen, ranks')] k (.refl _)) (first := 0) (k := 16) (by omega)).inside (Y := Z) Zone.inside_without
    exact ⟨(fit_part h.1 .rfl).cons (.masked (h.1.gate_chosen (layer := layer))), ((this.mul (live h2 (.head _))).congr fun _ _ _ _ => by valued []).1⟩
  · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨-, ⟨k, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hg⟩
    refine ⟨fun u v U => ?_, a.m ▸ hg⟩
    exact (Zoned.renameOne (A := [axis "wide_expert" 32]) (u := Menu.share) (w := owner) ((((pick v u k).mul (mark hn')).inside Zone.inside_without).mul (live h3 (.tail _ (.head _)))) U
      Names.bare rfl fun k _ => (KindZone.all [Menu.share] : ∀ u ∈ _, _) _ (.head _) k).congr fun _ _ _ _ => by simp
  · refine .masked (q := lines B (i + 1)) (.head _) Ve T.fair spanT ⟨rfl, w.symm⟩ sp ?_ fun x ⟨⟨⟨h, h'⟩, _⟩, given⟩ => ⟨fit_share h.1 (fit h), fun _ η e m inn on' => ?_⟩
    · simp only [lines, tab, List.forall_mem_cons, List.forall_mem_append]
      exact ⟨ex1.sub (.refl _), y2.1.2.sub (.refl _), ex1.sub (Planar.free (c := c) (by simp [c])), y2.2.1.2.sub (.refl _), y2.2.2.1.2.sub (.refl _),
        fun z m => ex1.sub (entry_curve z m).planar.free, fun z m => ex1.sub (entry_curve z m).planar.free⟩
    have st : SitsOn Zr x De t c := T.sits Zr [(expert, X)] (given _ (.head _)) (by simpa [Dict.axes] using swap.subset)
    have kr := given (.table r _ _) (by simp; tauto)
    simp only [List.forall_mem_cons, List.forall_mem_append] at on'
    obtain ⟨a0, a1, a2, -, -, a3, a4, -, a5, a6, -⟩ := on'
    refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 (w ▸ (st.bits_at m inn).1 (a0 rfl) :), nofun⟩
    have b4 := ent.own st m inn (List.forall_mem_singleton.2 a4.1)
    have cu {C : Ints.Placed} : (C.rules c).map K.sums = C.rules c := (List.map_congr_left fun z k => (entry_curve z k).planar.sums K).trans (List.map_id _)
    simp only [lines, tab, List.map_cons, List.map_append, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨((own0 h' st).1.zero_at m inn).1 (a3 rfl), b4 _ (.head _), ((own2 h h' st).1.zero_at m inn).1 (a5 rfl), ((own3 h st kr).1.zero_at m inn).1 (a6 rfl),
      cu ▸ N.own st m inn a1, cu ▸ N'.own st m inn a2⟩
  · simp only [masked_iff, rankRules, lines, ranking, sharing, tab, q, o, u, List.take, List.drop, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun ⟨p, q0, q1, t, c1, c2, r, s, o0, o1, q2, o2, o3, q3, q4, q5, q6, n, u0, u1, u2, u3, u4, u5, u6⟩ =>
      ⟨⟨⟨o0, o1, o2, o3, c1, c2⟩, t⟩, ⟨⟨q0, q1, q2, q3, q4, q5, q6⟩, r, p⟩, ⟨u0, u1, u2, u3, u4, u5, u6⟩, n, s⟩,
      fun ⟨⟨⟨o0, o1, o2, o3, c1, c2⟩, t⟩, ⟨⟨q0, q1, q2, q3, q4, q5, q6⟩, r, p⟩, ⟨u0, u1, u2, u3, u4, u5, u6⟩, n, s⟩ =>
      ⟨p, q0, q1, t, c1, c2, r, s, o0, o1, q2, o2, o3, q3, q4, q5, q6, n, u0, u1, u2, u3, u4, u5, u6⟩⟩
end Readable.Direct.Broader
