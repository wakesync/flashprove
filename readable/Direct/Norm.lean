-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The norms are those of KL.Ten. -/
import Direct.NormParts
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model
set_option linter.unusedSectionVars false
variable [Setting] [Booked] [M : Model] {N : Ten.Norm}
attribute [local simp] Ten.Norm.times Ten.Norm.divisor Ten.Norm.roots Ten.Norm.scale Ten.Norm.stream Ten.Norm.rest Ten.Norm.inner Ten.innerTable
  Ten.choice Llama.shares Ints.cell Ints.held Ints.tab siteKey siteGroups siteWidth Ten.site Ten.onChannels
theorem Is.middle {x D b} : Is x D (middle.V b) fun _ => 2 ^ (b - 1) + 4 := Is.ofNat.pow.add .ofNat
variable (B : Batch) [Seats B] (i : ℕ)
structure _root_.Readable.Model.Stream.V.Is (s : Stream.V) (N : Ten.Norm) (x : Both) : Prop where
  carry : Named x (cellName i "carry") (Seats.groups B) s.carry
  stream : Named x (cellName i "stream/x") (Seats.groups B ++ [channels]) s.x
  features : Named x (cellName i "stream/features") (Seats.groups B ++ [features M.settings.code]) s.features
  capped : Direct.Is x (Seats.dict B) s.capped ((N.capped B i).val x.W)
def outerKeys := ["outer/length", "outer/scale", "stream", "stream/rest", "carry", "stream/x", "stream/features"]
theorem Does.outerNorm {name V} (key : String) (hN : M.settings.outer i = N) (z : N.less = 0 ∧ N.lower = 0) (ok : N.ok (M.settings.code.bits + 3)) :
    let b := M.settings.code.bits + 3
    Does (outerNorm.V name V N) fun s l => Tells (Named · (cellName i key) (Seats.groups B ++ [channels]) V) l (outerKeys.map (cellName i))
      (fun x => (N.outer B i b key).Hold x.W ∧ x.Zero (Ten.features B i M.settings.code "stream/features" "stream" (3 - N.less)))
      [N.rest B i b key] (s.Is B i N) ∧ (∃ c, Clamps l c ∧ Site B l i 0 s.rest c) ∧ s.x.axes = tokens ++ channels ∧ ∀ u ∈ s.hashed, Idle l u := by
  intro b; have hb : b = M.settings.code.bits + 3 := rfl
  have top : N.top ≤ b := by simp [Ten.Norm.ok] at ok; omega
  refine (normWords B i "outer" key).bind fun (r, s) l ⟨words, quiet, idle, F⟩ => .one .zeroProduct fun _ _ => .one .rule fun _ _ => ?_
  dsimp only at words idle F ⊢
  have bare := Seats.bare_with B channels; have ne : channels ≠ [] := List.cons_ne_nil _ _
  refine .one (.byToken (cellName i "stream") (Seats.groups B ++ [channels]) bare ne) fun c C =>
    .one (.byToken (cellName i "stream/rest") (Seats.groups B ++ [channels]) bare ne) fun t T => ?_
  have u := F.width; have v := C.width; have w := T.width; simp [← hb] at u v w
  fields [F.field, C.field, T.field, ← hb]; runs; rw [show b - 3 = M.settings.code.bits from rfl]
  refine (Does.clamp N (first := N.shift + N.top) (by fields [T.field]) (by omega)).bind fun y k ⟨E, ⟨_, clamps⟩, past⟩ =>
    .one .own fun _ _ => .one .rule fun _ _ => .one (.store (cellName i "carry") (Seats.groups B) (Seats.bare_with B [])) fun carry ⟨⟨a, p⟩, hc⟩ =>
    .one (.store (cellName i "stream/x") (Seats.groups B ++ [channels]) bare) fun X ⟨⟨a', p'⟩, hx⟩ =>
    (encoded B i _ "stream/features" "stream" C.good (by omega)).bind fun f j ⟨calm, coded⟩ => .pure ⟨?_, ⟨_,
      quiet.append (clamps.append (c' := []) (by simpa [Clamps] using calm)), by simp, by simp [hN]; omega, ?_⟩, a', ?_⟩
  rotate_left
  · unfold siteCount; simpa [hN] using T.clamped (by omega)
  · simp only [List.forall_mem_cons]
    exact ⟨idle.1.mono (List.subset_append_left ..), idle.2.mono (List.subset_append_left ..), ⟨cellName i "stream", _, by simp; tauto, by simp⟩, nofun⟩
  let D : Dict := (Ten.channel, channels) :: Seats.dict B; have sub : Seats.dict B ⊆ D := List.subset_cons_self ..
  have V := Dict.valid (Seats.dict B); have U := Dict.valid D; let R := N.rest B i b key
  have width : t.table.width = R.width := by simp [R]; omega
  let y k := (N.outer B i b key).zero.reverse.getD k 0
  refine (Tells.append words (fun _ => id) (List.nil_subset _) <| .entry (.product (z := fun c => c.number (N.m + 2 * N.root + 56) N.spill *
      (Ints.pow2 24 - 1 - c.number (N.m + 2 * N.root + 32) 24)) fun x D c s =>
        ⟨_, _, .run s (by omega), (Is.ofNat.pow.sub .ofNat).sub (.run s (by omega)), fun _ => by simp [Ints.pow2, -mul_eq_mul_left_iff]; ring_nf⟩)
      V (fun _ h => h.2.2) <| .rule V (y 3) ?_ <| .table U (spells_one B) C.good (Seats.covers_one B C.good.axes.1 C.axes) v
      (.table U (spells_one B) T.good (Seats.covers_one B T.good.axes.1 T.axes) width
      (.enters E U (fun _ h => h.2.2) <| .own U (y 5) ?_ <| .rule U (y 0) ?_ <|
        .kept V (spells_tok B) (Seats.covers_tok B (a ▸ p.1) (.of_eq a)) ((Ten.Norm.scale B i "outer").number (N.m + 2 * N.root + 32) 24) ?_ <|
        .kept U (spells_one B) (Seats.covers_one B (a' ▸ p'.1) (.of_eq a')) (2 * (Ten.Norm.stream B i).number 0 b - Ints.pow2 b - .num (2 ^ 3 - 1)) ?_ <|
        .append coded (fun _ h => h.1.1.1.2.1) (List.nil_subset _) (.nil ?_))
      fun _ => ⟨R, .head _, D, U, ⟨rfl, width.symm⟩, spells_one B, ?_⟩) (by simp [C.hashed])).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · rintro x ⟨-, _, _⟩; agree [y, R, Ten.Norm.outer, Rules.all, z]
  · rintro x ⟨⟨⟨h, -, s⟩, -, _⟩, -, t⟩
    have := h.is (spells_one B (v := Ten.channel)); have := s.mono sub; have := past _ _ _ t; have := Is.middle (x := x) (D := D) (b := b)
    agree [y, R, Ten.Norm.outer, Rules.all, z]
  · rintro x ⟨⟨-, -, _⟩, -, _⟩; agree [y, R, Ten.Norm.outer, Rules.all, z, Nat.sub_sub_self top]
  · rintro x ⟨⟨⟨-, -, _⟩, -⟩, -⟩; refine .of_has ?_ hc; agree []
  · rintro x ⟨⟨⟨-, -, _⟩, -⟩, -⟩; have := Is.middle (x := x) (D := D) (b := b); refine .of_has ?_ hx; agree [hb]
  · rintro x ⟨⟨⟨⟨⟨⟨-, -, s⟩, -⟩, -⟩, h⟩, h'⟩, h''⟩
    exact ⟨h, h', h'', (Is.added fun j m => .run s (by simp at m; omega)).congr fun _ _ _ => by simp [Ten.Norm.capped, z, sum_map_range]; ring_nf⟩
  · rintro x ⟨⟨⟨h, -, s⟩, -, _⟩, given⟩ - η e m o
    have t := Spread.sits (given _ (.head _)) T.good (spells_one B (v := Ten.channel))
    have := h.is (spells_one B (v := Ten.channel)); have := s.mono sub; have := past _ _ _ t; have := Is.middle (x := x) (D := D) (b := b)
    simp only [List.forall_mem_cons, List.forall_mem_append] at o
    exact at_iff.2 ⟨List.forall_mem_append.2 ⟨E.own t m o.2.1, List.forall_mem_singleton.2 ((Is.zero_at (by agree [z, R]) m).1 (o.2.2.1 rfl))⟩,
      List.forall_mem_singleton.2 (width ▸ (t.bits_at m).1 (o.1 rfl) :), nofun⟩
  · simp [x.hold_iff, y, R, Ten.Norm.outer, Rules.all, z, or_imp, forall_and, ← add_assoc]; tauto
theorem Is.relabel {x D f key} {t : Grid.V} (G : t.Good) (h : Is x D (Grid.field.V t key) f) (name) :
    Is x D (Grid.field.V { t with table := { t.table with name } } key) f :=
  have k (t : Grid.V) (G : t.Good) : Has (Grid.field.V t key) x.θ _ := .form G ⟨by simp, fun p => by split <;> simp⟩
  have y := k { t with table := { t.table with name } } ⟨G.1, G.2, G.3, G.4, G.5, G.6⟩
  ⟨y.1, fun η e m => (y.2 η m.range).trans (((k t G).2 η m.range).symm.trans (h.2 η e m))⟩
variable (L : Model.Layer)
structure _root_.Readable.Model.Inner.V.Is (r : Inner.V) (x : Both) : Prop where
  inputs : List.Forall₂ (fun (a : Atom.V) key => Named x (cellName i key) (Seats.groups B ++ [features L.code]) a) r.inputs
    ("inner/features" :: L.router.toList.map fun _ => "routed/features")
  chosen : ∀ R ∈ L.router, Direct.Is x ((Ten.expert, owner :: expert) :: Seats.dict B) r.chosen (((Ten.choice B i).plane R.gap).val x.W)
def innerKeys := ["inner/length", "inner/scale", "inner", "inner/features"] ++
  L.router.elim [] fun _ => ["inner/x", "share", "choice", "routed/features"]
set_option maxHeartbeats 800000 in
theorem Does.innerNorm [Stands Ten.expert (share :: expert) 15] {name V} (hL : M.settings.block i = L) (z : L.inner.less = 0) (ok : L.inner.ok (L.code.bits + 3))
    (router : ∀ R ∈ L.router, (R.ok ∧ R.half.own = 0) ∧ Booked.has s!"{name}/router" ⟨.weight, i, "router"⟩ [share :: expert, channels]) :
    let N := L.inner; let b := L.code.bits + 3
    Does (innerNorm.V name L V) fun r l => Tells (fun x => Named x (cellName i "middle") (Seats.groups B ++ [channels]) V ∧
        ∀ j ≤ Ten.expert.top, x.W ⟨.data, 0, "number"⟩ [j] = j) l ((innerKeys L).map (cellName i))
      (fun x => ((N.words B i "inner" "middle" 0).Hold x.W ∧ (Ten.innerTable L B i).own.Hold x.W ∧
        x.Zero (Ten.features B i L.code "inner/features" "inner" (N.shift + (3 - N.less)))) ∧ ∀ R ∈ L.router, (R.rules B i).Hold x.W ∧
        x.Zero (Ten.features B i (R.code L.code) "routed/features" "inner" (N.shift + (b - N.less) + N.excess + 1 + R.cut L.code)))
      [Ten.innerTable L B i] (r.Is B i L) ∧ (∃ c, Clamps l c ∧ Site B l i 2 r.table c) ∧ r.inputs.length = (Model.halves L).length ∧ ∀ u ∈ r.hashed, Idle l u := by
  intro N b; have hb : b = L.code.bits + 3 := rfl; have hN : N = L.inner := rfl
  have top : N.top ≤ b := by simp [Ten.Norm.ok] at ok; rw [hN]; omega
  refine (normWords B i "inner" "middle").bind fun (r, s) l ⟨words, quiet, idle, F⟩ => ?_
  dsimp only at words idle F ⊢
  have bare := Seats.bare_with B channels
  refine .one (.byToken (cellName i "inner") (Seats.groups B ++ [channels]) bare (List.cons_ne_nil _ _)) fun t T => ?_
  have u := F.width; have w := T.width; simp [← hb, ← hN] at u w
  fields [F.field, T.field "low", T.field "code", ← hb, ← hN]; runs; rw [show b - 3 = L.code.bits from rfl, Nat.sub_sub_self top]
  refine (Does.clamp N (first := N.shift + b) (by fields [T.field]; rfl) (by omega)).bind fun y k ⟨E, ⟨_, clamps⟩, past⟩ => .one .own fun _ _ =>
    (encoded B i _ "inner/features" "inner" T.good (by omega)).bind fun f j ⟨calm, coded⟩ => ?_
  let D : Dict := (Ten.channel, channels) :: Seats.dict B; have sub : Seats.dict B ⊆ D := List.subset_cons_self ..
  have V' := Dict.valid (Seats.dict B); have U := Dict.valid D; let I := Ten.innerTable L B i
  have code : ∀ R ∈ L.router, R.code L.code = L.code := fun R m => by simp [Ten.Router.code, Ten.Half.narrow, (router R m).1.2]
  have width : t.table.width = I.width := by cases h : L.router <;> simp [I, h, z, code, hb, hN] at w ⊢ <;> omega
  have site {l} (m : _ ∈ l) : Site B l i 2 t (clampOf N t (N.shift + (b - N.top)) (N.shift + b) ++ []) :=
    ⟨m, by rw [width]; simp [hL, I, Function.comp_def], by unfold siteCount; simpa [hL, z] using T.clamped (N := N) (top := N.shift + (b - N.top)) (first := N.shift + b) (by omega)⟩
  have cover := Seats.covers_one B T.good.axes.1 T.axes; let y k := I.own.zero.reverse.getD k 0
  have early := And.intro (fun k => idle.1.mono (List.subset_append_left l k)) fun k => idle.2.mono (List.subset_append_left l k)
  have facts x (h : Named x (cellName i "middle") (Seats.groups B ++ [channels]) V) (q : Sits x (Seats.dict B) s (Ten.Norm.scale B i "inner"))
      (p : Sits x D t I.cell) := And.intro (h.is (spells_one B (v := Ten.channel))) <| And.intro (q.mono sub) <| And.intro (past _ _ _ p) (Is.middle (x := x) (D := D) (b := b))
  rcases h : L.router with _ | R
  · refine .pure ⟨(Tells.append words (fun _ => And.left) (List.nil_subset _) <| .table U (spells_one B) T.good cover width
      (.enters E U (fun _ h => h.2.2) <| .own U (y 0) ?_ <| .append coded (fun _ h => h.2.1) (List.nil_subset _) (.nil fun x k => ⟨by simpa [h] using k.2, by simp [h]⟩))
      fun _ => ⟨I, .head _, D, U, ⟨rfl, width.symm⟩, spells_one B, ?_⟩).mono (fun _ => id) (by simp [innerKeys, h]) (fun x _ => ?_) fun _ => id,
      ⟨_, quiet.append (clamps.append (c' := []) (by simpa [Clamps] using calm)), site (by simp)⟩, by simp [Model.halves, h], by simp [early]⟩
    · rintro x ⟨⟨⟨a, -⟩, -, q⟩, -, p⟩; obtain ⟨_, _, _, _⟩ := facts x a q p; agree [y, I, h, z, hb, hN]
    · rintro x ⟨⟨⟨a, -⟩, -, q⟩, given⟩ - η e m o
      have p := Spread.sits (given _ (.head _)) T.good (spells_one B (v := Ten.channel)); obtain ⟨_, _, _, _⟩ := facts x a q p
      simp only [List.forall_mem_cons, List.forall_mem_append] at o
      have := (Is.zero_at (f := (y 0).val x.W) (by agree [y, I, h, z, hb, hN]) m).1 (o.2.2.1 rfl)
      refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 (width ▸ (p.bits_at m).1 (o.1 rfl) :), nofun⟩
      simpa [y, I, h, z, or_imp, forall_and, -Ex.val_sub] using And.intro (E.own p m o.2.1) this
    · simp [x.hold_iff, y, I, h, z, hb, hN, or_imp, forall_and]; tauto
  obtain ⟨⟨ok, -⟩, booked⟩ := router R h; have code := code R h; rw [h] at T; simp [h] at w
  have reads : R.sigmoid.ok ∧ R.share.reads R.sigmoid.low R.sigmoid.gates.length := by
    simp [Ten.Router.ok, Ints.Curve.scan, Ints.Curve.reads] at ok; tauto
  have size := Stands.size (v := Ten.expert) (A := share :: expert); rw [Ten.expert_size] at size
  refine .assoc <| .one (.store (cellName i "inner/x") (Seats.groups B ++ [channels]) bare) fun X ⟨⟨a, p⟩, hx⟩ => .pure_bind <| .one .weight fun G ⟨name, good, _⟩ =>
    .one (.words (cellName i "share") (Seats.groups B) (Seats.bare_with B [])) fun c ⟨C, ca⟩ =>
    (curveRules R.placed rfl C reads.1).bind fun (best, form) n ⟨⟨calm', curve⟩, values⟩ => .assoc <| .made (makes_counting Names.bare) fun number counts => .pure_bind <|
    .one (.words (cellName i "choice") (Seats.groups B ++ [share :: expert]) (Seats.bare_with B _)) fun o ⟨O, oa⟩ =>
    .one .zeroProduct fun _ _ => .one .rule fun _ _ => .one .rule fun _ _ => .one .own fun _ _ => ?_
  have v := O.width; simp at v
  fields [T.field, O.field, Option.toList, ← hb, ← hN]; runs; rw [Nat.add_sub_cancel_left]
  refine (encoded B i _ "routed/features" "inner" T.good (by omega)).bind fun f' j' ⟨calm'', coded'⟩ => .pure ⟨?_, ⟨_,
    quiet.append (clamps.append (c' := []) (calm.append (c' := []) (calm'.append (c' := []) (by simpa [Clamps] using calm'')))), site (by simp)⟩,
    by simp [Model.halves, h], ?_⟩
  swap
  · simp only [List.forall_mem_cons]
    exact ⟨early.1 _, early.2 _, ⟨cellName i "share", _, by simp; tauto, by simp⟩, ⟨cellName i "choice", _, by simp; tauto, by simp⟩, nofun⟩
  let A : Dict := (Ten.expert, share :: expert) :: Seats.dict B; have S := Dict.valid A; let q k := (R.rules B i).zero.getD k 0
  refine (Tells.append words (fun _ => And.left) (List.nil_subset _) <| .table U (spells_one B) T.good cover width
      (.enters E U (fun _ h => h.2.2) <| .own U (y 2) ?_ <| .append coded (fun _ h => h.2.1) (List.nil_subset _) <|
        .kept U (spells_one B) (Seats.covers_one B (a ▸ p.1) (.of_eq a)) (2 * I.cell.number N.shift b - Ints.pow2 b - .num (2 ^ 3 - 1)) ?_ <|
        .weight good (name ▸ booked) <| .table V' (spells_tok B) C.good (Seats.covers_tok B C.good.axes.1 ca) (w := R.placed.last)
          (by simp [C.width, curveFields, Ints.Placed.last, Ints.Placed.place, Ten.Router.placed]; omega)
        (.enters curve V' (fun _ h => h.2.2) <| .table S (spells_one B) O.good (Seats.covers_one B O.good.axes.1 oa) v
          (.entry (.product (z := fun c => c.plane R.gap * c.number 0 R.gap) fun x D c s => ⟨_, _, .run s (by omega), .run s (by omega), by simp⟩)
            S (fun _ h => h.2.2) <| .rule V' (q 1) ?_ <| .rule S (q 2) ?_ <| .own U (y 0) ?_ <|
            .append coded' (fun _ h => h.1.1.1.1.1.2.1) (List.nil_subset _) (.nil ?_)) (by simp [O.hashed])) (by simp [C.hashed]))
      fun _ => ⟨I, .head _, D, U, ⟨rfl, width.symm⟩, spells_one B, ?_⟩).mono (fun _ => id) (by simp [innerKeys, h]) (fun x _ => ?_) fun _ => id
  · rintro x ⟨⟨⟨a, -⟩, -, q⟩, -, p⟩; obtain ⟨_, _, _, _⟩ := facts x a q p; agree [y, I, h, z, hb, hN]
  · rintro x ⟨⟨⟨⟨a, -⟩, -, q⟩, -, p⟩, -⟩; obtain ⟨_, _, _, _⟩ := facts x a q p; refine .of_has ?_ hx; agree [I, hb]
  · rintro x ⟨-, -, s⟩; have := (Is.run s v.ge).sum _ S; agree [q, Ten.Router.rules]
  · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨-, data⟩, -⟩, -⟩, -⟩, hX⟩, hG⟩, -, s⟩, -, s'⟩
    have num : Is x A number ((datum "number" [Ten.expert]).val x.W) := .shows counts fun η e m => by
      simp [datum, Nemotron.each, data _ (m.ok _), ← m.get (.head _)]
    have := ((num.mul (.run s' v.ge)).sum _ S).mono (List.subset_cons_self (Ten.expert, share :: expert) _)
    have := ((hX.is ((spells_one B (v := Ten.channel)).mono (by simp [A]))).mul (hG.is (ixs := Nemotron.each [Ten.expert, Ten.channel])
      (.one (by simp [A]) (.one (.head _) .nil)))).sum Ten.channel (Dict.valid ((Ten.channel, channels) :: A))
    have := (values x _ _ (s.mono (List.subset_cons_self (Ten.expert, share :: expert) _))).1
    rw [size]; agree [q, Ten.Router.rules, Ints.weight]
  · rintro x ⟨⟨⟨⟨⟨⟨-, -, _⟩, -⟩, hX⟩, -⟩, -, s⟩, -⟩
    have := hX.is (spells_one B (v := Ten.channel)); have := (values x _ _ (s.mono sub)).2 _ reads.2
    agree [y, I, h, z, hb, hN, code]
  · rintro x ⟨⟨⟨⟨⟨⟨-, a⟩, -⟩, -⟩, -⟩, -, s⟩, a'⟩
    refine ⟨by simpa [h] using ⟨a, a'⟩, fun _ m => ?_⟩
    cases h.symm.trans m
    have stays {C : Axes} (n : share ∉ C) : C.map (newName [share] [owner]) = C :=
      (List.map_congr_left fun a m => by simp [newName, beq_false_of_ne (ne_of_mem_of_not_mem m n)]).trans C.map_id
    have apart := List.nodup_cons.1 (show (share :: (expert ++ (Seats.dict B).axes)).Nodup from S.nodup)
    refine ((Is.relabel O.good (by fields [O.field]; exact Is.run s v.ge) _).rename Names.bare Names.bare (by simp; rfl) (List.forall_mem_cons.2 ⟨?_, fun y m => ?_⟩)).congr fun _ _ _ => by simp
    · simp [stays fun m => apart.1 (List.mem_append_left _ m), newName]
    · rw [stays fun k => apart.1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, k⟩))]; exact .tail _ m
  · rintro x ⟨⟨⟨a, -⟩, -, q⟩, given⟩ kept η e m o
    have p := Spread.sits (given _ (.head _)) T.good (spells_one B (v := Ten.channel)); obtain ⟨_, _, _, _⟩ := facts x a q p
    have s := (Spread.sits (given (.table c _ _) (by simp; tauto)) C.good (spells_tok B)).mono sub
    have hX : Is x D X ((2 * I.cell.number N.shift b - Ints.pow2 b - .num (2 ^ 3 - 1)).val x.W) := .of_has (by agree [I, hb]) hx
    have called : Called x _ _ X := kept (.kept X _ _) (by simp; tauto) _ rfl (by simp [I, h])
    have stored := (hX.called_iff U (spells_one B)).1 called e m.ok
    replace hX := Is.called hX.1 called (spells_one B (v := Ten.channel)); have := (values x _ _ s).2 _ reads.2
    simp only [List.forall_mem_cons, List.forall_mem_append] at o
    have first := (Is.zero_at (f := (y 2).val x.W) (by agree [y, I, h, z, hb, hN]) m).1 (o.2.2.1 rfl)
    have last := (Is.zero_at (f := (y 0).val x.W) (by agree [y, I, h, z, hb, hN, code]) m).1 (o.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
    refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 (width ▸ (p.bits_at m).1 (o.1 rfl) :), nofun⟩
    simpa [y, I, h, z, or_imp, forall_and] using And.intro (E.own p m o.2.1) (And.intro first (And.intro stored last))
  · simp [x.hold_iff, y, q, I, h, z, hb, hN, code, Ten.Router.rules, or_imp, forall_and, ← add_assoc]; tauto
end Readable.Direct
