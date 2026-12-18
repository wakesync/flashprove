-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Held tables and their constraints are those of KL.Far. -/
import Chain.Coding
import Chain.Common
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Chain Function
open Far (queries keyCard keySlot farAt)
open Bf16 (Frame exactly warmth)
variable [M : Readable.Far] [Setting] [Booked] [S : Lengthy] {i : ℕ} {x : Both} {C : Dy.Chain.Common.V} {name : String}
    {r : Dy.Chain.Region.V}
local notation "K" => M.setting
local notation "Z" => M.frame
local notation "B" => slotted
variable {D : Dict} {a : Tensor.V} {t : Grid.V} {as bs : List Tensor.V} {zs ys : List Spec.Ex}
instance : Stands Far.spare [axis "spare" 32] 81 := ⟨rfl, rfl⟩
instance : Stands (keyCard B) [cardAxis "home"] 66 := ⟨rfl, Stands.size (v := batch.card) (A := [card])⟩
instance : Stands (keySlot B) [axis "home_slot" M.slots] 67 := ⟨rfl, Stands.size (v := batch.slot) (A := [slot])⟩
/-- The tensors vanish just if these do. -/
def Vanish (x : Both) (as : List Tensor.V) (zs : List Spec.Ex) : Prop :=
  (∀ a ∈ as, a.Good) ∧ ((∀ a ∈ as, ∀ η, InRange η → Vanishes (a.val x.θ η)) ↔ ∀ z ∈ zs, x.Zero z)
theorem Vanish.nil : Vanish x [] [] := ⟨nofun, by simp⟩
theorem Vanish.append (h : Vanish x as zs) (g : Vanish x bs ys) : Vanish x (as ++ bs) (zs ++ ys) :=
  ⟨List.forall_mem_append.2 ⟨h.1, g.1⟩, by rw [List.forall_mem_append, List.forall_mem_append, h.2, g.2]⟩
theorem Vanish.cons {f z} (h : Is x D a f) (V : D.Valid) (g : Vanish x as zs)
    (e : ∀ e, f e = z.val x.W e := by intro; simp only [Ex.val_sub, Ex.val_add, Ex.val_mul]; try rfl) :
        Vanish x (a :: as) (z :: zs) :=
  append (as := [a]) (zs := [z]) ⟨by simpa using h.1, by simpa [e, Both.Zero] using h.zero V⟩ g
theorem Sits.tame {c w} (h : Sits x D t c) (V : D.Valid) (e : t.table.width = w) (b : ∀ i l, l.length = 5 → Bit (x.θ i l)) :
    x.Bits (c, w) :=
  fun _ o => let ⟨_, m⟩ := V.place o; e ▸ (h.bits_at m).1 fun _ _ => b _ _ rfl
theorem Yields.next {α β H P names R post} {y : α} {j : α → XV β} (h : Yields H (j y) P names R post) :
    Yields H (Pure.pure y >>= j) P names R post := h
abbrev sourceDict : Dict := (Frame.source Z, [source]) :: tokDict
abbrev chosenDict : Dict := [(batch.card, [card]), (Frame.head Z, Bfloat.heads), (Frame.source Z, [source])]
/-- The same all through a request. -/
theorem Is.same {y : Atom.V} {first n} (c : C.Is x) (h : Is x sourceDict a (((Far.reaches Z B i).number first n).val x.W))
    (s : Shows y ([] ++ [span]) fun η => if index [span] η = [0].getD (index [] η) 0 then 1 else 0) :
    Is x sourceDict (a - Tensor.summed.V (C.toFirst * Tensor.rename.V (Tensor.fix.V (Tensor.summed.V (y * a) [span]) [Model.pos]
        0)
      [card, slot] home) home) ((Far.sameInRequest Z B i first n).val x.W) := by
  have u := (((Is.shows (D := [(batch.span, [span]), (Spec.pos, [Model.pos]), (batch.card, [card]), (batch.slot, [slot]),
      (Frame.source Z, [source])])
    s (g := fun e => if e batch.span = 0 then 1 else 0) fun η e m => by simp [m.one batch.span span]).mul (h.mono
        (by amid))).sum _
    (Dict.valid _)).fix _ (Dict.valid _) (Nat.zero_le _)
  have ne := Names.disjoint [source] [card, slot]; have ne' := Names.nodup [slot, card]
  have v := (u.rename (A := [card, slot]) Names.bare (Names.bare (A := home)) (by simp [home]; exact ⟨rfl, rfl⟩)
    (E := [(batch.card, home.take 1), (batch.slot, home.tail), (Frame.source Z, [source])]) (by
      simp only [List.forall_mem_cons, names_stay ne]; simp at ne'; simp [newName, home, List.lookup_cons,
          beq_false_of_ne ne'])).pull
    (E := [(keyCard B, [cardAxis "home"]), (keySlot B, [axis "home_slot" M.slots])] ++ sourceDict)
    (fun e => update (update e batch.card (e (keyCard B))) batch.slot (e (keySlot B))) fun η e m =>
      ⟨m.range, (m.ok.update (v := batch.card) (m.ok (keyCard B))).update (v := batch.slot) (m.ok (keySlot B)), by
        have := m.same; simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at this ⊢
        refine ⟨⟨?_, this.1.2⟩, ⟨?_, this.2.1.2⟩, ⟨?_, this.2.2.1.2⟩, nofun⟩ <;> simp [home, Batch.card, Batch.slot, this.1,
            this.2.1, this.2.2.1]⟩
  refine (h.sub (.sums _ ((c.toFirst.mono (by simp [home])).mul v) (Dict.valid _) (.refl _))).congr fun _ e _ => ?_
  simp [Far.sameInRequest, Spec.summed, Far.reaches, Batch.card, Batch.slot, Batch.span, Spec.pos, Nemotron.row]
variable (i) in
def reaching : List Spec.Ex := let k := Far.reaches Z B i
  if isTotal then [] else [squareOf i (queries Z B i) 12 - (Far.rows Z B i).number 21 45,
    squareOf i (Far.keys Z B i) 18 + k.number 42 34 - k.number 8 34] ++ (Far.bounding K Z B i).zero.extract 5 8
variable (i x) in
def Encoded : Prop :=
  let tied s := x.Bits (Far.codes i s, code.width) ∧ ∀ z ∈ (tying K i s 0 0).take (if isTotal then 2 else 1), x.Zero z
  x.Bits (Far.copies Z B i, 2) ∧ x.Nil ((Far.copies Z B i).plane 0 - Bf16.picks Z i) ∧
  x.Nil ((Far.copies Z B i).plane 1 - Bf16.weights i "far" [.num 0, .num 0]) ∧ tied (queries Z B i) ∧ tied (Far.keys Z B i) ∧
  (isTotal = false → x.Zero (exponentOf i (queries Z B i) 14 + .sum (Frame.source Z) (Far.picked Z B i * Far.lift Z B i)) ∧
    x.Zero (exponentOf i (Far.keys Z B i) 28 + -Far.lift Z B i)) ∧ True
theorem reaches_iff : x.Bits (Far.rows Z B i, if isTotal then 258 else 128) ∧ (isTotal = false → x.Bits (Far.reaches Z B i,
    76)) ∧ Encoded i x ↔
    Reaches i x := by
  cases z : isTotal <;> simp [Encoded, Reaches, heldRules, Rules.all, Far.Code.laid, Far.bounding, z, tieRules, tying,
      x.hold_iff, exactly_iff,
    Far.common, exponentOf] <;> tauto
theorem copies_laid (f : Fields t [("on", 1), ("far", 1)] true) (l : Laid t.toP (card :: (Bfloat.heads ++ [source,
    axis "spare" 32])) 2) :
    let picked := Tensor.fix.V (Grid.field.V t "on") [axis "spare" 32] 0; let live := Tensor.summed.V picked [source]
    let far := Tensor.fix.V (Grid.field.V t "far") (Bfloat.heads ++ [source, axis "spare" 32]) 0
    (picked.toP.Good ∧ picked.axes ⊆ card :: source :: Bfloat.heads) ∧ (far.toP.Good ∧ far.axes ⊆ [card]) ∧
    (live.axes ⊆ card :: Bfloat.heads ∧ ∀ θ, Readable.Has live.toP θ (sumOn [source] (picked.toP.val θ))) ∧
    picked.Good ∧ ∀ θ, (∀ i l, l.length = 5 → Bit (θ i l)) → ∀ η, InRange η → Bit (picked.val θ η) := by
  have P : Proper (card :: (Bfloat.heads ++ [source, axis "spare" 32])) := f.good.axes.of_sub (Names.nodup _) l.1.symm.subset
  have run θ j (e : j + 1 ≤ 2) := Has.run (θ := θ) f.good (e.trans_eq l.2.2.symm)
  have pick θ := (run θ 0 (by decide)).fixZero (P.of_sub («B» := [axis "spare" 32]) (by simp) (by simp))
  have sub v m := ((mem_fix (a := t.run 0 1) (A := [axis "spare" 32]) (n := 0) (v := v) Names.bare).1 m).imp_left (l.1.subset ·)
  have live θ := (Has.self (θ := θ) (pick 0).1).summed (A := [source]) (by simp) Names.bare
  rw [f.field, f.field]
  refine ⟨⟨(pick 0).1.toP, fun v m => ?_⟩, ⟨((run 0 1 le_rfl).fixZero (P.of_sub (List.nodup_cons.1 P.1).2 (by simp))).1.toP,
      fun v m => ?_⟩,
    ⟨fun v m => ?_, fun θ => ⟨(live 0).1.toP, fun η r => ?_⟩⟩, (pick 0).1, fun θ h η r => ?_⟩
  · have := sub v m; simp at this ⊢; tauto
  · have := ((mem_fix Names.bare).1 m).imp_left (l.1.subset ·); simp at this ⊢; tauto
  · have := ((mem_summed Names.bare).1 m).imp_left (sub v); simp at this ⊢; tauto
  · rw [← tabsP_lift θ]
    exact (tensorVal_toP _ (live 0).1 _).trans ((congrArg _ ((live _).2 η r)).trans (by simp only [map_sumOn, ← tensorVal_toP _ (pick 0).1]; rfl))
  · erw [(pick θ).2 η r]; simp only [Finset.sum_range_one, pow_zero, one_mul]; exact h _ _ rfl
theorem Yields.reach {q k number} (sq : OnHeads false (queries Z slotted i) q) (sk : OnSources false (Far.keys Z slotted i) k)
    (b : Booked.float s!"{name}/{"heard"}" ⟨.long, i, "heard"⟩ [Bfloat.heads, [source]])
    (c : Booked.float s!"{name}/{"far"}" ⟨.long, i, "far"⟩ [[quantity], [Bfloat.piece]]) :
    Yields (fun x => (Shorts i x.W ∧ C.Is x) ∧ Spread x ⟨.cell, i, "q"⟩ queryGroups q.table ∧ Spread x ⟨.cell, i,
        "k"⟩ sourceGroups k.table)
      (Dy.Chain.reach.V name C q k number) (fun y => y.1.number = number ∧ y.1.Laid) (heldNames i) (Reaches i) fun y x =>
          y.1.Is i x := by
  unfold Dy.Chain.reach.V; extract_lets spare
  refine .mono (.held (Far.rows Z B i) (D := (Frame.head Z, Bfloat.heads) :: tokDict) (A := tokens ++ Bfloat.heads) (w :=
      if isTotal then 258 else 128)
    (Dict.valid _) (spells_tok (by amid) (.one (.head _) .nil)) ?_ (covers_of (.of_eq (by simp [tokens, position_eq]))) Names.bare
    (by split <;> rfl) (R := fun x => (isTotal = false → x.Bits (Far.reaches Z B i, 76)) ∧ Encoded i x) fun rows fr lr =>
        ?_) .rfl fun x _ => reaches_iff
  · simp [tokens, position_eq]
  extract_lets jp
  have J keys (none : keys.isNone = isTotal) (fk : ∀ t ∈ keys, Fields t [("lift", 8), ("longest", 34), ("room", 34)] true) :
      Yields (fun x => (((Shorts i x.W ∧ C.Is x) ∧ Spread x ⟨.cell, i, "q"⟩ queryGroups q.table ∧ Spread x ⟨.cell, i,
          "k"⟩ sourceGroups k.table) ∧
        Sits x ((Frame.head Z, Bfloat.heads) :: tokDict) rows (Far.rows Z B i)) ∧ ∀ t ∈ keys, Sits x sourceDict t (Far.reaches Z
            B i)) (jp keys)
        (fun y => y.1.number = number ∧ y.1.Laid) (["copies", "q_codes", "k_codes"].map (⟨.cell, i, ·⟩)) (Encoded i) fun y x =>
            y.1.Is i x := by
    refine .held (Far.copies Z B i) (D := (Far.spare, [spare]) :: chosenDict) (A := card :: (Bfloat.heads ++ [source, spare]))
        (Dict.valid _)
      (.one (.tail _ (.head _)) (.one (A := Bfloat.heads) (by simp) (.one (A := [source]) (by simp) (.one (.head _) .nil))))
          (.of_eq (by simp))
      (covers_of (.of_eq rfl)) Names.bare rfl fun t f l => ?_
    have plane x (u : Sits x ((Far.spare, [spare]) :: chosenDict) t (Far.copies Z B i)) key j e :
        Is x _ _ (((Far.copies Z B i).plane j).val x.W) :=
      (f.is u key j 1 e).congr fun _ _ _ => by simp [Spec.spell]
    have picked x u : Is x chosenDict _ ((Far.picked Z B i).val x.W) := ((plane x u "on" 0 (by decide)).fix _ (Dict.valid _)
        (Nat.zero_le _)).congr
      fun _ _ _ => by simp [Far.picked, Far.copies, Batch.card]
    refine .reading b fun _ _ _ => .exact (Dict.valid _) _ (fun x u => ((plane x u.1.2 "on" 0 (by decide)).equals.sub
      (u.2.equals (.one (v := Frame.head Z) (by simp) (.one (v := Frame.source Z) (by simp) .nil)))).congr fun _ e m => ?_) <|
      .reading c fun _ _ _ => .exact (Dict.valid _) _ (fun x u => ((plane x u.1.1.2 "far" 1 (by decide)).equals.sub (.mono
          (.fixZero (D := [])
        [(Bf16.number, [quantity]), (Bf16.piece, [Bfloat.piece])] (u.2.equals (.one (.head _) (.one (.tail _ (.head _)) .nil)))
            (Dict.valid _) rfl)
        nofun)).congr fun _ e m => by simp [Bf16.weights, Bf16.long, Dy.val_leaf]) <|
      .bind (.codes rfl sq) (fun x u => u.1.1.1.1.1.2.1) fun y ly => .bind (.codes (A := [source]) rfl sk) (fun x u =>
          u.1.1.1.1.1.1.2.2) fun y' ly' =>
      .bind (names := []) («B» := fun _ => True) (P := fun bs x => Vanish x bs (reaching i)) ?_ (fun _ => id) fun bs _ =>
          .pure ⟨rfl, ?_⟩ ?_
    · have := (exactly_iff.1 u.1.1.1.1.1.1) _ (.tail _ (.tail _ (.head _))) e m.ok
      rw [Dy.val_sub, sub_eq_zero] at this; rw [Dy.val_sub, this, Dy.val_whole]; rfl
    · obtain _ | u := keys
      · exact .mono (.pure trivial fun _ _ => by rw [reaching, ← none]; exact .nil) .rfl (by simp [← none])
      replace fk := fk u rfl; rw [show isTotal = false from none.symm] at fr
      have lift x (h : ∀ t ∈ some u, Sits x sourceDict t (Far.reaches Z B i)) : Is x sourceDict _ ((Far.lift Z B i).val x.W) :=
        ((fk.is (h u rfl) "lift" 0 8).sub (.ofNat (k := 99))).congr fun _ _ _ => (Ex.val_sub _ 99).symm
      have heard {x a z} p (h : Is x sourceDict a (z.val x.W)) : Is x ((Frame.head Z, Bfloat.heads) :: tokDict) _
          ((Spec.Ex.sum (Frame.source Z) (Far.picked Z B i * z)).val x.W) :=
        (((picked x p).mono (by amid)).mul (h.mono (by amid))).sum (A := [source]) _ (Dict.valid _)
      refine .mono (.zeroed sq.valid _ (fun x ⟨⟨⟨⟨⟨⟨_, h⟩, p⟩, _⟩, _⟩, v⟩, _⟩ =>
          ((v.2 none.symm).1.add ((heard p (lift x h)).mono (by amid))).congr
        fun _ _ _ => (Ex.val_add ..).symm) (.zeroed sk.valid (exponentOf i (Far.keys Z B i) 28 + -Far.lift Z B i)
        (fun x ⟨⟨⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩, _⟩, v⟩ => ((v.2 none.symm).1.sub ((lift x h).mono (by amid))).congr fun _ _ _ =>
            by simp [sub_eq_add_neg]) <|
        .assoc <| .made (makes_mapOf Names.bare rfl) fun _ s => .next <| .assoc <|
        .made (makes_mapOf Names.bare rfl) fun _ s' => .next <| .pure trivial ?_))
        .rfl fun _ _ => by simp [← none]
      rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, o⟩, -⟩, r⟩, h⟩, p⟩, -⟩, -⟩, v⟩, w⟩
      have long := fk.is (h u rfl) "longest" 8 34; have square := fr.is r "square" 21 45; have left := fr.is r "left" 14 7
      simp only [reaching, Far.bounding, ← show false = (K).total from none, Bool.false_eq_true, if_false, List.extract,
          List.cons_append,
        Nat.reduceSub, List.drop, List.take]
      exact .cons ((v.2 none.symm).2.sub square) (Dict.valid _) (.cons (((w.2 none.symm).2.add (fk.is (h u rfl) "room" 42
          34)).sub long)
        (Dict.valid _) (.cons ((((heard p long).mul square).add (fr.is r "room" 66 62)).sub ((left.mul left).mul Is.ofNat.pow))
            (Dict.valid _)
        (.cons (.same o (fk.is (h u rfl) "lift" 0 8) s) (Dict.valid _) (.cons (.same o long s') (Dict.valid _) .nil fun _ =>
            rfl) fun _ => rfl)))
    · have ⟨a, b, c, d⟩ := copies_laid f l
      exact ⟨⟨ly, ly', lr, a, b, c⟩, fun z => by rwa [z] at fr, d⟩
    rintro x ⟨⟨⟨⟨⟨⟨⟨⟨-, r⟩, h⟩, p⟩, -⟩, -⟩, v⟩, w⟩, u⟩
    have live : Is x [(batch.card, [card]), (Frame.head Z, Bfloat.heads)] _ ((Far.live Z B i).val x.W) :=
      .sum (A := [source]) _ ((picked x p).mono (by amid)) (Dict.valid _)
    have same key j e : Is x ((Far.spare, [spare]) :: chosenDict) _ (((Far.copies Z B i).plane j - (Far.copies Z B i (.num
        0)).plane j).val x.W) :=
      ((plane x p key j e).sub (.mono (.fix (A := [card]) (D := [(Far.spare, [spare]), (Frame.head Z, Bfloat.heads),
          (Frame.source Z, [source])])
        batch.card ((plane x p key j e).mono (by amid))
        (Dict.valid _) (Nat.zero_le _)) (by amid))).congr fun _ _ _ => by simp [Far.copies, Batch.card]
    refine ⟨v.1, w.1, r, picked x p, (Equals.congr (.fixZero (D := [_]) [(Frame.head Z, Bfloat.heads), (Frame.source Z,
        [source]), (Far.spare, [spare])]
      ((plane x p "far" 1 (by decide)).equals.mono (by amid)) (Dict.valid _) rfl) fun _ _ _ => by
        simp [Far.copies, Batch.card, Frame.head, Frame.source, Far.spare]; rfl).is, fun a => ?_,
      Vanish.cons (live.mul (live.sub .ofNat)) (Dict.valid _) (u.append (.cons (same "on" 0 (by decide)) (Dict.valid _)
        (.cons (same "far" 1 (by decide)) (Dict.valid _) .nil fun _ => rfl) fun _ => rfl))⟩
    have := And.intro (v.1.tame sq.valid ly.2.2 a) (And.intro (w.1.tame sk.valid ly'.2.2 a) (And.intro (p.tame (Dict.valid _)
        l.2.2 a)
      (And.intro (r.tame (Dict.valid _) lr.2.2 a) fun t m => (h t m).tame (Dict.valid _) (fk t m).width a)))
    cases keys <;> simpa [heldRules, Rules.all, Far.Code.laid, Far.bounding, ← show _ = (K).total from none] using this
  clear_value jp
  have J keys a b {H} (h : ∀ x, H x → _) : Yields H _ _ _ _ _ :=
    Declares.mono (J keys a b) fun _ _ q => ⟨q.1, q.2.1, q.2.2.mono h .rfl (fun _ _ => .rfl) fun _ => id⟩
  cases z : isTotal
  · exact .mono (.held (Far.reaches Z B i) (along := [slot, span]) (j2 := [source]) (slots := []) (lanes := [Model.pos]) (A :=
      tokens ++ [source])
      (j := (jp <| some ·)) (Dict.valid sourceDict) (spells_tok (by amid) (.one (.head _) .nil)) (.cons _ (.cons _ (.cons _
          (.swap ..))))
      (covers_of (.of_eq rfl)) Names.bare rfl fun t f _ => J (some t) z.symm (by simpa) (by simp)) .rfl (by simp)
  · exact .mono (J none z.symm nofun fun _ u => ⟨u, nofun⟩) .rfl (by simp)
end Readable.Direct.Dy
