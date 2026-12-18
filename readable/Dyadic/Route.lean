-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The router in bf16. -/
import Dyadic.Experts
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.rename.V Tensor.V.val Grid.field.V
    stepStarts sigmoidSteps
variable [M : Bfloat] [Setting] [Booked] [S : Short] {i : ℕ} {name : String} {n : Normed.V}
local notation "Z" => M.frame
theorem ones_eq : (stepStarts.map 1).toArray = .replicate 1069 (1 : ℤ) := by
  rw [← show stepStarts.length = 1069 by decide +kernel, ← List.toArray_replicate, ← List.map_const]; rfl
theorem forall₂_swap {α β γ} {P : γ → Prop} {R : γ → α → β → Prop} {l m} (h : ∀ x, P x → List.Forall₂ (R x) l m) (e : l.length =
    m.length := by rfl) :
    List.Forall₂ (fun a b => ∀ x, P x → R x a b) l m := List.forall₂_iff_get.2 ⟨e, fun i a b x p => (List.forall₂_iff_get.1 (h x
        p)).2 i a b⟩
theorem dense {x D w} (h : Titled x ⟨.long, i, "dense"⟩ [[quantity], [Bfloat.piece]] 133 w) :
    Equals x D (Tensor.fix.V w [quantity, Bfloat.piece] 0) ((weights i "dense" [.num 0, .num 0]).val x.W) := by
  refine .mono (.congr (.fix ⟨7, 0⟩ (D := []) (f := fun e => x.W ⟨.long, i, "dense"⟩ [e ⟨7, 0⟩ / 4, e ⟨7, 0⟩ % 4] / 2 ^ 133)
      ⟨h.1, fun η e m => ?_⟩
    ⟨by simp, Names.nodup ([quantity, Bfloat.piece] ++ []), Names.bare (A := [_, _] ++ []), by simp; rfl⟩ (Nat.zero_le _))
    fun _ _ _ => by simp [weights, Bf16.long, Dy.val_leaf]) (List.nil_subset _)
  have : η Bfloat.piece < 4 := m.range _ (by decide)
  rw [h.2 η m.range]; simp [m.get (.head _), index, show Bfloat.piece.size = 4 from rfl, Nat.mul_add_div, Nat.div_eq_of_lt,
      Nat.mod_eq_of_lt, this]
set_option maxRecDepth 4000 in
theorem gap_point : (gapSum i).point ≤ 547 := le_of_eq rfl
theorem Yields.step {t β H C names R post key} {l : List ℤ} {j : Tensor.V → XV β} (h : Worded tokDict tokGroups (tokens ++ [])
    (routeWords batch i) t)
    (m : onSteps key l.toArray ∈ stepData) (k : ∀ x, H x → Based (longData Z batch) x.W ∧ x.Words tokGroups (routeWords batch i)
        t)
    (g : ∀ a, (∀ x, H x → Equals x tokDict a (((routeWords batch i).pick key).val x.W)) → Yields H (j a) C names R post) :
    Yields H ((placed.V (t.slots ++ t.lanes) (32 * 92) (l.map (↑)) >>= fun p =>
      Pure.pure (Tensor.summed.V (Grid.field.V t "on" * p) (t.slots ++ t.lanes))) >>= j) C names R post := by
  rw [h.slots, h.lanes]
  refine .assoc (.quiet (.placed Names.bare (by simp)) fun p ⟨_, u⟩ => g _ fun x a => .sums [(_, [_]), (_, [_])]
    ((h.on (k x a).2).whole.scale (.of (u _) fun η e y => ?_)) h.valid .rfl)
  have s : Spells _ [.on [Bf16.word 152, Bf16.lane]] [[wordAxis 152, bitLane]] := .two (A := [_]) (B := [_]) (.head _) (.tail _
      (.head tokDict)) .nil
  have := index_lt (A := [wordAxis 152, bitLane]) y.range (by decide)
  rw [Bf16.long, Dy.val_leaf]
  erw [s η e y, (k x a).1.data _ (List.mem_append_right _ m) _ (.cons (Nat.le_of_lt_succ this) .nil)]
  rw [← Int.cast_zero (R := ℚ), List.getD_map, ← Int.cast_ite, Dya.rat_cast (.intCast _)]; simp [onSteps, routeWords,
      -Int.cast_ite]; rfl
theorem Yields.route (b : Booked.float s!"{name}/{"router"}" ⟨.long, i, "router"⟩ [experts, channels])
    (c : Booked.float s!"{name}/{"dense"}" ⟨.long, i, "dense"⟩ [[quantity], [Bfloat.piece]]) :
    Yields (fun x => Based (longData Z batch) x.W ∧ n.Is i "norm2" "gain2" (middles Z batch i).value x) (route.V name n) (fun _
        => True)
      (routeNames i) (Routes i) fun y x => Equals x streamDict y.1 ((shareEx i).val x.W) ∧ Equals x heldDict y.2 ((hotEx i).val
          x.W) := by
  have sp : Spells tokDict (tok batch []) tokGroups := spells_tok (fun _ => id) .nil
  let t := routeWords batch i; let c' := Bf16.choice Z batch i
  have V : Dict.Valid ((Frame.expert Z, experts) :: tokDict) := Dict.valid _
  unfold route.V; let g := gaps Z batch i
  refine .mono (names := wordNames t ++ ([g.table.table] ++ ([c'.table] ++ (siteNames g ++ ([] ++ []))))) (R := fun x =>
      t.rules.Hold x.W ∧
    (∀ s ∈ [g], s.laid.Hold x.W) ∧ (x.Bits (c', 1) ∧ True) ∧ (Summed true g (gapSum i) x ∧ ∀ u ∈ none, x.Nil (g.part "masked" -
        u)) ∧
    (exactly ((exactOfExperts i).take 8)).Hold x.W ∧ True) ?_ ?_ ?_
  refine .bind (.words t (D := tokDict) rfl (by simp only [t, routeWords]; decide) (Dict.valid ((Bf16.word (151 + 1), [wordAxis
      (151 + 1)]) :: _))
    sp (covers_of (.of_eq rfl)) Names.bare) (fun x h => h.1.mono
      (by intro; simp only [longData, List.mem_append, List.mem_cons]; tauto)) ?_
  rintro ⟨u, _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ U <;> try exact .fail
  refine .know (fun x => List.Forall₂ (fun a k => Equals x tokDict a ((t.field k).val x.W)) [y0, y1, y2, y3, y5, y6, y7]
      (t.fields.map (·.1))) (fun x h => ?_) ?_
  · obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨-, _ | ⟨e, _ | ⟨f, _ | ⟨g, -⟩⟩⟩⟩⟩⟩⟩⟩ := h.2.2
    have k {q a} (j : Fin 7) (h : ∀ f ∈ t.fields, f.2 = q → Titled x ⟨.long, i, t.key ++ "/" ++ f.1⟩ tokGroups 0 a) :=
      (h _ (List.getElem_mem j.2) · |>.equals sp)
    exact .cons (k 0 a rfl) <| .cons (k 1 b rfl) <| .cons (k 2 c rfl) <| .cons (k 3 d rfl) <| .cons (k 4 e rfl) <| .cons (k 5 f
        rfl) <| .cons (k 6 g rfl) .nil
  refine .bind (.onTokens [gaps Z batch i] _ (Frame.seat Z) (A := seats) rfl ⟨rfl, fun _ => rfl, by simp [g, gaps, site,
      entries]⟩) (fun _ _ => trivial) ?_
  rintro _ (_ | ⟨G, ⟨⟩⟩)
  refine .bind (K := fun _ => True) (B := fun _ => True) (names := [c'.table]) (R := fun x => x.Bits (c', 1) ∧ True)
    (P := fun y x => Equals x ((Frame.expert Z, experts) :: tokDict) (Grid.field.V y "on") ((hotEx i).val x.W))
    (.lift ((Does.table c'.table (tokGroups ++ [experts]) Names.bare).mono ?_)) (fun _ _ => trivial) fun y _ => ?_
  · rintro y _ ⟨rfl, f, a⟩
    refine ⟨trivial, rfl, .table V spells_on f.good ?_ f.width (.nil fun x h => ?_) fun _ => trivial⟩
    · simp only [Grid.axes.V, Grid.place.V, a]; exact covers_of (by simp; exact (List.perm_append_singleton ..).symm)
    · rw [f.field]; exact Is.whole ((Is.run (first := 0) (k := 1) h.2.2 f.width.ge).congr fun _ _ _ => by simp [spell, c',
        Bf16.choice])
  refine .closeAfter <| .closeAfter <| .know (fun x => Equals x tokDict (y0 * two.V (-547) - two.V 271) ((best batch i).val x.W))
    (fun x h => ((List.forall₂_cons.1 h.1.1.2).1.scale .power).minus .power) <| .reading b fun w _ _ =>
    .made (makes_mapOf (B := seats) Names.bare (by simp)) fun p hp => .bind (.equals G (gapSum i) gap_point none nofun fun x h =>
        h)
      (fun x h => ⟨h.1.1.1.2 _ (.head _), .sums [(Frame.expert Z, experts)] (.scale (Is.whole (.shows hp fun η e m => ?_))
          ((h.1.2.mono (by amid)).minus
        (.sums [(Frame.d Z, channels)] ((h.1.1.1.1.1.1.2.tensor.mono (by amid)).scale (h.2.equals (.one (by simp) (.one (by simp)
            .nil))))
          (Dict.valid _) (by simp [Dict.axes])))) (Dict.valid _) (by simp [Dict.axes]), .none⟩) fun _ _ => .reading c fun d _ _
              => ?_
  · have := m.ok (Frame.expert Z); have s := Stands.size (v := Frame.expert Z) (A := experts)
    rw [← m.get (.head _), ← m.get (v := Frame.seat Z) (by simp), List.getD_eq_getElem _ _
        (by simp only [List.length_range]; omega)]
    simp [eq_comm]
  refine .quiet (.spelled G.valid) fun s0 t0 => .quiet (.spelled V) fun s1 t1 => ?_
  refine .step U (key := "route/ones") (by rw [ones_eq]; exact .head _) (fun x h => ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2.1⟩)
      fun _ t2 => ?_
  refine .step U (.tail _ (.head _)) (fun x h => ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2.1⟩) fun _ t3 => ?_
  refine .step U (.tail _ (.tail _ (.head _))) (fun x h => ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2.1⟩) fun _ t4 => ?_
  refine .step U (.tail _ (.tail _ (.tail _ (.head _)))) (fun x h => ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2.1⟩) fun _ t5 => ?_
  refine .bind (.exacts (zs := (exactOfExperts i).take 8) V.tail (forall₂_swap fun x h => ?_)) (fun _ => id) fun _ _ => .pure
      trivial fun x h => ?_
  · have a2 := t2 x h; have a3 := t3 x h; have a4 := t4 x h; have a5 := t5 x h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨B, N⟩, -⟩, _ | ⟨-, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, -⟩⟩⟩⟩⟩⟩⟩⟩, g⟩, o⟩, q⟩, -⟩, -⟩, k⟩ :=
        h
    have l := q.plus ((dense k).scale (.power (k := 271)))
    exact .cons ((t0 x _ (B.mono (by simp [longData])) (Is.whole (G.form (g _ (.head _)) (by simp [Entry.forms, gaps,
        site])))).minus (f6.scale (.plus .digit (.scale .digit f7)))) <|
      .cons ((t1 x _ (B.mono (by simp [longData])) o).minus f6) <| .cons ((Equals.sums [(Frame.expert Z, experts)] o V
          (by simp [Dict.axes])).minus .digit) <|
      .cons (a2.minus .digit) <| .cons ((l.minus (a3.scale .power)).minus (f1.scale .power)) <|
      .cons (((a4.scale .power).minus l).minus ((f2.plus .digit).scale .power)) <| .cons (f5.minus a5) <| .cons (f3.minus
          (f5.scale N.factor)) .nil
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, N⟩, -⟩, _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨f3, -⟩⟩⟩⟩⟩, -⟩, o⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    refine ⟨((N.stream.scale (f3.mono (by amid))).scale (N.gain.mono (by amid))).scale .power,
      o.rename (Names.bare (A := [axis "holder" M.cards])) Names.bare (by simp [experts]; rfl) ?_⟩
    simp [experts, newName, Bfloat.expert, axis, slot, card, span, Model.pos, cardAxis]
  · simp [routeNames, wordNames, siteNames, t, c', g]
  · intro x _; simp only [Routes, rules_iff, Summed, Firms, exactly_iff, List.forall_mem_singleton, t, c', g,
      Option.not_mem_none, false_imp_iff, implies_true, and_true]
    exact iff_of_eq (by ac_rfl)
end Readable.Direct.Dy
