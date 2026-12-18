-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The start of the family wide. -/
import Direct.ClassKeys
import Direct.ClassWideRules
import Direct.ClassUsual
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace Readable.Menu.Said.Wide
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Ints (is)
local notation "𝔽" => Direct.F
attribute [local instance] Frame.outline
variable [Setting] [Depth] [Fact Sane] [Z : Frame] [Stating] [R : Menu.Reach] {H} (F : Filing) (near : Depth.far = false)
def startRows : List Row := [{ var := ⟨15, 180⟩, lead := axis "d0" 16, mask := some ("d0", ⟨.weight, 0, "mask/d0"⟩) }, { var := ⟨15, 181⟩, lead := axis "d1" 2, post := channelTail.tail.dropLast },
  { var := KL.Llama.position, lead := allSpans, post := [Model.pos] }, plainRow 1 175 "angles", plainRow 1 20 "head2"] ++ pairRows 13 14 ""
def opening (ok : rowsOk startRows) : Scene := scene (sw := [switchRow "start" 0 "wide" "family"]) (N := knows H (blockData true)) ok
  ⟨by simpa [startRows, plainRow, pairRows, axis] using F.model (_, "d0", 16, _) (.head _), List.forall_mem_singleton.2 (F.owner _ (by simp))⟩ fun θ W n =>
  ⟨n.1.small, by
    simp [startRows, plainRow, pairRows, -String.reduceAppend]
    exact fun j lt => ((n.2.1.mask (.head _)).2.row j lt).trans (by rw [Nat.div_one, Nat.mod_eq_of_lt (by exact lt)]), List.forall_mem_singleton.2 (n.2.1.owner (by simp))⟩
include near
theorem sees_stretch {c : Scene} (t : ∀ θ W, c.N θ W → Told W.weights) (k : (let x := [KL.Spec.Ix.on [⟨1, 175⟩]]; let g := groupsIn c.toGating x
    spelt c.toGating [] x [axis "angles" 2] g [(175, 0)] ∧ (Reading.flat "" [2]).counts [axis "angles" 2] g : Bool)) (z : c.Sizes [axis "angles" 2] [(175, 0)]) :
    Makes stretch.V (Sees c · [(175, 0)] [(175, 0)] fun W => (KL.Spec.Ex.leaf ⟨.weight, 0, "wide/words/roots"⟩ [.on [⟨1, 175⟩]]).val W) :=
  (makes_fitted (r := .flat "model/wide/root" [2]) [] _ _ (fun θ W n => ((t θ W n).model (by simp [modelReadings, near])).1) (by decide +kernel) k z).mono fun _ => And.right
include F in
theorem says_start (e : Depth.reach = R.toReach) (short : KL.Spec.Reach.long = false → Z.spans = 32) {a} (h : Lone a (numberOf "model/wide")) :
    Says (knows H (blockData true)) (wideEnds.V a) fun W => ∀ q ∈ startAsks, q.Met W := by
  have k part (m : part ∈ ["cos", "sin"]) θ W (n : knows H (blockData true) θ W) := (n.2.1.model (key := "wide/words/" ++ "" ++ part)
    (r := .flat s!"model/{"wide"}/{""}{part}" [32 * longest, 2, 2, 64] true) (by
    simp only [modelReadings, List.mem_append]; exact .inl (.inr (List.mem_flatMap.2 ⟨_, .head _, List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩⟩)))).1
  let ixs := each [KL.Llama.position, ⟨1, 175⟩, ⟨1, 20⟩, ⟨63, 14⟩]; let us := [(18, 0), (175, 0), (20, 0), (14, 0)]
  rw [longest, e] at k
  let _ := Z; let _ := R; obtain ⟨_, _, spans⟩ := Z; obtain @⟨⟨_ | _⟩⟩ := R <;> try cases short rfl
  all_goals
    let c := opening (H := H) F (by evident); revert us c; intro us c; have told θ W (n : c.N θ W) := n.2.1
    have t : Sited c (start.V "wide").switch 1 [] [] := ⟨by unfold c opening; exact numbered (s := switchRow "start" 0 "wide" "family") (j := 0) _ _ _ rfl, nofun⟩
    have p : Placed c wideStart "start" 0 default := ⟨fun θ W n q m => n.2.1.model (by simp_all [modelReadings]), by simp⟩
    have h := h.model (key := "wide") told (by simp); have s := sees_stretch near told (by evident) (by evident)
    refine .congr (.begin (N := c.N) (ks := ["last", "wide/turn", "wide/outer/least", "wide/outer/root", "wide/outer/spill", "wide/outer/longest", "wide/outer/floored"]) ?_)
      fun _ _ _ => (met_keys _ (by evident)).symm
    simp only [wideEnds.V, Scope.outerNorm.V, norm.V, bind_assoc, OfNat.ofNat_ne_zero, if_false, gt_iff_lt, Nat.ofNat_pos, if_true]
    refine .made (makes_fitted (c := c) (r := .flat "model/wide/last" [16]) (n := ⟨.weight, 0, "wide/words/last"⟩) [] (each [⟨15, 180⟩]) [(180, 0)]
      (fun _ _ n => (n.2.1.model (by simp [modelReadings, near])).1) (by decide +kernel) (by evident) (by evident)) fun x ⟨_, _⟩ => ?_
    table y; as y (fun x => if decide (x + 1 = 16) then 1 else 0) (is ⟨15, 181⟩ 15); upto t
    · intro _ W n e he _
      have := he ⟨15, 181⟩; have := he ⟨31, 23⟩; have m := n.2.1.mask (.head _)
      simp only [Gating.gate, List.map, List.prod_cons, List.prod_nil, summed]; spell_out
      simp [KL.Spec.Ex.val, KL.Spec.Ix.val, KL.radix, KL.num, KL.Aff.val, KL.volume, KL.tops, update_apply, sub_eq_add_neg] at *
      refine .inl (sum_congr rfl fun j l => ?_); rw [mem_range] at l
      rw [m.1 _ (by omega), m.2.row j l, show _ / 512 % 16 = j by omega]
    refine .made ((makes_fitted (c := c) [] ixs us (k _ (.head _)) (of_decide_eq_true (by evident)) (by evident) (by evident)).bind fun _ ⟨_, x⟩ =>
      (makes_fitted (c := c) [] ixs us (k _ (.tail _ (.head _))) (of_decide_eq_true (by evident)) (by evident) (by evident)).bind fun _ ⟨_, y⟩ =>
      .pure (Q := (Sees c · _ _ _)) ((x.mul x).add (y.mul y))) fun _ _ => .made s fun _ _ => .made s fun _ _ => ?_
    keyed t; word x; keyed t; word x; keyed t; word x; keyed t; keyed t; word x; word x; keyed t; exact .done trivial
end Readable.Menu.Said.Wide
