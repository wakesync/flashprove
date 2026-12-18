-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Gated neurons, with the tables on which their sites lie. After Dyadic/Experts. -/
import Dyadic.Experts
import Mixed.Homed
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.rename.V Tensor.V.val Grid.field.V
variable [M : Bfloat] {i : ℕ} {r : Bool} [Setting] [Booked] [S : Short] {name : String}
local notation "Z" => M.frame
theorem Yields.onTokens' (ss : List Bf16.Site) (c : Spec.Cell) (v : Var) {A k l fill slots} {hashed : Bool} [Stands v A k] [Names
    A l] (p : c.ixs = tok batch [v])
    (h : ss.map (·.first) = starts (ss.map (·.entry.width)) ∧ (hashed → ss.length = 1) ∧
      ∀ s ∈ ss, s.table = c ∧ s.width = (ss.map (·.entry.width)).sum ∧ s.entry ∈ entries) (ne : ss ≠ [] := by simp)
    (V : Dict.Valid ((v, A) :: tokDict) := by exact Dict.valid _) (C : Covers (tokGroups ++ [A]) (tokens ++ A) :=
        by exact covers_of (by simp; rfl)) :
    Yields (fun _ => True) (siteTable.V name (ss.map (·.entry)) A hashed [] tokens.tail fill slots)
      (fun ys => List.Forall₂ (Sited ((v, A) :: tokDict) (tokGroups ++ [A]) (tokens ++ A) hashed) ss ys ∧
        ∀ y ∈ ys, y.table.table.name = name) [c.table] (fun x => ∀ s ∈ ss,
          s.laid.Hold x.W)
      fun ys x => ∀ y ∈ ys, Spread x c.table (tokGroups ++ [A]) y.table := .siteTable' ss c V (p ▸ spells_on) C Names.bare ne h
theorem Yields.gated' {input hot} (b : ∀ q ∈ gatedGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => Equals x streamDict input ((if r then shareEx i else normedMiddle Z batch i).val x.W) ∧
      Equals x (if r then heldDict else []) hot ((if r then hotEx i else 1).val x.W)) (gated.V name r input hot) (fun _ => True)
      (gatedNames i r) (Gates i r) fun y x => Equals x streamDict y ((downSum i r).val x.W) ∧
        AllHomed name [gateSite Z batch i r, neuronSite Z batch i r] x := by
  let g := gateSite Z batch i r
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := gated_sizes (i := i) (r := r); obtain ⟨m1, m2, m3⟩ := mem_gated (r := r)
  unfold gated.V; rw [s8]
  refine .mono (.bind (.onTokens' [g, neuronSite Z batch i r] g.table (Frame.neuron Z) s9 ⟨by simp [starts, s1.1, g], nofun,
      s1.2⟩) (fun _ _ => trivial)
    (names' := (if r then [g.name "sum"] else []) ++ (siteNames g ++ upsName i r :: (siteNames (neuronSite Z batch i r) ++ [])))
    (R' := fun x => x.Nil (gateSum i r - inward i r "gate") ∧
      (Summed false g (gateSum i r) x ∧ ∀ u ∈ none, x.Nil (g.part "masked" - u)) ∧ x.Nil (.leaf (upsName i r) g.table.ixs
          g.entry.point - inward i r "up") ∧
      Summed false (neuronSite Z batch i r) (neuronSum i r) x ∧ True) ?_) (by simp [gatedNames, g]) fun x _ => ?_
  swap; · simp only [Gates, rules_iff, Summed, Firms, List.forall_mem_cons, g, s7,
            List.not_mem_nil, Option.not_mem_none, false_imp_iff, implies_true, imp_and, and_true]
          exact iff_of_eq (by ac_rfl)
  rintro _ ⟨_ | @⟨_, y, _, _, G, _ | @⟨_, z, _, _, N, ⟨⟩⟩⟩, named⟩
  refine .closeAfter (.assoc (.reading (b _ m1) fun w _ _ => .pure_bind ?_))
  let P a x := Equals x neuronDict a ((gateSum i r).val x.W)
  cases r
  on_goal 1 =>
   refine .mono (.know (fun _ => True) (fun _ _ => trivial) (.know (P _) (fun x h => h.1.1.1.2.inward h.1.1.1.1 h.1.2) (.no
       (.pure_bind ?_)))) (names := _ ++ _) (.of_eq (List.nil_append _).symm)
    fun x _ => (and_iff_right fun _ _ => by simp [gateSum]).symm
  on_goal 2 =>
   rw [show gateSum i true - _ = .leaf (g.name "sum") g.table.ixs g.entry.point - _ from rfl, if_pos (t := [g.name "sum"]) rfl,
       List.singleton_append]
   refine .yes <| .stored G.laid.table.1.2.1 fun u ua up uh => .title (a := u) G.valid G.spells G.covers up (fun _ m => ua ▸ m) _
    (fun x h => (h.1.1.2.inward h.1.1.1 h.2).of_has uh) (fun x _ e _ => grid_of_point (s2 _).le _ e) (.know (P u) (fun x h =>
        h.2.equals G.spells) (.pure_bind ?_))
  all_goals
   exact .bind (.equals' G _ s3.le none nofun fun x h => h) (fun x h => ⟨h.1.1.1.2 _ (.head _), h.2, .none⟩) fun _ _ =>
    .assoc <| .reading (b _ m2) fun w _ _ => .pure_bind <| .sums G.laid.table.1.2.1 fun u ua up uh => .title (a := u) G.valid
        G.spells G.covers up (fun _ m => ua ▸ m) _
      (fun x h => (h.1.1.1.1.1.1.2.inward h.1.1.1.1.1.1.1 h.2).of_has uh) (fun x _ e _ => grid_of_point (s2 _).le _ e) <|
    .bind (.nearest' N s5 _ s4 fun x h => h) (fun x h => ⟨h.1.1.1.1.1.1.2 _ (.tail _ (.head _)),
      ((h.1.1.2.1.1 s6).equals G.spells).scale (h.2.equals G.spells)⟩) fun v _ => .reading (b _ m3) fun w _ _ =>
    .pure trivial fun x h => have k := h.1.1.1.1.1.1.1.1.2; ⟨h.1.1.1.1.1.1.1.1.1.2.down (h.1.2.1.equals N.spells) h.2, List.forall_mem_cons.2
      ⟨G.homed ((named _ (.head _)).trans String.append_assoc) h.1.1.1.1.2.2 (k _ (.head _)), List.forall_mem_singleton.2
        (N.homed ((named _ (.tail _ (.head _))).trans String.append_assoc) h.1.2.2 (k _ (.tail _ (.head _))))⟩⟩
end Readable.Direct.Dy
