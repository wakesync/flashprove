-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Experts and neurons in bf16 (KL.Bf16.expertRules). -/
import Dyadic.Norm
import Dyadic.Nearest
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.rename.V Tensor.V.val Grid.field.V
def Firms (l : List (Bool × Bf16.Site × Spec.Dy)) (x : Spec.World) : Prop :=
  ∀ q ∈ l, ∀ e, Ok e → q.2.1.entry.Firm q.1 (q.2.1.bits x e) (q.2.2.val x e)
def siteNames (s : Bf16.Site) : List Nm := s.roles.map s.name
def upsName (i : ℕ) (r : Bool) : Nm := ⟨.long, i, if r then "routed_ups/distance" else "ups/distance"⟩
variable [M : Bfloat] (i : ℕ) (r : Bool)
local notation "Z" => M.frame
def hotEx : Spec.Dy := (Bf16.choice Z batch i).plane 0
def gapSum : Spec.Dy := Spec.Dy.sum (Frame.expert Z) (Spec.Ex.tie (var (Frame.expert Z)) (var (Frame.seat Z)) *
  (best batch i - times Z i (normedMiddle Z batch i) "router" (each [Frame.expert Z])))
def shareEx : Spec.Dy :=
  (middles Z batch i).value * (routeWords batch i).field "share" * weights i "gain2" (each [Frame.d Z]) * .two (-281)
/-- The sums of gates and of ups. -/
def inward (key : String) : Spec.Dy :=
  if r then routedEx Z batch i ("routed_" ++ key) else times Z i (normedMiddle Z batch i) key (each [Frame.neuron Z])
def gateSum : Spec.Dy := if r then (gateSite Z batch i true).part "sum" 680 else inward i r "gate"
def neuronSum : Spec.Dy := (gateSite Z batch i r).value * ups Z batch i r
def downSum : Spec.Dy := if r then .sums [Frame.expert Z, Frame.neuron Z] ((neuronSite Z batch i true).value * hotEx i *
    weights i "routed_down" (each [Frame.expert Z, Frame.neuron Z, Frame.d Z]))
  else Spec.Dy.sum (Frame.neuron Z) ((neuronSite Z batch i false).value * weights i "down" (each [Frame.d Z, Frame.neuron Z]))
def exactOfExperts : List Spec.Dy := ((expertRules Z batch i).getD 5 {}).exact.zero
def routeNames : List Nm :=
  wordNames (routeWords batch i) ++ [(gaps Z batch i).table.table, (Bf16.choice Z batch i).table] ++ siteNames (gaps Z batch i)
def gatedNames : List Nm := let g := gateSite Z batch i r
  g.table.table :: (if r then [g.name "sum"] else []) ++ siteNames g ++ upsName i r :: siteNames (neuronSite Z batch i r)
abbrev heldDict : Dict := (Frame.expert Z, [owner, Bfloat.expert]) :: tokDict
variable [Setting] [Booked] [S : Short]
def Routes (x : Both) : Prop := ((routeWords batch i).rules.Hold x.W ∧ x.Bits (Bf16.choice Z batch i, 1) ∧
  ((gaps Z batch i).rules (gapSum i)).Hold x.W ∧ ∀ z ∈ (exactOfExperts i).take 8, x.Nil z) ∧
  (x.honest → Firms [(true, gaps Z batch i, gapSum i)] x.W)
def Gates (x : Both) : Prop := (((gateSite Z batch i r).rules (gateSum i r)).Hold x.W ∧
  ((neuronSite Z batch i r).rules (neuronSum i r)).Hold x.W ∧ x.Nil (gateSum i r - inward i r "gate") ∧ x.Nil (ups Z batch i r -
      inward i r "up")) ∧
  (x.honest → Firms [(false, gateSite Z batch i r, gateSum i r), (false, neuronSite Z batch i r, neuronSum i r)] x.W)
variable {i r} {name : String} {n : Normed.V}
section
variable {x : Both} {D : Dict} {a b : Tensor.V} {u w : Spec.Dy} (h : Equals x D a (u.val x.W)) (g : Equals x D b (w.val x.W))
theorem Equals.digit {k} : Equals x D (OfNat.ofNat k) ((OfNat.ofNat k : Spec.Dy).val x.W) := ofNat.congr fun _ _ _ =>
    (Dy.val_whole (.num k)).symm
theorem Equals.power {k} : Equals x D (two.V k) ((Spec.Dy.two k).val x.W) := two.congr fun _ _ _ => (Dy.val_two _).symm
theorem Is.whole {z : Spec.Ex} (h : Is x D a (z.val x.W)) : Equals x D a ((z : Spec.Dy).val x.W) := h.equals.congr fun _ _ _ =>
    (Dy.val_whole _).symm
include h g
theorem Equals.plus : Equals x D (a + b) ((u + w).val x.W) := (h.add g).congr fun _ _ _ => (Dy.val_add ..).symm
theorem Equals.minus : Equals x D (a - b) ((u - w).val x.W) := (h.sub g).congr fun _ _ _ => (Dy.val_sub ..).symm
theorem Equals.scale : Equals x D (a * b) ((u * w).val x.W) := (h.mul g).congr fun _ _ _ => (Dy.val_mul ..).symm
end
theorem spells_on {v A} : Spells ((v, A) :: tokDict) (tok batch [v]) (tokGroups ++ [A]) := spells_tok (by amid) (.one (.head _)
    .nil)
theorem Yields.onTokens (ss : List Bf16.Site) (c : Spec.Cell) (v : Var) {A k l fill slots} {hashed : Bool} [Stands v A k] [Names
    A l] (p : c.ixs = tok batch [v])
    (h : ss.map (·.first) = starts (ss.map (·.entry.width)) ∧ (hashed → ss.length = 1) ∧
      ∀ s ∈ ss, s.table = c ∧ s.width = (ss.map (·.entry.width)).sum ∧ s.entry ∈ entries) (ne : ss ≠ [] := by simp)
    (V : Dict.Valid ((v, A) :: tokDict) := by exact Dict.valid _) (C : Covers (tokGroups ++ [A]) (tokens ++ A) :=
        by exact covers_of (by simp; rfl)) :
    Yields (fun _ => True) (siteTable.V name (ss.map (·.entry)) A hashed [] tokens.tail fill slots)
      (List.Forall₂ (Sited ((v, A) :: tokDict) (tokGroups ++ [A]) (tokens ++ A) hashed) ss) [c.table] (fun x => ∀ s ∈ ss,
          s.laid.Hold x.W)
      fun ys x => ∀ y ∈ ys, Spread x c.table (tokGroups ++ [A]) y.table := .siteTable ss c V (p ▸ spells_on) C Names.bare ne h
def gatedGroups : List (String × List Axes) := let D := channels; let N := Bfloat.neurons; let E := [owner, Bfloat.expert]
  [("gate", [N, D]), ("up", [N, D]), ("down", [D, N]), ("routed_gate", [E, D, N]), ("routed_up", [E, D, N]), ("routed_down", [E,
      N, D])]
abbrev neuronDict : Dict := (Frame.neuron Z, Bfloat.neurons) :: tokDict
def across (r : Bool) (A B : Axes) : List Axes := if r then [[owner, Bfloat.expert], A, B] else [B, A]
theorem mem_gated : let p := if r then "routed_" else ""; let g := across r channels Bfloat.neurons
    (p ++ "gate", g) ∈ gatedGroups ∧ (p ++ "up", g) ∈ gatedGroups ∧ (p ++ "down", across r Bfloat.neurons channels) ∈ gatedGroups
        := by
  cases r <;> simp [gatedGroups, across]
section
variable {x : Both} {a hot w : Tensor.V} {key : String} (q : Equals x (if r then heldDict else []) hot ((if r then hotEx i else
    1).val x.W))
include q
theorem Equals.inward (h : Equals x streamDict a ((if r then shareEx i else normedMiddle Z batch i).val x.W))
    (k : Titled x ⟨.long, i, (if r then "routed_" else "") ++ key⟩ (across r channels Bfloat.neurons) 133 w) :
    Equals x neuronDict (Tensor.summed.V (a * hot * w) (channels ++ if r then [owner, Bfloat.expert] else [])) ((inward i r
        key).val x.W) := by
  cases r
  · exact (sums [(Frame.d Z, channels)] (((h.mono (by amid)).scale (q.mono (by simp))).scale (k.equals (.one (.tail _ (.head _))
      (.one (.head _) .nil))))
      (Dict.valid _) (by simp [Dict.axes])).congr fun _ _ _ => by simp [Dy.inward, Bf16.times]; rfl
  · exact sums [(Frame.d Z, channels), (Frame.expert Z, [owner, Bfloat.expert])] (((h.mono (by amid)).scale (mono (D := heldDict)
      q (by amid))).scale
      (k.equals (.one (.tail _ (.head _)) (.one (.head _) (.one (.tail _ (.tail _ (.head _))) .nil))))) (Dict.valid _)
          (by simp [Dict.axes])
theorem Equals.down (h : Equals x neuronDict a ((neuronSite Z batch i r).value.val x.W))
    (k : Titled x ⟨.long, i, (if r then "routed_" else "") ++ "down"⟩ (across r Bfloat.neurons channels) 133 w) :
    Equals x streamDict (Tensor.summed.V (a * hot * w) (Bfloat.neurons ++ if r then [owner, Bfloat.expert] else [])) ((downSum i
        r).val x.W) := by
  cases r
  · exact (sums [(Frame.neuron Z, Bfloat.neurons)] (((h.mono (by amid)).scale (q.mono (by simp))).scale
      (k.equals (.one (.tail _ (.head _)) (.one (.head _) .nil)))) (Dict.valid _) (by simp [Dict.axes])).congr fun _ _ _ =>
          by simp [downSum]; rfl
  · exact sums [(Frame.expert Z, [owner, Bfloat.expert]), (Frame.neuron Z, Bfloat.neurons)] (((h.mono (by amid)).scale
      (mono (D := heldDict) q (by amid))).scale (k.equals (.one (.head _) (.one (.tail _ (.head _)) (.one (.tail _ (.tail _
          (.head _))) .nil)))))
      (Dict.valid _) (by simpa [Dict.axes] using List.perm_append_comm (l₂ := [_, _]))
end
theorem gated_sizes : let g := gateSite Z batch i r; let u := neuronSite Z batch i r
    ((g.first = 0 ∧ u.first = g.entry.width) ∧ ∀ s ∈ [g, u], s.table = g.table ∧ s.width = g.entry.width + (u.entry.width + 0) ∧
        s.entry ∈ entries) ∧
    (∀ key, (inward i r key).point = g.entry.point) ∧ (gateSum i r).point = g.entry.point ∧ (neuronSum i r).point ≤ u.entry.point
        ∧
    u.entry.shape = .store ∧ "value" ∈ g.roles ∧ ups Z batch i r = .leaf (upsName i r) g.table.ixs g.entry.point ∧
    [gateEntry r, neuronEntry r] = [g, u].map (·.entry) ∧ g.table.ixs = tok batch [Frame.neuron Z] := by
  have : (gateEntry r).width = (if r then 150 else 146) ∧ (neuronEntry r).width = (if r then 102 else 98) ∧
    180 + (gateEntry r).point ≤ (neuronEntry r).point := by revert r; decide +kernel
  cases r <;> exact ⟨by simp [gateSite, neuronSite, site, entries, this], fun _ => rfl, rfl, this.2.2, rfl,
    by simp [gateSite, site, Site.roles, gateEntry], rfl, rfl, rfl⟩
section
variable {α β : Type} {H R : Known} {C : β → Prop} {names : List Nm} {post : β → Known}
theorem Yields.pure_bind {y : α} {j} (h : Yields H (j y) C names R post) : Yields H (Pure.pure y >>= j) C names R post := h
theorem Yields.yes {a b} (h : Yields H a C names R post) : Yields H (if true = true then a else b) C names R post := h
theorem Yields.no {a b} (h : Yields H b C names R post) : Yields H (if false = true then a else b) C names R post := h
end
theorem Yields.gated {input hot} (b : ∀ q ∈ gatedGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => Equals x streamDict input ((if r then shareEx i else normedMiddle Z batch i).val x.W) ∧
      Equals x (if r then heldDict else []) hot ((if r then hotEx i else 1).val x.W)) (gated.V name r input hot) (fun _ => True)
      (gatedNames i r) (Gates i r) fun y x => Equals x streamDict y ((downSum i r).val x.W) := by
  let g := gateSite Z batch i r
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := gated_sizes (i := i) (r := r); obtain ⟨m1, m2, m3⟩ := mem_gated (r := r)
  unfold gated.V; rw [s8]
  refine .mono (.bind (.onTokens [g, neuronSite Z batch i r] g.table (Frame.neuron Z) s9 ⟨by simp [starts, s1.1, g], nofun,
      s1.2⟩) (fun _ _ => trivial)
    (names' := (if r then [g.name "sum"] else []) ++ (siteNames g ++ upsName i r :: (siteNames (neuronSite Z batch i r) ++ [])))
    (R' := fun x => x.Nil (gateSum i r - inward i r "gate") ∧
      (Summed false g (gateSum i r) x ∧ ∀ u ∈ none, x.Nil (g.part "masked" - u)) ∧ x.Nil (.leaf (upsName i r) g.table.ixs
          g.entry.point - inward i r "up") ∧
      Summed false (neuronSite Z batch i r) (neuronSum i r) x ∧ True) ?_) (by simp [gatedNames, g]) fun x _ => ?_
  swap; · simp only [Gates, rules_iff, Summed, Firms, List.forall_mem_cons, g, s7,
            List.not_mem_nil, Option.not_mem_none, false_imp_iff, implies_true, imp_and, and_true]
          exact iff_of_eq (by ac_rfl)
  rintro _ (_ | @⟨_, y, _, _, G, _ | @⟨_, z, _, _, N, ⟨⟩⟩⟩)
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
   exact .bind (.equals G _ s3.le none nofun fun x h => h) (fun x h => ⟨h.1.1.1.2 _ (.head _), h.2, .none⟩) fun _ _ =>
    .assoc <| .reading (b _ m2) fun w _ _ => .pure_bind <| .sums G.laid.table.1.2.1 fun u ua up uh => .title (a := u) G.valid
        G.spells G.covers up (fun _ m => ua ▸ m) _
      (fun x h => (h.1.1.1.1.1.1.2.inward h.1.1.1.1.1.1.1 h.2).of_has uh) (fun x _ e _ => grid_of_point (s2 _).le _ e) <|
    .bind (.nearest N s5 _ s4 fun x h => h) (fun x h => ⟨h.1.1.1.1.1.1.2 _ (.tail _ (.head _)),
      ((h.1.1.2.1 s6).equals G.spells).scale (h.2.equals G.spells)⟩) fun v _ => .reading (b _ m3) fun w _ _ =>
    .pure trivial fun x h => h.1.1.1.1.1.1.1.1.1.2.down (h.1.2.equals N.spells) h.2
end Readable.Direct.Dy
