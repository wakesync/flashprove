-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer in bf16 behind its mixer (KL.Bf16.secondRules). -/
import Dyadic.Route
import Dyadic.Tiles
import Dyadic.Worlds
import Floats.Booking
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.V.val stepStarts sigmoidSteps
variable [M : Bfloat] (i : ℕ) (m z : Spec.Dy)
local notation "Z" => M.frame
def middleSum : Spec.Dy := z + .sums [Frame.head Z, Bf16.pair, Bf16.side] (m * weights i "o" (.on [Frame.d Z] :: channel
    (Frame.head Z)))
def outputSum : Spec.Dy := (middles Z batch i).value + (downSum i false + downSum i true)
def blockNames : List Nm := (middles Z batch i).table.table :: siteNames (middles Z batch i) ++ wordNames (normWords batch i
    "norm2") ++
  routeNames i ++ gatedNames i false ++ gatedNames i true ++ (Bf16.outputs Z batch i).table.table :: siteNames (Bf16.outputs Z
      batch i)
def blockSites : List (Bool × Bf16.Site × Spec.Dy) := [(false, middles Z batch i, middleSum i m z), (true, gaps Z batch i, gapSum
    i),
  (false, gateSite Z batch i false, gateSum i false), (false, neuronSite Z batch i false, neuronSum i false),
  (false, gateSite Z batch i true, gateSum i true), (false, neuronSite Z batch i true, neuronSum i true),
  (true, Bf16.outputs Z batch i, outputSum i)]
def tagsOf (l : List Nm) : List (Spec.Kind × String) := l.map fun n => (n.kind, n.key)
/-- Names don't go by sizes. -/
@[reducible] def sizeless : Bfloat :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩, ⟨{ question := 0 }, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, [],
      false⟩
theorem ranked_block {n} : Ranked n (blockNames i) (3 * i + 4) := by
  refine (ranked (n := n) (i := i) (tagsOf (@blockNames sizeless 0)) 4).perm (.of_eq ?_)
  simp only [blockNames, routeNames, gatedNames, named, tagsOf, List.map_append]; rfl
theorem ranked_norm {n} : Ranked n (wordNames (normWords batch i "norm1")) (3 * i + 2) :=
  ranked (tagsOf (wordNames (normWords ⟨0, 0, 0, false⟩ 0 "norm1"))) 2
variable [Setting] [Booked] [S : Short]
def Blocked (x : Both) : Prop := (∀ R ∈ (middles Z batch i).rules (middleSum i m z) :: secondRules Z batch i, R.Hold x.W) ∧
  (x.honest → Firms (blockSites i m z) x.W)
def Weighed : Prop := ∀ q ∈ Bfloat.layerGroups, Booked.float s!"layer{i}/{q.1}" ⟨.long, i, q.1⟩ q.2
variable {i m z} {n : Normed.V} {x : Both}
theorem hidden_zero : Frame.hidden Z i = 0 := by
  have := (of_decide_eq_true S.supported).2.2.1; simp only [List.append_eq_nil_iff] at this; simp [Frame.hidden, this]
theorem second_iff : (∀ R ∈ secondRules Z batch i, R.Hold x.W) ↔ (normRules Z batch i "norm2" "numbers2" (middles Z batch
    i).value).Hold x.W ∧
    ((routeWords batch i).rules.Hold x.W ∧ x.Bits (Bf16.choice Z batch i, 1) ∧ ∀ z ∈ exactOfExperts i, x.Nil z) ∧
    ∀ q ∈ (blockSites i m z).tail, (q.2.1.rules q.2.2).Hold x.W := by
  have : Spec.Both.Hold { plain := { bits := [(Bf16.choice Z batch i, 1)] } } x.W ↔ x.Bits (Bf16.choice Z batch i, 1) := by
    simp [x.exact_iff, x.hold_iff]
  rw [secondRules, if_pos hidden_zero, ← this, ← exactly_iff]
  simp only [expertRules, expertPlates, blockSites, double, both_all, List.map, List.cons_append, List.nil_append, List.tail,
      List.forall_mem_cons]
  exact ⟨fun ⟨a, b, c, d, e, f, ⟨g, h, _⟩, ⟨j, k, _⟩, l⟩ => ⟨a, ⟨b, c, f⟩, d, g, h, j, k, e, nofun⟩,
    fun ⟨a, ⟨b, c, f⟩, d, g, h, j, k, e, _⟩ => ⟨a, b, c, d, e, f, ⟨g, h, nofun⟩, ⟨j, k, nofun⟩, nofun⟩⟩
theorem Weighed.at (b : Weighed i) (q) (h : q ∈ Bfloat.layerGroups := by simp [Bfloat.layerGroups, matrixGroups, wordGroups]) :
    Booked.float s!"{s!"layer{i}"}/{q.1}" ⟨.long, i, q.1⟩ q.2 := b q h
theorem Yields.first (b : Weighed i) {a} :
    Yields (fun x => Based (longData Z batch) x.W ∧ Equals x streamDict a (z.val x.W))
      (norm.V s!"layer{i}" "1" a channels [] s!"numbers{"1"}" s!"gain{"1"}") (·.x = a) (wordNames (normWords batch i "norm1"))
      (fun x => (normRules Z batch i "norm1" "numbers1" z).Hold x.W) fun n x => n.Is i "norm1" "gain1" z x :=
  .norm i _ _ _ z (b.at ("numbers1", _)) (b.at ("gain1", _))
theorem Yields.layer (b : Weighed i) (point : m.point ≤ 133 ∧ z.point ≤ 266) {o before} :
    Yields (fun x => Based (longData Z batch) x.W ∧ Equals x streamDict n.x (z.val x.W) ∧
      Equals x (channelDict (Frame.head Z) Bfloat.heads) o (m.val x.W)) (layer.V s!"layer{i}" n o before) (fun _ => True)
          (blockNames i)
      (Blocked i m z) fun y x => Equals x streamDict y.1 ((streamEx Z batch (i + 1)).val x.W) := by
  unfold layer.V; let s := middles Z batch i; let t := Bf16.outputs Z batch i
  refine .mono (names := [s.table.table] ++ (siteNames s ++ (wordNames (normWords batch i "norm2") ++ ([] ++ (routeNames i ++
      (gatedNames i false ++
    (gatedNames i true ++ ([t.table.table] ++ (siteNames t ++ []))))))))) (R := fun x => (∀ y ∈ [s], y.laid.Hold x.W) ∧
    Summed false s (middleSum i m z) x ∧ (normRules Z batch i "norm2" "numbers2" s.value).Hold x.W ∧ True ∧ Routes i x ∧ Gates i
        false x ∧
    Gates i true x ∧ (∀ s ∈ [t], s.laid.Hold x.W) ∧ Summed true t (outputSum i) x ∧ True) ?_ ?_ ?_
  refine .bind (.onTokens [middles Z batch i] _ (Frame.d Z) rfl ⟨rfl, nofun, by simp [s, middles, site, Bf16.entries]⟩) (fun _ _
      => trivial) ?_
  rintro _ (_ | ⟨G, ⟨⟩⟩)
  refine .reading (b.at ("o", [channels, Bfloat.heads, coordinates])) fun w _ _ => .bind (.nearest G rfl (middleSum i m z)
      (max_le point.2 (Nat.add_le_add_right point.1 133)) fun x h => h)
    (fun x h => ⟨h.1.2 _ (.head _), h.1.1.2.1.plus (.sums [(Frame.head Z, Bfloat.heads), (Bf16.pair, pairs), (Bf16.side,
        [Bfloat.side])] ((h.1.1.2.2.mono (by amid)).scale
      (h.2.equals (.one (by simp) (.one (by simp) (.two (A := pairs) (B := [Bfloat.side]) (by simp) (by simp) .nil)))))
          (Dict.valid _)
      (by simp [Dict.axes, coordinates]))⟩) fun y _ => ?_
  refine .bind (.norm i "norm2" _ _ (middles Z batch i).value (b.at ("numbers2", _)) (b.at ("gain2", _))) (fun x h => ⟨h.1.1.1.1,
      h.2.equals G.spells⟩)
    fun u _ => .closeAfter <| .closeAfter <| .bind (K := fun _ => True) (B := fun _ => True) (names := []) (R := fun _ => True)
        (P := fun _ _ => True)
      (Declares.forIn (fun _ _ l => True ∧ (∀ v ∈ l, v.Inside) ∧ Tells (fun _ => True) l [] (fun _ => True) [] fun _ => True)
        ⟨trivial, nofun, .nil fun _ => id⟩ fun _ _ _ _ l _ h => ?_) (fun _ _ => trivial) fun _ _ => ?_
  · refine (Declares.lift (Does.weight.mono fun w l q => ⟨q.1, by simp [q.1, Event.Alters]⟩)).bind fun w _ e =>
      Declares.closeAfter.bind fun _ _ f =>
      .pure ⟨_, rfl, trivial, ?_⟩
    subst e f
    exact ⟨List.forall_mem_append.2 ⟨h.2.1, List.forall_mem_singleton.2 trivial⟩, (h.2.2.append (fun _ => id) (fun _ => id)
      ((Tells.nil fun _ _ => trivial).skip (v := .weight w) ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ =>
          trivial⟩⟩)).mono (fun _ => id) .rfl (by simp) fun _ => id⟩
  have g : ∀ q ∈ gatedGroups, _ := fun q k => b.at q (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop (i :=
      7) k)))
  refine .bind (.route (b.at ("router", _)) (b.at ("dense", _))) (fun x h => ⟨h.1.1.1.1.1.1, h.1.2⟩) fun v _ =>
    .bind (.gated g) (fun x h => ⟨h.1.1.2.tensor, .digit⟩) fun c _ => .bind (.gated g) (fun x h => h.1.2) fun d _ =>
    .bind (.onTokens [Bf16.outputs Z batch i] _ (Frame.d Z) rfl ⟨rfl, fun _ => rfl, by simp [t, Bf16.outputs, site,
        Bf16.entries]⟩) (fun _ _ => trivial) ?_
  rintro _ (_ | ⟨O, ⟨⟩⟩)
  exact .bind (.nearest O rfl (outputSum i) (le_of_eq rfl) fun x h => h)
    (fun x h => ⟨h.2 _ (.head _), (h.1.1.1.1.1.1.2.equals G.spells).plus (h.1.1.2.plus h.1.2)⟩) fun _ _ => .pure trivial fun x h
        => h.2.equals O.spells
  · simp [blockNames, s, t]
  intro x _
  have : (∀ z ∈ exactOfExperts i, x.Nil z) ↔ (∀ z ∈ (exactOfExperts i).take 8, x.Nil z) ∧ x.Nil (ups Z batch i false - inward i
      false "up") ∧
      x.Nil (gateSum i true - inward i true "gate") ∧ x.Nil (ups Z batch i true - inward i true "up") := by
    rw [← List.take_append_drop 8 (exactOfExperts i), List.forall_mem_append, List.take_append_drop]
    exact and_congr_right' (List.forall_mem_cons.trans (and_congr_right' (List.forall_mem_cons.trans (and_congr_right'
        List.forall_mem_singleton))))
  have e : x.Nil (gateSum i false - inward i false "gate") := fun _ _ => by simp [gateSum]
  rw [Blocked, List.forall_mem_cons (l := secondRules ..), second_iff (m := m) (z := z), this]
  simp only [Routes, Gates, rules_iff, Summed, Firms, blockSites, List.tail, List.forall_mem_cons, e, List.not_mem_nil,
      false_imp_iff, implies_true,
    and_true, true_and, s, t]
  simp only [imp_and]; exact iff_of_eq (by ac_rfl)
end Readable.Direct.Dy
