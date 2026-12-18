-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer with all kinds (KL.Bf16.Mix.Plan.layerRules). After Dyadic/Block and Layer. -/
import Dyadic.Layer
import Mixed.Heads
import Mixed.Gated
import Mixed.Scan
import Mixed.Experts
import Mixed.Homes
import Mixed.Booking
import Mixed.Twins.Layer
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.V.val stepStarts sigmoidSteps
variable [M : Readable.Mixed] (i : ℕ)
attribute [local instance] reached
local notation "Z" => M.frame
local notation "Plan'" => M.sizes.plan M.frame
def layerNames : List Nm := let s := Mix.inner Z batch i; let t := Mix.outer Z batch i
  ⟨.long, i, "awake/bit"⟩ :: (attentionNames i ++ (scanNames i ++ ([s.table.table] ++ (siteNames s ++ (wordNames (normWords batch i "norm2") ++
    (routeNames i ++ (gatedNames i false ++ (gatedNames i true ++ (manyNames i ++ ([t.table.table] ++ (siteNames t ++ [])))))))))))
def woken : Spec.Dy := Mix.awake Z i - weights i "awake" (each [Frame.head Z])
variable [Setting] [Booked] [S : Short] [T : Spanned] [Scans] [Manifold]
/-- The rules of layer i behind its first norm. -/
def Layered (x : Both) : Prop := let z := streamEx Z batch i; let s := Mix.inner Z batch i; let t := Mix.outer Z batch i
  x.Nil (woken i) ∧ Wakes i z x ∧ Scanned i z x ∧ (∀ y ∈ [s], y.laid.Hold x.W) ∧ Summed false s ((Plan').middleSum batch i) x ∧
  (normRules Z batch i "norm2" "numbers2" s.value).Hold x.W ∧ Routes i x ∧ Gates i false x ∧ Gates i true x ∧ Gathers i s.value x ∧
  (∀ y ∈ [t], y.laid.Hold x.W) ∧ Summed true t ((Plan').addedSum batch i) x ∧ True
def Weighed : Prop := ∀ q ∈ Readable.Mixed.layerGroups, Booked.float s!"layer{i}/{q.1}" ⟨.long, i, q.1⟩ q.2
/-- What is known ahead of a layer. -/
def Ahead (Y : Starts) (W : Spec.World) : Prop :=
  (Public Y W ∧ Picked i W ∧ Woken i W) ∧ Based (scan.data batch) W ∧ Pooled i W
variable {i} {Y : Starts} {Q : Seating.V} {x : Both}
theorem head_iff : (∀ R ∈ Mix.headRules Z batch i (streamEx Z batch i), R.Hold x.W) ↔
    (normRules Z batch i "norm1" "numbers1" (streamEx Z batch i)).Hold x.W ∧ x.Nil (woken i) ∧ ∀ R ∈ headParts i (streamEx Z batch i), R.Hold x.W := by
  simp only [headParts, Mix.headRules, Mix.headPlates, attentionRules, attentionPlates, List.take, List.tail, List.drop, List.map,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.forall_mem_cons, exactly_iff, woken,
    show ∀ l, (Bf16.exactly l).exact.zero = l from fun _ => rfl, List.dropLast]
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact iff_of_eq (by ac_rfl)
theorem gated_iff : (∀ R ∈ Mix.gatedRules Z batch i, R.Hold x.W) ↔ (normRules Z batch i "norm2" "numbers2" (middles Z batch i).value).Hold x.W ∧
    Routes i { x with honest := false } ∧ Gates i false { x with honest := false } ∧ Gates i true { x with honest := false } := by
  have : Spec.Both.Hold { plain := { bits := [(Bf16.choice Z batch i, 1)] } } x.W ↔ x.Bits (Bf16.choice Z batch i, 1) := by
    simp [x.exact_iff, x.hold_iff]
  have e : x.Nil (gateSum i false - inward i false "gate") := fun _ _ => by simp [gateSum]
  simp only [Mix.gatedRules, expertRules, expertPlates, double, both_all, List.map, List.cons_append, List.nil_append, List.eraseIdx,
    List.forall_mem_cons, this, exactly_iff, Routes, Gates, exactOfExperts, List.getD_cons_succ, List.getD_cons_zero,
    show ∀ l, (Bf16.exactly l).exact.zero = l from fun _ => rfl, List.take]
  exact ⟨fun ⟨a, b, c, d, ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _⟩, ⟨g, h, _⟩, ⟨j, k, _⟩, _⟩ =>
      ⟨a, ⟨⟨b, c, d, f0, f1, f2, f3, f4, f5, f6, f7, nofun⟩, nofun⟩, ⟨⟨g, h, e, f8⟩, nofun⟩, ⟨j, k, f9, f10⟩, nofun⟩,
    fun ⟨a, ⟨⟨b, c, d, f0, f1, f2, f3, f4, f5, f6, f7, _⟩, _⟩, ⟨⟨g, h, _, f8⟩, _⟩, ⟨j, k, f9, f10⟩, _⟩ =>
      ⟨a, b, c, d, ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, nofun⟩, ⟨g, h, nofun⟩, ⟨j, k, nofun⟩, nofun⟩⟩
theorem Layered.parts (n : (normRules Z batch i "norm1" "numbers1" (streamEx Z batch i)).Hold x.W) (h : Layered i x) :
    ∀ R ∈ layerParts M.sizes Z batch i, R.Hold x.W := by
  obtain ⟨a, b, c, d, e, f, g, j, k, l, m, o, -⟩ := h
  simp only [layerParts, List.forall_mem_append, List.forall_mem_cons, head_iff, gated_iff, rules_iff]
  exact ⟨⟨⟨⟨⟨n, a, b.1⟩, c.1⟩, ⟨d _ (.head _), e.1⟩, f, ⟨g.1, nofun⟩, ⟨j.1, nofun⟩, k.1, nofun⟩, l.1⟩, ⟨m _ (.head _), o.1⟩, nofun⟩
theorem Layered.of (h : ∀ R ∈ layerParts M.sizes Z batch i, R.Hold x.W) (m : ((Plan').layerMore batch i).Hold x.W) :
    (normRules Z batch i "norm1" "numbers1" (streamEx Z batch i)).Hold x.W ∧ Layered i x := by
  simp only [layerParts, List.forall_mem_append, List.forall_mem_cons, head_iff, gated_iff] at h
  obtain ⟨⟨⟨⟨⟨n, a, b⟩, c⟩, d, f, g, j, k⟩, l⟩, o, -⟩ := h
  simp only [Mix.Plan.layerMore, Mix.Sizes.plan, Mix.Scan.part, Mix.Experts.part, both_all, List.map, List.forall_mem_cons] at m
  obtain ⟨b', ⟨c', -⟩, d', d'', g', ⟨l', -⟩, o', -⟩ := m
  simp only [Mix.gatedMore, expertMore, expertPlates, double, List.map, List.flatMap_cons, List.cons_append, List.nil_append, List.eraseIdx,
    List.forall_mem_cons] at g'
  obtain ⟨u, v, p, y, z, r, t, -⟩ := g'
  refine ⟨n, a, .of b b', .of c c', List.forall_mem_singleton.2 (rules_iff.1 d).1,
    ⟨(rules_iff.1 d).2, fun _ => firmly d'' d' (by listed) ⟨le_rfl, (Nat.zero_add _).le⟩ _ d⟩, f,
    ⟨g.1, fun _ => List.forall_mem_singleton.2 (firmly_hashed (p.of_all (.head _)) (by listed) le_rfl _ g.1.2.2.1)⟩,
    ⟨j.1, fun _ => List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩,
    ⟨k.1, fun _ => List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩, .of l l', List.forall_mem_singleton.2 (rules_iff.1 o).1,
    ⟨(rules_iff.1 o).2, fun _ => firmly_hashed (o'.of_all (.head _)) (by listed) le_rfl _ o⟩, trivial⟩
  exacts [firmly y (u.of_all (.head _)) (by listed) ⟨show 0 + (gateEntry false).width ≤ 244 by decide, (Nat.zero_add _).le.trans (Nat.le_add_right ..)⟩ _ j.1.1,
    firmly z (u.of_all (.tail _ (.head _))) (by listed) ⟨le_rfl, le_rfl⟩ _ j.1.2.1,
    firmly r (v.of_all (.head _)) (by listed) ⟨show 0 + (gateEntry true).width ≤ 252 by decide, (Nat.zero_add _).le.trans (Nat.le_add_right ..)⟩ _ k.1.1,
    firmly t (v.of_all (.tail _ (.head _))) (by listed) ⟨le_rfl, le_rfl⟩ _ k.1.2.1]
/-- **What the layering does.** -/
def Layers (Y : Starts) (f : String → Normed.V → Closing.V → XV (Tensor.V × Grid.V)) : Prop := ∀ i n before, Weighed i →
  Yields (fun x => Ahead i Y x.W ∧ n.Is i "norm1" "gain1" (streamEx Z batch i) x) (f s!"layer{i}" n before) (fun _ => True) (layerNames i)
    (Layered i) fun y x => Equals x streamDict y.1 ((streamEx Z batch (i + 1)).val x.W) ∧ ∀ l ∈ tenantSites i, AllHomed s!"layer{i}" l x
theorem declares_layer (P : Placing Y Q) : Declares (layer.V Q) fun f l => l = [] ∧ Layers Y f := by
  refine (Declares.lift ((Does.tiles P).mono fun _ _ q => ⟨q, by simp [q.1]⟩)).bind fun C _ q => .pure ⟨by simp [q.1], fun i n _ b => ?_⟩
  have p : (streamEx Z batch i).point = 133 := by cases i <;> rfl
  have b₀ : Dy.Weighed i := fun q m => b q (List.mem_append_left _ m)
  have b₁ q (m : q ∈ Readable.Mixed.furtherGroups) : Booked.float s!"{s!"layer{i}"}/{q.1}" ⟨.long, i, q.1⟩ q.2 := b q (List.mem_append_right _ m)
  have long {W} (h : Ahead i Y W) : Based (longData Z batch) W := h.2.2.1.mono (List.subset_append_left ..)
  have sa : Spells [onHeads] (each [Frame.head Z]) [Bfloat.heads] := .one (.head _) .nil
  refine .mono (.bind (K := fun _ => True) (B := fun _ => True) (names := []) (R := fun _ => True) (P := fun _ _ => True)
    (Declares.forIn (fun _ _ l => True ∧ (∀ v ∈ l, v.Inside) ∧ Tells (fun _ => True) l [] (fun _ => True) [] fun _ => True)
      ⟨trivial, nofun, .nil fun _ => id⟩ fun _ _ _ _ l _ h => ?_) (fun _ _ => trivial) (names' := layerNames i) (R' := Layered i) fun _ _ => ?_)
    (.refl _) fun _ _ => and_iff_right trivial
  · refine (Declares.lift (Does.weight.mono fun w l q => ⟨q.1, by simp [q.1, Event.Alters]⟩)).bind fun w _ e =>
      Declares.closeAfter.bind fun _ _ f => .pure ⟨_, rfl, trivial, ?_⟩
    subst e f
    exact ⟨List.forall_mem_append.2 ⟨h.2.1, List.forall_mem_singleton.2 trivial⟩, (h.2.2.append (fun _ => id) (fun _ => id)
      ((Tells.nil fun _ _ => trivial).skip (v := .weight w) ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ =>
          trivial⟩⟩)).mono (fun _ => id) .rfl (by simp) fun _ => id⟩
  refine .closeAfter <| .reading (b₁ _ (.head _)) fun w pr ax => .made Makes.require fun _ some => .title (a := w) (k := 0)
    (Dict.valid _) sa ⟨ax ▸ pr.1, ax ▸ fun _ => id, ax ▸ fun _ m _ => m⟩ pr (fun _ => id) _ (fun _ h => h.2.equals sa)
    (fun _ h => h.1.1.1.1.2.2) <| .bind (.heads P p (of_decide_eq_true some) fun y m => b₀.at y ?_)
    (fun x h => ⟨⟨⟨long h.1.1.1.1, h.1.1.1.1.1.imp_right And.left⟩, h.2.equals sa⟩, q.2 x h.1.1.1.1.1.1, h.1.1.1.2⟩) fun o _ =>
    .reading (b₀.at ("o", [channels, Bfloat.heads, coordinates])) fun w _ _ =>
    .bind (.scanned p fun y m => b₁ y (.tail _ (List.mem_append_left _ m)))
      (fun x h => have h := h.1.1.1.1.1; ⟨⟨long h.1, h.1.2.1⟩, h.2⟩) fun u _ =>
    .bind (.onTokens [Mix.inner Z batch i] _ (Frame.d Z) rfl (one_site i (by listed))) (fun _ _ => trivial) ?_
  · revert y; unfold Bfloat.layerGroups wordGroups; cases Frame.bound Z <;> simp [attentionGroups, matrixGroups]
  rintro _ (_ | ⟨G, ⟨⟩⟩)
  have g : ∀ q ∈ gatedGroups, _ := fun q k => b₀.at q (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop (i := 7) k)))
  refine .bind (.nearest G rfl ((Plan').middleSum batch i) ?_ fun x h => h) (fun x h => ⟨h.2 _ (.head _),
      ((h.1.1.1.1.1.1.1.2.stream.plus (.sums [(Frame.head Z, Bfloat.heads), (Bf16.pair, pairs), (Bf16.side, [Bfloat.side])]
        ((h.1.1.1.2.1.mono (by amid)).scale (h.1.1.2.equals (ixs := .on [Frame.d Z] :: channel (Frame.head Z)) (.one (by simp) (.one (by simp)
          (.two (A := pairs) (B := [Bfloat.side]) (by simp) (by simp) .nil))))) (Dict.valid _) (by simp [Dict.axes, coordinates]))).plus h.1.2.1).congr fun _ _ _ => ?_⟩) fun y _ =>
    .bind (.norm i "norm2" _ _ (middles Z batch i).value (b₀.at ("numbers2", _)) (b₀.at ("gain2", _)))
      (fun x h => ⟨long h.1.1.1.1.1.1.1.1.1, h.2.equals G.spells⟩) fun u _ => .closeAfter <|
    .bind (.route (b₀.at ("router", _)) (b₀.at ("dense", _))) (fun x h => ⟨long h.1.1.1.1.1.1.1.1.1.1, h.2⟩) fun v _ =>
    .bind (.gated' g) (fun x h => ⟨h.1.2.tensor, .digit⟩) fun c _ => .bind (.gated' g) (fun x h => h.1.2) fun d _ =>
    .bind (.experts rfl fun y m => b₁ y (.tail _ (List.mem_append_right _ m)))
      (fun x h => ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2, h.1.1.1.2⟩) fun e _ =>
    .bind (.onTokens [Mix.outer Z batch i] _ (Frame.d Z) rfl (one_site i (by listed))) (fun _ _ => trivial) ?_
  · show max (streamEx Z batch i).point _ ≤ _; rw [p]; exact le_of_eq rfl
  · simp [Mix.Plan.middleSum, Mix.furtherEx, Mix.attendedEx, Mix.Sizes.plan, Mix.Scan.part, add_assoc]; rfl
  rintro _ (_ | ⟨O, ⟨⟩⟩)
  refine .bind (.nearest O rfl ((Plan').addedSum batch i) (le_of_eq rfl) fun x h => h) (fun x h => ⟨h.2 _ (.head _),
    ((h.1.1.1.1.1.1.2.equals G.spells).plus ((h.1.1.1.2.1.plus h.1.1.2.1).plus h.1.2.1)).congr fun _ _ _ => ?_⟩) fun _ _ =>
    .pure trivial fun x h => ⟨h.2.equals O.spells, ?_⟩
  · simp [Mix.Plan.addedSum, Mix.furtherEx, Mix.gatedEx, Mix.Sizes.plan, Mix.Experts.part, downSum, hotEx]; rfl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -, a⟩, -⟩, -, b⟩, -⟩, -⟩, -⟩, -⟩, -, c⟩, -, d⟩, -, e⟩, -⟩, -⟩ := h
  simp only [tenantSites, List.forall_mem_cons]
  exact ⟨a, b, List.forall_mem_append (l₁ := [_, _]).2 ⟨c, d⟩, e, nofun⟩
end Readable.Direct.Dy.Mixed
