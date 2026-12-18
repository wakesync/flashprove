-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of the family ints is that of its rules. -/
import Direct.ClassInteger
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open Ints (heatGroup floorAsk)
local notation "𝔽" => Direct.F
local notation "up" m => StateT.lift (StateT.lift m)
theorem far_long (d : Depth) (far : d.far) : d.reach = ⟨true⟩ := by obtain ⟨_ | _ | _ | _⟩ := d <;> first | rfl | cases far
theorem start_dial (R Z Z') : @Ints.startAsks R Z = @Ints.startAsks R Z' :=
  congrArg (gatedAsks _ _ _) (by delta KL.Sized.bounds; exact (if_pos rfl).trans (if_pos rfl).symm)
variable [Setting] [Depth] (c : KL.Ints.Cells) (i : ℕ)
def firstKeys (ks : List String) : Tensors → Prop := Somewhere (blockData false) (Keys (@Ints.startAsks Depth.reach ⟨none⟩) ks)
def IntsTurn := firstKeys ["turn"]
def IntsNorm := firstKeys ["outer/least", "outer/root", "outer/spill", "outer/longest"]
/-- Rules as bounds without gates. -/
def heatAsks (j : ℕ) : List Ask := (heatGroup j).core.zero.map (⟨[], "", [], 0, ·⟩) ++ (heatGroup j).asks
def Heated (j : ℕ) : Tensors → Prop := Somewhere (blockData false) fun W => ∀ q ∈ heatAsks j, q.Met W
def Warm := Heated 0
def Heat (i : ℕ) := Heated (i + 1)
def FarLayers : Tensors → Prop := Somewhere (blockData false) fun W => ∀ g < KL.Menu.layers / 4, (floorAsk (4 * g + 4)).Met W
section
variable (b : Bool) {rows : List Row} {H} (F : Filing) (plain : ((∀ r ∈ rows, r.mask = none) ∧ rowsOk rows : Bool))
def heatRows := [plainRow 31 203 "heat"]
theorem kin_mem : kin b ∈ ["ints", "super", "wide"] := by cases b <;> decide
/-- The scene of a start. -/
def opening : Scene := scene (rows := rows) (sw := [switchRow "start" 0 (kin b) "family"]) (N := knows H (blockData b)) (of_decide_eq_true plain).2
  ⟨by simp +contextual [(of_decide_eq_true plain).1], List.forall_mem_singleton.2 (F.owner _ (kin_mem b))⟩ fun θ W n =>
  ⟨n.1.small, by simp +contextual [(of_decide_eq_true plain).1], List.forall_mem_singleton.2 (n.2.1.owner (kin_mem b))⟩
theorem start_name : (switchRow "start" 0 (kin b) "family").1 = (start.V (kin b)).switch := by cases b <;> evident
theorem opening_sited : Sited (opening (H := H) b F plain) (start.V (kin b)).switch 1 [] [] :=
  ⟨by unfold opening; exact start_name b ▸ numbered (j := 0) _ _ _ rfl, nofun⟩
theorem opening_placed (near : b → Depth.far = false) : Placed (opening (H := H) b F plain) (if b then wideStart else intsStart) "start" 0 default :=
  ⟨fun θ W n q m => n.2.1.model (by cases b <;> simp_all [modelReadings]), by simp⟩
end
variable [Fact Sane] [M : Outline] [Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {c i H weight} (r : Ready H weight c) {θ W} (k : knows H [] θ W)
  (lt : i < KL.Menu.layers) {a : Tensor.V}
include r
theorem states_intsTurn (h : Lone a (numberOf "model/turn")) :
    States H ((up turned.V "ints" (allSpans :: Model.pos :: coordinate)) >>= fun t => Scope.atMost.V (start.V "ints") t (a * a) 28) IntsTurn := by
  have e := r.reach'; have F := r.filing
  have k part (m : part ∈ ["cos", "sin"]) θ W (n : knows H (blockData false) θ W) := (n.2.1.model (key := "words/" ++ "" ++ part) (r := .flat s!"model/{"ints"}/{""}{part}" [32 * longest, 64]) (by
    simp only [modelReadings, List.mem_append]; exact .inl (.inr (List.mem_flatMap.2 ⟨_, .head _, List.mem_flatMap.2 ⟨_, m, .head _⟩⟩)))).1
  let rows : List Row := { var := KL.Llama.position, lead := allSpans, post := [Model.pos] } :: pairRows 13 14 ""
  let A := allSpans :: Model.pos :: coordinate; let ixs := each [KL.Llama.position, KL.Llama.cA]
  refine .of (coherent_block false) (.begin ?_); rw [longest] at k; rw [e] at k ⊢
  obtain ⟨a₁, a₂, a₃, rfl, u⟩ := r.sizes; let _ := outlined a₁ a₂ a₃; replace u := u.spans; rw [e] at u
  obtain @⟨⟨_ | _⟩⟩ := R <;> (
    try (obtain rfl := u rfl)
    let c' := opening (H := H) (rows := rows) false F (by evident); have t : Sited c' .. := opening_sited ..
    have h := h.model (c := c') (key := "turn") (fun _ _ n => n.2.1) (by simp)
    have f part m := makes_fitted (c := c') (A := A) [] ixs [(18, 0), (14, 0)] (k part m) (by fin_cases m <;> exact of_decide_eq_true (by evident)) (by evident) (by evident)
    refine Adds.assoc (N := c'.N) (.made ((f _ (.head _)).bind fun _ x => (f _ (.tail _ (.head _))).bind fun _ y => .pure (Q := (Sees c' · _ _ _)) ((x.2.mul x.2).add (y.2.mul y.2))) fun _ _ => ?_)
    keyed t; exact .done trivial)
theorem states_intsNorm (h : Lone a (numberOf "model/wide")) : States H (norm.V (start.V "ints") "outer" (Menu.embedded * a) (4 * outerLength) 29 17) IntsNorm := by
  let c' := opening (H := H) (rows := []) false r.filing rfl; have t : Sited c' .. := opening_sited ..; have p : Placed c' .. := opening_placed _ _ _ nofun
  have h := h.model (c := c') (key := "wide") (fun _ _ n => n.2.1) (by simp)
  refine .of (coherent_block false) (.begin (N := c'.N) ?_)
  simp only [norm.V, bind_assoc, OfNat.ofNat_ne_zero, if_false, gt_iff_lt, Nat.ofNat_pos, if_true]
  word x; keyed t; word x; keyed t; word x; keyed t; keyed t; exact .done trivial
theorem states_warmth (far : Depth.far) : States H (warmth.V (start.V "ints")) Warm := by
  let c' := opening (H := H) (rows := heatRows) false r.filing (by evident); have t : Sited c' .. := opening_sited ..
  refine .of (coherent_block false) (.last (N := c'.N) ?_)
  simp only [warmth.V, warmest, bind_assoc]; ordered [4, 1, 0, 2, 3]
  refine .made (makes_fitted (c := c') (r := .flat "model/ints/warm" [32]) (n := ⟨.weight, 0, "words/warm"⟩) [] (each [KL.Reach.heat]) [(KL.Reach.heat.name, 0)]
    (fun _ _ n => (n.2.1.model (by simp [modelReadings, far])).1) (by decide +kernel) (by evident) (by evident)) fun _ x => .made makes_number fun y h => ?_
  replace x := x.2
  have h := h.sees (c := c') fun _ _ n e _ => (n.2.1.number (key := "ints/heats") (by simp [modelNumbers, far])).one (by decide +kernel) e
  step t; table z; as z (List.getD _ · 0) (.upTo 32 fun j => KL.Ints.is KL.Reach.heat j * .num (KL.Reach.Int.warmth.getD j 0 - 2048))
  step t; step t; step t; step t; exact .pure trivial
omit r in
theorem sees_switch {c' : Scene} (t : ∀ θ W, c'.N θ W → Told W.weights) (far : Depth.far) (lt : i < KL.Menu.layers) {kind name} (m : kind ∈ ["block", "far"])
    (e : name = "/" ++ ("ints" ++ ("/" ++ kind))) : Makes (isOn.V (s!"layer{i}" ++ name)) (Sees c' · [] [] fun W => (KL.Sized.switch (i + 1) kind).val W) :=
  makes_isOn.mono fun _ h => h.sees fun θ W n _ _ => by
    rw [e, ← String.append_assoc (s₂ := "/"), ← String.append_assoc (s₂ := "ints"), ← String.append_assoc (s₂ := "/")]
    exact ((t θ W n).switch lt (.tail _ (.head _)) (by revert kind; simp [far]) [0] (by simp [InBox])).symm
theorem states_farLayers (far : Depth.far) : States H farLayers.V FarLayers := by
  let c' := opening (H := H) (rows := []) false r.filing rfl
  have e : layers = KL.Menu.layers := let ⟨_, _, _, e, _⟩ := r.sizes; e ▸ rfl
  refine .of (coherent_block false) ((Adds.forM (N := c'.N) (C := fun n => (floorAsk (n + 4)).Met) fun n m => ?_).congr fun _ _ _ => by simp [List.mem_range', e, forall_comm (α := ℕ)])
  have lt : n + 3 < KL.Menu.layers := by simp [List.mem_range', e] at m; omega
  have sw {i} lt {kind name} := sees_switch (i := i) (c' := c') (kind := kind) (name := name) (fun _ _ n => n.2.1) far lt
  simp only [List.range', List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, added.V, List.foldl]
  iterate 4 refine .made (sw (by omega) (.tail _ (.head _)) (by decide)) fun _ _ => ?_
  refine .made (sw lt (.head _) (by decide)) fun _ _ => ?_
  apply Adds.notNegative; seen; exact fun _ _ _ _ _ _ _ => .inl nofun
  evident; answer; agree
include lt
theorem states_heat (far : Depth.far) : States H (heat.V (intsScope weight i)) (Heat i) := by
  have p : Placed (r.layer lt) .. := block_placed _ _ _ _ nofun; have t : Sited (r.layer lt) .. := (block_sites _ _ _ _ weight).1
  refine .of (coherent_block false) (.last (N := (r.layer lt).N) ?_)
  simp only [heat.V, warmest, bind_assoc]; ordered [1, 2, 0]
  word x; word y; step t; apply Adds.forget; word y; word y; step t
  refine .made (sees_switch (c' := r.layer lt) (fun _ _ n => n.2.1) far lt (.tail _ (.head _)) (by decide)) fun _ y =>
    .next (Adds.nought _ [] (y.mul x) (fun _ _ _ _ _ _ _ => .inl nofun) rfl (.of rfl rfl ?_)).1 (.pure trivial)
  agree
omit lt
include k
theorem ints_parts : ∃ U, knows H (blockData false) θ U ∧ W.weights = U.weights ∧ (∀ i < KL.Menu.layers, Ints.Dead (i + 1) U) ∧ let w := U.weights; let _ := Depth.reach
    (IntsTurn w ∧ IntsNorm w ∧ (∀ i < KL.Menu.layers, IntsLayer c i w) ↔ (∀ q ∈ @Ints.startAsks _ ⟨some c⟩, q.Met U) ∧ ∀ i < KL.Menu.layers, Ints.Layer c (i + 1) U) := by
  obtain ⟨U, t⟩ := (coherent_block false).world k.1; have n := k.twin t
  refine ⟨U, n, t.2.symm, fun i lt key m e he o => ?_, ?_⟩
  · have m' : key ∈ kinKeys false := (by decide : _ ⊆ kinKeys false) m
    obtain ⟨_, w, -⟩ := r.weighs lt m' fun _ _ => id; obtain ⟨⟨u, v⟩, -⟩ := r.seated lt (fun _ _ => id) key m'
    have := Weighs.dead (c := r.at lt _ key) _ _ _ w u v n he fun l => o ((ajar_iff (ls := [(999, 1), (12, 0)]) (by evident) (by evident) n he).2 (opens (by fin_cases m <;> evident) l))
    fin_cases m <;> exact this
  have keys {A ks} (h : (ks.map (pick A)).all fun q => (q.a :: q.gates).all (·.reads [] (blockData false))) : Somewhere _ (Keys A ks) U.weights ↔ Keys A ks U :=
    Steady.iff (by have := steady_asks h; simp only [List.forall_mem_map] at this; exact this) t.1
  intro _ _; rw [← and_assoc]; refine and_congr ?_ (forall₂_congr fun i _ => Steady.iff (.and (steady_asks ?_) (.and ?_ steady_groups)) t.1)
  · rw [IntsTurn, IntsNorm, firstKeys, firstKeys, keys (by evident), keys (by evident), Keys, Keys, ← List.forall_mem_append, start_dial _ ⟨some c⟩ ⟨none⟩]; exact (met_keys _ (by evident)).symm
  · generalize Depth.reach = R; obtain ⟨_ | _⟩ := R <;> evident
  · simpa only [List.forall_mem_map] using steady_items (l := (kinKeys false).map (rangeItem false (i + 1))) (by evident)
theorem ints_passes : let F := KL.Menu.ints ⟨some c⟩; let w := W.weights
    F.once.Passes F.onceData w ↔ IntsTurn w ∧ IntsNorm w ∧ ∀ i < KL.Menu.layers, IntsLayer c i w :=
  let ⟨_, n, e, d, h⟩ := ints_parts r k; e ▸ (Ints.rules_iff c rfl n.2.1 n.1 d).trans h.symm
theorem farInts_passes (far : Depth.far) : let F := @KL.Reach.ints _ c ⟨2⟩; let w := W.weights
    F.once.Passes F.onceData w ↔ (IntsTurn w ∧ IntsNorm w ∧ ∀ i < KL.Menu.layers, IntsLayer c i w) ∧ Warm w ∧ FarLayers w ∧ ∀ i < KL.Menu.layers, Heat i w := by
  obtain ⟨U, n, e, d, h⟩ := ints_parts r k
  have heat j (s : (heatAsks j).all fun q => (q.a :: q.gates).all (·.reads [] (blockData false))) (w : ∀ q ∈ (heatGroup j).core.within, Item.Holds q U) :
      (heatGroup j).Met U ↔ Heated j U.weights := by
    rw [Heated, (steady_asks s).iff n.1, Group.Met, hold_iff rfl, and_iff_left w, heatAsks, List.forall_mem_append, List.forall_mem_map]; simp [Ask.Met, Ajar, spelled_none]
  obtain ⟨a, b⟩ := n.2.1.model (key := "words/warm") (r := .flat "model/ints/warm" [32]) (by simp [modelReadings, far])
  obtain ⟨x, y⟩ := n.2.1.model (key := "model/ints/heats") (r := .flat "model/ints/heats" [1]) (by simp [modelReadings, modelNumbers, far])
  rw [e]; refine (Ints.far_iff c rfl n.2.1 n.1 d ?_).trans (and_congr h.symm (and_congr (heat 0 (by evident) (List.forall_mem_cons.2 ⟨a.within (b (by decide)) n.1.small (by evident) (by decide),
    List.forall_mem_singleton.2 (x.within (y (by decide)) n.1.small (by evident) (by decide))⟩)) (and_congr (.symm (Steady.iff ?_ n.1))
    (forall₂_congr fun i _ => heat _ (by evident) nofun))))
  · exact far_long _ far
  · exact fun U V a t k g l => steady_asks (qs := [_]) (by evident) U V a t (List.forall_mem_singleton.2 (k g l)) _ (.head _)
end Readable.Menu.Said
