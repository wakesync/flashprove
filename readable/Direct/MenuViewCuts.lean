-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The families' rules on the shorter axes. -/
import Direct.MenuViewParts
namespace Readable.Direct
open KL hiding Parts
open KL.Spec Function
open KL.Menu (Depth Parts Family)
def _root_.KL.Menu.Family.to (F : Family) (s : Var → Var) : Family := { F with
  tabs B i := (F.tabs B i).map (·.to s), rules B i := (F.rules B i).to s, promised B i := (F.promised B i).to s
  nowEx B i := (F.nowEx B i).to s, laterEx B i := (F.laterEx B i).to s, ownHead := F.ownHead.map fun h B => (h B).to s }
theorem family_to_id {F : Family} : F.to id = F := by simp [Family.to, Tab.to_id, Rules.to_id, Ex.to_id]
def Kinds.to (ks : Kinds) (s : Var → Var) : Kinds := ks.map fun q => (q.1.to s, q.2.1.map (·.to s), q.2.2.to s)
variable {B : Batch} {i : ℕ} {s : Var → Var}
open Lean Elab Tactic Meta in
/-- The kernel compares both sides, apart from the rest. -/
elab "kernel_eq" : tactic => liftMetaFinishingTactic fun g => do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, a, _) := t.eq? | throwError "no equation"
  g.assign (← mkAuxTheorem t (← mkEqRefl a) (zetaDelta := true))
/-! ## The integer families -/
def intsCut : Var → Var := resize 39 127 63 ∘ resize 16 127 63
theorem resizes_ints : Resizes intsCut := .comp (resizes (name := 16)) (resizes (name := 39))
theorem shortens_ints {P : Parts} (ok : P.ok) (e : P.less = [(⟨127, 16⟩, ⟨63, 16⟩), (⟨127, 39⟩, ⟨63, 39⟩)]) : Shortens P intsCut id :=
  ⟨ok, fun ⟨_, _⟩ h => by simp [Parts.plain, Parts.flat, e] at h; simp only [intsCut, comp, resize]; grind, by rw [e]; decide, injective_id, rfl, rfl, rfl⟩
section
open KL.Sized KL.Ints
open Llama (Dial)
theorem ints_rest : (letI := rooms; if i = 0 then {} else Rules.all [promisedWhole B i, promisedPart B i]).to intsCut = IntsCut.promised B i ∧
    (spilled B i).to intsCut = spilled B i := by obtain _ | _ | i := i <;> constructor <;> kernel_eq
theorem ints_cut {R d} (h : @KL.Menu.seats B R) : Kinds.to (@kinds R d B i) intsCut = @IntsCut.kinds B i R d := by
  replace h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256 := h.imp_right (·.2)
  obtain ⟨_ | c⟩ := d
  · obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> obtain _ | _ | i := i <;> kernel_eq
  let _ : Dial := ⟨c⟩
  obtain _ | i := i; · kernel_eq
  have k : (@scores rooms _ _ B (i + 1)).to intsCut = @scores IntsCut.cut _ _ B (i + 1) ∧ (@attends rooms _ _ B (i + 1)).to intsCut = @attends IntsCut.cut _ _ B (i + 1) := by
    simp only [scores, attends, show Dial.cells = some c from rfl, Option.elim, Ten.Soft.attention, Ten.Soft.scores, Ten.Soft.argument, Ten.Soft.entry,
      Ten.Soft.stepOf, Ten.Soft.factorOf, Ten.Soft.marked, show ∀ n, (Llama.soft c n).cells = some c from fun _ => rfl, tab, Tab.to, Rules.to_all, List.map_cons]
    simp only [Rules.to, List.map_cons, Ex.to_sub, cells_to]
    generalize Ten.Soft.direct _ = b
    obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> cases i <;> cases b <;> constructor <;> kernel_eq
  simp only [Kinds.to, kinds, tables, layer, IntsCut.kinds, IntsCut.headTables, IntsCut.headRules, i.succ_ne_zero, if_false, Rules.to_all, List.map_cons, k]
  generalize @scores IntsCut.cut _ _ B _ = x, @attends IntsCut.cut _ _ B _ = y
  obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> cases i <;> kernel_eq
open KL.Reach KL.Reach.Int
attribute [local instance] Reach.far
variable {c : Cells} [Deal]
theorem far_cut : Kinds.to (Int.kinds c i) intsCut = IntsCut.farKinds i c := by
  obtain _ | i := i; · kernel_eq
  let _ := IntsCut.cut
  have a := soft_to (c := c) (.inl rfl); have b := soft_to (c := c) (.inr rfl)
  have far (l) : (@farTable c rooms (i + 1) l).to intsCut = farTable c (i + 1) l := by
    simp only [farTable, tab, Tab.to, Rules.to, List.map_cons, Ex.to_sub, b]; kernel_eq
  have all : (@farAll c rooms _ (i + 1)).to intsCut = farAll c (i + 1) := by
    simp only [farAll, Rules.to_all, List.map_map, comp_def, farRules, List.map_cons, fun l => own_to (far l)]
    simp only [Int.segment, Rules.to, List.map_append, to_tops (s := intsCut) fun _ => rfl, b, Ex.sums_cons, Ex.sums_nil, to_sum]; kernel_eq
  have near' : (@nearTable c rooms (i + 1)).to intsCut = nearTable c (i + 1) := by
    simp only [nearTable, tab, Tab.to, Rules.to, List.map_cons, List.map_append, Ex.to_sub, a]; kernel_eq
  have out : (@outputTable rooms _ (i + 1)).to intsCut = outputTable (i + 1) := by
    simp only [outputTable, tab, Tab.to, Rules.to, List.map_cons, Ex.to_sub, Ex.to_add, Ex.to_mul, to_number]; kernel_eq
  have att : (@Int.attends c rooms _ (i + 1)).to intsCut = Int.attends c (i + 1) := by
    simp only [Int.attends, Rules.to_all, List.map_cons, own_to near', own_to out]
    generalize (nearTable c _).own = x, (outputTable _).own = y
    simp only [nearRules, inPart, rowRules, joinedOf, Rules.to, List.map_append, List.map_cons, to_seen (s := intsCut) fun _ => rfl, a, Ex.sums_cons, Ex.sums_nil,
      Ex.to_sub, Ex.to_add, Ex.to_mul, to_sum, to_gathered (s := intsCut) ⟨rfl, rfl⟩, to_number, to_atTop, to_weighed]; kernel_eq
  simp only [Kinds.to, Int.kinds, Int.tables, Int.layer, Int.farTables, IntsCut.farKinds, IntsCut.farTables, IntsCut.farRules, i.succ_ne_zero, if_false, Rules.to_all,
    List.map_cons, List.map_map, comp_def, near', out, att, far, all]
  generalize nearTable c _ = x, outputTable _ = y, Int.attends c _ = z, farAll c _ = u
  cases i <;> kernel_eq
end

/-! ## The hybrid family -/
open KL.Super KL.Super.Hybrid
variable [Depth]
def farCut : Var → Var := resize 25 16383 8191 ∘ resize 24 16127 (8192 / Depth.grain * Depth.grain - 1)
def nearCut : Var → Var := farCut ∘ resize 8 15 7
def pickCut : Var → Var := resize 23 31 (Depth.picks.2 - 1)
theorem resizes_far : Resizes farCut := .comp (resizes (name := 24)) (resizes (name := 25))
theorem resizes_near : Resizes nearCut := .comp (resizes (name := 8)) resizes_far
theorem resizes_pick : Resizes pickCut := resizes (name := 23)
variable {P : Parts} (ok : P.ok) (flat : P.axis = 97)
include ok flat
theorem shortens_far (e : P.less = KL.Menu.superParts.less.tail) : Shortens P farCut pickCut := by
  change _ = [_, _] at e
  refine ⟨ok, fun ⟨_, _⟩ h => ?_, by rw [e]; exact List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩, resizes_pick.inj, by rw [Parts.flat, flat]; rfl, rfl, rfl⟩
  simp [Parts.plain, Parts.flat, e, flat] at h; simp only [farCut, comp, resize]; grind
theorem shortens_near (e : P.less = KL.Menu.superParts.less) : Shortens P nearCut pickCut := by
  change _ = [_, _, _] at e
  refine ⟨ok, fun ⟨_, _⟩ h => ?_, by rw [e]; exact List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩⟩,
    resizes_pick.inj, by rw [Parts.flat, flat]; rfl, rfl, rfl⟩
  simp [Parts.plain, Parts.flat, e, flat] at h; simp only [nearCut, farCut, comp, resize]; grind
theorem shortens_pick (e : P.less = KL.Menu.pickParts.less) : Shortens P pickCut id := by
  change _ = List.map _ _ at e
  refine ⟨ok, fun ⟨_, _⟩ h => ?_, ?_, injective_id, rfl, rfl, rfl⟩
  · by_cases c : Depth.picks.2 - 1 = 31 <;> simp [Parts.plain, Parts.flat, e, flat, c] at h <;> simp only [pickCut, resize] <;> grind
  · rw [e]; exact List.forall_mem_map.2 fun p m => List.mem_singleton.1 (List.mem_of_mem_erase m) ▸ rfl
omit ok flat
theorem kinds_to {K K' : String → Masks} {l l'} (h : l.map (Part.to · s) = l') (k : ∀ P ∈ l, (K P.kind).to s = K' P.kind) :
    (SuperCut.kinds K l).to s = SuperCut.kinds K' l' ∧ (SuperCut.promised l).to s = SuperCut.promised l' := by
  subst h; simp only [SuperCut.kinds, Kinds.to, SuperCut.promised, Rules.to_all, List.map_map, comp_def, Part.to_rules]
  exact ⟨List.map_congr_left fun P m => by rw [k P m]; rfl, rfl⟩
macro "by_parts" : tactic => `(tactic| (simp -implicitDefEqProofs only [List.map_cons, List.map_nil, List.cons.injEq, Part.to, Part.mk.injEq, and_true, true_and, ending,
  Hybrid.Site.others, Hybrid.Site.root, Hybrid.ExpertRules.others, mixing, Hybrid.attended, Hybrid.gathered, Hybrid.first, Hybrid.closing, site_room, small_room]; repeat' apply And.intro) <;> kernel_eq)
theorem near_cut : (roomy B i).map (Part.to · (pickCut ∘ nearCut)) = SuperCut.near B i := by
  rcases i with _ | i
  · unfold roomy SuperCut.near Hybrid.parts; by_parts
  unfold roomy SuperCut.near Hybrid.parts mixerPart Hybrid.MambaRules.tabs Hybrid.MambaRules.ownTabs Hybrid.MambaRules.hashed Hybrid.MambaRules.stateRules
    Hybrid.MambaRules.marksTab Hybrid.MambaRules.gateTab Hybrid.MambaRules.scan Hybrid.MambaRules.pairs Hybrid.MambaRules.ahead Hybrid.AttentionRules.tabs
    Hybrid.AttentionRules.others
  obtain ⟨a, b, c, p⟩ := B; generalize Depth.reach = R; obtain ⟨_ | _⟩ := R <;>
  rcases more_is (B := ⟨a, b, c, p⟩) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> cases p <;> cases i <;> by_parts
open KL.Reach (Deal room)
variable [D : Deal] (fair : Deal.ok)
include fair
theorem farSuper_cut : (Far.roomy i).map (Part.to · (pickCut ∘ farCut)) = SuperCut.far i := by
  rcases i with _ | i
  · unfold Far.roomy SuperCut.far Far.parts Hybrid.parts; by_parts
  unfold Far.roomy SuperCut.far Far.parts Far.mixerPart
  generalize Depth.reach = R; obtain ⟨_ | _⟩ := R <;> obtain ⟨n⟩ := D <;> rcases fair with h | h | h | h <;> obtain rfl : n = _ := h <;> cases i <;> by_parts
end Readable.Direct
