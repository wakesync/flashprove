-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of a class is the format of its rules. -/
import Direct.ClassCommon
import Direct.ClassLines
import Direct.ClassWords
import Direct.ClassTold
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL.Menu (Depth fulfilled lined)
local notation "𝔽" => Direct.F
local macro "shuffle" : tactic => `(tactic| (constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> with_reducible assumption))
variable [Depth] {c : KL.Ints.Cells}
def stripped (F : KL.Menu.Family) : KL.Menu.Family :=
  { KL.Reach.unserved with name := F.name, whole := F.whole, parts := F.parts, masks := F.masks, needs := F.needs, head := F.head, squares := F.squares
                           once := F.once, onceData := F.onceData, Format := F.Format }
theorem common_stripped {fs} : KL.Menu.common (fs.map stripped) = KL.Menu.common fs := by
  unfold KL.Menu.common KL.Menu.both KL.Menu.rooms KL.Menu.layerOnce KL.Menu.masks KL.Menu.switches KL.Menu.byFamily
  simp only [List.map_map, List.flatMap_map]; rfl
open KL.Reach in
theorem stripped_far (N N' : Deal) : (@KL.Reach.families _ c N).map stripped = (@KL.Reach.families _ c N').map stripped := by
  have a : stripped (@ints _ c N) = stripped (@ints _ c N') := by dsimp only [stripped, ints, KL.Menu.Family.inParts, Int.family]
  have b : stripped (@super _ N) = stripped (@super _ N') := by dsimp only [stripped, super, leaner, KL.Menu.Family.inParts, KL.Super.Hybrid.Far.family]
  simp only [KL.Reach.families, List.map_append, apply_ite (List.map stripped), List.map, a, b]
/-- A family's format is that its rules pass. -/
theorem family_passes (s : fulfilled ⟨some c⟩) {W} (b : Based [] W) (p : (KL.Menu.common (KL.Menu.families ⟨some c⟩)).Passes [] W.weights) :
    ∀ F ∈ KL.Menu.families ⟨some c⟩, Coherent F.onceData → (F.Format W.weights ↔ F.once.Passes F.onceData W.weights) := by
  have key {F : KL.Menu.Family} (t : F.Tidy W.weights) (a : ∀ W, Based F.onceData W → F.Tidy W.weights → F.once.Hold W → F.Format W.weights)
      (o : ∀ w, F.Tidy w → F.Format w → Fills (Keyed F.onceKeys) fun W => Based F.onceData W → W.weights = w → F.once.Hold W) (d : Coherent F.onceData) :
      F.Format W.weights ↔ F.once.Passes F.onceData W.weights := by
    refine ⟨fun f => ?_, fun ⟨U, x, y, z⟩ => y ▸ a U x (y ▸ t) z⟩
    obtain ⟨φ, h⟩ := (o _ t f).world (D := F.onceData) fun q m y => nomatch (d.1 q m).symm.trans y.1
    obtain ⟨U, u, v⟩ := d.world b; obtain ⟨x, y, z, -⟩ := h U u
    have e : (φ U).weights = W.weights := (funext₂ fun i key => z _ (by simp [Keyed])).trans v
    exact ⟨_, x, e, y x e⟩
  cases f : Depth.far
  · have s := KL.Menu.fulfilled.near s f; have k := (of_decide_eq_true s).1
    exact fun F m => key ((KL.Menu.chosen (of_decide_eq_true k).2.1 p).choose_spec.tidy F m) (KL.Menu.forced KL.Menu.lone_broad k F m).format
      (KL.Menu.total s KL.Menu.lone_broad k F m).once
  obtain ⟨u, v⟩ := KL.Menu.fulfilled.far s f; obtain ⟨x, ⟨⟩, k, e⟩ := KL.Menu.reached.cells u
  generalize KL.Reach.dealOf _ = N at k
  have ⟨⟨a, _, o⟩, g, q, _⟩ := of_decide_eq_true k; have z := KL.Reach.seated k
  rw [e, ← common_stripped, stripped_far _ N, common_stripped] at p; have t := (KL.Menu.chosen o p).choose_spec.tidy
  have y := KL.Reach.all_served k (of_decide_eq_true v).1.1
  have d := KL.Reach.every c ((KL.Reach.Int.dealt g.1 a g.2.1 z.2).inParts q.1) (((KL.Super.Hybrid.Far.dealt a z.1 g.2.2.2).inParts q.2.1).inParts q.2.2) KL.Reach.unserved_dealt
  let Q (F : KL.Menu.Family) := Coherent F.onceData → (F.Format W.weights ↔ F.once.Passes F.onceData W.weights)
  rw [e]; exact (List.forall_mem_map (f := stripped) (P := Q)).1 (stripped_far N _ ▸ List.forall_mem_map.2 fun F m => (key (t F m) (d F m).format (y F m).once :))
variable [Setting] [Fact Sane] [M : Outline] [T : Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {H weight} (r : Ready H weight c) (s : fulfilled ⟨some c⟩)
  (read : (KL.Menu.narrowing ⟨some c⟩).isSome) (cheap : KL.Menu.affordable Depth.budgets (KL.Menu.families ⟨some c⟩)) (b : Batch) (cards : b.cards = 8)
include r
theorem makes_superLines {i} : Makes ((Hybrid.declared.V i).run' ⟨[], #[], [], [], []⟩) fun l => l.map (fun x => (x.key, weight x.name, x.columns.length)) = superLines weight i := by
  obtain ⟨⟨a₁, a₂, a₃, rfl, u⟩, rfl⟩ := And.intro r.sizes r.bounds; let _ := outlined a₁ a₂ a₃
  have name (key : String) : toString "layer" ++ toString i ++ toString "/super/" ++ toString key = s!"{s!"layer{i}"}/{"super"}/{key}" := by simp [toString, String.append_assoc]
  simp only [Hybrid.declared.V, name, shape_eq, List.flatMapM_cons, List.flatMapM_nil, show ∀ x : Shape, StateT.lift (pure x) = (pure x : StateT Relation.V V _) from fun _ => rfl,
    List.mapM_pure, bind_assoc, pure_bind]
  refine makes_superByte.bind ?_; rintro _ rfl
  iterate 5 refine makes_view.bind fun _ _ => ?_
  refine .pure ?_
  simp only [List.map_append, List.map_map, comp_def, Model.Shape.key, shapeOf, toString, backwards_append, laidOn, List.length_drop, List.length_set]
  evident
include s read cheap cards
theorem states_format : States H (format.V weight) (lined ⟨some c⟩ b).Format := by
  obtain ⟨_, _, _, e, u⟩ := r.sizes
  have eight : M.cards = 8 := e ▸ rfl; have n : M.layers = KL.Menu.layers := e ▸ rfl
  refine ((states_ends r).next (.next (.forIn (C := fun i W => let w := W.weights; IntsLayer c i w ∧ (Depth.far → Heat i w) ∧ SuperLayer i w ∧
    if Depth.far then UnservedLayer i w else WideLayer i w ∧ Windowed i w) fun i m => ?_) ((states_switches r).next (states_lines r read cheap)))).congr fun θ W k => ?_
  · have lt : i < KL.Menu.layers := n ▸ List.mem_range.1 m
    refine .made (makes_intsAxles eight) ?_; rintro _ rfl
    refine .made (makes_intsDeclared weight i eight) fun l h => .made makes_intsDense ?_; rintro _ rfl
    refine .made makes_intsRouted ?_; rintro _ rfl
    rw [show scope.V weight intsAxles i l _ _ [] = intsScope weight i by rw [intsScope, show named .. = _ from h.symm]; rfl]
    refine (states_integer r lt).next (.when (states_heat r lt) (.made (makes_superLines r) fun _ h => ?_))
    rw [h]; refine (states_hybrid r lt).next (.made (makes_general weight i eight) ?_); rintro _ rfl
    split
    · exact .congr (.next (states_unservedLayer r lt ‹_›) (.pure rfl)) (by simp)
    · refine .made makes_wideDense ?_; rintro _ rfl; exact .congr (.next (states_general r lt (by simp_all)) (.pure rfl)) (by simp)
  have split : (lined ⟨some c⟩ b).Format W.weights ↔ (_ ∧ EndsFormat (lined ⟨some c⟩ b) W.weights) ∧ (∀ F ∈ KL.Menu.families ⟨some c⟩, F.Format W.weights) ∧ _ :=
    ⟨fun h => ⟨⟨h.1.1.1, trivial, h.2⟩, h.1.1.2, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.2.1⟩, h.2.2⟩, h.1.2.2⟩⟩
  have none : Coherent [] := ⟨nofun, W, k.1⟩
  have a := super_passes r k; have a₁ := ints_passes r k; have a₂ := wide_passes r k; have a₃ := farInts_passes r k; have a₄ := unserved_passes r k
  obtain ⟨x, y, z⟩ := u.families
  rw [split, and_congr_right fun h => and_congr_left' (forall₂_congr fun F m => family_passes s k.1 h.1 F m ?_), show _ ↔ _ from common_passes r k cards]
  all_goals cases f : Depth.far <;> simp only [KL.Menu.families, KL.Menu.nearby, KL.Menu.dealt, KL.Reach.families, Option.elim, f, x, y, z, u.made.1, Bool.not_false, Bool.false_eq_true, if_true,
    if_false, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, n, List.mem_range] at *
  · rw [a, a₁, a₂ trivial]; simp only [imp_and, forall_and, true_imp_iff, false_imp_iff, true_and, and_true]; shuffle
  · rw [a, a₃ trivial]; erw [a₄ trivial]; simp only [imp_and, forall_and, true_imp_iff, false_imp_iff, and_true, Bool.true_eq_false]; shuffle
  all_goals rcases m with rfl | rfl | rfl <;> first | exact none | exact coherent_block false | exact coherent_block true
/-- **What the format and the ranges of words state.** -/
theorem class_format (steady : ∀ θ θ' w, (∀ i ≠ T.advice, θ' i = θ i) → H θ w → H θ' w) :
    Makes ((format.V weight >>= fun _ => StateT.lift wordsInRange.V) ⟨T.doubled, #[], ⟨[]⟩⟩ ⟨T.advice, 0, #[], #[]⟩) fun y => Fine y.1.2 y.2 ∧
      ∀ θ w, (∀ i key l, 2 * |w i key l| < KL.Spec.prime) → HasWording wordOf w → (WordsKept → ∀ r ∈ allReadings, r.Kept) → H θ w →
        (Holds y.1.2 y.2 θ → WordsKept ∧ (lined ⟨some c⟩ b).Format w) ∧
        (WordsKept → (lined ⟨some c⟩ b).Format w → ∃ θ', (∀ i ≠ T.advice, θ' i = θ i) ∧ Holds y.1.2 y.2 θ') := by
  have run {m k : GV Unit} {s x P Q} (h : Makes (m s x) P) (g : ∀ y, P y → Makes (k y.1.2 y.2) Q) : Makes ((m >>= fun _ => k) s x) Q := h.bind g
  refine run (states_format r s read cheap b cards _ _ (knows H []) ⟨rfl, rfl, by simp, by simp, by simp, rfl, by simp⟩
    (fun θ θ' W u l => ⟨l.1, l.2.1, steady θ θ' _ (fun i ne => funext fun l => u i l (absurd · ne)) l.2.2⟩) fun _ _ l _ => l) fun y ⟨_, p, t⟩ =>
    (says_wordsInRange (U := Unit) (N := ⊤) _ _ ⊤ p (fun _ _ _ _ => id) fun _ _ _ _ => trivial).mono fun z ⟨_, p', t'⟩ => ⟨p', fun θ w small words kept h => ?_⟩
  have k (x : WordsKept) : knows H [] θ (ofWeights w) := ⟨⟨fun n l => small .., nofun⟩, ⟨words, kept x⟩, h⟩
  refine ⟨fun o => have x := t'.sound θ () trivial o; ⟨x, t.sound θ _ (k x) (t'.back θ o)⟩, fun x f => ?_⟩
  obtain ⟨θ₁, u, v⟩ := t.fill θ _ (k x) f; obtain ⟨θ₂, u', v'⟩ := t'.fill θ₁ () trivial x
  exact ⟨θ₂, fun i ne => funext fun l => (u' i l fun e => absurd (e.trans p.advice) ne).trans (u i l (absurd · ne)),
    v' _ (fun _ _ _ => rfl) (v _ u' ⟨by simp, by simp, by simp⟩)⟩
end Readable.Menu.Said
