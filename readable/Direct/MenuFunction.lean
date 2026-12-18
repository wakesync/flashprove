-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function of a class on shared slots has the rules of its branch (KL.Menu.lined). -/
import Direct.MenuSuperNear
import Direct.MenuIntsNear
import Direct.MenuOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model List Readable.Menu
open KL.Menu (Depth)
theorem keys_plain {P : KL.Menu.Parts} (h : P.own = false) (l : List String) : l.map (P.key .cell) = l := by
  rw [show P.key .cell = id from funext fun _ => by simp [KL.Menu.Parts.key, h], map_id]
variable [Depth] {D : Llama.Dial}
theorem keys_near : (fixedKinds.flatten :: [KL.Menu.ints D, KL.Menu.super, KL.Menu.broad].map (·.keys)).Pairwise List.Disjoint := by
  have a : (KL.Menu.ints D).keys = Sized.layerKeys := keys_plain rfl _
  have b : KL.Menu.super.keys = Super.Hybrid.keys := (keys_plain rfl _).trans (keys_plain rfl _)
  have c : KL.Menu.broad.keys = Broad.layerKeys.map fun k => if !KL.Menu.Parts.shared k then "wide/" ++ k else k :=
    map_congr_left fun k _ => by simp [KL.Menu.Parts.key, KL.Menu.broadParts, KL.Menu.Family.placing]
  simp only [map, a, b, c]; show List.Pairwise (fun u v : List String => ∀ k ∈ u, k ∉ v) _; decide +kernel
/-- Without a cut, narrowing leaves the rules of batches. -/
theorem lined_uncut (none : Depth.kinds = []) (q B) : let S := (KL.Menu.lined D Ends.oneSlot).at B q; let M := KL.Menu.laced D
    S.body.rules B = M.rules B ∧ S.body.tabs B = M.tabs B ∧ (KL.Menu.linedHonest D).promised B = (KL.Menu.lineHonest D).promised B :=
  have e := cutting_none (D := D) none
  ⟨(congrArg (Cut.batch · (KL.Menu.laced D) B) e).trans rfl, (congrArg (Cut.tabs · _ _) e).trans rfl, (congrArg (Cut.promised · _) e).trans rfl⟩
variable [Setting] [Booked]
theorem both_zero {fs} {x : Both} (a : KL.Menu.apart fs) (f : (KL.Menu.body fs).Format x.W.weights) : ∀ z ∈ KL.Menu.both fs, x.Zero z := fun z m e o =>
  have ⟨V, b, y, h⟩ := f.1
  Ex.reads_eq b ⟨x.small, nofun⟩ y.symm (keys := []) nofun z (all_eq_true.1 a.2.2.2 z m) o ▸ (h.of_all (.head _) e o).zero z (by simp [m])
theorem middle_iff {fs B} {x : Both} {more} : (Rules.all ({ zero := KL.Menu.headRules fs B ++ more } :: (range (KL.Menu.layers + 1)).map fun i =>
    .all (KL.Menu.streamRules fs B i :: fs.map (·.rules B i)))).Hold x.W ↔ Middle B fs x ∧ ∀ z ∈ more, x.Zero z := by
  simp only [Middle, hold_all, forall_mem_cons, forall_mem_map, mem_range, Nat.lt_succ_iff, x.hold_iff { zero := _ }, forall_mem_append, not_mem_nil,
    false_imp_iff, implies_true, and_true]; tauto
theorem ClassSchedulesBy.unmannered [M : Outline] [Hybrid.Bounds] {E : Menu.Ends.V} (h : ¬@Mannered E.outline) {G T b promised families Q oracles} :
    ClassSchedulesBy G T b promised (Menu.schedule.V families Q E oracles) := fun r n _ s _ =>
  (@Does.unmannered _ _ E.outline h Q (fun _ _ => False) r n s).bind fun _ _ _ ⟨_, _, p⟩ => p.elim
abbrev widened' (b : Spec.Branch) (more : Data) : Spec.Branch := { b with data := b.data ++ more }
/-- What the batch knows of a world. -/
def knownOf (b : Spec.Branch) : Known := fun x => Based b.data x.W ∧ HasWording wordOf x.W.weights ∧ b.Format x.W.weights
omit [Booked] in
theorem knownOf_base {b} (c : Coherent b.data) (x x' : Both) (e : ∀ k, k.kind ≠ .cell → x'.W k = x.W k) (h : knownOf b x) : knownOf b x' :=
  ⟨c.based h.1 x'.small e, (show x'.W.weights = x.W.weights from funext₂ fun _ _ => e _ nofun) ▸ h.2⟩
theorem Cast.of [M : Outline] {B} [Classy B] {families fs H tabs source} (few : fs.length ≤ 3) (len : families.length = fs.length)
    (h : ∀ (k : ℕ) F G, families[k]? = some F → fs[k]? = some G → Forms B F G H headByte ∧ ∃ S, Blocks B F S k H source ∧ S.Are B G H)
    (apart : (fixedKinds.flatten :: fs.map (·.keys)).Pairwise List.Disjoint) (sub : ∀ G ∈ fs, ∀ i ≤ layers, G.tabs B i ⊆ tabs)
    (words : ∀ x, H x → PlainWording x) (deep : layers = KL.Menu.layers) : ∃ S, Cast B families fs S H tabs source := by
  have none : Shown' := ⟨fun _ => [], fun _ _ => True, fun _ => [], 0, 0, fun _ _ _ => True⟩
  have (k : ℕ) : ∃ S, ∀ F G, families[k]? = some F → fs[k]? = some G → Blocks B F S k H source ∧ S.Are B G H := by
    cases a : families[k]?; · exact ⟨none, nofun⟩
    cases b : fs[k]?; · exact ⟨none, nofun⟩
    exact (h k _ _ a b).2.imp fun _ p _ _ e e' => by cases e; cases e'; exact p
  choose S s using this
  exact ⟨S, forall₂_of_length_eq_of_get len fun k a b => (h k _ _ (getElem?_eq_getElem a) (getElem?_eq_getElem b)).1, few,
    fun k F e => (s k F _ e (getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 e).1))).1,
    fun k G e => (s k _ G (getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 e).1)) e).2, apart, sub, words, deep⟩
attribute [local instance] classReach superBounds packing
variable [M : Outline] {B : Batch} [Classy B] {L : Starts} [Orderly] [Fact Sane] {K : Menu.Class} {q}
local notation "𝕊" => Ends.Model.at (KL.Menu.lined (Llama.Dial.mk (some K.cells)) Ends.oneSlot) B q
local notation "𝕓" => widened' (Ends.Model.branch 𝕊) (B.layout L)
theorem schedules_of {I U X fs} {S : Ends.Model} {more N E Q G T oracles} {D : Llama.Dial} : let b := widened' S.branch more; let H := knownOf b
    Plays' B I (KL.Menu.ints D) 0 H headByte ∧ Plays' B U KL.Menu.super 1 H headByte ∧ Plays' B X KL.Menu.broad 2 H headByte →
    fs = [KL.Menu.ints D, KL.Menu.super, KL.Menu.broad] → (∀ x, H x → PlainWording x) → layers = KL.Menu.layers → N.S = S → N.source = embedded →
    Ended E Q B N H G T headByte ((KL.Menu.body fs).cappedEx B) → (∀ x, N.back x ∧ N.there x ∧ N.refusal x ∧ ∀ i, N.view i x) → S.toBatch = B →
    S.body.rules B = (KL.Menu.body fs).rules B → S.body.tabs B = (KL.Menu.body fs).tabs B → (∀ x, H x → ∀ z ∈ KL.Menu.both fs, x.Zero z) → Coherent b.data →
    (∀ W, Booked.worded W → HasWording wordOf W.weights ∧ b.Format W.weights) →
    ClassSchedulesBy G T b ((KL.Menu.honest fs).promised B) (Menu.schedule.V [I, U, X] Q E oracles) := by
  rintro b H ⟨i, u, w⟩ fam words deep rfl source ends none seat rules tabs two data worded
  rw [← seat] at rules tabs
  obtain ⟨S, cast⟩ := Cast.of (families := [I, U, X]) (tabs := N.S.branch.tabs) (fam ▸ le_rfl) (fam ▸ rfl)
    (by rw [fam]; rintro (_ | _ | _ | k) _ _ ⟨⟩ ⟨⟩; exacts [i, u, w]) (fam ▸ keys_near) (fun G g j le _ t => mem_append_left _
      (tabs ▸ mem_flatMap.2 ⟨j, mem_range.2 (Nat.lt_succ_of_le (deep ▸ le)), mem_flatMap.2 ⟨G, g, seat ▸ t⟩⟩)) words deep
  exact classSchedulesBy (source ▸ cast) ends ⟨rfl, rfl⟩ (subset_append_right ..) (knownOf_base data) (fun x a b => ⟨a, worded _ b⟩)
    (fun x h a _ => rules ▸ seat ▸ middle_iff.2 ⟨a, two x h⟩)
    fun x h a b => ⟨⟨(middle_iff.1 (seat ▸ rules ▸ a :)).1, .of b⟩, ⟨(none x).1, (none x).2.1, fun i _ => (none x).2.2.2 i⟩, (none x).2.2.1⟩
/-- **Requests that share slots.** -/
theorem near_function (near : K.chunks = 0) (s : NearScene K.cells B L (knownOf 𝕓)) (listed : SpansListed L) (data : Coherent (𝕓).data)
    (worded : ∀ W, Booked.worded W → HasWording wordOf W.weights ∧ (𝕓).Format W.weights) (terms : (𝕊).toTerms = M.terms) (ok : (𝕊).shares)
    (plain : M.terms.prompted = none ∧ M.terms.clamps = false ∧ M.unshown = []) (guarded : @Guarded _ unbounded) :
    Makes (Class.function.V K M classReach superBounds) fun z => z.2.2.2 = superBounds ∧ ∃ Y, z.2.2.1 = Sharing.seating.V Y ∧ LaidOut L Y ∧ ∀ oracles,
      ClassSchedulesBy (·.Rowed (M := unbounded)) (·.Shared (M := unbounded) L) 𝕓 ((KL.Menu.linedHonest ⟨some K.cells⟩).promised B)
        (Menu.schedule.V z.1 z.2.2.1 z.2.1 oracles) := by
  unfold Class.function.V; rw [if_neg (by omega)]
  refine (makes_sharing listed).bind fun Y y => (makes_common (s.seated y) (of_decide_eq_true s.checked).1).bind fun C ⟨_, c⟩ =>
    (s.super y c).bind fun back b => (s.ints c).bind fun I i => b.bind fun U u => (s.wide c).bind fun X w => .pure ⟨rfl, Y, rfl, y, fun oracles => ?_⟩
  by_cases m : @Mannered unbounded; swap; · exact .unmannered m
  obtain ⟨N, ⟨e, source⟩, none, ends⟩ := s.ended y terms ok plain m guarded fun x h => h.1.mono fun _ m => mem_append_left _ (mem_append_right _ m)
  obtain ⟨parted, a₁, a₂, a₃, whole, -⟩ := s.made
  have fam : KL.Menu.families ⟨some K.cells⟩ = [KL.Menu.ints ⟨some K.cells⟩, KL.Menu.super, KL.Menu.broad] := by
    simp [KL.Menu.families_near s.near, KL.Menu.nearby, *]
  obtain ⟨rules, tabs, promised⟩ := lined_uncut (D := ⟨some K.cells⟩) whole q B
  rw [(KL.Menu.laced_near (B := B) s.near).1] at rules tabs; rw [KL.Menu.honest_near s.near] at promised
  exact promised.symm ▸ schedules_of ⟨i, u, w⟩ fam s.words s.deep e source ends none rfl rules tabs
    (fun x h => both_zero (of_decide_eq_true s.served).2.1 (s.format x h)) data worded
end Readable.Direct
