-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceManyHides.lean: zero knowledge for the provider of KL/KeyedOnceManyBand, from that at all fixed tags. -/
import KL.KeyedOnceManyBand
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace KL.Keyed.OneCopy.Once.Proof
open KL.Klv KL.Final KL.Final.Sets KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open Sealed (tagged untagged taggedRelation)
open Sets.Proof
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Final.Rooms (kinds kit)} (keeper : Keeper sets) (formed : AllFormedOnce sets) {budget : LinkBudget} (renews : keeper.Renews budget) (w : Weights sets) (s : Safeguards sets)
/-- As Sets.Proof.goodTagged. -/
def goodLinked (tags) : ((keeper.linksAt tags).keys (fittingAt keeper s w tags) fun k => ((keeper.bandAt tags).C k).shade).Good budget (w, s) ⟨keeper.opens, budget.batches, budget.links * keeper.reads, 1 / 2 ^ 180, 1 / 2 ^ 381⟩
    ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) keeper.reads :=
  have firm := firmAt keeper formed tags (show 2 ^ 48 ≤ 2 ^ 52 by norm_num)
  have each k := (of_decide_eq_true (Rooms.Proof.steady (keeper.staff k)).2.1).2
  have most k : (keeper.staff k).links.opens ≤ keeper.reads := Finset.le_sup (f := fun kit => (keeper.staff kit).links.opens) (Finset.mem_univ k)
  have wide : 2 ^ 24 + 2 ≤ 2 ^ 26 := by norm_num
  { keys := goodAt keeper s w formed tags renews.1 fun k => (renews.2 k).1
    model := firm.1.1.renewal firm.2.1 wide ⟨(renews.2 0).1, (renews.2 0).1⟩ (renews.2 0).2 ((each 0 false).1.trans (most 0)) (each 0 false).2
    guard k := (firm.1.2 k).renewal (firm.2.2 k) wide ⟨(renews.2 k).1, (renews.2 k).1⟩ (renews.2 k).2 ((each k true).1.trans (most k)) (each k true).2
    room := ⟨le_rfl, le_rfl⟩ }
include formed renews
theorem meek (tags) : Keys.Meek (((links keeper tags).service budget (w, s)).trimming (firstSlots 1)) ((last + 1 + 2) * 2 ^ 52) ((last + 1 + 2) * 2 ^ 52 + (6 * 2 ^ 24 + 2 * 2 ^ 54 + 6)) :=
  have g := goodLinked keeper formed renews w s tags
  have k := (mildAt keeper s w formed tags renews.1).linked (R := links keeper tags) ⟨g.model.tame ((Band.other _).2 _) _, fun k => (g.guard k).tame ((Band.other _).2 _) _⟩ budget
  ⟨k.1, fun σ => ⟨(k.2 σ).1, fun i y => ((k.2 σ).2 i y).map _⟩⟩
omit formed renews in
theorem told (tags b) : (keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b = ((keeper.bandAt tags).shade (fittingAt keeper s w tags)).told (w, s) b := by simp only [Keys.told, Band.shade]; rfl
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAt (tags turns q a) (few : q ≤ 2 ^ 64 + turns * 2 ^ 50 + 2 ^ 57) :
    ZeroKnowledgeBy (((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade).firstSlotsSimulator 1 budget) (((links keeper tags).service budget (w, s)).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b)))
      (Limits.withLinks ⟨fun m : TaggedPlaces sets => taggedFitting keeper s w m.1 m.2, turns, q, a⟩) (Sets.linkedError turns budget.links + (q : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have firm := firmAt keeper formed tags le_rfl
  have near := (lendsAt keeper formed tags).1.hidesLinked (steadyAt keeper formed tags · |>.1) firm.1 firm.2 (x := (w, s)) (admits := fittingAt keeper s w tags) (metAt keeper s w tags)
    (goodLinked keeper formed renews w s tags) ⟨(0 : Fin (last + 1))⟩ turns q a
  let K := (keeper.bandAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade
  let R : K.Links := (keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade
  have slots (m : K.Mode) : (K.protocol m).slots ≤ 2 ^ 24 := ((steadyAt keeper formed tags m.1).1.one.small.2 m.2.1).1.1.2
  have k := Keys.Links.hidesFirst 1 slots R budget (Star.remembered (I := K.linked) near)
  have e : (leakWithLinks fun b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b)) = fun y => PMF.pure (((keeper.bandAt tags).shade (fittingAt keeper s w tags)).tells (w, s) y) := by
    rw [funext fun b => congrArg PMF.pure (told keeper w s tags b)]; funext ⟨m, _⟩; cases m; exacts [rfl, PMF.pure_map ..]
  have small := le_self_add.trans (smallLinked (K := (keeper.bandAt tags).shade (fittingAt keeper s w tags)) (budget := budget) (b := turns) (q := q) (opens := keeper.opens) (spare := budget.links * keeper.reads) renews.1 rfl (few.trans (by omega)))
  have k := k.mono' (add_le_add small le_rfl)
  erw [e]; exact k
attribute [local irreducible] ZeroKnowledgeBy in
theorem hides (turns q) (few : turns ≤ 2 ^ 18 ∧ q + 2 ^ 48 ≤ 2 ^ 64 + turns * 2 ^ 50 + 2 ^ 57) :
    ZeroKnowledgeBy (inner keeper budget) ((Many.running (provider keeper formed) budget w s).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b)))
      (Limits.withLinks ⟨fun m : TaggedPlaces sets => taggedFitting keeper s w m.1 m.2, turns, q, q⟩) (Sets.linkedError turns budget.links + (q + 2 ^ 48 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 143 + 1 / 2 ^ 250) := by
  let I := (taggedFace sets).withLinks (Posts (last := last)); let T tags : Service I := ((links keeper tags).service budget (w, s)).trimming (firstSlots 1)
  have n := renews.1
  have most : (last + 1 + 2) * 2 ^ 52 + (q + turns * ((last + 1 + 2) * 2 ^ 52 + (6 * 2 ^ 24 + 2 * 2 ^ 54 + 6))) ≤ 2 ^ 90 := by
    have a : last ≤ 16 := n.le; have b : q ≤ 2 ^ 64 + 2 ^ 18 * 2 ^ 50 + 2 ^ 57 := (le_self_add.trans few.2).trans (by grw [few.1])
    grw [few.1, a, b]; norm_num
  have k := Indexes.hides (I := I) (goodIndexes formed) (by simp [indexes]; omega) (pack := id) (first := making sets) (fun h => (madeOwn keeper formed h).1) (T := T) (t := fun made => T ((indexes sets).tags made)) (fun _ => rfl)
    (fun tags => (meek keeper formed renews w s tags).both.1) (fun tags => (meek keeper formed renews w s tags).both.2) (limits := Limits.withLinks ⟨fun m : TaggedPlaces sets => taggedFitting keeper s w m.1 m.2, turns, q, q⟩)
    most
    (sim := fun tags => ((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade).firstSlotsSimulator 1 budget)
    (leak := trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b))) fun tags => by exact hidesAt keeper formed renews w s tags turns (q + 2 ^ 48) q few.2
  have real : Mix.Real (I := I) (making sets).asExperimentStep ((((provider keeper formed).service w s).within budget).trimming (firstSlots 1)) fun made => T ((indexes sets).tags made) :=
    (Mix.real_within (fun made => (providerAt keeper formed ((indexes sets).tags made)).service w s) budget).trimming _
  have k := ((Mix.unshown real k).underRule endRule_rare).ruledFirst
  exact k
omit renews w s
theorem hidden [Lifetime] {Key : Type} (key : Key → TaggedPlaces sets × ℕ) {N links turns q} (renews : keeper.Renews ⟨links, N⟩) (few : turns ≤ q ∧ turns ≤ 2 ^ 18 ∧ q + 2 ^ 48 ≤ 2 ^ 64 + turns * 2 ^ 50 + 2 ^ 57) :
    ZeroKnowledge (taggedRelation keeper key).withLinks (Many.linking (provider keeper formed) key).argument (renewing links N turns) (Many.simulator (provider keeper formed) key (inner keeper ⟨links, N⟩) turns).linked
      fun queries => if queries ≤ q then Sets.linkedError turns links + (q + 2 ^ 48 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 143 + 1 / 2 ^ 250 else 1 := by
  refine Many.zeroKnowledgeTo (K := tagged sets) (key := key) (Valid := (Valid sets <| untagged ·)) (IsVerdict := (IsVerdict sets <| untagged ·)) (Admits := (Admits keeper <| untagged ·)) (budget := ⟨links, N⟩) (admits := fun w s m => taggedFitting keeper s w m.1 m.2)
    (tells := fun w s b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b)) (Many.Once.Proof.starts fun _ => starts keeper formed _) few.1 (by intro w s name request _ ok; exact Sealed.Proof.fits keeper (each formed) key w s ok)
    (fun w s name request v ok => ?_) fun w s => hides keeper formed renews w s turns q few.2
  exact (Indexed.Rooms.Proof.told (keeper.staff _) _ (key name).1.2.2.2 (Final.Rooms.Proof.fitted (keeper.staff _) (untagged (key name).1).2 (w.1 _, s _) _ (absurd · ok.1) ok.2) v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)
end KL.Keyed.OneCopy.Once.Proof
