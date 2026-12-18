-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployParts
import Proofs.Extra.DeployTies
import Proofs.Extra.EqualExist
import Proofs.Extra.JudgeReads
import Proofs.Extra.LiftDeployed
import Proofs.Extra.LongFiles
import Proofs.Front.Sites

/-! A deployment is read as an installation that is consistent and fits. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Deploy
open Statements Proofs.Front Proofs.Core KL.Klp.Rooms

abbrev tools : SystemTools := ⟨flashProveTranslator, flashProveExtendedProverCheck, judgeModelTranslator, flashProveSameWeightsTranslator⟩
abbrev Whole := MultiProtocolSystem tools flashProveCompatibilityCheck

theorem allResults_some {n α} (f : Fin n → α) : allResults (fun i => some (f i)) = some f := by simp [allResults]
theorem allResults_of {n α} {g : Fin n → Option α} {f : Fin n → α} (e : ∀ i, g i = some (f i)) : allResults g = some f := by rw [funext e, allResults_some]

structure Reading (z : Whole) where
  V : Fin z.batchProvers → ParsedVerifierDescription
  chose : ∀ i, Chosen (z.batchProver i).description (V i)
  meant : ∀ i, Says (z.batchProver i).onTensors (z.batchProver i).shapes (V i)
  J : Fin z.judges → Judge
  is : ∀ j, Judged.Is (z.judge j).description (J j)
  judged : ∀ j, Judged.Says (z.judge j).onTensors (J j)
  setup : ∀ j, JudgeProverSetup (J j)
  based : ∀ j, (setup j).description = (z.judge j).proverDescription.programs 0
  links : ∀ j, AllowsLinks (J j).contents.schedules ((z.judge j).proverDescription.programs 0) (z.judge j).chosen.links (z.judge j).chosen.batches
  E : ∀ e, SameWeightsVerifierDescription (V (z.batchProverOf e))
  reads : ∀ e, Equal.Reads (z.batchProver (z.batchProverOf e)).description (z.comparison e).1 (V (z.batchProverOf e)) (E e)
  passes : ∀ e, (E e).Passes (Long.wide (z.batchProver (z.batchProverOf e)).proverDescription (V (z.batchProverOf e)) 0) (z.comparison e).2 (.replicate 11 0, [0])

theorem reading (z : Whole) : Nonempty (Reading z) := by
  choose V chose meant using fun i => reads (z.batchProver i).toSeparatedParameters
  choose J is judged _ using fun j => Judged.reads (z.judge j).toSeparatedParameters
  have p j := Judged.plans (z.judge j).toSeparatedProverParameters (is j)
  choose setup based using fun j => (p j).1
  choose E reads _ using fun e => Equal.reads_of (chose _) (Option.isSome_iff_exists.1 (z.comparisonPasses e).1).choose_spec
  refine ⟨⟨V, chose, meant, J, is, judged, setup, based, fun j => ?_, E, reads, fun e => ?_⟩⟩
  · obtain ⟨a, ⟨b, c⟩, d⟩ := (p j).2.2.2.1
    obtain ⟨⟨few, short⟩, -⟩ := (z.judge j).covered
    exact ⟨a, ⟨few.trans b, (Nat.mul_le_mul_right _ few).trans c⟩, short.trans d⟩
  · obtain ⟨k, -⟩ := (reads e).plans (Option.isSome_iff_exists.1 (z.comparisonPasses e).2).choose_spec
    revert k; unfold used; split <;> exact id

variable {z : Whole} (r : Reading z)
namespace Reading

abbrev data (i) : ParsedProverDescription (r.V i) := Long.wide (z.batchProver i).proverDescription (r.V i)
abbrev T (i) := ((r.V i).contents 0).schedules
abbrev tie (e) : SameWeightsProverDescription (r.V (z.batchProverOf e)) (r.data (z.batchProverOf e) 0) := ⟨r.E e, (z.comparison e).2, _, r.passes e⟩
abbrev twin (e) := KL.Bond.twinOf [] false (r.T (z.batchProverOf e)) (r.E e).contents (r.tie e).joint
abbrev seats (i) := List.ofFn fun c : Fin ((z.batchProver i).description.last + 1) => KL.Bond.seatOf [] ((r.V i).variant (.ofNat _ c.1)).schedules (r.data i 0)

attribute [local irreducible] checkSharing checkSameWeightsProofs areUniform in
theorem check_all : (checkSharing z.toSharingMap (fun i => ((r.V i).variant 0).toPublicFiles) (r.data · 0) (fun i => (z.batchProver i).chosen.links) ∧
    checkSameWeightsProofs z.toSharingMap (fun i => KL.Bond.seatOf [] (r.T i) (r.data i 0)) (List.ofFn r.seats).flatten r.twin (fun i => (z.batchProver i).chosen.batches) ∧
    z.batchProvers ≤ 16 ∧ z.judges ≤ 16) ∧ areUniform z.toSharingMap (fun i => ((r.V i).variant 0).toPublicFiles) r.twin = z.uniform := by
  have k := z.passes
  unfold flashProveCompatibilityCheck at k
  dsimp only at k
  rw [allResults_of (f := fun i => (((r.V i).variant 0).toPublicFiles, r.seats i)) fun i => by rw [parsed_eq (r.chose i).is]; rfl,
    allResults_of (f := fun e => (r.E e).contents) fun e => (r.reads e).parsed] at k
  simp only [Option.bind_eq_bind, Option.bind_some, allResults_some, Option.pure_def, Option.mem_def, Option.bind_eq_some_iff, guard, Option.ite_none_right_eq_some, failure, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨_, ⟨k, -⟩, e⟩ := k
  exact ⟨⟨k.1.1.1, k.1.1.2, k.1.2, k.2⟩, Option.some.inj e⟩
theorem check_gives : type_of% r.check_all.1 := r.check_all.1

abbrev side (i g) := stack (r.T i) (some (r.data i 0)) g
abbrev read (i) := (second (r.T i) ((r.V i).contents 0).layout (((r.V i).variant 0).further.map (·.1)), ((r.data i 0).fills.getD 0 {}).knows.filter (· ∉ (r.T i).index.here.claims))

structure Sharing : Prop where
  named : ∀ k, ∃ i g, z.commitmentOf i g = k
  few : ∑ i, ((z.batchProver i).chosen.links + 1) ≤ 2 ^ 16
  kinds : ∀ i j, z.commitmentOf i false ≠ z.commitmentOf j true
  forms : ∀ i j g, z.commitmentOf i g = z.commitmentOf j g → (r.side i g).form = (r.side j g).form
  room : ∀ i g, (r.side i g).only ∧ (∑ j with z.commitmentOf j g = z.commitmentOf i g, ((r.side j g).once + (z.batchProver j).chosen.links * (r.side j g).link)) + 2 ≤
    (r.side i g).form.1.1.reach (r.side i g).form.1.2.2.1
  unfixed : ∀ i j, i ≠ j → z.commitmentOf i false = z.commitmentOf j false → (r.V j).FixNothing
  written : ∀ i j, z.commitmentOf i false = z.commitmentOf j false → writtenForm ((r.V i).contents 0) false = writtenForm ((r.V j).contents 0) false
  alike : ∀ i j, i ≠ j → z.commitmentOf i true = z.commitmentOf j true → r.read i = r.read j ∧ (r.T i).index.reads = []

attribute [local irreducible] stack second writtenForm in
theorem sharing : r.Sharing := by
  have k := r.check_gives.1
  unfold checkSharing at k
  have side (i : Fin z.batchProvers) g : (bif g then (Vector.ofFn fun i => (r.side i false, r.side i true))[i].2 else (Vector.ofFn fun i => (r.side i false, r.side i true))[i].1) = r.side i g := by
    cases g <;> simp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  simp only [Reading.side, T, Fin.getElem_fin] at side k
  simp only [side] at k
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, i⟩ := k
  exact ⟨a, b, c, d, e, fun i j n u s m => of_decide_eq_true ((Option.all_eq_true ..).1 (f i j n u).2 s m), fun i j u => (eq_or_ne i j).elim (· ▸ rfl) fun n => (f i j n u).1, i⟩

structure Level : Prop where
  unfixed : ∀ i, (r.V i).FixNothing
  level : ∀ e e', z.referenceOf e = z.referenceOf e' → writtenForm ((r.V (z.batchProverOf e)).contents 0) false = writtenForm ((r.V (z.batchProverOf e')).contents 0) false ∧ (r.twin e).pairs = (r.twin e').pairs
attribute [local irreducible] writtenForm in
theorem level (yes : z.uniform) : r.Level :=
  have k := of_decide_eq_true (r.check_all.2.trans yes); ⟨fun j s m => of_decide_eq_true ((Option.all_eq_true ..).1 (k.1 j) s m), k.2⟩

theorem tying : (∀ j, z.referenceOf (z.committing j) = j) ∧
    let placed : List KL.Bond.Placed := List.ofFn fun e => (z.batchProverOf e, z.referenceOf e, (r.twin e).strap)
    (z.comparisons ≠ 0 → KL.Bond.circle (List.ofFn fun i => KL.Bond.seatOf [] (r.T i) (r.data i 0)) (List.ofFn r.seats).flatten placed) ∧
    ∀ e, (z.batchProver (z.batchProverOf e)).chosen.batches ≤ KL.Bond.batchesOf placed (z.batchProverOf e) (KL.Bond.seatOf [] (r.T (z.batchProverOf e)) (r.data (z.batchProverOf e) 0)) :=
  of_decide_eq_true r.check_gives.2.1

/-- What isn't public. -/
structure Fill where
  tables : ∀ i, Tables (r.V i)
  alone : ∀ i, List Token × List Token → (r.V i).iop.BatchLayout
  Fits : ∀ i, (r.V i).iop.Provability
  setup : ∀ j, JudgeProverSetup (r.J j)
  place : ∀ j, (r.J j).iop.BatchLayout

variable {r} (f : r.Fill)
abbrev Fill.site (i : Fin z.batchProvers) : CoService := let pp := z.batchProver i
  ⟨r.V i, Long.plansOf (Long.gives (r.chose i).is pp.proverPasses).1 (f.Fits i), pp.chosen, Long.renews (r.chose i).is pp.proverPasses pp.covered.1.1 pp.covered.1.2, f.alone i⟩
theorem Fill.alike (i g j g') (e : z.commitmentOf i g = z.commitmentOf j g') : g = g' ∧ (f.site i).form g = (f.site j).form g := by
  have : g = g' := by
    cases g <;> cases g' <;> first | rfl | exact absurd e (r.sharing.kinds _ _) | exact absurd e.symm (r.sharing.kinds _ _)
  subst this
  exact ⟨rfl, form_of (r.sharing.forms i j g e)⟩
abbrev Fill.co : CoServices := ⟨z.batchProvers, f.site, 0, fun _ => f.tables, z.commitments, z.commitmentOf, r.sharing.named, f.alike⟩
variable (r) in
abbrev ties : Ties r.V (r.data · 0) := ⟨z.references, z.comparisons, z.referenceOf, z.batchProverOf, r.tie, fun e => ((z.batchProver (z.batchProverOf e)).separators, z.separators e), z.committing, r.tying.1⟩
abbrev Fill.own (j) : JudgeProverSetup (r.J j) := { f.setup j with description := (z.judge j).proverDescription.programs 0, accepted := r.based j ▸ (r.setup j).accepted }
abbrev Fill.judge (j : Fin z.judges) : ServingJudge 0 := ⟨r.J j, f.place j, (z.judge j).chosen, fun _ => f.own j, r.links j, fun _ => rfl⟩
abbrev number (z : Whole) (j : Fin z.judges) (g : Bool) : Fin (z.commitments + z.judges * 2) := .natAdd _ (finProdFinEquiv (j, finTwoEquiv.symm g))
abbrev Fill.install : Installation (z.commitments + z.judges * 2) := ⟨f.co, fun i => (z.batchProver i).separators, r.ties, z.judges, f.judge, Fin.castAddEmb _, number z, fun j => (z.judge j).separators⟩
variable (r) in
abbrev searches : Searches := let _ := r; ⟨0, rfl⟩

theorem number_inj {j g j' g'} (e : number z j g = number z j' g') : j = j' ∧ g = g' := by
  have := finProdFinEquiv.injective ((Fin.natAdd_inj _).1 e)
  exact ⟨congrArg (·.1) this, finTwoEquiv.symm.injective (congrArg (·.2) this)⟩
theorem number_ne {k j g} : Fin.castAddEmb _ k ≠ number z j g := fun e => by
  have := congrArg Fin.val e; have := k.2; simp at *; omega

theorem Fill.tested (e : Fin z.comparisons) : Tested r.ties
    fun i => if ∃ e, z.batchProverOf e = i then (z.batchProver i).chosen.batches else 0 := by
  refine ⟨fun _ => [], fun _ => [], [], (List.ofFn r.seats).flatten, by rw [List.append_nil]; exact r.tying.2.1 (Nat.pos_iff_ne_zero.1 e.pos), fun i => ?_⟩
  beta_reduce; split
  · obtain ⟨e, rfl⟩ := ‹∃ _, _›; exact r.tying.2.2 e
  · exact Nat.zero_le _

theorem Fill.apart (i j g) (e : (f.install.server i).commitmentOf g = f.install.judgeNumber j g) : i = .inr j := by
  obtain i | i := i
  · exact absurd e number_ne
  · exact congrArg _ (number_inj e).1

theorem Fill.consistent : f.install.Consistent := by
  refine ⟨fun e => (passTest_gives (Fill.tested e) z.oneReference).1 e, fun _ => rfl, fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => obtain ⟨i, g, e⟩ := r.sharing.named k; exact ⟨.inl i, g, congrArg (Fin.castAddEmb _) e⟩
    | right k => exact ⟨.inr (finProdFinEquiv.symm k).1, finTwoEquiv (finProdFinEquiv.symm k).2, congrArg (Fin.natAdd _) (by rw [Equiv.symm_apply_apply]; exact finProdFinEquiv.apply_symm_apply k)⟩
  rintro (i | i) g (j | j) g' e
  · obtain ⟨rfl, k⟩ := f.alike i g j g' ((Fin.castAddEmb _).injective e)
    have l := z.oneLabel i j g ((Fin.castAddEmb _).injective e)
    refine Prod.ext rfl (Prod.ext k ?_)
    cases g <;> exact l
  · exact absurd e number_ne
  · exact absurd e.symm number_ne
  · obtain ⟨rfl, rfl⟩ := number_inj e; rfl

theorem Fill.fit (servers : Finset f.install.Server) (left : ∀ i ∈ servers, i.isLeft) : f.install.Fit servers := by
  let V := f.install
  have sub : servers ⊆ Finset.univ.map ⟨.inl, Sum.inl_injective⟩ := fun i m => by obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 (left i m); simp
  have sum (u : V.Server → ℕ) : ∑ i : servers, u i ≤ ∑ i, u (.inl i) :=
    (Finset.sum_coe_sort servers u).trans_le ((Finset.sum_le_sum_of_subset sub).trans_eq (Finset.sum_map ..))
  have gives (e : Fin z.comparisons) := passTest_gives (Fill.tested (r := r) e) z.oneReference
  refine ⟨(Finset.card_le_card sub).trans (by simpa using r.check_gives.2.2.1), ⟨(sum fun i => (V.server i).bound.links + 1).trans r.sharing.few, fun ⟨i, m⟩ => ?_⟩,
    ⟨?_, fun e d m => ?_, fun j => (gives (z.committing j)).2.2.1.2.2 j⟩, fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 (left i m)
    refine ⟨(z.batchProver i).covered.2, fun g => ⟨by have := (r.sharing.room i g).1; cases g <;> exact @of_decide_eq_true _ (_) this, le_trans (Nat.add_le_add_right ?_ 2) (r.sharing.room i g).2⟩⟩
    rw [Finset.sum_filter, Finset.sum_filter]
    refine (sum fun j => if (V.server j).commitmentOf g = (V.server (.inl i)).commitmentOf g then symbolsOpened (listedOneTimeProgram (V.server j).schedules (V.server j).proverDescription g false).moves.1 1 +
      (V.server j).bound.links * symbolsOpened (listedOneTimeProgram (V.server j).schedules (V.server j).proverDescription g true).moves.1 1 else 0).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    exact if_congr (Fin.castAddEmb _).injective.eq_iff (Sites.opens_eq (f.site j) g) rfl
  · obtain zero | pos := z.comparisons.eq_zero_or_pos
    exacts [zero.le.trans (by norm_num), (gives ⟨0, pos⟩).2.2.1.1]
  · obtain ⟨⟨i, u⟩, m⟩ := Set.mem_iUnion.1 m
    obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 (left i u)
    obtain ⟨c, le, rfl⟩ := m
    have all : ∀ p : (r.V i).iop.BatchLayout, let label := (z.batchProver i).separators.batchLabel p.1; ¬ (z.separators e).2.2 <+: label ∧ ¬ label <+: (z.separators e).2.2 := by
      have k : ∀ p : (z.batchProver i).iop.BatchLayout, _ := z.apart e i
      dsimp only at k
      rw [show (z.batchProver i).iop = _ from congrArg (·.iop) ((r.chose i).tools _)] at k
      exact k
    exact all ⟨⟨c, Nat.lt_succ_of_le le⟩, (served (r.V i) _).choose⟩
  by_cases tied : ∃ e, z.batchProverOf e = i
  swap
  · exact ⟨_, le_rfl, 0, by omega, Nat.mul_le_mul_left _ (f.site i).renews.2.2,
      (Finset.sum_eq_zero fun e u => absurd ⟨e, (Finset.mem_filter.1 u).2⟩ tied).trans_le (Nat.zero_le _), fun e u => absurd ⟨e, u⟩ tied⟩
  have k := (gives tied.choose).2.2.2 i
  simp only [if_pos tied] at k
  exact ⟨_, le_max_left _ (V.ties.opens _), 1, by omega, k, (le_max_right ..).trans (Nat.one_mul _).ge, fun _ _ => le_rfl⟩

abbrev Fill.more (f : r.Fill) : More f.install.publicPart r.searches where
  face | .inl i => .of (interp (z.batchProver i).description (r.V i) (z.batchProver i).separators) | .inr j => .of (((r.J j).translated ((z.judge j).description.raw 0)).under (z.judge j).separators)
  valid i := (z.translated.component i).IsValid
  marks i := (z.translated.component i).isRestricted

theorem Fill.server_eq : z.translated.component = (partsOf f.more).component := funext fun
  | .inl i => congrArg (ProvingComponent.mk · _ _ _) ((r.chose i).tools _)
  | .inr j => congrArg (fun I : KeyedIOP _ => ProvingComponent.mk (I.under (z.judge j).separators) (z.judge j).onTensors.IsJudged (z.judge j).chosen ⊥) (r.is j).interpret
theorem Fill.equality_eq : z.translated.comparison = (partsOf f.more).comparison := funext fun e => congrArg (fun I : KeyedIOP _ => I.iop.under (r.ties.separators e)) (r.reads e).interpret
theorem Fill.parts_eq : z.translated = partsOf f.more := congrArg₂ (fun a b => KeyedSystem.mk z.toSharingMap a b) f.server_eq f.equality_eq
set_option smartUnfolding false
theorem Fill.public_eq (f' : r.Fill) : f.install.publicPart = f'.install.publicPart := rfl
theorem Fill.same_parts (f' : r.Fill) : partsOf f.more = partsOf f'.more := rfl

end Reading
end Proofs.Extra.Deploy
