-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchFrom.lean: the step from batches over KL/KeyedNotion to KL/ArchBatch. The errors stay. The simulator notes group and kind of each turn, as the provider does. -/
import KL.ArchBatch
import KL.ArchBatchKeyed
import KL.ArchFromKeyed
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture.FromKeyed
open Preprocessing.Proof (bind_assoc pure_bind withTrace_map queryBound_map)
variable {lam : ℕ} {Key Model Safeguards Request Told Group : Type} {A : Preprocessing.Argument lam Key Model Safeguards Request} (group : Key → Group) (budget : Budget Group (Option Unit))
/-- **The batches**, by the provider that counts. -/
def batching (B : Preprocessing.Batching A) : Batching (argument A group budget) where
  Shared := B.Shared
  Own := B.Own
  prove pk st requests := ifAllowed A budget st (pk.1, some ()) fun n st => (B.prove pk.2 st requests).bind fun out => .pure (out.1, n, out.2)
  proof := B.proof
  place := B.place
/-- A simulator that counts by notes of the turns. -/
def noting {X : Type} {A : Preprocessing.Argument lam Key Model Safeguards X} {T : Argument lam Key (pair Model Safeguards) X} (start : A.Keys × A.Published → T.Keys × T.Published) (proof : A.Proof → T.Proof)
    (note : Key × X → Group × Option Unit) (S : Preprocessing.Simulator A Told) : Simulator T Told where
  State := List (Group × Option Unit) × S.State
  start := S.start.map (Option.map fun started => (start started.1, [], started.2))
  answer st q := (S.answer st.2 q).map fun out => (out.1, st.1, out.2)
  prove st x shown := if budget st.1 (note x) then (S.prove st.2 x shown).map fun out => (some (proof out.1), st.1 ++ [note x], out.2) else .pure (none, st)
def published (p : A.Published) : Part 1 → A.Commitment × A.CommitProof | none => p.1 | some _ => p.2
variable (B : Preprocessing.Batching A) (L : Preprocessing.LinkingByKey A Group) (S : (B.linkingByKey L).Simulator Told)
def batchSimulator : Simulator (batching group budget B).argument Told :=
  noting budget (A := B.argument) (fun start => (keys A group start.1, published start.2)) id (fun x => (group x.1, some ())) S.toSimulator
def linkedBatchSimulator : Simulator (((batching group budget B).links (links group budget L)).argument group) (Option Told) :=
  noting budget (A := (B.linkingByKey L).argument group) (fun start => let own := keys A group (Preprocessing.Proof.ByKey.downKeys group L start.1)
    ((own.1, fun key => (((own.1, group key), (own.2 key).1), group key, (own.2 key).2)), published (A := A) start.2)) id (turn group) (S.linked group)
/-- Simulators whose moves agree under a map of states hide alike. -/
theorem sameMoves {blocks : ℕ} {Data : Part blocks → Type} {X : Type} {T : Argument lam Key Data X} {R : Relation Key Data X Told} {budget E α β ε ζ} {S S' : Simulator T Told} (f : S.State → S'.State)
    (start : S'.start = S.start.map (Option.map (Prod.map id f))) (answer : ∀ st q, S'.answer (f st) q = (S.answer st q).map (Prod.map id f)) (prove : ∀ st x t, S'.prove (f st) x t = (S.prove st x t).map (Prod.map id f))
    (k : IsArgument R T budget E S α β ε ζ) : IsArgument R T budget E S' α β ε ζ := by
  have loop shown Z (V : AdvVerifier lam (Key × X) (Option T.Proof)) : ∀ v st, idealLoop T S' shown Z V v (f st) = idealLoop T S shown Z V v st := by
    induction V with
    | halt => exact fun _ _ => rfl
    | query q k ih => intro v st; simp only [idealLoop, answer, PMF.bind_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id, ih]
    | sample m k ih => intro v st; simp only [idealLoop, ih]
    | request k ih => intro v st; simp only [idealLoop]; cases Z v; rfl; simp only [prove, PMF.bind_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id, ih]
  have e data V Z : idealExp R T S' data V Z = idealExp R T S data V Z := by
    simp only [idealExp, start, PMF.bind_map]
    exact congrArg _ (funext fun | none => rfl | some (_, _) => congrArg (PMF.map some) (loop ..))
  exact { k with zeroKnowledge := fun data t V Z a b => e data V Z ▸ k.zeroKnowledge data t V Z a b }
variable (N most : Group → ℕ) (turns : ℕ)
def batchRest : Rest B.argument := let X := (batching group (counts N most turns) B).argument
  ⟨X.ProverKey, X.VerifierKey, X.State, X.index, X.named, X.commitModel, X.commitBlock, X.prove, X.verify⟩
def batchCore : Renders (byGroup group turns fun g => upTo (N g)) (batchRest group B N most turns) := let P := core (A := B.argument) group N most turns
  { P with
    prove := fun made key ms st request => Eq.trans (by
      simp only [batchRest, Batching.argument, batching, rest, ifAllowed, P, core, keys, Option.elim_some, Preprocessing.Batching.argument]
      split_ifs; swap; · rfl
      simp only [bind_assoc, pure_bind]; exact bind_assoc ..) (P.prove made key ms st request) }
def batchLinkedRest : Rest ((B.linkingByKey L).argument group) := let X := ((batching group (counts N most turns) B).links (links group (counts N most turns) L)).argument group
  ⟨X.ProverKey, X.VerifierKey, X.State, X.index, X.named, X.commitModel, X.commitBlock, X.prove, X.verify⟩
def batchLinked : Renders (byGroup group turns fun g => renewing (most g) (N g)) (batchLinkedRest group B L N most turns) := let P := linked group (B.linkingByKey L) N most turns
  { P with
    prove := fun made key ms st request => Eq.trans (by
      cases request; · rfl
      simp only [batchLinkedRest, linkedRest, Links.argument, Batching.argument, batching, argument, Rest.argument, rest, ifAllowed, P, linked, keys, Option.elim_some, Preprocessing.Batching.argument]
      split_ifs <;> simp only [bind_assoc, pure_bind, Option.map_some, Option.map_none] <;> rfl) (P.prove made key ms st request)
    verify := fun _ _ _ request proof => by obtain _ | ⟨_ | _, _⟩ := proof <;> cases request <;> rfl }
variable {B L S}
/-- **At fixed public parameters.** -/
theorem isArgument_inBatches {R : Preprocessing.Relation Key Model Safeguards (BatchOf Request) Told} {E : Preprocessing.Extractor A} {α β ε ζ}
    (secure : Preprocessing.IsArgumentWithLinksByKey R B.argument group (B.linkingByKey L) N most turns (B.extractor E) S α β ε ζ) : let own := counts N most turns
    IsArgument (relation R) (batching group own B).argument (byGroup group turns fun g => upTo (N g)) (extractor group own E) (batchSimulator group own B L S) α β ε ζ ∧
    IsArgument (relation R).withLinks (((batching group own B).links (links group own L)).argument group) (byGroup group turns fun g => renewing (most g) (N g)) (extractor group own E) (linkedBatchSimulator group own B L S) α β ε ζ := by
  intro own
  refine ⟨sameMoves (S := (batchCore group B N most turns).simulator S.toSimulator) (Prod.map (List.map fun x => (group x.1, some ())) id) ?_ (fun st q => ?_) (fun st x t => ?_) ((batchCore group B N most turns).isArgument secure.core :),
    sameMoves (S := (batchLinked group B L N most turns).simulator (S.linked group)) (Prod.map (List.map (turn group)) id) ?_ (fun st q => ?_) (fun st x t => ?_) ((batchLinked group B L N most turns).isArgument (renewing_eq group N most turns ▸ secure.linked) :)⟩
  all_goals simp only [batchSimulator, linkedBatchSimulator, noting, Renders.simulator, Preprocessing.Simulator.counting, PMF.map_comp, Prod.map_fst, Prod.map_snd, own, counts_core, counts_iff]
  · exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => congrArg (fun p => some ((_, p), _)) (funext fun | none => rfl | some _ => rfl))
  · rfl
  · split_ifs; swap; · exact Eq.symm (PMF.pure_map ..)
    refine Eq.trans ?_ (PMF.map_comp ..).symm; simp only [Function.comp_def, Prod.map, List.map_append]; rfl
  · exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  · rfl
  · split_ifs; swap; · exact Eq.symm (PMF.pure_map ..)
    refine Eq.trans ?_ (PMF.map_comp ..).symm; simp only [Function.comp_def, Prod.map, List.map_append]; rfl
theorem readsOnly (blind : S.toSimulator.ReadsOnly BatchOf.marked) : (batchSimulator group budget B L S).ReadsOnly BatchOf.marked ∧ (linkedBatchSimulator group budget B L S).ReadsOnly (Option.map BatchOf.marked) := by
  refine ⟨fun st key x x' t e => ?_, fun st key x x' t e => ?_⟩
  · simp only [batchSimulator, noting, blind _ key x x' t e]
  · rcases x with _ | x <;> rcases x' with _ | x' <;> cases t <;> first | rfl | cases e | skip
    simp only [linkedBatchSimulator, noting, turn, Preprocessing.LinkingByKey.Simulator.linked, Option.map_some, blind _ key x x' _ (Option.some.inj e)]
theorem oneAtEachPlace {E : Preprocessing.Extractor A} {Content} {content : Request → Content} {ε} (k : B.OneAtEachPlace E content ε) : (batching group budget B).OneAtEachPlace (extractor group budget E) content ε := by
  intro tC tP St committer prover hC hP
  refine le_trans ?_ (k tC tP St (fun made => (committer (keys A group made)).bind fun c => .pure (c.1 none, c.1 (some 0), c.2)) prover (fun _ => queryBound_map _ _ _ (hC _)) hP)
  have e : (argument A group budget).index.withTrace = _ := withTrace_map A.index _
  refine MeasureTheory.lintegral_mono fun f => ?_
  simp only [PrCoins, Argument.withKeys, e, Preprocessing.Argument.withKeysAndTrace, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine expect_mono _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (.some made, first) => ?_
  simp only [Option.map_some, withTrace_map, bind_eq, pure_eq, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine expect_mono _ fun c => expect_mono _ fun x => expect_mono _ fun a => expect_mono _ fun b => ?_
  simp only [prob_pure]; split_ifs with u v
  exacts [le_rfl, absurd (by obtain ⟨_, ⟨⟩, p, q⟩ := u; exact ⟨_, rfl, p, q⟩) v, zero_le, le_rfl]
theorem oneAtEachPlaceOn {E : Preprocessing.Extractor A} {Content} {content : Request → Content} {ε} (k : B.SameOnLinks L E (content · = content ·) ε) : (batching group budget B).OneAtEachPlaceOn (links group budget L) (extractor group budget E) content ε := by
  intro tC tP St committer prover hC hP
  refine le_trans ?_ (k tC tP St (fun made => (committer (keys A group made)).bind fun c => .pure (c.1 none, c.1 (some 0), c.2)) prover (fun _ => queryBound_map _ _ _ (hC _)) hP)
  have e : (argument A group budget).index.withTrace = _ := withTrace_map A.index _
  refine MeasureTheory.lintegral_mono fun f => ?_
  simp only [PrCoins, Argument.withKeys, e, Preprocessing.Argument.withKeysAndTrace, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine expect_mono _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (.some made, first) => ?_
  simp only [Option.map_some, withTrace_map, bind_eq, pure_eq, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine expect_mono _ fun c => expect_mono _ fun x => expect_mono _ fun a => expect_mono _ fun b => ?_
  simp only [prob_pure]; split_ifs with u v
  exacts [le_rfl, absurd (by obtain ⟨_, ⟨⟩, p, q⟩ := u; exact ⟨_, rfl, p, q⟩) v, zero_le, le_rfl]

/-! ## For all inputs -/

section
variable {C : Preprocessing.Claims} (D : (claims C).OnBatches) (derive : C.Spec → C.Par → C.PublicParameters) {Group : C.PublicParameters → Type} (group : ∀ pp, C.Key pp → Group pp)
  (X : ∀ pp, Preprocessing.BatchedByKey lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (D.Told pp) (Group pp)) (N most : ∀ pp, Group pp → ℕ) (turns : C.PublicParameters → ℕ)
/-- **The scheme** of one with links by key. -/
def byKeyInBatches : WithBatches lam D := let own pp := counts (N pp) (most pp) (turns pp)
  { derive, Group, group, requests := N, most, turns
    argument pp := argument (X pp).argument (group pp) (own pp)
    batching pp := batching _ _ (X pp).batching
    links pp := links _ _ (X pp).linking
    extractor pp := extractor _ _ (X pp).extractor
    simulator pp := batchSimulator _ _ _ (X pp).linking (X pp).simulator
    linkedSimulator pp := linkedBatchSimulator _ _ _ (X pp).linking (X pp).simulator }
variable {D derive group X N most turns}
theorem byKeyInBatches_isSecure {Admits : C.Spec → C.Par → Prop} {α β ε ζ}
    (secure : ∀ spec par, let pp := derive spec par; (X pp).Secure ((C.relation pp).inBatches (D.room pp) fun key m s => D.shown pp key (both m s)) (D.content pp) (group pp) (N pp) (most pp) (turns pp) α β ε ζ)
    (onLinks : ∀ spec par, let pp := derive spec par; (X pp).batching.SameOnLinks (X pp).linking (X pp).extractor (D.content pp · = D.content pp ·) β)
    (keys : ∀ spec par, Admits spec par → let pp := derive spec par; (X pp).argument.GivesKeys ∧ (Nonempty (C.Key pp) ∧ (group pp).Surjective) ∧ 0 < turns pp ∧ ∀ g, 0 < N pp g) :
    (byKeyInBatches D derive group X N most turns).IsSecure Admits α β ε ζ := by
  refine ⟨fun spec par => ?_, fun spec par => ⟨readsOnly _ _ (secure spec par).blind, oneAtEachPlace _ _ (secure spec par).places, oneAtEachPlaceOn _ _ (onLinks spec par)⟩⟩
  have k := isArgument_inBatches _ _ _ _ (secure spec par).secure
  have e : relation ((C.relation (derive spec par)).inBatches (D.room _) fun key m s => D.shown _ key (both m s)) = D.claims.relation (derive spec par) :=
    congrArg (Relation.mk _ _) (funext₃ fun _ data _ => congrArg (D.shown _ _ · _) (both_eq data))
  rw [e] at k
  exact ⟨k.1, k.2, fun a => ⟨((core (A := (X _).argument) (group _) (N _) (most _) (turns (derive spec par))).givesKeys (keys spec par a).1 :), (keys spec par a).2⟩⟩
end

end CommitAndProve.Architecture.FromKeyed
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Told Group : Type}
/-- What the case of one client asks: every proof has a shared part and an own, and there are spare parts. -/
def Batching.HasParts {A : Argument lam Key Model Safeguards Request} (B : Batching A) : Prop := (∀ π, ∃ shared own, B.proof shared own = π) ∧ Nonempty (B.Shared → B.Own)
theorem BatchedByKey.ifPasses_hasParts {Passes} {keyed : Passes → BatchedByKey lam Key Model Safeguards Request Told Group} (k : ∀ passes, (keyed passes).batching.HasParts) : (BatchedByKey.ifPasses Passes keyed).batching.HasParts := by
  let P (X : BatchedByKey lam Key Model Safeguards Request Told Group) := X.batching.HasParts; show P _; unfold BatchedByKey.ifPasses; split; exacts [k _, ⟨nofun, ⟨nofun⟩⟩]
theorem BatchedByKey.ifPasses_onLinks {Passes} {keyed : Passes → BatchedByKey lam Key Model Safeguards Request Told Group} {Same ε} (k : ∀ passes, (keyed passes).batching.SameOnLinks (keyed passes).linking (keyed passes).extractor Same ε) :
    let X := BatchedByKey.ifPasses Passes keyed; X.batching.SameOnLinks X.linking X.extractor Same ε := by
  let P (X : BatchedByKey lam Key Model Safeguards Request Told Group) := X.batching.SameOnLinks X.linking X.extractor Same ε; show P _; unfold BatchedByKey.ifPasses; split
  exacts [k _, fun _ _ _ _ _ _ _ => (Proof.Pr_pure none _ (by simp)).trans_le zero_le]
end CommitAndProve.Preprocessing
