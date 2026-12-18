-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SixBits.lean: from a service with bits to an argument whose index is weights and safeguard, whose key is both commitments, and whose instances are requests with bits. -/
import KL.SixSteady
import KL.BitsCores
import KL.RequestSound
import KL.KeyedGRunHides
import KL.OnceReported
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open CommitAndProve Function FlashProve FlashProve.Compiler Ride Star WithLinks Bits
variable {I : Interface} {n : ℕ} {Ix X W IVK Pf A B C Y : Type}
/-- The definition, where completeness and privacy are asked only for the instances that the provider takes, and privacy only for those that are allowed after the sessions so far. -/
structure IsZKCPArgWhereTaken {ISK PP : Type} (R : IndexedRelation Ix X W PP) (Takes : Ix → X → W → Prop) (A : Argument 256 Ix X W IVK ISK Pf) (E : Extractor 256 Ix X W IVK Pf) (S : CommitAndProve.Simulator 256 PP IVK X Pf)
    (Allowed : List (X × Pf) → X → Prop) (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop where
  completeness : HasCompletenessError ⟨fun i x w => R.rel i x w ∧ Takes i x w, R.pp⟩ A α
  indexBinding : HasIndexBindingWith R A E ε
  indexPrivacy : ∀ (i : Ix) (Z : ViewEnv 256 IVK X W Pf), Z.IsValid R i → (∀ v x w, Z v = some (x, w) → Takes i x w ∧ Allowed v.sessions x) → PrivacyFor R A S ζ i Z
/-- What a simulator is told with a batch: as before, and the bits at the slots of the served clients. -/
abbrev toldBits (served : A → List ℕ) (now : A) (bits : C) : A × (ℕ → Option C) := (now, fun slot => if slot ∈ served now then some bits else none)
/-- The price of opening slot by slot. -/
def openingPrice (queries turns most : ℕ) : ℝ≥0∞ := (queries + turns * (most + most) : ℕ) * ((turns * (most + most) : ℕ) * (1 / 256 ^ 32))
namespace Counter
variable {ask : I.Ask} {piece : I.Part → ℕ → Option Y} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ} {S : ServiceSimulator I A B}
  {D : Counter (I.withBits Y) n X W IVK Pf} {s : Service I} {who : I.Mode → Fin n} {renews : I.Mode → Bool} {budget : Fin n → LinkBudget} {R : IndexedRelation Ix X W Unit} {i : Ix} {Z : ViewEnv 256 IVK X W Pf}
theorem inTurns_first (first : D.copy = fun _ => 0) {budget : Fin n → LinkBudget} {N} (le : ∀ k, N ≤ (budget k).batches) (l : List (X × Pf)) (x) (lt : l.length < N) : InTurns D.kit D.copy budget l x :=
  first ▸ ⟨.inl (by cases List.getLast? _ <;> rfl), Nat.zero_le _, ((List.countP_le_length.trans (List.length_filter_le ..)).trans_lt lt).trans_le (le _)⟩
theorem privacyFor [Inhabited I.Package] (g : Sealed S ask piece seat ok served bit most) {V leak} {limits : Limits I.Mode} {ε : ℝ≥0∞} {ζ : ℕ → ℕ → ℝ≥0∞} {atLink : A} {atBatch : X → A} {blank : C} {bits : X → C}
    (even : s.Even ask who renews budget) (links : ∀ k, D.links k = (budget k).links) (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1) (room : limits.batches ≤ limits.parts) (zk : ZeroKnowledgeBy S s leak limits ε)
    (roles : ∀ x, (who (D.mode x) = D.kit x ∧ renews (D.mode x) = false) ∧ (0 < D.copy x → who (D.link (D.kit x)) = D.kit x ∧ renews (D.link (D.kit x)) = true))
    (good : ∀ v x w, Z v = some (x, w) → D.Seated x w ∧ (limits.admits (D.mode x) ((D.members x w).map (·.1)) ∧ ∃ b, leak ⟨D.mode x, D.members x w⟩ = PMF.pure (atBatch x, b) ∧ ∀ slot ∈ served (atBatch x), bit b slot = bits x) ∧
      (0 < D.copy x → limits.admits (D.link (D.kit x)) [] ∧ served atLink = [] ∧ ∃ b, leak ⟨D.link (D.kit x), []⟩ = PMF.pure (atLink, b)))
    (always : ∀ N, ∃ batches : Fin n → ℕ, ∀ v x w, v.sessions.length < N → Z v = some (x, w) → InTurns D.kit D.copy (fun k => ⟨D.links k, batches k⟩) v.sessions x)
    (small : ∀ q N, ζ q N = 1 ∨ (N + ∑ k, D.links k ≤ limits.batches ∧ q ≤ limits.queries) ∧ (∀ v x w, v.sessions.length < N → Z v = some (x, w) → InTurns D.kit D.copy budget v.sessions x) ∧
      ε + openingPrice limits.queries limits.batches most ≤ ζ q N) :
    PrivacyFor R (D.argument (s.withBits ask piece seat) V) (D.simulator g.simulator (toldBits served atLink blank) fun x => toldBits served (atBatch x) (bits x)) ζ i Z := fun q U N few => by
  have told x w (y : ∃ v, Z v = some (x, w)) : D.Seated x w ∧ (∃ l, bitsLeak served bit leak (D.batch x w) = PMF.pure (toldBits served (atBatch x) (bits x), l)) ∧
      (0 < D.copy x → ∃ l, bitsLeak served bit leak ⟨D.link (D.kit x), []⟩ = PMF.pure (toldBits served atLink blank, l)) := by
    obtain ⟨v, y⟩ := y; obtain ⟨a, ⟨-, b, c, d⟩, e⟩ := good v x w y
    refine ⟨a, ⟨bit b, (congrArg (PMF.map _) c).trans ((PMF.pure_map ..).trans (congrArg (fun f => PMF.pure ((atBatch x, f), bit b)) (funext fun slot => ?_)))⟩, fun p => ?_⟩
    · dsimp only; split; exacts [congrArg some (d _ ‹_›), rfl]
    obtain ⟨-, u, b, c⟩ := e p
    exact ⟨bit b, (congrArg (PMF.map _) c).trans ((PMF.pure_map ..).trans (by simp only [toldBits, u, List.not_mem_nil, if_false]))⟩
  refine ⟨?_, ?_⟩
  · obtain e | ⟨a, b, c⟩ := small q N; · exact e ▸ KL.Single.trivially
    exact (near (limits := { limits with parts := 0 }) b few links a (fun v x w e => ⟨(good v x w e).2.1.1, fun p => ((good v x w e).2.2 p).1⟩) told (even.withBits piece seat) (g.hides fine room zk 0) roles).trans c
  obtain ⟨batches, keeps⟩ := always N
  exact consistent (limits := ⟨fun _ _ => True, _, q, 0⟩) keeps few (fun _ => rfl) ⟨le_rfl, le_rfl⟩ (fun _ _ _ _ => ⟨trivial, fun _ => trivial⟩) told
    (remembering_consistent (ServiceSimulator.Opens.core seat g.opens most).perAsk _ _ _)
/-- **Key and proof come from a run of the service below**, in which the batch's openings were asked. -/
theorem ranWithBits {limits : Limits I.Mode} {Q V} (k : HoldsInEveryRun s limits Q) (room : limits.batches ≤ limits.parts) {x w h} (seated : D.Seated x w) (few : D.links (D.kit x) < limits.batches)
    (admits : limits.admits (D.mode x) ((D.members x w).map (·.1))) (admits' : 0 < D.links (D.kit x) → limits.admits (D.link (D.kit x)) []) : let A := D.argument (s.withBits ask piece seat) V
    ∀ key ∈ ((A.C i).run h).support, ∀ π ∈ ((A.P key.2 x w).run h).support, ∃ v file own part, ∃ shown : List (Shown I), Q h v ∧ (shown.length ≤ D.links (D.kit x) ∧ ∀ s ∈ shown, s.1 = D.link (D.kit x)) ∧
      v.batches = shown ++ [(D.mode x, file, [(D.request x, own)])] ∧ (shown.length, ask, part) ∈ v.parts ∧ key.1 = D.key (v.commitment, v.published) ∧
      π = D.proof (v.commitment, v.published) x file (some (own, (seat own).bind fun slot => part.bind (piece · slot))) := by
  intro A key a π b
  obtain ⟨v, file, own, shown, ⟨u, q, same, all, long, e, asked, -⟩, ⟨le, links⟩, last, told, rfl⟩ := ran (D := D) (i := i) (V := V) (limits := { limits with parts := 0 }) (Bits.holds room k 0) seated few admits admits' key a π b
  rw [last] at e
  have n : u.batches.length = shown.length + 1 := by have := congrArg List.length e; simp only [List.length_append, List.length_zipWith, long, min_self, List.length_singleton] at this; omega
  obtain ⟨l, y, c⟩ : ∃ l y, u.batches = l ++ [y] := ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
  obtain ⟨l', p, rfl⟩ : ∃ l y, all = l ++ [y] := ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
  have m : l.length = shown.length := by rw [c] at n; simpa using n
  have m' : l.length = l'.length := by rw [c] at long; simpa using long.symm
  rw [c, List.zipWith_append m'] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
  obtain ⟨mode, f, packages⟩ := y
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, joined, List.cons.injEq, and_true, Prod.mk.injEq] at e₂
  obtain ⟨rfl, rfl, e₃⟩ := e₂
  obtain ⟨⟨r, o⟩, rfl, e₄⟩ := List.map_eq_singleton_iff.1 e₃.symm
  cases e₄
  refine ⟨u, _, o, p, l, q, ⟨m ▸ le, fun z z' => ?_⟩, c, asked _ p (by rw [m', List.getElem?_concat_length]; rfl), told.trans (congrArg D.key same), by rw [same]⟩
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem z'
  exact links _ (e₁ ▸ List.mem_of_getElem (i := j) (h := by simp; omega) (List.getElem_zipWith ..)) |>.1
end Counter
theorem completeByIndex {K : Ix → Type} {A : ∀ i, Argument 256 Ix X W IVK (K i) Pf} {V} {R : IndexedRelation Ix X W Unit} (same : ∀ i, (A i).V = V)
    (passes : ∀ i x w, R.rel i x w → ∀ h, ∀ key ∈ (((A i).C i).run h).support, ∀ π ∈ (((A i).P key.2 x w).run h).support, (V key.1 x π).run h = PMF.pure true) : HasCompletenessError R (KL.byIndex A V) 0 := fun i x w r =>
  KL.ByIndex.completeAt (same i) x w ▸ WithLinks.complete (R := ⟨fun j x w => j = i ∧ R.rel i x w, R.pp⟩) (by rintro _ x w ⟨rfl, ok⟩; exact same _ ▸ passes _ x w ok) i x w ⟨rfl, r⟩
open KL.OnRequest in
/-- **Soundness on requests is index binding**, for a verifier that first tests instance and key. -/
theorem bindsOnRequests {Announced Wt Sg K : Type} {V : Verifier Announced} {e : Commitment → QueryLog → Option Wt} {e' : Announced → QueryLog → Option Sg} {Holds ε} (sound : V.Sound e e' Holds ε)
    {R : IndexedRelation Ix X W Unit} {A : Argument 256 Ix X W (Commitment × Announced) K V.Proof} (request : X → Request) (enters : X → V.Key → Prop) {join : Wt → Sg → Ix} {filler : X → W}
    (check : ∀ c x π h, (A.V c x π).run h = PMF.pure (decide (enters x (V.key π)) && (V.verify c (request x) π).evaluate h))
    (filled : ∀ w s x key, Holds key w s (request x) → enters x key → R.rel (join w s) x (filler x)) :
    HasIndexBindingWith R A ⟨fun c log => (e c.1 log).bind fun w => (e' c.2 log).map (join w), fun _ _ x _ _ => filler x⟩ fun a b => ε (a + b) := by
  intro tC tP St Ct Pt hC hP
  have b1 := sound tC tP St (RandomizedOracleAlgorithm.ofCommitAndProve Ct) ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve Ct tC).mpr hC)
    (fun state => (RandomizedOracleAlgorithm.ofCommitAndProve (Pt state)).bind fun xp => .done (request xp.1, xp.2))
    (fun state => queryBound_map _ (RandomizedOracleAlgorithm.ofCommitAndProve (Pt state)) tP ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve (Pt state) tP).mpr (hP state)))
  refine le_trans ?_ b1
  unfold Prob Pr PrCoins
  refine MeasureTheory.lintegral_mono fun H => ?_
  simp only [bindingExp, check, CommitAndProve.run_bind, bind, pure, VerifiableInference.run_bind, run_done, DeterministicOracleAlgorithm.run_asExperimentStep,
    PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog, OracleAlgorithm.run, eventProbability_eq]
  rw [prob_bind, prob_bind]
  refine expect_mono _ fun c => ?_
  have hlog := run_withQueryLog_bind_fst H (RandomizedOracleAlgorithm.ofCommitAndProve (Pt c.1.2))
    (fun xp => PMF.pure (⟨decide (enters xp.1 (V.key xp.2)) && (V.verify c.1.1 (request xp.1) xp.2).evaluate H, (e c.1.1.1 c.2).bind fun w => (e' c.1.1.2 c.2).map (join w), xp.1, filler xp.1⟩ : BindingOutcome Ix X W))
  rw [RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog] at hlog
  rw [hlog, prob_bind, prob_bind]
  refine expect_mono _ fun p => ?_
  rw [prob_pure, prob_pure]
  refine ind_le ?_
  rintro ⟨accepted, bad⟩
  obtain ⟨entered, accepted⟩ := Bool.and_eq_true_iff.1 accepted
  refine ⟨accepted, ?_⟩
  rintro ⟨w, a, s, b, holds⟩
  have good := filled w s _ _ holds (of_decide_eq_true entered)
  dsimp only at bad; rw [show e c.1.1.1 c.2 = _ from a, show e' c.1.1.2 c.2 = _ from b] at bad
  exact bad.elim (· ⟨_, good⟩) (· good)
end VerifiableInference
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
variable {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ}
/-- Both commitments, read off the start. -/
def bothOf (c : Commitment) (first : List ProofFiles) : Commitment × Commitment := (c, (first.headD CodeToy.Argument.noFiles).safeguardCommitment)
/-- A client's proof and the opening of its slot, read off what it is handed. -/
def Sealing.handed (X : Sealing modes) (blank : Tag) (first : List ProofFiles) (mode : Mode) (file : Option (sealedProofs Mode Tag ℕ).BatchFile) (client : Option Bytes) (opening : Option (Bytes × Option ℕ)) : X.Proof × Bytes :=
  let made := file.elim ((blank, []), CodeToy.Argument.noFiles) fun file => (file.1, file.2.1)
  (X.proofOf (first.headD CodeToy.Argument.noFiles) mode made.1 { made.2 with client := client.getD [] }, opening.elim [] (·.1))
theorem mapM_at {α β : Type} {h} {f : α → Check β} : ∀ {l : List α} {r} (i : ℕ) {y}, Check.at h (l.mapM f) = some r → r[i]? = some y → ∃ a ∈ l[i]?, Check.at h (f a) = some y
  | [], _, _, _, e, m => by cases e; cases m
  | a :: l, _, i, _, e, m => by
    simp only [List.mapM_cons, Check.at_bind, Check.at_pure, Option.bind_eq_some_iff] at e
    obtain ⟨b, u, r, v, e⟩ := e; cases e
    cases i; exacts [⟨a, rfl, u.trans m⟩, mapM_at (l := l) _ v m]
namespace Outer
variable {Y : Outer modes} {relation : Mode → List Token → List Token → Prop} {right : Mode → List Token → List Token → ℕ → Prop} {slots : Mode → ℕ} {h : Hash} {allows : Mode → List Token → Bool} {blank : Tag}
theorem passesHanded {c published first mode file request own bitCheck bits} (head : first ∈ List.head? published) (k : Y.Passes relation right slots h c first (mode, file, [(request, own)]) bitCheck) (rel : relation mode request.prompt request.output)
    (one : ∀ v, right mode request.prompt request.output v → v = bits) (allowed : allows mode request.prompt) :
    let π := Y.inner.handed blank published mode (some file) own.2 ((seatOf own).bind (openingAt bitCheck))
    Check.at h (Y.verifyRequest allows (bothOf c published) ⟨request.prompt, request.output, bits⟩ π.1 π.2) = some () := by
  obtain ⟨-, empty, guard, verdicts, read, each⟩ := k
  have g := each request own.1 own.2 (.head _); rw [if_pos rel] at g
  obtain ⟨⟨lt, -⟩, is, client, m, slot, check⟩ := g
  have e : published.headD CodeToy.Argument.noFiles = first := by rw [List.headD_eq_head?_getD, head]; rfl
  obtain ⟨place, own⟩ := own; cases m
  have some := some_of_all read
  simp only [readSome, Check.at_bind, Option.bind_eq_some_iff] at some
  obtain ⟨b, batch, -, -, all⟩ := some
  obtain ⟨opening, o, reads⟩ := mapM_at place all (y := (place, verdicts place)) (by rw [List.getElem?_map, List.getElem?_range lt]; rfl)
  have at' : ((seatOf (place, some client)).bind (openingAt bitCheck)).elim [] (·.1) = opening := by simp only [seatOf, openingAt, Option.map_some, Option.bind_some, show bitCheck.2.1[place]? = _ from o]; rfl
  simp only [Sealing.handed, bothOf, e, at', Option.elim_some, Option.getD_some]
  generalize file.2.1 = shared at *
  have beside : besideSetup (first.weights, first.safeguardWeights) { shared with client } = (let z := besideSetup (first.weights, first.safeguardWeights) shared; ({ z.1 with client }, z.2)) ∧
      (besideSetup (first.weights, first.safeguardWeights) shared).1.safeguardCommitment = shared.safeguardCommitment ∧ (besideSetup (first.weights, first.safeguardWeights) shared).1.client = shared.client := by
    unfold besideSetup; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  refine (verify_iff ..).2 ⟨⟨allowed, ?_⟩, check, ?_⟩
  · simp only [Sealing.proofOf, beside.1]; exact beside.2.1.trans guard
  have same : Y.batch (c, first.safeguardCommitment) (Y.inner.proofOf first mode file.1 { shared with client }) = Y.batch (c, first.safeguardCommitment) (Y.inner.proofOf first mode file.1 shared) := by
    have k (z : ProofFiles × LinkFiles) : Y.batch (c, first.safeguardCommitment) ((mode, file.1.1), file.1.2, { z.1 with client }, z.2) = Y.batch (c, first.safeguardCommitment) ((mode, file.1.1), file.1.2, z) :=
      (Y.batch_shared _ ((mode, file.1.1), file.1.2, { z.1 with client }, z.2)).symm.trans (Y.batch_shared _ ((mode, file.1.1), file.1.2, z))
    have := k (besideSetup (first.weights, first.safeguardWeights) shared)
    rw [← beside.1] at this; exact this
  have here : Y.slot (Y.inner.proofOf first mode file.1 { shared with client }) = place := by simp only [Outer.slot, Sealing.proofOf, beside.1]; exact slot
  rw [verifyCommitted, same, here, Check.at_bind]
  refine (congrArg (Option.bind · _) batch).trans ((Check.at_bind ..).trans ?_)
  exact (congrArg (Option.bind · _) reads).trans (by simp only [Option.bind_some, Check.at_guard, one _ is, if_true])
variable {Opens : Commitment → Commitment → Prop} {mode : Mode} {request : ClientRequest} {bits : ℕ} (rel : relation mode request.prompt request.output) (one : ∀ v, right mode request.prompt request.output v → v = bits) (allowed : allows mode request.prompt)
include rel one allowed
theorem handedAlone {v : ServiceView (sealedProofs Mode Tag ℕ)} (k : Y.ServesAlone relation right slots h Opens v) {shown file own part} (last : v.batches = shown ++ [(mode, file, [(request, own)])]) (asked : (shown.length, (), part) ∈ v.parts) :
    let π := Y.inner.handed blank v.published mode (some file) own.2 ((seatOf own).bind fun slot => part.bind (openingAt · slot))
    Check.at h (Y.verifyRequest allows (bothOf v.commitment v.published) ⟨request.prompt, request.output, bits⟩ π.1 π.2) = some () := by
  obtain ⟨first, head, -, -, all⟩ := k
  obtain ⟨_, passes, got⟩ := all shown.length _ (last ▸ List.getElem?_concat_length)
  cases got _ asked; exact passesHanded head passes rel one allowed
theorem handedLinked {v : ServiceView ((sealedProofs Mode Tag ℕ).withLinks (List ProofFiles))} {budget} (k : Y.Serves relation right slots h budget Opens v) (some' : 0 < budget.batches) {shown file own part}
    (few : shown.length ≤ budget.links ∧ ∀ s ∈ shown, s.1 = none) (last : v.batches = shown ++ [(some mode, file, [(request, own)])]) (asked : (shown.length, (), part) ∈ v.parts) :
    let π := Y.inner.handed blank v.published mode (file.bind Sum.getLeft?) (own.bind (·.2)) ((seatInTurn own).bind fun slot => part.bind (openingAt · slot))
    Check.at h (Y.verifyRequest allows (bothOf v.commitment v.published) ⟨request.prompt, request.output, bits⟩ π.1 π.2) = some () := by
  obtain ⟨first, head, -, within, -, all⟩ := k
  have none (l : List (Shown ((sealedProofs Mode Tag ℕ).withLinks (List ProofFiles)))) (e : l <+: shown) : Served.batch ∉ ({ v with batches := l } : ServiceView _).turns := fun m => by
    obtain ⟨s, m, c⟩ := List.mem_map.1 m; obtain ⟨j, at'⟩ := List.getElem?_of_mem (e.subset m)
    have := within j s (by rw [last, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at').1]; exact at')
    obtain ⟨_, _ | _ | _, _⟩ := s <;> cases c
    cases few.2 _ (e.subset m); split at this
    · obtain ⟨⟨_, ⟨⟩, z⟩, -⟩ := this; cases z
    · cases this
  have turns : v.turns.take shown.length = ({ v with batches := shown } : ServiceView _).turns := by simp only [ServiceView.turns, last, List.map_append]; exact List.take_left' (List.length_map ..)
  have served := within _ _ (last ▸ List.getElem?_concat_length)
  rw [turns, if_pos (show budget.Allows _ (some mode) from (List.count_eq_zero.2 fun m => none shown List.prefix_rfl (List.mem_reverse.1 ((List.takeWhile_prefix _).subset m))).trans_lt some')] at served
  obtain ⟨⟨_ | _, ⟨⟩, z⟩, y⟩ := served; swap; · cases z
  obtain ⟨own, rfl⟩ := Option.isSome_iff_exists.1 (y _ (.head _))
  have zero : batchAt v.turns shown.length = some 0 := by
    rw [batchAt, if_pos (by simp only [ServiceView.turns, last, List.getElem?_map, List.getElem?_concat_length]; rfl), turns, List.count_eq_zero.2 (none shown List.prefix_rfl)]
  obtain ⟨_, passes, got⟩ := all 0 (mode, _, [(request, own)]) (by
    simp only [ServiceView.withoutLinks, last, List.filterMap_append]
    rw [List.filterMap_eq_nil_iff.2 fun s m => by obtain ⟨_, _⟩ := s; cases few.2 _ m; rfl]; rfl)
  cases got part (List.mem_filterMap.2 ⟨_, asked, by simp only [zero]; rfl⟩); exact passesHanded head passes rel one allowed
end Outer
end KL.Paths
