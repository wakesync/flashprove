-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedCheats.lean: from the games on digests of KL/PickedGame to binding and soundness of KL/PickedNotion. No protocol is named. -/
import KL.PickedGame
import KL.PathsSchemeSound
noncomputable section
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type}
/-- An argument with its links, its extractor, and a simulator for each list of earlier queries. -/
structure NamedAfter (lam : ℕ) (Key Model Safeguards Request Shown : Type) where
  argument : Argument lam Key Model Safeguards Request
  linking : Linking argument
  extractor : Extractor argument
  simulator : Trace lam → linking.Simulator Shown
open scoped Classical in
/-- **The indexer's check**: keys only if it passes. -/
def NamedAfter.ifPasses (Passes : Prop) (keyed : Passes → NamedAfter lam Key Model Safeguards Request Shown) : NamedAfter lam Key Model Safeguards Request Shown :=
  if passes : Passes then keyed passes else let none : Named lam Key Model Safeguards Request Shown := .refusing; ⟨none.argument, none.linking, none.extractor, fun _ => none.simulator⟩
/-- The scheme that has such an argument at all public parameters and digests. -/
def NamedAfter.scheme {C : Claims} (derive : C.Spec → C.Par → C.PublicParameters) {Digests : C.PublicParameters → Type} (digests : ∀ pp, OracleAlgorithm lam (Digests pp))
    (made : ∀ pp, Digests pp → NamedAfter lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp)) (requests links turns : C.Par → ℕ) : HashedScheme lam C :=
  { derive, Digests, digests, requests, links, turns, argument pp d := (made pp d).argument, linking pp d := (made pp d).linking }
theorem NamedAfter.ifPasses_pos {Passes : Prop} {keyed : Passes → NamedAfter lam Key Model Safeguards Request Shown} (passes : Passes) : ifPasses Passes keyed = keyed passes := dif_pos passes
end CommitAndProve.Preprocessing
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve CommitAndProve.Preprocessing
open RandomizedOracleAlgorithm (ofCommitAndProve)
open Keyed.Proof.Sound Keyed.Indexed.Proof
open scoped ENNReal Classical
variable {α β : Type}
theorem of_bind (g : α → OracleAlgorithm 256 β) : ∀ c : OracleAlgorithm 256 α, ofCommitAndProve (c.bind g) = (ofCommitAndProve c).bind fun x => ofCommitAndProve (g x)
  | .pure _ => rfl
  | .query q k => congrArg (RandomizedOracleAlgorithm.query q) (funext fun r => of_bind g (k r))
  | .sample n k => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun r => of_bind g (k r))
/-- Asks, in the terms of the notion. -/
def Pays (c : OracleAlgorithm 256 α) (loud all : ℕ) : Prop := Asks (ofCommitAndProve c) loud all
theorem Pays.of {c : OracleAlgorithm 256 α} {n} (few : c.QueryBound n) : Pays c n n := Asks.of ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve _ _).2 few)
theorem Pays.bind {c : OracleAlgorithm 256 α} {g : α → OracleAlgorithm 256 β} {l n l' n'} (k : Pays c l n) (next : ∀ x, Pays (g x) l' n') : Pays (c.bind g) (l + l') (n + n') := by rw [Pays, of_bind]; exact Asks.bind k next
theorem Pays.few {c : OracleAlgorithm 256 α} {l n} (k : Pays c l n) : c.QueryBound n := (RandomizedOracleAlgorithm.queryBound_ofCommitAndProve _ _).1 (Asks.few k)
theorem Pays.step {d : DeterministicOracleAlgorithm α} {l n} (k : Asks d.asExperimentStep l n) : Pays d.asExperimentStep.toCommitAndProve l n := by rwa [Pays, RandomizedOracleAlgorithm.ofCommitAndProve_toCommitAndProve]
theorem expect_on {p : PMF α} {F G : α → ℝ≥0∞} (k : ∀ a ∈ p.support, F a ≤ G a) : expect p F ≤ expect p G := ENNReal.tsum_le_tsum fun a => by
  by_cases m : a ∈ p.support; exacts [mul_le_mul_right (k a m) _, by rw [(PMF.apply_eq_zero_iff ..).2 m]; simp]
section
variable {Key Model Safeguards Request Answer X : Type} (A : Argument 256 Key Model Safeguards Request) (E : Extractor A)
/-- The indexer pays for few queries, and where Ok holds a win against the judge is one in the game on digests. -/
def Reduces (judge : A.Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm 256 Bool) (Wrong : Option Model → Option Safeguards → Answer → Prop) (most loud all : ℕ) (Ok : Hash → Prop)
    (Bad : Hash → List Commitment → QueryLog → X → Prop) : Prop :=
  ∃ (Held : Type) (step : OracleAlgorithm 256 Held) (keysOf : Held → Option A.Keys), (A.index = step.bind fun made => .pure (keysOf made)) ∧ Pays step loud all ∧
    ∃ (name : A.Commitment → A.Commitment → List Commitment) (sent : Held → A.Commitment → A.Commitment → QueryLog → Answer → Option X), (∀ c c', (name c c').length ≤ most) ∧
      ∀ hash, Ok hash → ∀ made ∈ (step.run hash).support, ∀ keys ∈ keysOf made, ∀ cm cm' log x, true ∈ ((judge keys cm cm' x).run hash).support →
        Wrong (E.model keys.1.1 cm log) (E.safeguards keys.1.2 cm' log) x → ∃ y ∈ sent made cm cm' log x, Bad hash (name cm cm') log y
end
variable {Input : Type} {Key Model Safeguards Request Shown : Input → Type} {F : Family 256 Key Model Safeguards Request} {E : F.Extractor}
/-- **A cheater that picks the input plays the game on digests**, with step 2 and the indexer in its first stage. -/
theorem cheats {Answer : ∀ i, F.Digests i → Type} {judge Wrong} {X most Bad ε' s s' loud all} {ε : ℕ → ℝ≥0∞} (game : Game most (X := X) Bad ε') (first : ∀ i, Pays (F.digests i) s s')
    (each : ∀ i d, Reduces (F.argument i d) (E i d) (judge i d) (Wrong i d) most loud all (fun hash => d ∈ ((F.digests i).run hash).support) Bad) (le : ∀ q, ε' (q + (s + loud)) (q + (s' + all)) ≤ ε q) :
    F.CheatsAtMost E (Answer := Answer) judge Wrong fun a b => ε (a + b) := by
  intro tI tC tP cheater
  choose Held step keysOf index pays name sent few sub using each
  let A := F.argument
  let At (T : ∀ i, F.Digests i → Type) := Option (Σ i d, Held i d × (A i d).Commitment × (A i d).Commitment × T i d)
  let start : OracleAlgorithm 256 (At (fun i d => Within 256 tP (Answer i d)) × Unit) := cheater.1.bind fun p => (F.digests p.1).bind fun d => (step p.1 d).bind fun made =>
    ((keysOf p.1 d made).bind (p.2 d)).elim (.pure (none, ())) fun c => c.1.bind fun out => .pure (some ⟨p.1, d, made, out⟩, ())
  let prover (c : At (fun i d => Within 256 tP (Answer i d)) × Unit) : OracleAlgorithm 256 (At Answer) := c.1.elim (.pure none) fun y => y.2.2.2.2.2.1.bind fun x => .pure (some ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, x⟩)
  have k := game (tI + (s + (loud + tC))) (tI + (s' + (all + tC))) tP _ _ _ start prover ((Pays.of cheater.2).bind fun p => (first p.1).bind fun d => (pays p.1 d).bind fun made => by
      rcases (keysOf p.1 d made).bind (p.2 d) with _ | c; exacts [Asks.mono (Asks.done _) (Nat.zero_le _) (Nat.zero_le _), Pays.of (bound_map _ _ _ c.2)])
    (by rintro ⟨_ | y, _⟩; exacts [by cases tP <;> trivial, bound_map _ _ _ y.2.2.2.2.2.2])
    (fun c => c.1.elim [] fun y => name y.1 y.2.1 y.2.2.2.1 y.2.2.2.2.1) (fun c a => a.bind fun y => sent y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 c.2 y.2.2.2.2.2) (by rintro ⟨_ | y, _⟩; exacts [Nat.zero_le _, few ..])
  refine le_trans (MeasureTheory.lintegral_mono fun hash => ?_) (k.trans (le_of_eq_of_le (by congr 1 <;> omega) (le (tI + tC + tP))))
  simp only [PrCoins, Family.afterPick, Argument.withKeysAndTrace, index, stages, start, withTrace_bind, bind_eq, pure_eq, CommitAndProve.run_bind, PMF.bind_bind, prob_bind, OracleAlgorithm.withTrace, OracleAlgorithm.run, OracleAlgorithm.bind, PMF.pure_bind, expect_pure, expect_bind, List.append_nil]
  refine expect_mono _ fun p => expect_on fun d md => expect_on fun made mm => ?_
  have ok := sub _ _ hash (traced hash _ d md) _ (traced hash _ made mm)
  cases e : keysOf p.1.1 d.1 made.1 with
  | none => simp [OracleAlgorithm.run, prob_pure]
  | some keys =>
    simp only [Option.bind_some, CommitAndProve.run_bind, prob_bind]
    cases p.1.2 d.1 keys with
    | none => simp [OracleAlgorithm.run, prob_pure, expect_pure]
    | some c =>
      simp only [Option.elim_some, withTrace_bind, CommitAndProve.run_bind, expect_bind, OracleAlgorithm.withTrace, OracleAlgorithm.run, OracleAlgorithm.bind, PMF.pure_bind, expect_pure, prover, List.append_nil, PMF.bind_bind]
      refine expect_mono _ fun out => expect_mono _ fun x => le_trans (expect_on fun yes my => ?_) (expect_const ..).le
      simp only [prob_pure, Set.mem_singleton_iff, Option.some.injEq, eq_iff_iff, iff_true, Set.mem_ofPred_eq, Option.bind_some]
      split; swap; · exact zero_le
      obtain ⟨rfl, wrong⟩ := ‹_ ∧ _›
      rw [List.append_assoc, List.append_assoc] at wrong
      exact (if_pos (ok keys e _ _ _ _ my wrong)).ge
section
variable {Key Model Safeguards Request Shown X Y Z : Type} (M : NamedAfter 256 Key Model Safeguards Request Shown) (R : Relation Key Model Safeguards Request Shown)
/-- Reduces, for all clauses of binding and soundness at once. Commit proofs and proofs lose one game, openings two others. -/
def Falls (most loud all : ℕ) (Ok : Hash → Prop) (Bad : Hash → List Commitment → QueryLog → X → Prop) (Other : Hash → List Commitment → QueryLog → Y → Prop) (Other' : Hash → List Commitment → QueryLog → Z → Prop) : Prop := let A := M.argument
  ∃ (Held : Type) (step : OracleAlgorithm 256 Held) (keysOf : Held → Option A.Keys), (A.index = step.bind fun made => .pure (keysOf made)) ∧ Pays step loud all ∧
    ∃ name : A.Commitment → A.Commitment → List Commitment, (∀ c c', (name c c').length ≤ most) ∧
      let Loses {Answer W : Type} (judge : A.Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm 256 Bool) (Wrong : Option Model → Option Safeguards → Answer → Prop) (Bad : Hash → List Commitment → QueryLog → W → Prop) :=
        ∃ sent : Held → A.Commitment → A.Commitment → QueryLog → Answer → Option W, ∀ hash, Ok hash → ∀ made ∈ (step.run hash).support, ∀ keys ∈ keysOf made, ∀ cm cm' log x, true ∈ ((judge keys cm cm' x).run hash).support →
          Wrong (M.extractor.model keys.1.1 cm log) (M.extractor.safeguards keys.1.2 cm' log) x → ∃ y ∈ sent made cm cm' log x, Bad hash (name cm cm') log y
      (Loses (fun keys cm _ π => A.verifyModel keys.1.1 cm π) (fun model _ _ => model = none) Bad ∧ Loses (fun keys _ cm' π => A.verifySafeguards keys.1.2 cm' π) (fun _ safeguards _ => safeguards = none) Bad) ∧
      (Loses (fun keys cm _ (x : _ × _) => A.opensModel keys.1.1 cm x.1 x.2) (fun model _ x => model ≠ some x.1) Other ∧ Loses (fun keys _ cm' (x : _ × _) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ safeguards x => safeguards ≠ some x.1) Other') ∧
      Loses (fun keys => M.linking.argument.acceptsAll keys.withCommitKeys) (fun model safeguards x => ¬∃ m ∈ model, ∃ s ∈ safeguards, R.withLinks.holds x.1 m s x.2.2.1) Bad
variable {R}
theorem Falls.ifPasses {Passes keyed most loud all Ok Bad Other Other'} (k : ∀ passes : Passes, Falls (X := X) (Y := Y) (Z := Z) (keyed passes) R most loud all Ok Bad Other Other') : Falls (.ifPasses Passes keyed) R most loud all Ok Bad Other Other' := by
  unfold NamedAfter.ifPasses; split; · exact k _
  exact ⟨Unit, .pure (), fun _ => none, rfl, Asks.mono (Asks.done _) (Nat.zero_le _) (Nat.zero_le _), nofun, nofun, ⟨⟨nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩, ⟨⟨nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩
end
/-- **Binding and soundness at picked inputs**, from three games on digests. -/
theorem sound {Digests : Input → Type} {digests : ∀ i, OracleAlgorithm 256 (Digests i)} {made : ∀ i, Digests i → NamedAfter 256 (Key i) (Model i) (Safeguards i) (Request i) (Shown i)} {R : ∀ i, Relation (Key i) (Model i) (Safeguards i) (Request i) (Shown i)}
    {X Y Z most Bad Other Other' ε' β' s s' loud all} {ε : ℕ → ℝ≥0∞} (game : Game most (X := X) Bad ε') (opens : Game most (X := Y) Other β') (opens' : Game most (X := Z) Other' β') (first : ∀ i, Pays (digests i) s s')
    (each : ∀ i d, Falls (made i d) (R i) most loud all (fun hash => d ∈ ((digests i).run hash).support) Bad Other Other') (le : ∀ q, ε' (q + (s + loud)) (q + (s' + all)) ≤ ε q) (le' : ∀ q, β' (q + (s + loud)) (q + (s' + all)) ≤ ε q) :
    let F : Family 256 Key Model Safeguards Request := ⟨Digests, digests, fun i d => (made i d).argument⟩; let E i d := (made i d).extractor
    F.Binding E (fun a b => ε (a + b)) ∧ F.Soundness R E (fun a b => ε (a + b)) ∧
      (F.linked fun i d => (made i d).linking).Soundness (R · |>.withLinks) (fun i d => (made i d).linking.extractor (E i d)) fun a b => ε (a + b) := by
  refine ⟨⟨cheats game first (fun i d => ?_) le, cheats game first (fun i d => ?_) le, cheats opens first (fun i d => ?_) le', cheats opens' first (fun i d => ?_) le'⟩, cheats game first (fun i d => ?_) le, cheats game first (fun i d => ?_) le⟩ <;>
    obtain ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, e, ke⟩, f, kf⟩ := each i d
  exacts [⟨_, step, keysOf, index, pays, name, a, few, ka⟩, ⟨_, step, keysOf, index, pays, name, b, few, kb⟩, ⟨_, step, keysOf, index, pays, name, c, few, kc⟩, ⟨_, step, keysOf, index, pays, name, e, few, ke⟩,
    ⟨_, step, keysOf, index, pays, name, fun made cm cm' log x => f made cm cm' log (x.1, x.2.1, some x.2.2.1, .inr (none, x.2.2.2)), few, fun hash ok made m keys n cm cm' log x yes no =>
      kf hash ok made m keys n cm cm' log _ yes fun ⟨m, u, s, v, right⟩ => no ⟨m, u, s, v, right _ rfl⟩⟩,
    ⟨_, step, fun made => (keysOf made).map (·.withCommitKeys), (congrArg (OracleAlgorithm.bind · _) index).trans (Preprocessing.Proof.bind_assoc ..), pays, name, f, few, fun hash ok made m keys n => by
      obtain ⟨own, e, rfl⟩ := Option.map_eq_some_iff.1 n; exact kf hash ok made m own e⟩]
end KL.Picked
