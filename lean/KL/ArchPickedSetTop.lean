-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedSetTop.lean: the step from KL/PickedSet to KL/ArchPickedSet, and zero knowledge of the schemes of KL/ArchPickedAll in the seven steps, by simulators that read no query. Errors and limits are those of KL/PickedSetTop and ArchPickedAll. -/
import KL.ArchPickedSet
import KL.PickedSetMoved
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Architecture.FromKeyed
open Preprocessing.Proof (prob_map)
section
variable {Key Model Safeguards Request Shown : Type} {A : Preprocessing.Argument 256 Key Model Safeguards Request} {budget : Preprocessing.Budget Key Request} {T : Rest A} (P : Renders budget T) (S : Preprocessing.Setter A Shown)
/-- The same simulator, which counts as the provider does. -/
def Renders.setter : Setter T.argument Shown := let S := S.counting budget; ⟨S.State, S.start.bind fun o => .pure (o.map fun started => (P.start started.1, started.2)), S.set, S.prove⟩
def keyedAt (keys : A.Keys) (f : Oracle 256) : Preprocessing.Simulator A Shown := { S.at f with start := (S.start.run f).map (Option.map fun started => ((keys, started.1.2), started.2)) }
theorem loop_run (keys f shown Z V) : ∀ v st, ((P.setter S).loop shown Z V v st).run f = idealLoop T.argument (P.simulator (keyedAt S keys f)) shown Z V v st := by
  have e := congrFun (Preprocessing.Setting.counting_at (budget := budget) S) f
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih =>
    intro v st; rw [Setter.loop, idealLoop, run_bind]
    refine Eq.trans ?_ (Eq.symm ((congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)))
    simp only [ih]; show PMF.bind (OracleAlgorithm.run f ((S.set st.2 q).elim _ _)) _ = _
    cases S.set st.2 q <;> exact PMF.pure_bind ..
  | sample _ k ih => exact fun v st => congrArg _ (funext fun r => ih ..)
  | request k ih =>
    intro v st; rw [Setter.loop, idealLoop]; cases Z v; · rfl
    refine (run_bind ..).trans (congrArg₂ _ ?_ (funext fun _ => ih ..))
    simp only [Renders.setter, Renders.simulator, Preprocessing.Setter.counting, Preprocessing.Simulator.counting]; split; exacts [run_bind .., rfl]
variable {R : Preprocessing.Relation Key Model Safeguards Request Shown} {wide : Preprocessing.Budget Key Request} (wider : ∀ served x, budget served x → wide served x) {t : ℕ} (c : Choice (relation R) T.argument t)
theorem Renders.simulated_eq (keys f) : (c.simulated (P.setter S) (P.keys keys)).run f = (((P.down wider c).simulated S keys).run f).map (Option.map (P.back c)) := by
  have a := P.idealExp_eq R (keyedAt S keys f) (c.data none) (c.data (some 0)) c.watcher c.environment
  rw [both_eq] at a
  have low : ((P.down wider c).simulated S keys).run f = Preprocessing.idealExp R A (keyedAt S keys f) (c.data none) (c.data (some 0)) (P.down wider c).watcher (P.down wider c).environment := by
    refine (run_bind ..).trans (.trans (congrArg _ (funext fun | none => rfl | some (_, _) => ?_)) (PMF.bind_map ..).symm)
    refine (run_bind ..).trans (congrArg (PMF.bind · _) ((Preprocessing.Setting.loop_run ..).trans ?_))
    rw [Preprocessing.Wraps.ideal_loop]; erw [Preprocessing.Wraps.ideal_loop]; rfl
  have high : (c.simulated (P.setter S) (P.keys keys)).run f = idealExp (relation R) T.argument (P.simulator (keyedAt S keys f)) c.data c.watcher c.environment := by
    simp only [Choice.simulated, idealExp, Renders.setter, Renders.simulator, Preprocessing.Setter.counting, Preprocessing.Simulator.counting, keyedAt, Preprocessing.Proof.bind_assoc]
    erw [run_bind, PMF.bind_map, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun | none => rfl | some (a, st) => ?_)
    have k := loop_run P S keys f (fun x => (relation R).shown x.1 c.data x.2) c.environment (c.watcher (P.start (keys.withNames, a.2))) ⟨P.start (keys.withNames, a.2), [], [], []⟩ ([], st)
    exact (run_bind f (Setter.loop (P.setter S) ..) fun v => .pure (some v)).trans (congrArg (PMF.map some) k)
  rw [low, high]
  exact a.trans ((congrArg (PMF.map _) (Preprocessing.Proof.Counting.ideal_eq _ _ _ _ _).1).trans ((PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl))))
end
theorem pickedSets {Input : Type} {Key Model Safeguards Request Shown : Input → Type} {F : Preprocessing.Family 256 Key Model Safeguards Request} {R : ∀ i, Preprocessing.Relation (Key i) (Model i) (Safeguards i) (Request i) (Shown i)}
    {budget wide : ∀ i, Preprocessing.Budget (Key i) (Request i)} {T : ∀ i d, Rest (F.argument i d)} (P : ∀ i d, Renders (budget i) (T i d)) (wider : ∀ i served x, budget i served x → wide i served x) {S : F.Setter Shown} {ζ}
    (hides : F.ZeroKnowledgeBySetting R wide S ζ) : (family F fun i d => (T i d).argument).ZeroKnowledgeBySetting (fun i => relation (R i)) (fun i d => (P i d).setter (S i d)) ζ := fun tI tW tV picker => by
  have real {rel : ℝ≥0∞ → ℝ≥0∞ → Prop} (le) (refl : ∀ {a b}, a = b → rel a b) := means P wider picker (value := fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)) (value' := fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)) le
    fun i d m c tr f => refl ((congrArg (prob · _) ((P i d).real_eq (wider i) c m f).1).trans ((prob_map ..).trans (congrArg _ (test_eq ..))))
  have ideal {rel : ℝ≥0∞ → ℝ≥0∞ → Prop} (le) (refl : ∀ {a b}, a = b → rel a b) := means P wider picker (value := fun i d keys choice _ f => PrCoins f (choice.simulated (S i d) keys) (some '' choice.test))
    (value' := fun i d keys choice _ f => PrCoins f (choice.simulated ((P i d).setter (S i d)) keys) (some '' choice.test)) le
    fun i d m c tr f => refl ((congrArg (prob · _) ((P i d).simulated_eq _ (wider i) c ..)).trans ((prob_map ..).trans (congrArg _ (test_eq ..))))
  obtain ⟨a, b⟩ := hides _ _ _ (downPicker P wider picker)
  exact ⟨(real (.inl rfl) le_of_eq).trans (a.trans (add_le_add (ideal (.inr rfl) ge_of_eq) le_rfl)), (ideal (.inl rfl) le_of_eq).trans (b.trans (add_le_add (real (.inr rfl) ge_of_eq) le_rfl))⟩
variable {C : Preprocessing.Claims}
section
variable (X : Preprocessing.HashedScheme 256 C) (N most turns : C.PublicParameters → ℕ) (E S₀) (S : ∀ pp digests, (X.linking pp digests).Setter (C.Shown pp))
/-- The scheme in the seven steps hides, by these simulators with a count. -/
def Sets (ζ : ℕ → ℝ≥0∞) : Prop := (hashed X N most turns E S₀).HidesBySetting (fun pp d => (core (fun _ => ()) (fun _ => N pp) (fun _ => most pp) (turns pp)).setter (S pp d).toSetter) (fun pp d => (linkedOne (X.linking pp d) (N pp) (most pp) (turns pp)).setter (S pp d).linked) ζ
variable {X N most turns E S₀ S}
theorem hashed_sets (told : ∀ spec par, let pp := X.derive spec par; N pp = X.requests par ∧ most pp = X.links par ∧ turns pp = X.turns par) {ζ} (hides : X.HidesBySetting S ζ) : Sets X N most turns E S₀ S ζ := by
  refine ⟨pickedSets (F := X.onInputs) (fun i _ => core (fun _ => ()) (fun _ => N (X.at' i)) (fun _ => most (X.at' i)) (turns (X.at' i))) (fun i served x k => ?_) hides.1,
    pickedSets (F := X.onInputs.linked (X.linking <| X.at' ·)) (fun i d => linkedOne (X.linking _ d) (N (X.at' i)) (most (X.at' i)) (turns (X.at' i))) (fun i served x k => ?_) hides.2⟩
  · simpa only [Preprocessing.upTo, upTo, decide_true, List.filter_true, (told i.1 i.2).1] using k.2
  · obtain ⟨u, v, w⟩ := told i.1 i.2
    exact ⟨w ▸ k.1, by have k := k.2; simp only [renewing, decide_true, List.filter_true, u, v] at k; exact k⟩
end
variable (X : Preprocessing.HashedByKey 256 C) (turns : C.PublicParameters → ℕ) (E S₀) (S : ∀ pp digests, (X.linking pp digests).Setter (C.Shown pp))
/-- The same with links by key. -/
def SetsByKey (ζ : ℕ → ℝ≥0∞) : Prop := (hashedByKey X turns E S₀).HidesBySetting (fun pp d => (core (X.group pp) (X.requests pp) (X.links pp) (turns pp)).setter (S pp d).toSetter)
  (fun pp d => (linked (X.group pp) (X.linking pp d) (X.requests pp) (X.links pp) (turns pp)).setter ((S pp d).linked (X.group pp))) ζ
variable {X turns E S₀ S}
theorem hashedByKey_sets (told : ∀ spec par, turns (X.derive spec par) = X.turns par) {ζ} (hides : X.HidesBySetting S ζ) : SetsByKey X turns E S₀ S ζ :=
  ⟨pickedSets (F := X.onInputs) (fun i _ => core (X.group _) (X.requests _) (X.links _) (turns (X.at' i))) (fun i _ _ k => told i.1 i.2 ▸ k) hides.1.1,
    pickedSets (F := X.onInputs.byKey _ (X.linking <| X.at' ·)) (fun i d => linked (X.group _) (X.linking _ d) (X.requests _) (X.links _) (turns (X.at' i))) (fun i _ _ k => by rw [renewing_eq, ← told i.1 i.2]; exact k) hides.2.1⟩
end CommitAndProve.Architecture.FromKeyed
namespace KL.Arch.Picked
open KL.Final CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (Sets hashed_sets)
open Lifetime (turns)
variable [Lifetime]
/-- **Zero knowledge for one setup in the seven steps, by a simulator that reads no query.** The scheme is that of isArgument. -/
theorem OneSetup.setsInSteps (planner : Keyed.OneSetup.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.OneSetup.Sealer asks) (rules : Keyed.OneSetup.Rules) (placings) :
    Sets (scheme planner sealer rules placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp d => (named rules placings pp d).extractor) (fun pp d => (named rules placings pp d).simulator)
      (fun pp d => NamedAfter.setterIf fun takes : KL.Picked.OneSetup.Takes pp d => let rule := rules pp takes.1.toPasses; ((placings pp takes.1.toPasses).moves fun _ => pp.files.allows).linkingSetter (roomKeys d.1 rule) (KL.Picked.OneSetup.setter d.1 rule))
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 := hashed_sets (fun _ _ => ⟨rfl, rfl, rfl⟩) (hidesBySetting planner few sealer rules placings)
/-- **The same for rooms.** -/
theorem Rooms.setsInSteps (planner : Keyed.Rooms.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Rooms.Sealer asks) (rule : Keyed.Rooms.Rule) (placings) :
    Sets (scheme planner sealer rule placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp d => (named rule placings pp d).extractor) (fun pp d => (named rule placings pp d).simulator)
      (fun pp d => NamedAfter.setterIf fun takes : KL.Picked.Rooms.Takes pp d => let bytes := d.1 takes.toAreRooms; let own := rule pp takes.toPasses
        ((placings pp takes.toPasses).moves fun ρ => (pp.room ρ).allows).linkingSetter (roomKeys bytes own) (KL.Picked.Rooms.setter takes.toPasses bytes own))
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 := hashed_sets (fun _ _ => ⟨rfl, rfl, rfl⟩) (hidesBySetting planner few sealer rule placings)
/-- **The same for kits.** -/
theorem Kits.setsInSteps {copies : ℕ} (planner : Keyed.SeveralKits.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Kits.Sealer asks) (rule : Keyed.SeveralKits.Rule copies) (placings) :
    Sets (scheme planner sealer rule placings) (·.par.requests) (·.par.links) (·.par.turns) (fun pp d => (named rule placings pp d).extractor) (fun pp d => (named rule placings pp d).simulator)
      (fun pp d => NamedAfter.setterIf fun takes : KL.Picked.Kits.Takes copies pp d => setter takes.toPasses (d.1 takes.toAreKits) (rule pp takes.toPasses) (placings pp takes.toPasses))
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1 := hashed_sets (fun _ _ => ⟨rfl, rfl, rfl⟩) (hidesBySetting planner few sealer rule placings)
end KL.Arch.Picked
