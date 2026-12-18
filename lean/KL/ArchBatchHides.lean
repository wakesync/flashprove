-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchHides.lean: zero knowledge of batches with links, from that of a service whose reports are asked by slot. After KL/KeyedGRunHides. -/
import KL.ArchBatchSystem
import KL.ArchBatchLoop
import KL.KeyedGRunHides
noncomputable section
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing (Argument Linking Relation renewing)
open Keyed.Proof.Hides (Coupled Link)
open AsRun.Proof (slotTurns)
open scoped ENNReal Classical
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode}
  {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
/-- What the service tells of this batch: the marked requests are served, at their places, and the reports there are their bits, if they have any. -/
def Told {Mode : Type} (tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)) (mode : Mode) (batch : BatchOf Asked) : Prop :=
  ∃ reports, tells ⟨mode, batch.map (Prod.map Asked.client id)⟩ = PMF.pure ((batch.marked.map fun _ => true, batch.marked.map (·.2)), reports) ∧ ∀ member ∈ batch.marked, ∀ bits ∈ member.1.bits, reports[member.2]? = some bits
/-- **At this oracle the service T takes the provider's steps**, and answers an ask with the cut of the provider's part. -/
structure Mirrors {A B : Type} (P : Provider Mode Weights Safeguard A B) (budget : LinkBudget) (w : Weights) (s : Safeguard) (T : Service (slotTurns Mode)) (hash : Hash) where
  Rel : List Served → T.State → (P.service w s).State → Prop
  start : let h := endRule.on hash; Coupled (T.start.run hash) (P.sample.run h) fun a r => let one := a.2.1.headD CodeToy.Argument.noFiles
    (P.releaseModel w r).evaluate h = (a.1, one.weights) ∧ (P.releaseSafeguard w s r).evaluate h = (one.safeguardCommitment, one.safeguardWeights) ∧ Rel [] a.2.2 (P.begin w s r)
  link : ∀ t τ σ, Rel t τ σ → budget.Allows t (none : Option Mode) → Coupled ((T.batch τ none []).run hash) (((P.service w s).link σ (t.count .link + 1)).run (endRule.on hash)) fun a b => a.1 = some (.inr b.1) ∧ Rel (t ++ [.link]) a.2.2 b.2
  batch : ∀ t τ σ m l, Rel t τ σ → budget.Allows t (some m) → Coupled ((T.batch τ (some m) l).run hash) (((P.service w s).batch σ m l).run (endRule.on hash)) fun a b =>
    (a.1 = some (.inl b.1) ∧ a.2.1 = fun i => some (b.2.1 i)) ∧ Rel (t ++ [.batch]) a.2.2 b.2.2
  part : ∀ t σ i j, batchAt t i = some j → ∃ all, ((P.service w s).part σ j ()).run (endRule.on hash) = .pure (all, σ) ∧ ∀ τ a, Rel t τ σ → ∃ τ', (T.part τ i a).run hash = .pure (all.map (slotPart a), τ') ∧ Rel t τ' σ
namespace Proof.Hides
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Simulator idealLoop realLoop Batching)
open Keyed.Proof.Hides (honestAt realLoop_run repeating repeating_experiment idealLoop_keeps run_ruled run_pure)
open Loop

/-! ## Lists -/

abbrev Part : Type := Option (ProofFiles × List Bytes × List ℕ)
def asksOf (marked : List (Asked × ℕ)) : List (Option ℕ) := (marked.filter (·.1.bits.isSome)).map (some ·.2)
/-- The answers, laid out by marked request. -/
def fill : List (Asked × ℕ) → List Part → List (List Bytes)
  | [], _ => []
  | member :: rest, ps => if member.1.bits.isSome then (ps.headD none).elim [] (·.2.1) :: fill rest ps.tail else [] :: fill rest ps
theorem fill_length : ∀ (l : List (Asked × ℕ)) ps, (fill l ps).length = l.length
  | [], _ => rfl
  | _ :: l, _ => by unfold fill; split <;> simp [fill_length l]
theorem fill_cut (all : Part) : ∀ l : List (Asked × ℕ), fill l ((asksOf l).map fun a => all.map (slotPart a)) = l.map fun m => if m.1.bits.isSome then all.elim [] (cutTo (some m.2) ·.2.1) else []
  | [] => rfl
  | m :: l => by
    have ih := fill_cut all l
    by_cases b : m.1.bits.isSome
    · simp only [fill, asksOf, List.filter_cons, b, if_true, List.map_cons, List.tail_cons, List.headD_cons] at ih ⊢; rw [ih]; cases all <;> rfl
    · simp only [fill, asksOf, List.filter_cons, b, if_false, List.map_cons, Bool.false_eq_true] at ih ⊢; rw [ih]
theorem asks_short (batch : BatchOf Asked) : (asksOf batch.marked).length ≤ batch.length := by
  simp only [asksOf, BatchOf.marked, List.length_map]
  exact (List.length_filter_le ..).trans ((List.length_map _).trans_le ((List.length_filter_le ..).trans List.length_zipIdx.le))
theorem marked_at {batch : BatchOf Asked} {m} (mem : m ∈ batch.marked) : batch[m.2]? = some (m.1, true) := by
  obtain ⟨⟨⟨a, b⟩, i⟩, y, rfl⟩ := List.mem_map.1 mem
  obtain ⟨u, rfl⟩ := List.mem_filter.1 y
  exact List.mem_zipIdx_iff_getElem?.1 u
theorem request_at {batch : BatchOf Asked} {m} (mem : m ∈ batch.marked) : batch.requests[m.2]? = some m.1 := by rw [BatchOf.requests, List.getElem?_map, marked_at mem]; rfl
theorem members_eq (batch : BatchOf Asked) : (batch.map (Prod.map Asked.client id)).map (·.1) = batch.requests.map Asked.client := by simp [BatchOf.requests]
theorem marked_eq (batch : BatchOf Asked) : (batch.map (Prod.map Asked.client id)).zipIdx.filter (·.1.2) = batch.marked.map fun m => ((m.1.client, true), m.2) := by
  simp only [BatchOf.marked, List.zipIdx_map, List.filter_map, Function.comp_def, List.map_map, Prod.map_fst, Prod.map_snd, id]
  exact List.map_congr_left fun ⟨⟨_, _⟩, _⟩ m => by cases (List.mem_filter.1 m).2; rfl
theorem corrupted_eq {M : Type} (mode : M) (batch : BatchOf Asked) : VerifiableInference.Batch.corrupted ⟨mode, batch.map (Prod.map Asked.client id)⟩ = batch.marked.map (·.1.client) := by
  have := congrArg (List.map (·.1.1)) (marked_eq batch)
  rw [← List.zipIdx_map_fst 0 (batch.map _), Batch.corrupted, List.filter_map, List.map_map]
  exact this.trans (List.map_map ..)
/-- The asks of a simulated turn are the openings one by one. -/
theorem parts_openEach {I : Type} {P F : Type} {W : World PMF ⟨I, P, F, Option (ℕ × Option Bytes), Option ℕ, ProofFiles × List Bytes × List ℕ⟩} {St : Type} (f : St → W.State) {opens number} :
    ∀ (l : List (Asked × ℕ)), (∀ m ∈ l, m.1.bits.isSome → ∀ s, W.part (f s) number (some m.2) = (opens s m.2 m.1.bits.toList).map fun y : Part × St => (y.1, f y.2)) → ∀ s,
      Coupled (Loop.parts W number (asksOf l) (f s)) (openEach opens l s) fun a b => a.1.length = (asksOf l).length ∧ b.1 = fill l a.1 ∧ a.2 = f b.2
  | [], _, s => fun _ G H same => (PMF.pure_bind ..).trans ((same _ _ ⟨rfl, rfl, rfl⟩).trans (PMF.pure_bind ..).symm)
  | m :: l, k, s => fun _ G H same => by
    have ih := parts_openEach f l fun x y => k x (.tail _ y)
    by_cases b : m.1.bits.isSome
    · have e : asksOf (m :: l) = some m.2 :: asksOf l := by simp [asksOf, b]
      simp only [e, Loop.parts, openEach, b, if_true, k m (.head _) b, PMF.bind_bind, PMF.bind_map, Function.comp_def] at same ⊢
      refine congrArg _ (funext fun one => ih one.2 _ _ _ ?_)
      rintro ⟨ps, _⟩ ⟨_, s'⟩ ⟨long, a, b'⟩; dsimp only at a b'; subst a b'
      exact same _ _ ⟨congrArg (· + 1) long, by simp [fill, b], rfl⟩
    · have e : asksOf (m :: l) = asksOf l := by simp [asksOf, b]
      simp only [e, openEach, b, if_false, PMF.pure_bind, PMF.bind_map, Function.comp_def, Bool.false_eq_true] at same ⊢
      refine ih s _ _ _ ?_
      rintro ⟨ps, _⟩ ⟨_, s'⟩ ⟨long, a, b'⟩; dsimp only at a b'; subst a b'
      exact same _ _ ⟨long, by simp [fill, b], rfl⟩
/-- The asks of an honest turn are cuts of one part. -/
theorem parts_cut {I : Type} {P F : Type} {W : World PMF ⟨I, P, F, Option (ℕ × Option Bytes), Option ℕ, ProofFiles × List Bytes × List ℕ⟩} {Rel : W.State → Prop} {number} {all : Part}
    (k : ∀ τ a, Rel τ → ∃ τ', W.part τ number a = .pure (all.map (slotPart a), τ') ∧ Rel τ') : ∀ (l : List (Option ℕ)) τ, Rel τ → ∃ τ', Loop.parts W number l τ = .pure (l.map fun a => all.map (slotPart a), τ') ∧ Rel τ'
  | [], τ, r => ⟨τ, rfl, r⟩
  | a :: l, τ, r => by
    obtain ⟨τ₁, e, r⟩ := k τ a r; obtain ⟨τ₂, e', r⟩ := parts_cut k l τ₁ r
    exact ⟨τ₂, by simp only [Loop.parts, e, PMF.pure_bind, e', PMF.pure_map, List.map_cons], r⟩

/-! ## The two loops -/

abbrev Sessions (Key : Type) : Type := List ((Key × Option (BatchOf Asked)) × (Link ⊕ Option Link × (Shared × List Own)))
def last (sessions : Sessions Key) : Option Link := (sessions.filterMap (·.2.getLeft?)).getLast?
def kinds (sessions : Sessions Key) : List Served := sessions.map fun one => if one.1.2.isSome then .batch else .link
/-- The parts of the marked clients, read off what is shown. -/
def owns (marked : List (Asked × ℕ)) (packages : List (ClientRequest × Option (ℕ × Option Bytes))) (ps : List Part) : List Own :=
  (fill marked ps).zipIdx.map fun one => (((packages[one.2]?.bind (·.2)).bind (·.2)).getD [], one.1)
theorem owns_real (batch : BatchOf Asked) (package : ℕ → ℕ × Option Bytes) (all : Part) :
    owns batch.marked (batch.marked.map fun m => (m.1.client, some (package m.2))) ((asksOf batch.marked).map fun a => all.map (slotPart a)) = batch.marked.map (ownAt batch.requests package all ·.2) := by
  rw [owns, fill_cut]
  refine List.ext_getElem (by simp) fun i a b => ?_
  have lt : i < batch.marked.length := by simpa using b
  simp [ownAt, lt, request_at (List.getElem_mem lt)]
theorem owns_ideal (marked : List (Asked × ℕ)) (package : ℕ → Option (ℕ × Option Bytes)) (ps : List Part) :
    owns marked ((marked.map (·.1.client)).zipIdx.map fun m => (m.1, package m.2)) ps = (fill marked ps).zipIdx.map fun one => (((package one.2).bind (·.2)).getD [], one.1) :=
  List.map_congr_left fun one m => by
    have lt : one.2 < marked.length := by simpa [fill_length] using List.snd_lt_of_mem_zipIdx m
    simp [lt]
variable (modes part key) in
def reads : Reads (slotTurns Mode) (Key × Option (BatchOf Asked)) (Link ⊕ Option Link × (Shared × List Own)) where
  batch x := x.2.elim ⟨none, []⟩ fun batch => ⟨some (key x.1), batch.map (Prod.map Asked.client id)⟩
  asks x := x.2.elim [] (asksOf ·.marked)
  proof sessions x shown ps := x.2.elim (.inl (linkOf modes part ((shown.2.1.bind (·.getRight?)).getD []))) fun batch =>
    .inr (last sessions, sharedOf ((shown.2.1.bind (·.getLeft?)).elim CodeToy.Argument.noFiles (·.1)), owns batch.marked shown.2.2 ps)
theorem allows {Pf} {budget : LinkBudget} {turns} {sessions : List ((Key × Option (BatchOf Asked)) × Pf)} {x : Key × Option (BatchOf Asked)} (within : renewing budget.links budget.batches turns (sessions.map (·.1)) x) :
    budget.Allows (sessions.map fun one => if one.1.2.isSome then .batch else .link) (x.2.map fun _ => key x.1) := by
  obtain ⟨name, _ | request⟩ := x
  · refine lt_of_eq_of_lt ?_ within.2
    rw [List.count_eq_countP, List.countP_map, List.countP_map]
    exact List.countP_congr fun one _ => by cases h : one.1.2 <;> simp [h]
  · refine lt_of_le_of_lt (List.count_le_length.trans (le_of_eq ?_)) within.2
    rw [← List.map_reverse, ← List.map_reverse, List.takeWhile_map, List.takeWhile_map, List.length_map, List.length_map]
    congr 2; funext one; cases h : one.1.2 <;> simp [h]
theorem batchAt_last (sessions : Sessions Key) : batchAt (kinds sessions ++ [.batch]) sessions.length = some ((kinds sessions).count .batch) := by
  have : sessions.length = (kinds sessions).length := (List.length_map ..).symm
  simp [batchAt, this]
theorem kinds_link (sessions : Sessions Key) (name π) : kinds (sessions ++ [((name, none), π)]) = kinds sessions ++ [.link] := List.map_append
theorem kinds_batch (sessions : Sessions Key) (name request π) : kinds (sessions ++ [((name, some request), π)]) = kinds sessions ++ [.batch] := List.map_append
theorem last_link (sessions : Sessions Key) (x link) : last (sessions ++ [(x, .inl link)]) = some link := by simp [last]
theorem last_batch (sessions : Sessions Key) (x π) : last (sessions ++ [(x, .inr π)]) = last sessions := by simp [last]
variable (modes part Fits provider key) in
abbrev linked := ((directBatches modes part Fits provider key).linking (directLinks modes part Fits provider key)).argument
variable (modes part Fits provider key) in
abbrev keys : (linked modes part Fits provider key).Keys := Argument.Keys.withCommitKeys (A := (directBatches modes part Fits provider key).argument) (((), ()), fun name => (key name, key name))
variable {budget : LinkBudget} {turns : ℕ} {w : Weights} {s : Safeguard} {T : Service (slotTurns Mode)} {hash : Hash}
def Real (X : Mirrors provider budget w s T hash) (now : Sessions Key) (τ : T.State) (σ : Option Link × provider.State) : Prop :=
  ∃ st coins, X.Rel (kinds now) τ st ∧ σ = (last now, ⟨w, s, coins, st, (kinds now).count .batch, (kinds now).count .link⟩)
/-- One honest turn. -/
theorem real_turn (X : Mirrors provider budget w s T hash) (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (τ σ) (rel : Real X now τ σ) (allowed : budget.Allows (kinds now) (x.2.map fun _ => key x.1)) :
    let D := reads modes part key
    Coupled (Loop.turn D (T.world.at hash) now.length x τ) ((honestAt (keys modes part Fits provider key) hash).prove σ x ())
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof now x a.1.1 a.1.2) ∧ Real X (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  intro D γ f g same
  obtain ⟨st, coins, rel, rfl⟩ := rel
  obtain ⟨name, _ | batch⟩ := x
  · simp only [D, Loop.turn, Loop.parts, reads, World.at, Service.world, honestAt, Linking.argument, Batching.linking, directLinks, Keyed.linking, CommitAndProve.run_bind,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, Option.elim_none, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, CommitAndProve.OracleAlgorithm.run, List.map_nil]
    erw [run_ruled, Ride.run_bind, PMF.bind_bind]
    refine X.link _ _ _ rel allowed _ _ _ ?_
    rintro ⟨_, package, τ'⟩ b ⟨rfl, rel⟩
    refine Eq.trans ?_ (PMF.pure_bind ..).symm
    exact same _ _ ⟨⟨rfl, rfl⟩, b.2, coins, by rw [kinds_link]; exact rel, by simp [kinds_link]; exact congrArg (·, _) (last_link ..).symm⟩
  · simp only [D, Loop.turn, reads, World.at, Service.world, honestAt, Linking.argument, Batching.argument, directBatches, CommitAndProve.run_bind, run_ruled,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, Option.elim_some, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, CommitAndProve.OracleAlgorithm.run, members_eq, marked_eq]
    simp only [List.map_map (l := batch.marked), Function.comp_def]
    refine X.batch _ _ _ (key name) _ rel allowed _ _ _ ?_
    rintro ⟨_, _, τ'⟩ ⟨file, package, st'⟩ ⟨⟨rfl, rfl⟩, rel⟩
    obtain ⟨all, e, k⟩ := X.part _ st' _ _ (batchAt_last now)
    obtain ⟨τ₂, e', rel⟩ := parts_cut (W := T.world.at hash) (Rel := fun τ : T.State => X.Rel (kinds now ++ [Served.batch]) τ st') (number := now.length) (all := all) (fun τ a r => k τ a r) (asksOf batch.marked) τ' rel
    refine Eq.trans (congrArg (PMF.bind · _) e') (Eq.trans ?_ (congrArg (PMF.bind · _) e).symm)
    refine (PMF.pure_bind ..).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    exact same _ _ ⟨⟨List.length_map _, congrArg (fun l => Sum.inr (_, _, l)) (owns_real ..).symm⟩, st', coins, by rw [kinds_batch]; exact rel, by simp [kinds_batch]; exact congrArg (·, _) (last_batch ..).symm⟩
variable {inner : BySlot Mode} {tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)}
/-- One simulated turn. -/
theorem ideal_turn (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (state : inner.State) (later) (log : QueryLog) (count : later.length = now.length) (told : ∀ batch ∈ x.2, Told tells (key x.1) batch) :
    let D := reads modes part key
    Coupled (Loop.turn D (repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)) now.length x ((state, later), log))
      ((directSimulator modes part Fits provider key inner turns).linked.prove (last now, state, log, now.length) x (x.2.map fun _ => ()))
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof now x a.1.1 a.1.2) ∧ let next := now ++ ([(x, b.1)] : Sessions Key)
        a.2.1.2.length = next.length ∧ b.2 = (last next, a.2.1.1, a.2.2, next.length) := by
  intro D γ f g same
  obtain ⟨name, _ | batch⟩ := x
  · simp only [D, Loop.turn, Loop.parts, reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, slotLeak, leakWithLinks, PMF.pure_map, Linking.Simulator.linked, directSimulator,
      bind, pure, Option.elim_none, Option.map_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun made => same _ _ ⟨⟨rfl, rfl⟩, by simp [count], ?_⟩)
    simp; exact congrArg (·, _) (last_link ..).symm
  · obtain ⟨reports, tell, own⟩ := told batch rfl
    let W := repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)
    have asks := parts_openEach (W := W) (fun σ => ((σ, later ++ [fun ask => some (cutTo ask reports)]), log)) (opens := fun state place bits => inner.part state now.length (some place) (some bits)) (number := now.length) batch.marked fun m mem b σ => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 b
      simp only [W, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, ← count, List.getElem?_concat_length, cutTo, Option.elim_some, own m mem bits e, e, bind, pure]
      exact PMF.map_comp ..
    dsimp only at tell
    have step : W.batch ((state, later), log) ⟨some (key name), batch.map (Prod.map Asked.client id)⟩ = (inner.batch state (some (key name)) (batch.marked.map (·.1.client)) (some (batch.marked.map fun _ => true, batch.marked.map (·.2)))).map fun made =>
        ((some (key name), made.1, (batch.marked.map (·.1.client)).zipIdx.map fun m => (m.1, made.2.1 m.2)), ((made.2.2, later ++ [fun ask => some (cutTo ask reports)]), log)) := by
      simp only [W, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, slotLeak, leakWithLinks, tell, PMF.pure_map, bind, pure, PMF.pure_bind, Prod.map, corrupted_eq, Option.map_some, PMF.map_bind]
      rfl
    refine Eq.trans (b := (W.batch ((state, later), log) ⟨some (key name), batch.map (Prod.map Asked.client id)⟩).bind fun made => (Loop.parts W now.length (asksOf batch.marked) made.2).bind fun ps => f ((made.1, ps.1), ps.2))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))) ?_
    simp only [step, Linking.Simulator.linked, directSimulator, Option.map_some, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun made => ?_))
    refine asks made.2.2 _ _ _ ?_
    rintro ⟨ps, _⟩ ⟨_, σ⟩ ⟨long, a, b'⟩; dsimp only at a b'; subst a b'
    refine same _ _ ⟨⟨long, congrArg (fun l => Sum.inr (_, _, l)) (owns_ideal ..).symm⟩, by simp [count], ?_⟩
    simp; exact congrArg (·, _) (last_batch ..).symm
variable (modes part Fits provider key) in
def opening (commitment : Commitment) (files : List ProofFiles) : (linked modes part Fits provider key).Keys × (linked modes part Fits provider key).Published :=
  let one := files.headD CodeToy.Argument.noFiles
  (keys modes part Fits provider key, cut (headLength modes.model) (commitment, one.weights), cut (headLength part) (one.safeguardCommitment, one.safeguardWeights))
variable (V : (linked modes part Fits provider key).Watcher) (Z : (linked modes part Fits provider key).Environment)
def rebuilt (u : ServiceView (slotTurns Mode)) : (linked modes part Fits provider key).View :=
  let start := opening modes part Fits provider key u.commitment u.published
  replay (reads modes part key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView (slotTurns Mode)) : Option (VerifiableInference.Batch (Option Mode)) := (Z (rebuilt V Z u)).map (reads modes part key).batch
def watching (commitment : Commitment) (files : List ProofFiles) : Adversary (slotTurns Mode) :=
  let start := opening modes part Fits provider key commitment files
  adversary (reads modes part key) Z (V start) ⟨start, [], [], []⟩
theorem real_start : (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) w s V Z).run hash = (provider.sample.run (endRule.on hash)).bind fun r =>
    let start := (keys modes part Fits provider key, cut (headLength modes.model) ((provider.releaseModel w r).evaluate (endRule.on hash)), cut (headLength part) ((provider.releaseSafeguard w s r).evaluate (endRule.on hash)))
    (idealLoop (linked modes part Fits provider key) (honestAt (keys modes part Fits provider key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (none, ⟨w, s, r, provider.begin w s r, 0, 0⟩)).map some := by
  simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, Linking.argument, Batching.argument, direct, Keyed.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, through_run_bind, through_run_step, run_pure, PMF.bind_bind, realLoop_run, Option.map_some]
  rfl
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked modes part Fits provider key)
    (directSimulator modes part Fits provider key inner turns).linked w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (idealLoop_keeps (directSimulator modes part Fits provider key inner turns).linked _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, turn⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request <;> rcases t with _ | t <;> obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    on_goal 4 => obtain ⟨_, -, inward⟩ := (PMF.mem_support_bind_iff ..).1 inward
    all_goals obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward; rfl
variable (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked modes part Fits provider key) (renewing budget.links budget.batches turns) w s Z)
include fair
theorem fewer (v x) (chosen : Z v = some x) : v.sessions.length < turns := by simpa using (fair v x chosen).2.2.1
theorem real_eq (X : Mirrors provider budget w s T hash) : (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) w s V Z).run hash =
    ((T.world.experiment (scheduler V Z) (watching V Z) turns).run hash).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment files τ σ rel => loop_eq (A := linked modes part Fits provider key) (reads modes part key) Z (T.world.at hash) (honestAt (keys modes part Fits provider key) hash) (fun _ => ())
    (Real X) (fewer Z fair) (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => real_turn X v.sessions x τ σ rel (allows (fair v x chosen).2.2))
    (rebuilt V Z) (V (opening modes part Fits provider key commitment files)) ⟨opening modes part Fits provider key commitment files, [], [], []⟩ { commitment, published := files } turns τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans (X.start _ _ _ fun a r ⟨e, e', rel⟩ => ?_))
  rw [e, e']
  exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop a.1 a.2.1 a.2.2 _ ⟨_, r, rel, rfl⟩))
theorem ideal_eq (told : ∀ name batch, R.holds name w s batch → R.takes name batch → Told tells (key name) batch) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked modes part Fits provider key) (directSimulator modes part Fits provider key inner turns).linked w s V Z =
      ((repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)).experiment (scheduler V Z) (watching V Z) turns).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment files state => loop_eq (A := linked modes part Fits provider key) (reads modes part key) Z (repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns))
    (directSimulator modes part Fits provider key inner turns).linked (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (last now, u.1.1, u.2, now.length)) (fewer Z fair)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨count, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, Linking.Simulator.linked, directSimulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, count, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨count, rfl⟩
      exact ideal_turn v.sessions x u later log count fun batch mem => told x.1 batch ((fair v x chosen).1 batch mem) ((fair v x chosen).2.1 batch mem))
    (rebuilt V Z) (V (opening modes part Fits provider key commitment files)) ⟨opening modes part Fits provider key commitment files, [], [], []⟩ { commitment, published := files } turns ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
theorem near (X : ∀ hash, Mirrors provider budget w s T hash) {admits : Mode → List ClientRequest → Prop} {slots most t : ℕ}
    (asked : ∀ name batch, R.holds name w s batch → R.takes name batch → (admits (key name) (batch.requests.map Asked.client) ∧ batch.length ≤ slots) ∧ Told tells (key name) batch)
    {error} (few : turns * slots ≤ most) (le : t ≤ most) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk T (slotLeak (leakWithLinks tells)) (Limits.withLinks ⟨admits, turns, most, most⟩) error) :
    CommitAndProve.SD (fun E => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) w s V Z) fun _ => E)
      (fun E => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked modes part Fits provider key) (directSimulator modes part Fits provider key inner turns).linked w s V Z) E) ≤ error := by
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (rebuilt V Z u)).map (reads modes part key).batch = some batch from mem)
      · rfl
      · exact (congrArg _ (members_eq request)).mpr (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := slots) _ Z (fun v x chosen => ⟨fewer Z fair v x chosen, by
      obtain ⟨name, _ | request⟩ := x; · exact Nat.zero_le _
      exact (asks_short request).trans (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) le (few.trans (Nat.le_add_right ..)), le_rfl⟩
  refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (rebuilt V Z u)) ⁻¹' E)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) w s V Z) (fun _ => E) =
      Prob (T.world.experiment (scheduler V Z) (watching V Z) turns) ((fun u => some (rebuilt V Z u)) ⁻¹' E) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · E) (real_eq V Z fair (X hash))).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair fun n b x y => (asked n b x y).2, repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof.Hides
open _root_.KL.Keyed.InBatches.Proof.Hides in
/-- **Zero knowledge with links**, for any relation under which what is asked is admitted and told so, from any service that mirrors the provider. -/
theorem directHides {budget : LinkBudget} {turns slots most} {T : Weights → Safeguard → Service (slotTurns Mode)} (mirrors : ∀ w s hash, Mirrors provider budget w s (T w s) hash)
    {admits : Weights → Safeguard → Mode → List ClientRequest → Prop} (few : turns * slots ≤ most) {inner : BySlot Mode} {tells : Weights → Safeguard → VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s (key name) (batch.requests.map Asked.client) ∧ batch.length ≤ slots) ∧ Told (tells w s) (key name) batch)
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (T w s) (slotLeak (leakWithLinks (tells w s))) (Limits.withLinks ⟨admits w s, turns, most, most⟩) error) :
    CommitAndProve.Preprocessing.ZeroKnowledge R.withLinks ((directBatches modes part Fits provider key).linking (directLinks modes part Fits provider key)).argument
      (renewing budget.links budget.batches turns) (directSimulator modes part Fits provider key inner turns).linked fun queries => if queries ≤ most then error else 1 := by
  intro w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair (mirrors w s) (asked w s) few le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge

/-! ## Two mirrors -/

/-- The provider's own service, with reports by slot. -/
abbrev bySlot {A B : Type} (P : Provider Mode Weights Safeguard A B) (budget : LinkBudget) (w : Weights) (s : Safeguard) : Service (slotTurns Mode) := (((P.service w s).within budget).asking () slotPart).underRule endRule
def Mirrors.plain (starts : Starts provider) (still : ∀ w s, (provider.service w s).Still) (budget w s hash) : Mirrors provider budget w s (bySlot provider budget w s) hash where
  Rel t τ σ := τ = (t, σ)
  start := fun γ f g same => by
    simp only [Service.underRule, Service.asking, LinkingService.within, run_underRule, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine Loop.coupled_of_map (starts w s (endRule.on hash)) _ _ _ fun a r e => ?_
    simp only [Prod.mk.injEq] at e
    exact same _ _ ⟨e.1.symm, e.2.1.symm, congrArg (_, ·) e.2.2⟩
  link := by
    rintro t _ σ rfl allowed γ f g same
    simp only [Service.underRule, Service.asking, LinkingService.within, run_underRule, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, if_pos allowed]
    exact congrArg _ (funext fun _ => same _ _ ⟨rfl, rfl⟩)
  batch := by
    rintro t _ σ m l rfl allowed γ f g same
    simp only [Service.underRule, Service.asking, LinkingService.within, run_underRule, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, if_pos allowed]
    exact congrArg _ (funext fun _ => same _ _ ⟨⟨rfl, rfl⟩, rfl⟩)
  part t σ i j at' := by
    obtain ⟨all, e⟩ := still w s σ j ()
    refine ⟨all, by rw [e]; rfl, ?_⟩
    rintro _ a rfl
    exact ⟨_, by simp only [Service.underRule, Service.asking, LinkingService.within, run_underRule, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, at', Option.elim_some, e, PMF.pure_bind], rfl⟩
section
open AsRun AsRun.Proof
variable {X : Type} {count : ℕ} (first : DeterministicOracleAlgorithm X) (p : Fin (count + 1) → X → Provider Mode Weights Safeguard modes.model.Randomness part.Randomness) (keys : KeyPlan (Turn Mode Weights Safeguard))
/-- **Drawn tables, and all draws from keys**, behind a first step. -/
abbrev fromKeys : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness := .behind first fun x => (Provider.drawn (p · x)).fromKeys keys
variable {first p keys}
def Mirrors.derived (begins : ∀ i x, Begins (p i x)) (budget w s hash) : Mirrors (fromKeys first p keys) budget w s (derived first p keys budget w s) hash where
  Rel t τ σ := ∃ i x st kept N, τ = (⟨i, x, t, st⟩, kept, N) ∧ σ = ⟨x, ⟨i, st⟩, kept, seen ((w, s), ·) N⟩
  start := fun γ f g same => by
    let h := endRule.on hash
    choose release start heads using fun i x => (begins i x w s).2.2
    simp only [Service.underRule, Service.derived, drawnService, keeping, Service.asking, LinkingService.within, start, run_underRule, bind, pure, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, Derivation.derive, derive_bind, Provider.behind, Provider.fromKeys, Provider.drawn]
    refine follow_seen h count _ [] [] _ _ _ ?_
    rintro ⟨i, kept, N⟩ _ ⟨rfl, none⟩
    obtain ⟨N', e, sees, none⟩ := derive_step (t := ((w, s), ·)) (D := keys.derivation) h first kept N none
    erw [e, PMF.pure_bind, ← sees]
    refine derive_seen h _ kept N' (.inr (begins i _ w s).1) _ _ _ ?_
    rintro ⟨r, kept, N⟩ _ ⟨rfl, none'⟩
    obtain ⟨N', e, sees, -⟩ := derive_step (t := ((w, s), ·)) (D := keys.derivation) h (release i _ r) kept N (none'.trans none)
    erw [e, PMF.pure_bind]
    exact same _ _ ⟨(heads ..).1, (heads ..).2, i, _, _, kept, N', rfl, by erw [sees]; rfl⟩
  link := by
    rintro t _ _ ⟨i, y, st, kept, N, rfl, rfl⟩ allowed γ f g same
    simp only [Service.underRule, Service.derived, drawnService, keeping, Service.after, Service.asking, LinkingService.within, Provider.behind, Provider.fromKeys, Provider.drawn, LinkingService.behind, derive_bind, Derivation.derive,
      RandomizedOracleAlgorithm.run, bind, pure, Ride.run_bind, run_underRule, if_pos allowed, PMF.bind_bind, PMF.pure_bind]
    refine derive_seen _ _ kept (.call (.inl (none, [])) :: N) (.inl rfl) _ _ _ ?_
    rintro a _ ⟨rfl, -⟩
    exact same _ _ ⟨rfl, i, y, a.1.2, a.2.1, a.2.2, rfl, rfl⟩
  batch := by
    rintro t _ _ m l ⟨i, y, st, kept, N, rfl, rfl⟩ allowed γ f g same
    simp only [Service.underRule, Service.derived, drawnService, keeping, Service.after, Service.asking, LinkingService.within, Provider.behind, Provider.fromKeys, Provider.drawn, LinkingService.behind, derive_bind, Derivation.derive,
      RandomizedOracleAlgorithm.run, bind, pure, Ride.run_bind, run_underRule, if_pos allowed, PMF.bind_bind, PMF.pure_bind]
    refine derive_seen _ _ kept (.call (.inl (some m, l)) :: N) (.inl rfl) _ _ _ ?_
    rintro a _ ⟨rfl, -⟩
    exact same _ _ ⟨⟨rfl, rfl⟩, i, y, a.1.2.2, a.2.1, a.2.2, rfl, rfl⟩
  part := by
    rintro t ⟨y, ⟨i, st⟩, held⟩ n j at'
    obtain ⟨all, e⟩ := (begins i y w s).2.1 st j ()
    refine ⟨all, by simp only [Provider.behind, Provider.fromKeys, Provider.drawn, LinkingService.behind, e]; rfl, ?_⟩
    rintro _ a ⟨_, _, _, kept, N, rfl, ⟨⟩⟩
    refine ⟨(⟨i, y, t, st⟩, kept, .call (.inr (n, a)) :: N), ?_, i, y, st, kept, _, rfl, rfl⟩
    simp only [Service.underRule, Service.derived, drawnService, keeping, Service.after, Service.asking, LinkingService.within, run_underRule, at', Option.elim_some, e]; rfl
end
end KL.Keyed.InBatches
