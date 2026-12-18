-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/UnsaltedHides.lean: drawing the salts neither gives nor takes honest-verifier zero knowledge.
-/
import FaceProof.UnsaltedTable

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α Safeguard Verdict : Type} [DecidableEq Name]

/-! ## Plays do not read salts -/

def bareOracle (oracle : TreeShape × Leaves) : TreeShape × (ℕ → Bytes) := (oracle.1, fun place => (oracle.2 place).2)

def bareOracles (oracles : Oracles Name) : List (Name × TreeShape × (ℕ → Bytes)) := oracles.map fun oracle => (oracle.1, bareOracle oracle.2)

theorem content_salted (shape : TreeShape) (leaves : Leaves) (salts : ℕ → Bytes) (place : ℕ) :
    (shape.salted leaves salts place).2 = (leaves place).2 := rfl

theorem bareOracle_salted (shape : TreeShape) (leaves : Leaves) (salts : ℕ → Bytes) :
    bareOracle (shape, shape.salted leaves salts) = bareOracle (shape, leaves) :=
  rfl

theorem lookup_bare (name : Name) : ∀ oracles : Oracles Name, (bareOracles oracles).lookup name = (oracles.lookup name).map bareOracle
  | [] => rfl
  | (other, oracle) :: rest => by
    have := lookup_bare name rest
    simp only [bareOracles, List.map_cons, List.lookup_cons] at this ⊢
    cases name == other
    exacts [this, rfl]

theorem found_bare {one other : Oracles Name} (same : bareOracles one = bareOracles other) (names : List Name) (places : List ℕ) :
    ((names.filterMap (one.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2) =
      (names.filterMap (other.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2 := by
  have key (l : Oracles Name) : ((names.filterMap (l.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2) =
      (names.filterMap ((bareOracles l).lookup ·)).map fun oracle => places.map oracle.2 := by
    simp only [lookup_bare, ← List.map_filterMap, List.map_map]
    rfl
  rw [key, key, same]

def Play.Alike (one other : Play Name α) : Prop := one.moves = other.moves ∧ one.result = other.result ∧ bareOracles one.sent = bareOracles other.sent

theorem play_salted (tosses : Tosses) {given given' : Oracles Name} (same : bareOracles given = bareOracles given') :
    ∀ (strategy : Strategy Name α) salts moves {sent sent' : Oracles Name}, bareOracles sent = bareOracles sent' →
      ((strategy.salted salts).play tosses given moves sent).Alike (strategy.play tosses given' moves sent')
  | .done _, _, _, _, _, h => ⟨rfl, rfl, h⟩
  | .message _ next, _, _, _, _, h => play_salted tosses same next _ _ h
  | .oracle _ _ _ next, _, _, _, _, h => play_salted tosses same next _ _ (by
    simp only [bareOracles, List.map_append, List.map_cons, List.map_nil, bareOracle_salted] at h ⊢; rw [h])
  | .coins _ next, _, _, _, _, h | .draw _ next, _, _, _, _, h | .work _ next, _, _, _, _, h => play_salted tosses same (next _) _ _ h
  | .answer names places _ next, _, _, sent, sent', h => by
    have : bareOracles (sent.reverse ++ given) = bareOracles (sent'.reverse ++ given') := by
      simp only [bareOracles, List.map_append, List.map_reverse] at h same ⊢; rw [h, same]
    simp only [Strategy.salted, Strategy.play, found_bare this]
    exact play_salted tosses same next _ _ h

omit [DecidableEq Name] in
theorem dropped_salted : ∀ (strategy : Strategy Name (α × Bool)) salts, (strategy.salted salts).dropped = strategy.dropped
  | .done _, _ => rfl
  | .message _ next, _ | .oracle _ _ _ next, _ | .answer _ _ _ next, _ => dropped_salted next _
  | .coins _ next, _ | .draw _ next, _ => congrArg (mean _) (funext fun _ => dropped_salted (next _) _)
  | .work _ next, _ => dropped_salted (next _) _

theorem Play.Alike.leaves {one other : Play Name α} (alike : one.Alike other) : one.part = other.part ∧ one.Opens = other.Opens := by
  have key (i : ℕ) := congrArg (·[i]?) alike.2.2
  simp only [bareOracles, List.getElem?_map] at key
  constructor <;> funext ⟨oracle, place, part⟩ <;> have key := key oracle <;> simp only [Play.part, Play.Opens, alike.1] <;> revert key <;>
    rcases one.sent[oracle]? with _ | ⟨n, s, l⟩ <;> rcases other.sent[oracle]? with _ | ⟨n', s', l'⟩ <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, bareOracle, Option.some.injEq, Prod.mk.injEq, IsEmpty.forall_iff, implies_true]
  · rintro ⟨rfl, rfl, e⟩
    simp only [Option.bind_eq_bind, Option.bind_some, congrFun e place]
  · rintro ⟨rfl, rfl, -⟩
    simp

theorem Held.play_salted (held : Held Name) (salts : Salts) (tosses : Tosses) : ((held.salted salts).play tosses).Alike (held.play tosses) :=
  Compiler.play_salted tosses (by exact congrArg (fun oracle => [(held.anchor.1, oracle), (held.sealed.1, bareOracle held.sealed.2)]) (bareOracle_salted _ _ _)) _ _ _ rfl

theorem Held.offline_salted (held : Held Name) (salts : Salts) (tosses : Tosses) : (held.salted salts).offline tosses = held.offline tosses := by
  obtain ⟨moves, result, -⟩ := held.play_salted salts tosses
  unfold Held.offline
  simp only [moves, result]
  congr 1
  funext number place
  by_cases zero : number = 0 <;> simp only [zero, Held.salted, if_true, if_false, content_salted]

/-! ## Events that do not read the table -/

section
variable {Ω View Position : Type} (program : RandomizedOracleAlgorithm Ω) (trees leaves first : ℕ)

theorem event_withSalts (event : Ω → Prop) :
    eventProbability (lawOf (withSalts program trees leaves first)) {ω | event ω.1} = eventProbability (lawOf program) {ω | event ω} := by
  rw [← map_fst_withSalts program trees leaves first]
  exact (PMF.toOuterMeasure_map_apply _ _ _).symm

theorem mean_withSalts (value : Ω → ℝ≥0∞) :
    ∑' ω, lawOf (withSalts program trees leaves first) ω * value ω.1 = ∑' ω, lawOf program ω * value ω := by
  rw [← map_fst_withSalts program trees leaves first]
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [tsum_eq_single ω.1 fun other ne => by rw [if_neg ne, zero_mul], if_pos rfl]

variable {program trees leaves first} {kept : Ω → Prop} {view : Ω → View} {kept' : Ω × Salts → Prop} {view' : Ω × Salts → View}

theorem dominated_withSalts {simulated : PMF View} (k : ∀ ω, kept' ω = kept ω.1) (v : ∀ ω, view' ω = view ω.1) :
    Dominated (lawOf (withSalts program trees leaves first)) kept' view' simulated ↔ Dominated (lawOf program) kept view simulated := by
  simp only [Dominated, k, v, ← event_withSalts program trees leaves first]

theorem dominated_cut {cut : View → View} {simulated : PMF View} (k : ∀ ω, kept' ω = kept ω.1) (v : ∀ ω, view' ω = view ω.1) :
    Dominated (lawOf (withSalts program trees leaves first)) kept' (cut ∘ view') simulated ↔ Dominated (lawOf program) kept (cut ∘ view) simulated :=
  dominated_withSalts k fun ω => congrArg cut (v ω)

theorem unguessable_withSalts {part : Ω → Position → Option Bytes} {Opens : Ω → Position → Prop} {part' Opens' error}
    (k : ∀ ω, kept' ω = kept ω.1) (v : ∀ ω, view' ω = view ω.1) (p : ∀ ω, part' ω = part ω.1 ∧ Opens' ω = Opens ω.1) :
    Unguessable (lawOf (withSalts program trees leaves first)) kept' view' part' Opens' error ↔ Unguessable (lawOf program) kept view part Opens error := by
  constructor <;> rintro ⟨a, b, c⟩ <;> constructor <;>
    simp only [k, v, (p _).1, (p _).2, ← event_withSalts program trees leaves first] at a b c ⊢ <;> assumption
end

/-! ## The honest side -/

variable {T : ServiceTypes} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}
  (honest : Honest protocol Secrets Tape Report) (trees leaves : ℕ)

theorem getElem?_held (mode secrets string coins) (ω : T.Randomness × Salts) (i : ℕ) :
    ((honest.ofUnsalted trees leaves).held mode secrets string coins ω)[i]? =
      ((honest.held mode secrets string coins ω.1)[i]?).map (·.salted fun index => ω.2 (4 * i + index.1, index.2)) := by
  refine (congrArg (·[i]?) (held_ofUnsalted honest trees leaves mode secrets string coins ω.1 ω.2)).trans ?_
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, zero_add]
  rfl

/-- What salts do not change is the same on both lists. -/
theorem map_held {β : Type} (mode secrets string coins) (ω : T.Randomness × Salts) (f : Held (protocol mode).Name × ℕ → β)
    (same : ∀ held salts i, f (held.salted salts, i) = f (held, i)) :
    ((honest.ofUnsalted trees leaves).held mode secrets string coins ω).zipIdx.map f = (honest.held mode secrets string coins ω.1).zipIdx.map f := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_zipIdx]
  erw [getElem?_held]
  simp only [Option.map_map, Function.comp_def, same]

theorem map_held' {β : Type} (mode secrets string coins) (ω : T.Randomness × Salts) (f : Held (protocol mode).Name → β)
    (same : ∀ held salts, f (held.salted salts) = f held) :
    ((honest.ofUnsalted trees leaves).held mode secrets string coins ω).map f = (honest.held mode secrets string coins ω.1).map f := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map]
  erw [getElem?_held]
  simp only [Option.map_map, Function.comp_def, same]

theorem offline_ofUnsalted (mode secrets string coins) (ω : T.Randomness × Salts) :
    (honest.ofUnsalted trees leaves).offline mode secrets string coins ω = honest.offline mode secrets string coins ω.1 :=
  map_held honest trees leaves mode secrets string coins ω _ fun held salts _ => held.offline_salted salts _

theorem kept_ofUnsalted (mode secrets string coins) (ω : T.Randomness × Salts) :
    (honest.ofUnsalted trees leaves).KeptOffline mode secrets string coins ω = honest.KeptOffline mode secrets string coins ω.1 := by
  have := congrArg (∀ bit ∈ ·, bit = true) (map_held honest trees leaves mode secrets string coins ω
    (fun entry => (entry.1.play (coins entry.2).tosses).result.2) fun held salts _ => congrArg (·.2) (held.play_salted salts _).2.1)
  simp only [List.forall_mem_map] at this
  exact this

theorem leaves_ofUnsalted (mode secrets string coins) (ω : T.Randomness × Salts) :
    let play (i : ℕ) := ((honest.held mode secrets string coins ω.1)[i]?).map (Held.play · (coins i).tosses)
    let play' (i : ℕ) := (((honest.ofUnsalted trees leaves).held mode secrets string coins ω)[i]?).map (Held.play · (coins i).tosses)
    (fun ((i, position) : ℕ × ℕ × ℕ × ℕ) => (play' i).bind (Play.part · position)) = (fun (i, position) => (play i).bind (Play.part · position)) ∧
    (fun ((i, position) : ℕ × ℕ × ℕ × ℕ) => ∃ one ∈ play' i, Play.Opens one position) = fun (i, position) => ∃ one ∈ play i, Play.Opens one position := by
  constructor <;> funext ⟨i, position⟩ <;> dsimp only <;> erw [getElem?_held] <;> cases (honest.held mode secrets string coins ω.1)[i]? <;>
    simp [(Held.play_salted _ _ _).leaves]

/-- What is fixed before a batch, with a table of salts. -/
abbrev Before.salted (before : Before T Secrets) (salts : Salts) :
    Before { T with Randomness := T.Randomness × Salts } Secrets :=
  { before with randomness := (before.randomness, salts) }

variable (before : Before T Secrets) (salts : Salts) (tape : Tape before.batch.mode × Salts)

theorem attempts_ofUnsalted : (honest.ofUnsalted trees leaves).attempts (before.salted salts) tape = (honest.attempts before tape.1).salted tape.2 := by
  unfold Honest.attempts
  rw [offline_ofUnsalted]
  rfl

theorem attempt_ofUnsalted : (honest.ofUnsalted trees leaves).attempt (before.salted salts) tape =
    ((honest.attempt before tape.1).1, (honest.attempt before tape.1).2.salted (tape.2 ⟨2, ·⟩)) :=
  congrFun (attempts_ofUnsalted honest trees leaves before salts tape) false

theorem copies_ofUnsalted : bareOracles ((honest.ofUnsalted trees leaves).copies (before.salted salts) tape) = bareOracles (honest.copies before tape.1) := by
  simp only [Honest.copies, bareOracles, List.map_map]
  exact map_held' honest trees leaves _ _ _ _ _ _ fun _ _ => rfl

theorem play_ofUnsalted (tosses) :
    ((honest.ofUnsalted trees leaves).play (before.salted salts) tape tosses).Alike (honest.play before tape.1 tosses) := by
  unfold Honest.play
  rw [attempt_ofUnsalted]
  exact play_salted tosses (copies_ofUnsalted honest trees leaves before salts tape) _ _ _ rfl

theorem view_ofUnsalted (tosses) : (honest.ofUnsalted trees leaves).view (before.salted salts) tape tosses = honest.view before tape.1 tosses := by
  obtain ⟨moves, result, -⟩ := play_ofUnsalted honest trees leaves before salts tape tosses
  unfold Honest.view
  simp only [moves, result, attempt_ofUnsalted]
  rfl

theorem masks_ofUnsalted (outcome) :
    (honest.ofUnsalted trees leaves).MasksFollow (before.salted salts) tape outcome ↔ honest.MasksFollow before tape.1 outcome := by
  unfold Honest.MasksFollow
  rw [Option.isSome_map]
  rfl

theorem runs_ofUnsalted (admits) : (honest.ofUnsalted trees leaves).Runs (before.salted salts) admits ↔
    honest.Runs before admits ∧ salts ∈ (saltLaw trees leaves 32).support := by
  unfold Honest.Runs
  rw [kept_ofUnsalted]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, (mem_withSalts.1 c).1, d⟩, (mem_withSalts.1 c).2⟩, fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, mem_withSalts.2 ⟨c, e⟩, d⟩⟩

theorem keptBatch_ofUnsalted (tosses) : (((honest.ofUnsalted trees leaves).play (before.salted salts) tape tosses).result.2 = true) =
    ((honest.play before tape.1 tosses).result.2 = true) :=
  congrArg (·.2 = true) (play_ofUnsalted honest trees leaves before salts tape tosses).2.1

theorem abort_offline (secrets string coins) :
    ∑' ω, lawOf (honest.ofUnsalted trees leaves).sample ω *
      (((honest.ofUnsalted trees leaves).held honest.first secrets string coins ω).map fun held => (held.attempts false).2.dropped).sum =
    ∑' ω, lawOf honest.sample ω * ((honest.held honest.first secrets string coins ω).map fun held => (held.attempts false).2.dropped).sum :=
  (tsum_congr fun ω => congrArg (_ * List.sum ·) (map_held' honest trees leaves _ _ _ _ ω _ fun _ _ => dropped_salted _ _)).trans
    (mean_withSalts honest.sample trees leaves 32 fun ω => ((honest.held honest.first secrets string coins ω).map fun held : Held _ => (held.attempts false).2.dropped).sum)

theorem abort_online : ∑' tape, lawOf ((honest.ofUnsalted trees leaves).seededTape before.batch.mode) tape *
      ((honest.ofUnsalted trees leaves).attempt (before.salted salts) tape).2.dropped =
    ∑' tape, lawOf (honest.seededTape _) tape * (honest.attempt before tape).2.dropped := by
  refine .trans (tsum_congr fun tape => ?_) (mean_withSalts (honest.seededTape _) trees leaves 40 fun tape => (honest.attempt before tape).2.dropped)
  rw [attempt_ofUnsalted, dropped_salted]
  rfl

/-- **Drawing the salts keeps honest-verifier zero knowledge, and does not make it.** -/
theorem hides_ofUnsalted_iff (leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)) (admits : T.Mode → List ClientRequest → Prop) (bounds : HidingBounds) :
    Nonempty ((honest.ofUnsalted trees leaves).Hides leak admits bounds) ↔ Nonempty (honest.Hides leak admits bounds) := by
  have kept := kept_ofUnsalted honest trees leaves honest.first
  have shown := offline_ofUnsalted honest trees leaves
  have runs := fun before salts => runs_ofUnsalted honest trees leaves before salts admits
  have kept' := fun before salts tosses tape => keptBatch_ofUnsalted honest trees leaves before salts tape tosses
  have view := fun before salts tosses tape => view_ofUnsalted honest trees leaves before salts tape tosses
  have play := fun before salts tosses tape => play_ofUnsalted honest trees leaves before salts tape tosses
  constructor <;> rintro ⟨h⟩
  · obtain ⟨s, hs⟩ := (saltLaw trees leaves 32).support_nonempty
    obtain ⟨t, ht⟩ := (saltLaw trees leaves 40).support_nonempty
    exact ⟨{ h with
      commitments := fun secrets string coins places long few =>
        (dominated_cut (kept secrets string coins) (shown honest.first secrets string coins)).1 (h.commitments secrets string coins places long few)
      batch := fun before values run => by
        have := (dominated_withSalts (kept := fun tape => (honest.play before tape values).result.2) (view := (honest.view before · values))
          (kept' before s _) (view before s _)).1 (h.batch (before.salted s) values ((runs _ _).2 ⟨run, hs⟩))
        rw [shown] at this
        exact this
      masks := fun before tosses run valid tape mem yes => (play before s tosses (tape, t)).2.1 ▸ (masks_ofUnsalted honest trees leaves before s (tape, t) _).1
        (h.masks (before.salted s) tosses ((runs _ _).2 ⟨run, hs⟩) valid (tape, t) (mem_withSalts.2 ⟨mem, ht⟩) ((kept' _ _ _ _).mpr yes))
      abortOffline := fun secrets string coins long => (abort_offline honest trees leaves _ _ _).ge.trans (h.abortOffline secrets string coins long)
      abortOnline := fun before run => (abort_online honest trees leaves before s).ge.trans (h.abortOnline _ ((runs _ _).2 ⟨run, hs⟩))
      leavesOffline := fun secrets string coins long => (unguessable_withSalts (kept secrets string coins) (shown honest.first secrets string coins)
        (leaves_ofUnsalted honest trees leaves honest.first secrets string coins)).1 (h.leavesOffline secrets string coins long)
      leavesOnline := fun before tosses run => (unguessable_withSalts (kept' before s _) (view before s _) fun tape => (play before s _ tape).leaves).1
        (h.leavesOnline (before.salted s) tosses ((runs _ _).2 ⟨run, hs⟩)) }⟩
  · exact ⟨{ h with
      commitments := fun secrets string coins places long few =>
        (dominated_cut (kept secrets string coins) (shown honest.first secrets string coins)).2 (h.commitments secrets string coins places long few)
      batch := fun after values run => by
        let before : Before T Secrets := { after with randomness := after.randomness.1 }
        refine (dominated_withSalts (kept := fun tape => (honest.play before tape values).result.2) (view := (honest.view before · values))
          (kept' before after.randomness.2 _) (view before after.randomness.2 _)).2 ?_
        rw [shown]
        exact h.batch before values ((runs before _).1 run).1
      masks := fun after tosses run valid tape mem yes => by
        let before : Before T Secrets := { after with randomness := after.randomness.1 }
        refine (masks_ofUnsalted honest trees leaves before after.randomness.2 tape _).2 ?_
        exact (congrArg (honest.MasksFollow before tape.1 ·.1) (play before after.randomness.2 tosses tape).2.1).mpr
          (h.masks before tosses ((runs before _).1 run).1 valid tape.1 (mem_withSalts.1 mem).1 ((kept' before _ _ _).mp yes))
      abortOffline := fun secrets string coins long => (abort_offline honest trees leaves _ _ _).le.trans (h.abortOffline secrets string coins long)
      abortOnline := fun after run =>
        let before : Before T Secrets := { after with randomness := after.randomness.1 }
        (abort_online honest trees leaves before after.randomness.2).le.trans (h.abortOnline before ((runs before _).1 run).1)
      leavesOffline := fun secrets string coins long => (unguessable_withSalts (kept secrets string coins) (shown honest.first secrets string coins)
        (leaves_ofUnsalted honest trees leaves honest.first secrets string coins)).2 (h.leavesOffline secrets string coins long)
      leavesOnline := fun after tosses run =>
        let before : Before T Secrets := { after with randomness := after.randomness.1 }
        (unguessable_withSalts (kept' before after.randomness.2 _) (view before after.randomness.2 _) fun tape => (play before _ _ tape).leaves).2
          (h.leavesOnline before tosses ((runs before _).1 run).1) }⟩

end FlashProve.Compiler
