-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopHidesDress.lean: honest-verifier zero knowledge of a proof system gives that of its honest side in a layout.
-/
import FaceProof.IopHidesPlay
import FaceProof.UnsaltedForm

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler

variable {Name α Secret Safeguard Verdict : Type} [DecidableEq Name]

def sealMove (layout : SchemeLayout Name) (coins : Compiler.SetupCoins) (answer : Bytes) : Compiler.Move Name :=
  .answer [layout.sealName] [0] false [[digestBytes coins.root ++ digestBytes coins.point ++ answer]]

def dressOffline (layout : SchemeLayout Name) (coins : Compiler.SetupCoins) (one : Offline Name) : Compiler.Offline Name :=
  ⟨optionBytes false false, sealMove layout coins one.answer :: dressMoves (layout.proof false false) one.moves 0 0 0,
    one.index, one.values, one.table⟩

def bareWord (oracle : Name × TreeShape × Leaves) : Name × Size × (ℕ → Bytes) := (oracle.1, oracle.2.1.size, fun place => (oracle.2.2 place).2)

/-- The strategy is the prover in the layout, but for salts and for lists of coins that no run gives. -/
def Bares (layout : Layout) (strategy : Strategy Name (α × Bool)) (prover : Prover Name α) : Prop :=
  ∃ same : Strategy Name (α × Bool), same.salted (fun _ => []) = (prover.dress layout 0 0 0 true).salted (fun _ => []) ∧
    (∀ tosses given moves sent, strategy.play tosses given moves sent = same.play tosses given moves sent) ∧ strategy.dropped = same.dropped

theorem Bares.self {layout : Layout} {prover : Prover Name α} : Bares layout (prover.dress layout 0 0 0 true) prover := ⟨_, rfl, fun _ _ _ _ => rfl, rfl⟩

theorem Bares.play {layout : Layout} {strategy : Strategy Name (α × Bool)} {prover : Prover Name α} (b : Bares layout strategy prover) (tosses : Tosses)
    {given given' first} (none : tossed' first = 0) (agree : Agree prover given given') :
    let play := prover.play tosses given [] []
    (strategy.play tosses given' first []).Alike ⟨first ++ dressMoves layout play.moves 0 0 0, (play.result, play.kept), dressSent layout play.sent 0⟩ := by
  obtain ⟨strategy, b, same, -⟩ := b
  rw [same]
  obtain ⟨new, more, a, c, e⟩ := play_dress layout tosses given given' prover 0 0 0 true [] first [] [] none agree
  rw [List.nil_append] at a c
  rw [Bool.and_true, List.nil_append, ← a, ← c] at e
  obtain ⟨x, y, z⟩ := play_salted tosses (given := given') rfl strategy (fun _ => []) first (sent := []) rfl
  obtain ⟨x', y', z'⟩ := play_salted tosses (given := given') rfl (prover.dress layout 0 0 0 true) (fun _ => []) first (sent := []) rfl
  rw [b] at x y z
  rw [e] at x' y' z'
  exact ⟨x.symm.trans x', y.symm.trans y', z.symm.trans z'⟩

theorem Bares.dropped {layout : Layout} {strategy : Strategy Name (α × Bool)} {prover : Prover Name α} (b : Bares layout strategy prover)
    (distinct : layout.Distinct) : strategy.dropped = prover.dropped := by
  obtain ⟨strategy, b, -, same⟩ := b
  rw [same, ← dropped_salted strategy, b, dropped_salted, dropped_dress distinct]

theorem leaves_alike {layout : Layout} {play : Play Name α} {play' : Compiler.Play Name (α × Bool)} {first result}
    (alike : play'.Alike ⟨first ++ dressMoves layout play.moves 0 0 0, result, dressSent layout play.sent 0⟩) :
    play'.part = play.part layout ∧ ∀ position, play.Opens position → play'.Opens position :=
  ⟨alike.leaves.1.trans (part_dress rfl), fun _ h => alike.leaves.2 ▸ opens_dress rfl rfl _ h⟩

/-- One commitment in the compiler's form beside the same without layout. -/
structure Dressed (layout : SchemeLayout Name) (coins : Compiler.SetupCoins) (held' : Compiler.Held Name) (held : Held Name) : Prop where
  anchor : bareWord held'.anchor = held.word
  copy : ∀ copy, bareWord (held'.copy copy) = held.copy copy
  copies : held'.copies = held.copies
  sealName : held'.sealed.1 = layout.sealName
  sealed : (held'.sealed.2.2 0).2 = digestBytes coins.root ++ digestBytes coins.point ++ held.answer
  attempt : ∃ next, held'.attempts false = (optionBytes false false, .answer [layout.sealName] [0] false next) ∧
    Bares (layout.proof false false) next held.attempt
  apart : layout.sealName ≠ held.word.1
  avoids : held.attempt.Avoids layout.sealName
  distinct : (layout.proof false false).Distinct

theorem Dressed.play {layout coins} {held' : Compiler.Held Name} {held} (d : Dressed layout coins held' held) (tosses : Tosses) :
    (held'.play tosses).Alike ⟨[sealMove layout coins held.answer] ++ dressMoves (layout.proof false false) (held.play tosses).moves 0 0 0,
      ((held.play tosses).result, (held.play tosses).kept), dressSent (layout.proof false false) (held.play tosses).sent 0⟩ := by
  obtain ⟨next, e, b⟩ := d.attempt
  have := b.play tosses (given := [held.word]) (given' := [held'.anchor, held'.sealed]) (first := [sealMove layout coins held.answer]) rfl
    (.inl ⟨_, d.avoids, fun name ne => by
      rw [← d.anchor]
      refine look_cons rfl fun _ => ?_
      rw [look', List.lookup_cons, beq_false_of_ne (d.sealName ▸ ne)]
      rfl⟩)
  have found : (held'.anchor :: [held'.sealed]).lookup layout.sealName = some held'.sealed.2 := by
    have ne : layout.sealName ≠ held'.anchor.1 := fun e => d.apart (e.trans (congrArg (·.1) d.anchor))
    rw [List.lookup_cons, beq_false_of_ne ne, ← d.sealName]
    simp [List.lookup]
  simp only [Compiler.Held.play, e, Strategy.play, List.reverse_nil, List.nil_append, List.filterMap_cons, found, List.filterMap_nil,
    List.map_cons, List.map_nil, d.sealed]
  exact this

theorem Dressed.offline {layout coins} {held' : Compiler.Held Name} {held} (d : Dressed layout coins held' held) (tosses : Tosses) :
    held'.offline tosses = dressOffline layout coins (held.offline tosses) := by
  obtain ⟨moves, result, -⟩ := d.play tosses
  obtain ⟨next, e, -⟩ := d.attempt
  simp only [Compiler.Held.offline, moves, result, e, d.copies, ← d.anchor, ← d.copy, dressOffline, Held.offline]
  congr 1
  funext number place
  by_cases zero : number = 0 <;> simp only [zero, if_true, if_false] <;> rfl

theorem Dressed.dropped {layout coins} {held' : Compiler.Held Name} {held} (d : Dressed layout coins held' held) :
    (held'.attempts false).2.dropped = held.attempt.dropped := by
  obtain ⟨next, e, b⟩ := d.attempt
  rw [e]; exact b.dropped d.distinct

theorem pelim_of_none {A : Type 1} {β : Type} {o : Option A} (e : o = none) (y : β) (f) : o.pelim y f = y := by subst e; rfl
theorem pelim_of_some {A : Type 1} {β : Type} {o : Option A} {a : A} (e : o = some a) (y : β) (f) : o.pelim y f = f a e := by subst e; rfl

omit [DecidableEq Name] in
theorem pelim_dressed {β : Type} (layout : SchemeLayout Name) (f : ∀ part : Committed Name Secret, part.Prover → β) :
    ∀ (old : Option (Scheme Name Secret)) provers, ((old.map (·.dress layout)).pelim [] fun part mem => [f part (dressedIfAny layout old provers part mem)]) =
      old.pelim [] fun scheme mem => [f _ ((provers scheme mem).dress layout)]
  | none, _ | some _, _ => rfl

variable {T : ServiceTypes} {family : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}
  {honest : Honest family Secrets Tape Report} {layouts : ∀ mode, ProtocolLayout (family mode).Name} {draws : honest.Draws}

abbrev bareCoins (coins : ℕ → Compiler.SetupCoins) : ℕ → SetupCoins := fun i => ((coins i).point, (coins i).tosses)

abbrev layoutAt (layout : ProtocolLayout Name) (i : ℕ) : SchemeLayout Name := if i = 0 then layout.model else layout.safeguard

/-- The two lists of commitments, place by place. -/
def Both {H H' : Type} (R : ℕ → H' → H → Prop) (list' : List H') (list : List H) : Prop :=
  ∃ a' a, R 0 a' a ∧ (list' = [a'] ∧ list = [a] ∨ ∃ b' b, R 1 b' b ∧ list' = [a', b'] ∧ list = [a, b])

theorem Both.map {H H' β : Type} {R : ℕ → H' → H → Prop} {list' list} (both : Both R list' list) {f' : H' × ℕ → β} {f : H × ℕ → β}
    (same : ∀ i a' a, R i a' a → f' (a', i) = f (a, i)) : list'.zipIdx.map f' = list.zipIdx.map f := by
  obtain ⟨a', a, r, ⟨rfl, rfl⟩ | ⟨b', b, s, rfl, rfl⟩⟩ := both
  exacts [congrArg ([·]) (same _ _ _ r), congrArg₂ ([·, ·]) (same _ _ _ r) (same _ _ _ s)]

theorem Both.map' {H H' β : Type} {R : ℕ → H' → H → Prop} {list' list} (both : Both R list' list) {f' : H' → β} {f : H → β}
    (same : ∀ i a' a, R i a' a → f' a' = f a) : list'.map f' = list.map f := by
  obtain ⟨a', a, r, ⟨rfl, rfl⟩ | ⟨b', b, s, rfl, rfl⟩⟩ := both
  exacts [congrArg ([·]) (same _ _ _ r), congrArg₂ ([·, ·]) (same _ _ _ r) (same _ _ _ s)]

theorem Both.get {H H' : Type} {R : ℕ → H' → H → Prop} {list' list} (both : Both R list' list) (i : ℕ) :
    list'[i]? = none ∧ list[i]? = none ∨ ∃ a' a, R i a' a ∧ list'[i]? = some a' ∧ list[i]? = some a := by
  obtain ⟨a', a, r, ⟨rfl, rfl⟩ | ⟨b', b, s, rfl, rfl⟩⟩ := both
  · match i with
    | 0 => exact .inr ⟨_, _, r, rfl, rfl⟩
    | _ + 1 => exact .inl ⟨rfl, rfl⟩
  · match i with
    | 0 => exact .inr ⟨_, _, r, rfl, rfl⟩
    | 1 => exact .inr ⟨_, _, s, rfl, rfl⟩
    | _ + 2 => exact .inl ⟨rfl, rfl⟩

variable (apart : honest.Apart layouts)
include apart

theorem held_dress (mode secrets string coins randomness) : Both (fun i => Dressed (layoutAt (layouts mode) i) (coins i))
    ((honest.dress layouts draws).held mode secrets string coins randomness) (honest.held mode secrets string (bareCoins coins) randomness) := by
  have answers := apart.seals mode secrets string (bareCoins coins) randomness
  have names := (apart.names mode).2
  refine ⟨((honest.committers mode secrets randomness).model.dress (layouts mode).model).held string (coins 0),
    (honest.committers mode secrets randomness).model.held string (coins 0).point, ⟨rfl, fun _ => rfl, rfl, rfl, rfl, ⟨_, rfl, .self⟩, (apart.names mode).1, answers (_, 0) List.mem_cons_self, (apart.cells mode).1⟩, ?_⟩
  unfold Compiler.Honest.held Compiler.Protocol.Committers.held
  erw [pelim_dressed (layouts mode).safeguard fun _ prover => prover.held string (coins 1)]
  unfold Honest.held at answers ⊢
  dsimp only at answers ⊢
  rcases Option.eq_none_or_eq_some (family mode).safeguard with e | ⟨scheme, e⟩
  · simp only [pelim_of_none e]
    exact .inl ⟨rfl, trivial⟩
  · simp only [pelim_of_some e] at answers ⊢
    refine .inr ⟨_, _, ?_, rfl, rfl⟩
    exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl, ⟨_, rfl, .self⟩, names _ e, answers (_, 1) (.tail _ (.head _)), (apart.cells mode).2.1⟩

def dressAll (layout : ProtocolLayout Name) (coins : ℕ → Compiler.SetupCoins) (shown : List (Offline Name)) : List (Compiler.Offline Name) :=
  shown.zipIdx.map fun (one, i) => dressOffline (layoutAt layout i) (coins i) one

section
omit apart
variable {layout : ProtocolLayout Name} {coins : ℕ → Compiler.SetupCoins} {list' : List (Compiler.Held Name)} {list : List (Held Name)}
  (both : Both (fun i => Dressed (layoutAt layout i) (coins i)) list' list)
include both

theorem Both.offline : (list'.zipIdx.map fun (held, i) => held.offline (coins i).tosses) =
    dressAll layout coins (list.zipIdx.map fun (held, i) => held.offline (coins i).tosses) := by
  refine (both.map (f := fun (held, i) => dressOffline (layoutAt layout i) (coins i) (held.offline (coins i).tosses)) fun _ _ _ d => d.offline _).trans ?_
  refine List.ext_getElem? fun i => ?_
  simp only [dressAll, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Function.comp_def, Nat.zero_add]

theorem Both.kept : (∀ entry ∈ list'.zipIdx, (entry.1.play (coins entry.2).tosses).result.2 = true) ↔
    ∀ entry ∈ list.zipIdx, (entry.1.play (coins entry.2).tosses).kept = true := by
  have := congrArg (∀ bit ∈ ·, bit = true) (both.map (f' := fun entry => (entry.1.play (coins entry.2).tosses).result.2)
    (f := fun entry => (entry.1.play (coins entry.2).tosses).kept) fun _ _ _ d => congrArg (·.2) (d.play _).2.1)
  simp only [List.forall_mem_map] at this
  exact this.to_iff

theorem Both.copies (prover : Prover Name α) (copy : ℕ) : Agree prover (list.map (·.copy copy)) (list'.map (·.copy copy)) := .inr fun name => by
  obtain ⟨a', a, r, ⟨rfl, rfl⟩ | ⟨b', b, s, rfl, rfl⟩⟩ := both
  · simp only [List.map_cons, List.map_nil, ← r.copy]
    exact look_cons rfl fun _ => rfl
  · simp only [List.map_cons, List.map_nil, ← r.copy, ← s.copy]
    exact look_cons rfl fun _ => look_cons rfl fun _ => rfl
end

theorem offline_dress (mode secrets string coins randomness) : (honest.dress layouts draws).offline mode secrets string coins randomness =
    dressAll (layouts mode) coins (honest.offline mode secrets string (bareCoins coins) randomness) :=
  (held_dress (draws := draws) apart mode secrets string coins randomness).offline

theorem kept_dress (mode secrets string coins randomness) : (honest.dress layouts draws).KeptOffline mode secrets string coins randomness ↔
    honest.KeptOffline mode secrets string (bareCoins coins) randomness :=
  (held_dress (draws := draws) apart mode secrets string coins randomness).kept

abbrev bareBefore (before : Compiler.Before T Secrets) : Before T Secrets := { before with coins := bareCoins before.coins }

variable (before : Compiler.Before T Secrets) (tape : Tape before.batch.mode)

omit apart [DecidableEq Name] in
theorem map_dressAll {β : Type} (layout : ProtocolLayout Name) (coins) (shown : List (Offline Name)) (f' : Compiler.Offline Name → β) (f : Offline Name → β)
    (same : ∀ one layout coins, f' (dressOffline layout coins one) = f one) : (dressAll layout coins shown).map f' = shown.map f := by
  refine List.ext_getElem? fun i => ?_
  simp only [dressAll, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Function.comp_def, same]

omit apart [DecidableEq Name] in
theorem cut_dressAll (layout : ProtocolLayout Name) (coins) (places : ℕ → ℕ → Finset ℕ) (shown : List (Offline Name)) :
    ((dressAll layout coins shown).zipIdx.map fun (one, i) => one.at (places i)) =
      dressAll layout coins (shown.zipIdx.map fun (one, i) => one.at (places i)) := by
  refine List.ext_getElem? fun i => ?_
  simp only [dressAll, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Function.comp_def, Nat.zero_add]
  rfl

omit apart in
theorem map_three {A B B' C : Type} (a : PMF A) (b : A → PMF B) (c : PMF C) (g : B → B') :
    (do let x ← a; pure (x, ← b x, ← c) : PMF _).map (Prod.map id (Prod.map g id)) = (do let x ← a; pure (x, ← (b x).map g, ← c)) := by
  simp only [bind, pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, Prod.map, id]

theorem attempt_dress : (honest.dress layouts draws).attempt before tape = ((honest.attempt (bareBefore before) tape).1,
    (honest.attempt (bareBefore before) tape).2.dress ((layouts before.batch.mode).online (honest.attempt (bareBefore before) tape).1) 0 0 0 true) := by
  unfold Compiler.Honest.attempt Compiler.Honest.attempts
  rw [offline_dress apart]
  erw [map_dressAll _ _ _ _ (·.data (honest.batchProver (bareBefore before) tape).copy) fun _ _ _ => rfl]
  rfl

theorem batch_dress (tosses) : let play := honest.play (bareBefore before) tape tosses
    let layout := (layouts before.batch.mode).online (honest.attempt (bareBefore before) tape).1
    ((honest.dress layouts draws).play before tape tosses).Alike ⟨[] ++ dressMoves layout play.moves 0 0 0, (play.result, play.kept), dressSent layout play.sent 0⟩ := by
  unfold Compiler.Honest.play
  rw [attempt_dress apart]
  exact Bares.self.play tosses rfl ((held_dress (draws := draws) apart before.batch.mode before.secrets before.string before.coins before.randomness).copies _ _)

def dressShared {iop : Protocol T.Weights Safeguard Verdict} (layout : ProtocolLayout iop.Name) (shared : Shared iop) :
    Compiler.Shared (iop.dress layout) :=
  (littleEndian 32 0, shared.1, dressMoves (layout.online shared.1) shared.2.1 0 0 0, shared.2.2)

theorem view_dress (tosses) : (honest.dress layouts draws).view before tape tosses =
    Prod.map id (Prod.map (dressShared (layouts before.batch.mode)) id) (honest.view (bareBefore before) tape tosses) := by
  unfold Compiler.Honest.view
  obtain ⟨moves, result, -⟩ := batch_dress (draws := draws) apart before tape tosses
  simp only [moves, result, attempt_dress apart]
  rfl

theorem runs_dress {admits} (run : (honest.dress layouts draws).Runs before admits) : honest.Runs (bareBefore before) admits :=
  ⟨run.1, (apart.pieces _).1 ▸ run.2.1, draws.laws.1 ▸ run.2.2.1, (kept_dress (draws := draws) apart ..).1 run.2.2.2⟩

theorem starts_dress {secrets string} (starts : (honest.dress layouts draws).Starts secrets string) : honest.Starts secrets string :=
  ⟨starts.1, (apart.pieces _).1 ▸ starts.2⟩

theorem dressedHides {leak admits} {bounds : HidingBounds} (hides : honest.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (leaves : honest.LeavesUnguessable layouts admits bounds.guess) :
    ∃ dressed : (honest.dress layouts draws).Hides leak admits bounds, dressed.abort = hides.abort := ⟨{
  offline string coins := (hides.offline string (bareCoins coins)).map (dressAll (layouts honest.first) coins)
  places := hides.places
  online mode string tosses copy data tables := (hides.online mode string tosses copy data tables).map (dressShared (layouts mode))
  abort := hides.abort
  commitments secrets string coins places starts few := by
    intro cut
    have := dominated_map (dressAll (layouts honest.first) coins) (dominated_at draws.laws.1
      (hides.commitments secrets string (bareCoins coins) places (starts_dress apart starts) few))
      (fun _ => (kept_dress (draws := draws) apart ..).1) (view' := cut ∘ (honest.dress layouts draws).offline honest.first secrets string coins) fun ω =>
        (congrArg cut (offline_dress apart ..)).trans (cut_dressAll ..)
    refine cast (congrArg _ ?_) this
    exact (PMF.map_comp ..).trans (.trans (congrArg (PMF.map · _) (funext (cut_dressAll (layouts honest.first) coins places)).symm)
      (PMF.map_comp (dressAll (layouts honest.first) coins) _ cut).symm)
  batch before tosses run := by
    intro shown
    have := dominated_map (Prod.map id (Prod.map (dressShared (layouts before.batch.mode)) id)) 
      (dominated_at (draws.laws.2 _) (hides.batch (bareBefore before) tosses (runs_dress apart before run)))
      (kept' := fun tape => ((honest.dress layouts draws).play before tape tosses).result.2) (fun tape h => (congrArg (·.2) (batch_dress (draws := draws) apart before tape tosses).2.1).symm.trans h)
      (view' := ((honest.dress layouts draws).view before · tosses)) fun tape => view_dress (draws := draws) apart before tape tosses
    have same : shown = _ := (congrArg (fun l : List (Compiler.Offline (family before.batch.mode).Name) => l.zipIdx.map fun (one, i) => one.at fun _ => hides.places before.batch.mode before.string tosses i)
      (offline_dress apart ..)).trans (cut_dressAll (layouts before.batch.mode) before.coins (fun i _ => hides.places before.batch.mode before.string tosses i) _)
    have data copy : shown.map (·.data copy) = _ := (congrArg (List.map (·.data copy)) same).trans (map_dressAll _ _ _ _ (·.data copy) fun _ _ _ => rfl)
    have table copy : shown.map (·.table copy) = _ := (congrArg (List.map (·.table copy)) same).trans (map_dressAll _ _ _ _ (·.table copy) fun _ _ _ => rfl)
    rw [map_three] at this
    simp only [data, table]
    exact this
  few := hides.few
  masks before tosses run valid tape mem kept := by
    rw [(batch_dress (draws := draws) apart before tape tosses).2.1] at kept ⊢
    have := hides.masks (bareBefore before) tosses (runs_dress apart before run) valid tape (draws.laws.2 _ ▸ mem) kept
    unfold Compiler.Honest.MasksFollow
    rw [Option.isSome_map]
    exact this
  rare := (mean_range (apart.pieces honest.first).2 _).le.trans ((apart.pieces _).1 ▸ hides.rare)
  abortOffline secrets string coins starts := tsum_at draws.laws.1 (fun ω => congrArg List.sum
    ((held_dress (draws := draws) apart _ secrets string coins ω).map' fun _ _ _ d => d.dropped)) (hides.abortOffline secrets string _ (starts_dress apart starts))
  abortOnline before run := tsum_at (draws.laws.2 _) (fun tape => by rw [attempt_dress apart, dropped_dress ((apart.cells _).2.2 _)])
    (hides.abortOnline (bareBefore before) (runs_dress apart before run))
  leavesOffline secrets string coins starts := by
    refine unguessable_of (dressAll (layouts honest.first) coins) 
      (unguessable_at draws.laws.1 (leaves.offline secrets string (bareCoins coins) (starts_dress apart starts)))
      (fun _ => (kept_dress (draws := draws) apart ..).1) (offline_dress apart _ _ _ _) (fun ω => funext fun (i, position) => ?_) fun ω _ (i, position) => ?_ <;>
      obtain ⟨e', e⟩ | ⟨a', a, d, e', e⟩ := (held_dress (draws := draws) apart honest.first secrets string coins ω).get i <;> dsimp only <;> erw [e', e]
    · rfl
    · exact congrFun (leaves_alike (d.play _)).1 position
    · simp
    · rintro ⟨_, ⟨⟩, h⟩
      exact ⟨_, rfl, (leaves_alike (d.play _)).2 _ h⟩
  leavesOnline before tosses run := unguessable_of _ (unguessable_at (draws.laws.2 _) (leaves.online (bareBefore before) tosses (runs_dress apart before run)))
    (fun tape h => (congrArg (·.2) (batch_dress (draws := draws) apart before tape tosses).2.1).symm.trans h) (fun tape => view_dress (draws := draws) apart before tape tosses)
    (fun tape => (leaves_alike (batch_dress (draws := draws) apart before tape tosses)).1) fun tape _ => (leaves_alike (batch_dress (draws := draws) apart before tape tosses)).2 }, rfl⟩

omit apart in
theorem laidOutHides {leak admits} {bounds : HidingBounds} (hides : honest.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (unguessable : honest.LeavesUnguessable layouts admits bounds.guess) (apart : honest.Apart layouts) :
    ∃ dressed : (honest.dress layouts draws).Hides leak admits bounds, dressed.abort = hides.abort := dressedHides apart hides unguessable

omit apart in
theorem laidOutHidesAndForm {trees leaves leak admits sizes} {bounds : HidingBounds}
    (hides : honest.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (unguessable : honest.LeavesUnguessable layouts admits bounds.guess) (apart : honest.Apart layouts)
    (small : (honest.dress layouts draws).Small admits sizes) (within : (honest.dress layouts draws).Within trees leaves) :
    (∃ compiled : (honest.laidOut layouts draws trees leaves).Hides leak admits bounds, compiled.abort = hides.abort) ∧
      (honest.laidOut layouts draws trees leaves).Form admits sizes := by
  obtain ⟨h, e⟩ := laidOutHides (draws := draws) hides unguessable apart
  obtain ⟨h'⟩ := (hides_ofUnsalted_iff _ trees leaves leak admits bounds).2 ⟨h⟩
  exact ⟨⟨{ h' with
      abort := h.abort
      rare := h.rare
      abortOffline := fun secrets string coins long => (abort_offline _ trees leaves _ _ _).le.trans (h.abortOffline secrets string coins long)
      abortOnline := fun after run =>
        let before : Compiler.Before T Secrets := { after with randomness := after.randomness.1 }
        (abort_online _ trees leaves before after.randomness.2).le.trans (h.abortOnline before ((runs_ofUnsalted _ trees leaves before _ admits).1 run).1) }, e⟩,
    form_ofUnsalted small within⟩

end FlashProve.Iop.Proof
