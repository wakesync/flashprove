-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongTop.lean: zero knowledge of batches when corrupted clients send any request that has room: a wrong reply, wrong bits, a score that isn't listed. For a setup, rooms and any keys, at the errors of KL/ArchBatchTop. Built, not claimed.
Beside what a batch declares, the simulators are told for each marked request whether it is served and the bits at its place. With whole slots these follow the client's own request and the secrets alone; for a valid reply they are its verdict (whatIsHeard).
Limits. Those of KL/ArchBatchTop and ArchBatchSizes. A refused client gets the bits at its place too. With shared slots, the bits at the place of a refused request may be those of another client's request whose spans cover its number: this is declared, not hidden, so honest clients' bits aren't hidden from a side that holds covered numbers. The service of 4 and 5 hands a refused client nothing (KL.Final.refusedGetsNoOpening). Kits and roots: KL/ArchBatchWrongSharedTop. -/
import KL.ArchBatchWrongFiles
import KL.ArchBatchSizes
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open CommitAndProve.Architecture (WithBatches)
open KL.Keyed.InBatches (Asked Heard)
open Lifetime (turns)
/-- All draws name the same places: so for each rule, and for whole slots. -/
def Placing.OneChoice {Mode Room : Type} {room : Mode → Room} (placing : Placing room) : Prop := ∀ ρ l, ∀ r ≤ placing.draws ρ l, placing.place ρ l r = placing.place ρ l 0
theorem Proof.narrow {Key M G Rq T : Type} {A : Argument 256 Key M G (Option Rq)} {R R' : Relation Key M G Rq T} {budget S ζ} (k : ZeroKnowledge R.withLinks A budget S ζ)
    (takes : ∀ key x, R'.takes key x → R.takes key x) (shown : ∀ key m g x, R'.shown key m g x = R.shown key m g x) (all : ∀ key m g x, R.holds key m g x := by exact fun _ _ _ _ => trivial) : ZeroKnowledge R'.withLinks A budget S ζ := fun m g t V Z fair bound => by
  have e : idealExp R'.withLinks A S m g V Z = idealExp R.withLinks A S m g V Z := by simp only [idealExp, Relation.withLinks, funext (shown _ m g)]
  exact e ▸ k m g t V Z (fun v x y => ⟨fun _ _ => all .., fun r z => takes _ _ ((fair v x y).2.1 r z), (fair v x y).2.2⟩) bound
variable [Lifetime]

namespace OneSetup
open Keyed.OneSetup (PublicParameters Planner)
variable (providers : Providers) (placings : Placings)
/-- What the marked clients hear at these places. -/
def heardAt {pp : PublicParameters} (_ : pp.Passes) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.OneSetup.claims Arch.OneSetup.alone)).Data pp part) (b : BatchOf Request) (mode : pp.files.Places) : Heard := (Keyed.InBatches.OneSetup.anyBatch pp).shown mode (data none) (data (.some (0 : Fin 1))) (b.map (Prod.map asked id))
/-- The places that may be drawn, each with what is heard there. -/
def table (pp : PublicParameters) (ρ : Unit) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.OneSetup.claims Arch.OneSetup.alone)).Data pp part) (b : BatchOf Request) : List (pp.files.Places × Heard) :=
  if passes : pp.Passes then (List.range ((placings pp passes).draws ρ b.requests + 1)).map fun r => let mode := (placings pp passes).place ρ b.requests r; (mode, heardAt passes data b mode) else []
/-- **The sizes, and what the marked clients hear.** -/
def heard (pp : PublicParameters) (ρ : Unit) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.OneSetup.claims Arch.OneSetup.alone)).Data pp part) (b : BatchOf Request) : List ℕ × Heard :=
  (sizes (pp.files) b.requests, if passes : pp.Passes then heardAt passes data b ((placings pp passes).place ρ b.requests 0) else [])
def hearingKeyed {pp : PublicParameters} (passes : pp.Passes) (provider) (placing) : (keyed passes provider placing).Hearing (List (pp.files.Places × Heard)) :=
  ((Keyed.InBatches.OneSetup.heard passes provider).byKey.moved (placing.seats fun ρ => (pp.files).allows) (roomKeys passes provider :)).simulator
def hearing (planner : Planner) : (scheme providers placings planner).Hearing fun pp => List (pp.files.Places × Heard) :=
  CommitAndProve.Architecture.FromKeyed.hearing fun pp => BatchedByKey.ifPassesHearing fun passes : Keyed.Once.OneSetup.Passes pp => hearingKeyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses)
variable {providers placings}
theorem hides {ζ} (planner : Planner) (k : ∀ pp (passes : Keyed.Once.OneSetup.Passes pp), let X := (Keyed.InBatches.OneSetup.heard passes.toPasses (providers pp passes.toPasses)).named
      ZeroKnowledge (Keyed.InBatches.OneSetup.anyBatch pp).withLinks X.linking.argument (renewing pp.par.links pp.par.requests turns) X.simulator.linked ζ) :
    (scheme providers placings planner).HidesFromAnyClients (table placings) (hearing providers placings planner) ζ := by
  refine CommitAndProve.Architecture.FromKeyed.byKeyInBatches_hides fun spec par => BatchedByKey.ifPasses_hides fun passes => ⟨?_, BatchedByKey.moved_blind (Keyed.InBatches.heardBlind (model := fun _ _ => none) (safeguard := fun _ _ => none))⟩
  have faithful : (roomKeys passes.toPasses (providers _ passes.toPasses)).Faithful := Proof.faithful fun _ _ => by rw [Keyed.InBatches.OneSetup.index, through_evaluate_bind]; rfl
  have y := BatchedByKey.moved_hides (X := (Keyed.InBatches.OneSetup.heard passes.toPasses (providers _ passes.toPasses)).byKey) (Q := (placings _ passes.toPasses).seats fun ρ => (fun pp : PublicParameters => fun _ : Unit => pp.files.allows) ⟨planner spec par, spec, par⟩ ρ) (P := (roomKeys passes.toPasses (providers _ passes.toPasses) :))
    faithful (room := fun mode l => PublicFiles.Admitted _ mode (l.map Asked.client)) (fun _ _ _ _ y => ⟨trivial, y⟩) (group := fun _ => ()) (Batched.byKey_hides (k _ passes))
  refine Proof.narrow y (fun ρ b ⟨_, t⟩ r le => ?_) fun _ _ _ _ => dif_pos passes.toPasses
  dsimp only; rw [List.map_map]; exact t r le
theorem fixed (law : placings.BySizes) (one : ∀ pp passes, (placings pp passes).OneChoice) (pp ρ data data') (b b' : BatchOf Request) (room : (onBatches placings).room pp ρ b.requests) (_ : (onBatches placings).room pp ρ b'.requests)
    (e : heard placings pp ρ data b = heard placings pp ρ data' b') : table placings pp ρ data b = table placings pp ρ data' b' := by
  obtain ⟨passes, -⟩ := room
  obtain ⟨u, v⟩ := Prod.mk.inj e
  simp only [table, dif_pos passes] at v ⊢
  exact Proof.table (bit := heardAt passes data b) (bit' := heardAt passes data' b') (law pp passes) u (fun r le => congrArg _ (one pp passes _ _ r le)) (fun r le => congrArg _ (one pp passes _ _ r le)) v
end OneSetup

namespace Rooms
open Keyed.Rooms (PublicParameters Planner)
variable (providers : Providers) (placings : Placings)
/-- What the marked clients hear at these places. -/
def heardAt {pp : PublicParameters} (passes : pp.Passes) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.Rooms.claims Arch.Rooms.alone)).Data pp part) (b : BatchOf Request) (mode : pp.Mode) : Heard := (Keyed.InBatches.Rooms.anyBatch passes).shown mode (data none) (data (.some (0 : Fin 1))) (b.map (Prod.map asked id))
/-- The places that may be drawn, each with what is heard there. -/
def table (pp : PublicParameters) (ρ : pp.Room) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.Rooms.claims Arch.Rooms.alone)).Data pp part) (b : BatchOf Request) : List (pp.Mode × Heard) :=
  if passes : pp.Passes then (List.range ((placings pp passes).draws ρ b.requests + 1)).map fun r => let mode := (placings pp passes).place ρ b.requests r; (mode, heardAt passes data b mode) else []
/-- **The sizes, and what the marked clients hear.** -/
def heard (pp : PublicParameters) (ρ : pp.Room) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.Rooms.claims Arch.Rooms.alone)).Data pp part) (b : BatchOf Request) : List ℕ × Heard :=
  (sizes (pp.room ρ) b.requests, if passes : pp.Passes then heardAt passes data b ((placings pp passes).place ρ b.requests 0) else [])
def hearingKeyed {pp : PublicParameters} (passes : pp.Passes) (provider) (placing) : (keyed passes provider placing).Hearing (List (pp.Mode × Heard)) :=
  ((Keyed.InBatches.Rooms.heard passes provider).byKey.moved (placing.seats fun ρ => (pp.room ρ).allows) (roomKeys passes provider :)).simulator
def hearing (planner : Planner) : (scheme providers placings planner).Hearing fun pp => List (pp.Mode × Heard) :=
  CommitAndProve.Architecture.FromKeyed.hearing fun pp => BatchedByKey.ifPassesHearing fun passes : Keyed.Once.Rooms.Passes pp => hearingKeyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses)
variable {providers placings}
theorem hides {ζ} (planner : Planner) (k : ∀ pp (passes : Keyed.Once.Rooms.Passes pp), let X := (Keyed.InBatches.Rooms.heard passes.toPasses (providers pp passes.toPasses)).named
      ZeroKnowledge (Keyed.InBatches.Rooms.anyBatch passes.toPasses).withLinks X.linking.argument (renewing pp.par.links pp.par.requests turns) X.simulator.linked ζ) :
    (scheme providers placings planner).HidesFromAnyClients (table placings) (hearing providers placings planner) ζ := by
  refine CommitAndProve.Architecture.FromKeyed.byKeyInBatches_hides fun _ _ => BatchedByKey.ifPasses_hides fun passes => ⟨?_, BatchedByKey.moved_blind (Keyed.InBatches.heardBlind (model := fun _ _ => none) (safeguard := fun _ _ => none))⟩
  have faithful : (roomKeys passes.toPasses (providers _ passes.toPasses)).Faithful := Proof.faithful fun _ _ => Arch.Proof.inRooms passes.rooms _ _ (by rfl)
  have y := BatchedByKey.moved_hides (X := (Keyed.InBatches.Rooms.heard passes.toPasses (providers _ passes.toPasses)).byKey) (Q := (placings _ passes.toPasses).seats fun ρ => (fun pp : PublicParameters => fun ρ : pp.Room => (pp.room ρ).allows) _ ρ) (P := (roomKeys passes.toPasses (providers _ passes.toPasses) :))
    faithful (room := fun mode l => Keyed.Rooms.PublicParameters.Admitted _ mode (l.map Asked.client)) (fun _ _ _ _ y => ⟨trivial, y⟩) (group := fun _ => ()) (Batched.byKey_hides (k _ passes))
  refine Proof.narrow y (fun ρ b ⟨_, t⟩ r le => ?_) fun _ _ _ _ => dif_pos passes.toPasses
  dsimp only; rw [List.map_map]; exact t r le
theorem fixed (law : placings.BySizes) (one : ∀ pp passes, (placings pp passes).OneChoice) (pp ρ data data') (b b' : BatchOf Request) (room : (onBatches placings).room pp ρ b.requests) (_ : (onBatches placings).room pp ρ b'.requests)
    (e : heard placings pp ρ data b = heard placings pp ρ data' b') : table placings pp ρ data b = table placings pp ρ data' b' := by
  obtain ⟨passes, -⟩ := room
  obtain ⟨u, v⟩ := Prod.mk.inj e
  simp only [table, dif_pos passes] at v ⊢
  exact Proof.table (bit := heardAt passes data b) (bit' := heardAt passes data' b') (law pp passes) u (fun r le => congrArg _ (one pp passes _ _ r le)) (fun r le => congrArg _ (one pp passes _ _ r le)) v
end Rooms

namespace Any
open Keyed.Any (PublicParameters Planner)
variable (providers : Providers) (placings : Placings)
/-- What the marked clients hear at these places. -/
def heardAt {pp : PublicParameters} (passes : pp.Passes) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.Any.claims Arch.Any.alone)).Data pp part) (b : BatchOf Request) (mode : pp.Mode) : Heard := (Keyed.InBatches.Any.anyBatch passes).shown mode (data none) (data (.some (0 : Fin 1))) (b.map (Prod.map asked id))
/-- The places that may be drawn, each with what is heard there. -/
def table (pp : PublicParameters) (ρ : pp.Name) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.Any.claims Arch.Any.alone)).Data pp part) (b : BatchOf Request) : List (pp.Mode × Heard) :=
  if passes : pp.Passes then (List.range ((placings pp passes).draws ρ b.requests + 1)).map fun r => let mode := (placings pp passes).place ρ b.requests r; (mode, heardAt passes data b mode) else []
/-- **The sizes, and what the marked clients hear.** -/
def heard (pp : PublicParameters) (ρ : pp.Name) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims (Arch.Any.claims Arch.Any.alone)).Data pp part) (b : BatchOf Request) : List ℕ × Heard :=
  (sizes (pp.publicFiles ρ) b.requests, if passes : pp.Passes then heardAt passes data b ((placings pp passes).place ρ b.requests 0) else [])
def hearingKeyed {pp : PublicParameters} (passes : pp.Passes) (provider) (placing) : (keyed passes provider placing).Hearing (List (pp.Mode × Heard)) :=
  ((Keyed.InBatches.Any.heard passes provider).byKey.moved (placing.seats fun ρ => (pp.publicFiles ρ).allows) (roomKeys passes provider :)).simulator
def hearing (planner : Planner) : (scheme providers placings planner).Hearing fun pp => List (pp.Mode × Heard) :=
  CommitAndProve.Architecture.FromKeyed.hearing fun pp => BatchedByKey.ifPassesHearing fun passes : Keyed.Once.Any.Passes pp => hearingKeyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses)
variable {providers placings}
theorem hides {ζ} (planner : Planner) (k : ∀ pp (passes : Keyed.Once.Any.Passes pp), let X := (Keyed.InBatches.Any.heard passes.toPasses (providers pp passes.toPasses)).named
      ZeroKnowledge (Keyed.InBatches.Any.anyBatch passes.toPasses).withLinks X.linking.argument (renewing pp.par.links pp.par.requests turns) X.simulator.linked ζ) :
    (scheme providers placings planner).HidesFromAnyClients (table placings) (hearing providers placings planner) ζ := by
  refine CommitAndProve.Architecture.FromKeyed.byKeyInBatches_hides fun _ _ => BatchedByKey.ifPasses_hides fun passes => ⟨?_, BatchedByKey.moved_blind (Keyed.InBatches.Late.heardBlind (model := fun _ _ => none) (safeguard := fun _ _ => none))⟩
  have faithful : (roomKeys passes.toPasses (providers _ passes.toPasses)).Faithful := Arch.Proof.faithful_of fun _ => ⟨_, Keyed.CommitKeys.index_run rfl, fun _ => rfl⟩
  have y := BatchedByKey.moved_hides (X := (Keyed.InBatches.Any.heard passes.toPasses (providers _ passes.toPasses)).byKey) (Q := (placings _ passes.toPasses).seats fun ρ => (fun pp : PublicParameters => fun ρ : pp.Name => (pp.publicFiles ρ).allows) _ ρ) (P := (roomKeys passes.toPasses (providers _ passes.toPasses) :))
    faithful (room := fun mode l => Keyed.Any.PublicParameters.Admitted _ mode (l.map Asked.client)) (fun _ _ _ _ y => ⟨trivial, y⟩) (group := fun _ => ()) (Batched.byKey_hides (k _ passes))
  refine Proof.narrow y (fun ρ b ⟨_, t⟩ r le => ?_) fun _ _ _ _ => dif_pos passes.toPasses
  dsimp only; rw [List.map_map]; exact t r le
theorem fixed (law : placings.BySizes) (one : ∀ pp passes, (placings pp passes).OneChoice) (pp ρ data data') (b b' : BatchOf Request) (room : (onBatches placings).room pp ρ b.requests) (_ : (onBatches placings).room pp ρ b'.requests)
    (e : heard placings pp ρ data b = heard placings pp ρ data' b') : table placings pp ρ data b = table placings pp ρ data' b' := by
  obtain ⟨passes, -⟩ := room
  obtain ⟨u, v⟩ := Prod.mk.inj e
  simp only [table, dif_pos passes] at v ⊢
  exact Proof.table (bit := heardAt passes data b) (bit' := heardAt passes data' b') (law pp passes) u (fun r le => congrArg _ (one pp passes _ _ r le)) (fun r le => congrArg _ (one pp passes _ _ r le)) v
end Any

/-! ## What is heard -/

open Keyed.InBatches in
/-- **With whole slots it follows the marked requests and the secrets alone**; and where the check passes, a valid reply in a batch with room is heard with its verdict. -/
theorem whatIsHeard : (∀ files : PublicFiles, ¬files.shared → ∀ places places' w s (b b' : BatchOf Asked), b.marked = b'.marked → heardAt files places w s b = heardAt files places' w s b') ∧
    ∀ (pp : Keyed.OneSetup.PublicParameters) (_ : pp.Passes) places w s (b : BatchOf Asked), pp.files.Admitted places (b.requests.map Asked.client) → ∀ (i : ℕ) m, b.marked[i]? = some m → let text := m.1.score :: m.1.words
      ∃ bits, (heardAt pp.files places w s b)[i]? = some (decide (pp.files.ValidOutput w text m.1.reply), bits) ∧ (pp.files.ValidOutput w text m.1.reply → pp.files.IsVerdict w s text m.1.reply bits) := by
  refine ⟨fun files whole places places' w s b b' e => ?_, fun pp passes places w s b ok i m e => ⟨_, (List.getElem?_map ..).trans (congrArg _ e), fun valid => ?_⟩⟩
  · obtain ⟨_, _, _ | _⟩ := files; swap; · exact absurd rfl whole
    rw [heardAt, heardAt, ← e]
    refine List.map_congr_left fun m mem => ?_
    simp only [PublicFiles.wholeVerdict, Keyed.AsRun.Proof.textAt (Keyed.InBatches.Proof.client_at mem), Keyed.AsRun.Proof.textAt (Keyed.InBatches.Proof.client_at (e ▸ mem))]
  · have sits := Keyed.InBatches.Proof.client_at (List.mem_of_getElem? e)
    obtain ⟨P, -⟩ := Keyed.OneSetup.Proof.served passes w
    have k := (Final.Proof.shownRight P w s _ _ ok m.2 ((List.getElem?_eq_some_iff.1 sits).1.trans_le (Keyed.AsRun.Proof.short ok))).2
    rw [Keyed.AsRun.Proof.textAt sits] at k; exact k valid
/-- **The same in rooms and under any keys**, also first rooms, for a batch that fits the provider's tables. -/
theorem whatIsHeard_inRooms : (∀ kinds, ∀ (rooms : Final.Rooms kinds) (C : rooms.Staff) (m : rooms.Places) (w : rooms.Weights) (s : rooms.Safeguard) (b : BatchOf Asked), let clients := b.requests.map Keyed.InBatches.Asked.client; C.troupe.Fits (w, s) m clients → ∀ x ∈ b.marked, let files := rooms.setup m.1; let text := x.1.score :: x.1.words
      files.ValidOutput (w.at m.1) text x.1.reply → files.IsVerdict (w.at m.1) (s.at m.1) text x.1.reply (files.shownAt x.2 (files.wholeVerdict m.2 (w.at m.1) (s.at m.1) (System.texts clients) x.2))) ∧
    ∀ Name, ∀ (rooms : Final.Keys Name) (C : rooms.Staff) (m : rooms.Places) (w : rooms.Weights) (s : rooms.Safeguard) (b : BatchOf Asked), let clients := b.requests.map Keyed.InBatches.Asked.client; C.troupe.Fits (w, s) m clients → ∀ x ∈ b.marked, let files := rooms.setup m.1; let text := x.1.score :: x.1.words
      files.ValidOutput (w.at m.1) text x.1.reply → files.IsVerdict (w.at m.1) (s.at m.1) text x.1.reply (files.shownAt x.2 (files.wholeVerdict m.2 (w.at m.1) (s.at m.1) (System.texts clients) x.2)) :=
  ⟨fun _ => (by
    intro rooms C m w s b _ fits x mem _ _ valid
    have sits := Keyed.InBatches.Proof.client_at mem
    have lt := (List.getElem?_eq_some_iff.1 sits).1.trans_le (fits.met []).1
    have r := (Final.Rooms.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
    have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
    have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
    erw [Guarded.bare_full (S := C.troupe.S) s] at e
    dsimp only at shown; rw [Keyed.AsRun.Proof.textAt sits] at shown
    exact Keyed.Rooms.Proof.right C (Eq.mp (congrFun₃ e _ _ _).symm (shown ((Final.Rooms.Proof.relation_iff C w m.1 m.2 _ _).2 valid)))), fun _ => (by
    intro rooms C m w s b _ fits x mem _ _ valid
    have sits := Keyed.InBatches.Proof.client_at mem
    have lt := (List.getElem?_eq_some_iff.1 sits).1.trans_le (fits.met []).1
    have r := (Final.Keys.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
    have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
    have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
    erw [Guarded.bare_full (S := C.troupe.S) s] at e
    dsimp only at shown; rw [Keyed.AsRun.Proof.textAt sits] at shown
    exact Keyed.Any.Proof.right C (Eq.mp (congrFun₃ e _ _ _).symm (shown ((Final.Keys.Proof.relation_iff C w m.1 m.2 _ _).2 valid))))⟩
omit [Lifetime] in
/-- A rule names one choice of places. With lawsExist the premises of the tops can be met. -/
theorem oneChoice {Mode Room : Type} {room : Mode → Room} {placing : Placing room} (rule : placing.draws = 0) : placing.OneChoice := fun _ _ _ le => by rw [rule] at le; rw [Nat.le_zero.1 le]

/-! ## The tops -/

/-- **One setup.** Under every law the table of places is declared, with what is heard at each; under a law that follows the sizes and names one choice of places, the sizes and what is heard. -/
theorem hidesFromAnyClients (planner : Keyed.OneSetup.Planner) (placings : OneSetup.Placings) : let Hides providers ζ := (let X := OneSetup.scheme providers placings planner; let S := OneSetup.hearing providers placings planner
      X.HidesFromAnyClients (OneSetup.table placings) S ζ ∧ (placings.BySizes → (∀ pp passes, (placings pp passes).OneChoice) → X.HidesFromAnyClients (OneSetup.heard placings) (S.toldLess (OneSetup.table placings) (OneSetup.heard placings)) ζ))
    (∀ rules, Hides (OneSetup.byRule rules) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ runs, Hides (OneSetup.fromKeys runs) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  have both {providers ζ} (k : (OneSetup.scheme providers placings planner).HidesFromAnyClients (OneSetup.table placings) (OneSetup.hearing providers placings planner) ζ) := And.intro k fun law one => k.toldLess (OneSetup.fixed law one)
  ⟨fun rules => both (OneSetup.hides planner fun pp passes => Keyed.InBatches.OneSetup.hidesAny passes (Keyed.InBatches.OneSetup.Proof.heard passes.formed (rules pp passes.toPasses)) Keyed.InBatches.Proof.back),
    fun runs => both (OneSetup.hides planner fun pp passes => let run := runs pp passes.toPasses; Keyed.InBatches.OneSetup.hidesAny passes (Keyed.InBatches.OneSetup.Proof.heardFromKeys passes.formed run.rules run.keys) Keyed.AsRun.Proof.back)⟩
/-- **Rooms.** -/
theorem hidesFromAnyClients_forRooms (planner : Keyed.Rooms.Planner) (placings : Rooms.Placings) : let Hides providers ζ := (let X := Rooms.scheme providers placings planner; let S := Rooms.hearing providers placings planner
      X.HidesFromAnyClients (Rooms.table placings) S ζ ∧ (placings.BySizes → (∀ pp passes, (placings pp passes).OneChoice) → X.HidesFromAnyClients (Rooms.heard placings) (S.toldLess (Rooms.table placings) (Rooms.heard placings)) ζ))
    (∀ rules, Hides (Rooms.byRule rules) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ runs, Hides (Rooms.fromKeys runs) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  have both {providers ζ} (k : (Rooms.scheme providers placings planner).HidesFromAnyClients (Rooms.table placings) (Rooms.hearing providers placings planner) ζ) := And.intro k fun law one => k.toldLess (Rooms.fixed law one)
  ⟨fun rules => both (Rooms.hides planner fun pp passes => Keyed.InBatches.Rooms.hidesAny passes (Keyed.InBatches.Rooms.Proof.heard passes (rule := rules pp passes.toPasses)) Keyed.InBatches.Proof.back),
    fun runs => both (Rooms.hides planner fun pp passes => let run := runs pp passes.toPasses; Keyed.InBatches.Rooms.hidesAny passes (Keyed.InBatches.Rooms.Proof.heardFromKeys passes (rules := run.rules) run.keys) Keyed.AsRun.Proof.back)⟩
/-- **Any keys.** -/
theorem hidesFromAnyClients_forAnyKeys (planner : Keyed.Any.Planner) (placings : Any.Placings) : let Hides providers ζ := (let X := Any.scheme providers placings planner; let S := Any.hearing providers placings planner
      X.HidesFromAnyClients (Any.table placings) S ζ ∧ (placings.BySizes → (∀ pp passes, (placings pp passes).OneChoice) → X.HidesFromAnyClients (Any.heard placings) (S.toldLess (Any.table placings) (Any.heard placings)) ζ))
    (∀ rules, Hides (Any.byRule rules) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ runs, Hides (Any.fromKeys runs) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  have both {providers ζ} (k : (Any.scheme providers placings planner).HidesFromAnyClients (Any.table placings) (Any.hearing providers placings planner) ζ) := And.intro k fun law one => k.toldLess (Any.fixed law one)
  ⟨fun rules => both (Any.hides planner fun pp passes => Keyed.InBatches.Any.hidesAny passes (Keyed.InBatches.Any.Proof.heard passes (rule := rules pp passes.toPasses)) Keyed.InBatches.Proof.back),
    fun runs => both (Any.hides planner fun pp passes => let run := runs pp passes.toPasses; Keyed.InBatches.Any.hidesAny passes (Keyed.InBatches.Any.Proof.heardFromKeys passes (rules := run.rules) run.keys) Keyed.AsRun.Proof.back)⟩
end KL.Arch.InBatches
