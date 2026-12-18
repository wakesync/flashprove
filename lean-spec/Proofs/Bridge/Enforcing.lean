-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Stated.Enforcing
import Proofs.Bridge.Stated.EnforcingRestricted
import Proofs.Bridge.EnforcingLemmas
import Proofs.Bridge.Checks
import Proofs.Bridge.Middle.EnforcingStated
import Proofs.Bridge.Forms
import Proofs.Extra.SlotsIdle
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesRestricted
import Proofs.Family.PublishedGamesRunning
import Proofs.Family.PublishedGamesSlots
/-! The theorems on enforced bounds and opened slots, from their earlier forms. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Statements Statements.Bridge Statements.Surface

theorem Bridge.publishedSlotOpeningIsZeroKnowledge : delta% New.publishedSlotOpeningIsZeroKnowledge := slots_same.1 fun files n => by
  intro P
  rw [show P.IsValid = _ from valid_eq _ n.spec_eq]
  intro b c
  obtain ⟨S, k⟩ := Bridged.publishedSlotOpeningIsZeroKnowledge files n.old b.chosen (n.covers_iff.1 c)
  refine ⟨S.pull oldKeys, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨complete, hidden⟩ := k x m
  let a := slotsAlike ((Statements.publishedProtocols files).protocol n.old).IsValid x.provers x.join b
  refine ⟨fun h y published steps r => ?_, fun s => a.hidesIn new_old generateKeys_eq (hidden.1 s), fun u => a.hidesIn new_old generateKeys_eq (hidden.2 u)⟩
  obtain ⟨t, j, session, e, view, v, w⟩ := (a.runs' ..).subset r
  cases w
  have := complete h _ (made h) t j session view v
  rw [e] at this
  exact openedPass_iff.2 this

theorem Bridge.publishedBoundEnforcingProversAreZeroKnowledge : delta% New.publishedBoundEnforcingProversAreZeroKnowledge := enforcing_same.1 fun files n => by
  intro P
  rw [show P.IsCorrectlyScored = _ from scored_eq _ n.spec_eq]
  intro b c
  obtain ⟨S, same, k⟩ := Bridged.publishedBoundEnforcingProversAreZeroKnowledge files n.old b.chosen (n.covers_iff.1 c)
  refine ⟨S.pull oldKeys, same, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨complete, hidden⟩ := k x m
  let a := enforcingAlike ((Statements.publishedProtocols files).protocol n.old).IsCorrectlyScored x.provers x.join b
  exact ⟨fun t => ⟨(a t).bound (complete t).1, fun h y _ _ _ r => instructionsPass_iff.2 ((complete t).2 h _ (made h) ⟨y, trivial⟩ _ _ _ (((a t).runs' ..).subset r))⟩,
    fun s => (a s).hidesAll new_old generateKeys_eq (hidden.1 s), fun u => (a _).hidesAll new_old generateKeys_eq (hidden.2 u)⟩

theorem Bridge.restrictedBoundEnforcingProversAreZeroKnowledge [∀ n : Published, n.Expands] : delta% New.restrictedBoundEnforcingProversAreZeroKnowledge := restricted_same.1 fun files n r => by
  intro P
  rw [show P.IsCorrectlyScored = _ from scored_eq _ n.spec_eq]
  intro b c
  obtain ⟨S, same, k⟩ := Bridged.restrictedBoundEnforcingProversAreZeroKnowledge files n.old (n.restricted_iff.2 r) b.chosen (n.covers_iff.1 c)
  refine ⟨S.pull oldKeys, same, ?_⟩
  rintro _ ⟨⟨H, Q⟩, m, rfl⟩
  obtain ⟨complete, hidden⟩ := k H Q m
  let a t := restrictedAlike ((Statements.publishedProtocols files).protocol n.old).IsCorrectlyScored H (fun ρ _ => ρ) b t Q
  exact ⟨fun t => ⟨(a t).bound (complete t).1, fun h y _ _ _ r => instructionsPass_iff.2 ((complete t).2 h _ (made h) ⟨y, trivial⟩ _ _ _ (((a t).runs' ..).subset r))⟩,
    fun s => (a s).hidesAll new_old generateKeys_eq (hidden.1 s), fun u => (a _).hidesAll new_old generateKeys_eq (hidden.2 u)⟩

theorem Bridge.publishedLateSlotOpeningIsZeroKnowledge : delta% New.publishedLateSlotOpeningIsZeroKnowledge := late_same.1 fun files n => by
  intro protocol P bitsAt
  rw [show protocol.IsCorrectlyScored = _ from scored_eq _ n.spec_eq]
  let P₀ := (Statements.publishedProtocols files).protocol n.old
  have k b c := Bridged.publishedLateSlotOpeningIsZeroKnowledge files n.old (ProofBound.chosen b) (n.covers_iff.1 c)
  refine ⟨fun p x => ?_, fun b c => ?_⟩
  · rw [show protocol.spec = _ from n.spec_eq]; exact (k _ ⟨le_rfl, le_rfl⟩).1 p _ _
  obtain ⟨-, runs, S, same, hidden⟩ := k b c
  refine ⟨?_, S.pull oldKeys, same, ?_⟩ <;> rintro _ ⟨x, m, rfl⟩
  · intro t
    let a := openingAlike P₀.IsCorrectlyScored x.provers x.join b t
    refine ⟨a.bound (runs x m t).1, fun h y named C first proofs r => ?_⟩
    obtain ⟨u, v⟩ := (runs x m t).2 h _ (made h) ⟨y, trivial⟩ named C first proofs ((a.runs' ..).subset r)
    refine ⟨((enforcingAlike P₀.IsCorrectlyScored x.provers x.join b t).runs' ..).superset u, ?_⟩
    simp only [P, protocol, Surface.publishedProtocols, checkWithoutMessages_eq]
    exact v
  · let a := openingAlike P₀.IsCorrectlyScored x.provers x.join b
    exact ⟨fun s => (a s).hidesAll new_old generateKeys_eq ((hidden x m).1 s), fun u => (a _).hidesAll new_old generateKeys_eq ((hidden x m).2 u)⟩

theorem Bridge.disclosingAndOpeningNeedNoQueries : delta% New.disclosingAndOpeningNeedNoQueries := fun P IsValid bitsAt H b t => by
  have idle keys s y u : ((P.boundEnforcingProver IsValid H b t).prove keys s (.inr y) u).QueryBound 0 := by
    obtain ⟨_, _, log⟩ := s; obtain ⟨i, _, _, _⟩ := y
    unfold HolographicIOP.boundEnforcingProver; dsimp only
    rcases log[i]?.join with _ | ⟨_, _, _⟩ <;> trivial
  refine ⟨Proofs.Extra.Idle.works (Z := (P.boundEnforcingProver IsValid H b t).old) idle fun (_, _) _ _ _ a => a.1, ?_, ?_⟩
  · rintro keys s ((y | y) | ⟨i, _, _, _⟩) m u
    · exact (m ⟨y, rfl⟩).elim
    · exact idle keys s y u
    · obtain ⟨_, _, log⟩ := s
      unfold HolographicIOP.slotOpeningProver HolographicIOP.boundEnforcingProver; dsimp only
      rcases log[i]?.join with _ | ⟨_, _, _⟩ <;> trivial
  · rintro ⟨_, _⟩ l y m u a
    obtain ⟨y, rfl⟩ := not_not.1 m
    exact ENat.natCast_lt_natCast.2 (by convert (Proofs.Extra.Idle.twice l).trans_lt a.1)

theorem Bridge.missingProofsAreRejected : delta% New.missingProofsAreRejected := by
  refine ⟨fun P h r => ?_, ?_⟩
  · obtain ⟨P, rfl⟩ := slim_onto P
    obtain ⟨a, b⟩ := Bridged.missingProofsAreRejected.1 P h r
    exact ⟨fun C C' π (s, o) e u => (by rw [Check.Passes, all_old, a C C' _ o e] at u; cases u), fun p key cm cm' _ _ (_, _) => b p key cm cm' ⟨_, _, [], _, _⟩ rfl⟩
  rintro ⟨c, P, _, _, _⟩ par ⟨-, ⟨place, -, -, shape⟩, -⟩ IsValid H bound x earlier p kept Z
  rw [List.unzip_eq_map]
  intro room apart each
  let B := par.shape (P.indexOf p)
  let ok (i : ℕ) (r : ProofRequest) : Prop :=
    (let y := request (0 :: r.prompt) r.output
      if B.track = 1 then B.WellFormedFor y else B.WellFormedFor y → (place p).start (i + (y.text.length + B.question - 1) / 32) = i) ∧
    (P.WellFormed r.prompt r.output → ProofRequest.WellFormed ⟨r.prompt, r.output, 0, 0⟩ c.spec (par.longest (P.indexOf p))) ∧
    if P.WellFormed r.prompt r.output then IsValid x r else r.score = 0
  have reads (l : List ProofRequest) : (P.Admitted p (l.map fun r => (r.prompt, r.output)) ∧ ∀ r ∈ l, if P.WellFormed r.prompt r.output then
      IsValid x r else r.score = 0) ↔ l.length ≤ B.usableSlots ∧ ∀ i, ∀ r ∈ l[i]?, ok i r := by
    refine (and_congr_left' ((shape p).2 _)).trans ?_
    simp only [Statements.Bridge.room_decoded, List.length_map, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, List.mem_map, forall_exists_index, and_imp]
    refine ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, fun i r m => ⟨b i _ _ r m rfl, c _ _ r (List.mem_of_getElem? m) rfl, d r (List.mem_of_getElem? m)⟩⟩,
      fun ⟨a, b⟩ => ⟨⟨⟨a, ?_⟩, ?_⟩, fun r m => let ⟨i, e⟩ := List.getElem?_of_mem m; (b i r e).2.2⟩⟩
    · rintro i _ _ r m ⟨⟩; exact (b i r m).1
    · rintro _ _ r m ⟨⟩; obtain ⟨i, e⟩ := List.getElem?_of_mem m; exact (b i r e).2.1
  obtain ⟨l, fine, has⟩ := Proofs.Further.Testing.together B.usableSlots ok kept apart fun item m =>
    let ⟨l, _, _, k⟩ := each item m; let ⟨a, b, c⟩ := k p _ rfl; ⟨l, (reads l).1 ⟨a, b⟩, (c item.1 item.2 (.head _)).1⟩
  refine ⟨l, room, nofun, ?_⟩
  rintro _ _ ⟨⟩
  exact ⟨((reads l).2 fine).1, ((reads l).2 fine).2, fun i r m => ⟨has _ m, let ⟨_, _, _, k⟩ := each _ m; ((k p _ rfl).2.2 i r (.head _)).2⟩⟩
