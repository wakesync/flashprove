-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsServe.lean: statements 4 to 6 for several rooms on one copy. -/
import KL.RoomsServe
import KL.FinalRooms
import KL.FinalLearned
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
/-- **5 with a told pick.** The simulator is also told the room and places that the provider picked, which may follow the secrets and all texts of the batch. Weaker form: the simulator reads the provider's rule for its tables; see Rooms.Keyed.routinesServe. -/
theorem zeroKnowledge_withAToldPick [Lifetime] (provider : rooms.Provider) (budget) (renews : provider.Renews budget) (safeguard weights) :
    ZeroKnowledgeBy (provider.simulator budget) (provider.service budget safeguard weights) (provider.leak safeguard weights) provider.limits (Lifetime.error (2 ^ 51)) :=
  Proof.hides provider budget renews safeguard weights (Proof.picks provider _ _)
/-- **5 for clients alone**, with the pick told. Weaker form: the simulator reads the provider's rule for its tables. -/
theorem zeroKnowledgeForClients [Lifetime] (provider : rooms.Provider) (budget) (renews : provider.Renews budget) (safeguard weights) :
    ZeroKnowledgeBy ((provider.simulator budget).toldThrough (fun _ => id) fun _ => none) (provider.service budget safeguard weights) (provider.clientLeak safeguard weights) { provider.limits with parts := 0 } (Lifetime.error (2 ^ 51)) :=
  withoutParts (I := rooms.interface) (limits := { provider.limits with parts := 0 }) rfl none fun run => zeroKnowledge_withAToldPick provider budget renews safeguard weights
    ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩
/-- If each batch is proved in the room asked for, watchers without slots can't tell secrets apart at equal rooms, places and renewals. Weaker form: all runs fill their tables by one rule. -/
theorem alikeToWatchers [Lifetime] (staff : rooms.Staff) (budget) (renews : staff.Renews budget) (safeguard safeguard' weights weights') : let provider := staff.asAsked; let limits := { provider.limits with parts := 0 }
    AlikeToWatchers (provider.service budget safeguard weights) (provider.service budget safeguard' weights') limits limits (Lifetime.error (2 ^ 51) + Lifetime.error (2 ^ 51)) := by
  have k := (zeroKnowledgeForClients staff.asAsked budget renews safeguard weights).lookAlike (zeroKnowledgeForClients staff.asAsked budget renews safeguard' weights')
  refine fun run run' a n none none' same => k run run' a n fun view => ?_
  have := same view
  cases e : run.scheduler view <;> cases e' : run'.scheduler view <;> simp only [e, e', Option.map_none, Option.map_some, reduceCtorEq] at this ⊢
  have x := none _ _ e; have y := none' _ _ e'; rename_i b b'
  simp only [Provider.clientLeak, Provider.leak, PMF.pure_map, Final.Provider.numbers, Option.some.inj this, x, y, nobody x, nobody y, List.map_nil]
  cases b'.mode <;> rfl
/-- Plans give a staff; where a further statement fixes parts, weights must exist. A total room fits all admitted batches at all secrets; first rooms are shown to fit at one pair of secrets only. -/
theorem nothingIsEmpty (plans first) (planned : rooms.Planned plans first) (some : (rooms.setup 0).Unfixed 0 ∨ Nonempty rooms.Weights) (endTokens) : ∃ staff : rooms.Staff, (staff.plans = plans ∧ staff.first = first ∧ staff.endTokens = endTokens) ∧ (¬first 0 ∧ 2 ^ 13 ≤ staff.serves) ∧
    (∀ weights safeguard places requests, staff.Admitted places requests → staff.Fits weights safeguard places requests) ∧
    ∃ weights safeguard, ∀ (places : rooms.Places) requests, (rooms.setup places.1).Admitted places.2 (requests.map (withClass 0)) → staff.Fits weights safeguard places requests := by
  obtain ⟨total, each⟩ := Proof.sizes planned
  obtain ⟨many, ⟨W, h⟩, m, -⟩ := Proof.total (rooms.setup 0) some (Bool.eq_false_iff.2 total ▸ (each 0).2); let staff : rooms.Staff := ⟨plans, first, planned, W, h, 0, endTokens, 0, m⟩
  obtain ⟨x, k⟩ := Proof.somewhere staff
  exact ⟨staff, ⟨rfl, rfl, rfl⟩, ⟨total, many⟩, Proof.fits staff, x.1, x.2, fun i l v => k i _ (Final.Proof.classes _ _ l (fun _ => 0) _ v)⟩
/-- **First, else total.** If places in a first room stand for places in a total room on the same terms, the provider may try any such first, and each text has a seat. -/
theorem firstElseTotal (staff : rooms.Staff) (standsFor tried : rooms.Places → rooms.Places) (sameTerms : ∀ places, (rooms.files (standsFor places).1).schedules.terms = (rooms.files places.1).schedules.terms)
    (total : ∀ places, ¬staff.first (standsFor places).1) (stands : ∀ places, ¬staff.first places.1 → standsFor places = places ∧ standsFor (tried places) = places) :
    (∃ provider : rooms.Provider, provider.toStaff = staff ∧ provider.standsFor = standsFor ∧
      ∀ weights safeguard asked requests, provider.pick weights safeguard asked requests = if staff.Fits weights safeguard (tried asked) requests then tried asked else asked) ∧ ∃ seat, staff.Seats seat := by
  let provider : rooms.Provider := ⟨staff, standsFor, sameTerms, fun w s i l => if staff.Fits w s (tried i) l then tried i else i, fun w s i l h => by
    dsimp only; split; exacts [⟨(stands i h.1).2, .inr ‹_›⟩, ⟨(stands i h.1).1, .inl rfl⟩]⟩
  choose m alone using fun i => (Proof.total (rooms.setup (standsFor i).1) (.inr ⟨Weights.at staff.tables.model.blank _⟩) (Bool.eq_false_iff.2 (total i) ▸ ((Proof.sizes staff.accepted).2 _).2)).2.2
  have : Nonempty rooms.Places := ⟨staff.somePlaces⟩
  refine ⟨⟨provider, rfl, rfl, fun _ _ _ _ => rfl⟩, fun x => ⟨_, m (Classical.epsilon fun i => (rooms.setup i.1).WellFormed x.1 x.2)⟩, fun x j fit => ?_⟩
  have k := (congrFun₂ (Proof.formed provider _) ..).mpr (Classical.epsilon_spec (p := fun i : rooms.Places => (rooms.setup i.1).WellFormed x.1 x.2) ⟨⟨j, (Final.Proof.facts _).2.1.some⟩, fit⟩)
  exact ⟨total _, k, alone _ _ _ k⟩
/-- If each room has a total one on its terms, as klr checks, each text has a seat. -/
theorem seatsOfTotals (staff : rooms.Staff) (totals : ∀ room, ∃ total, ¬staff.first total ∧ (rooms.files total).schedules.terms = (rooms.files room).schedules.terms) : ∃ seat, staff.Seats seat := by
  choose t a b using totals
  exact (firstElseTotal staff (fun i => if staff.first i.1 then ⟨t i.1, (Final.Proof.facts _).2.1.some⟩ else i) id (fun i => by split; exacts [b i.1, rfl]) (fun i => by split; exacts [a i.1, ‹_›]) fun i n => ⟨if_neg n, if_neg n⟩).2
set_option maxHeartbeats 500000 in
theorem Proof.formedAt (setup : Setup) {X most} (ok : Cards.Rooms.passing setup.schedules setup.certificates setup.layout setup.oneTimeNames setup.batchNames X most setup.shared false (setup.further.map (·.1))) :
    Bridge.Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = [] := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, F, shared⟩, yes, _⟩ := setup; replace ok := (of_decide_eq_true ok).2
  unfold PublicFiles.Accepted at yes; rw [Final.Proof.ahead_eq] at yes; obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes; replace h := (before_ok h).2.2.2.2
  rcases F with _ | ⟨F, a⟩ <;> cases shared <;> first | replace ok := of_decide_eq_true ok | skip
  all_goals replace ok := List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2); have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1; refine ⟨?_, ok.2⟩
  · exact pair_format T.unfed L r ok.1
  · exact shared_format T.unfed L r ok.1
  · replace r : F.allFaults T.unfed L once batch = [] := (F.thin_faults T L once batch false).symm.trans r
    exact Says.Further.formed (T := T.unfed) r (List.append_eq_nil_iff.1 ok.1).1
  replace r : F.sharedFaults T.thin.unfed L once batch = [] := r; rw [Final.Proof.unthin] at r
  exact Says.Further.formed_shared (T := T.unfed) r (List.append_eq_nil_iff.1 ok.1).1
/-- All tensors in the function's format are, on the layout's axes, weights of the rooms. -/
theorem everyTensorInTheFormat (staff : rooms.Staff) (checked : pairOnto (rooms.files 0).schedules (rooms.files 0).layout = []) (unfixed : (rooms.setup 0).Unfixed 0) (function) (member : function ∈ (rooms.setup 0).functions[0]?) (tensors : Spec.Tensors)
    (small : ∀ layer name place, 2 * |tensors layer name place| < Spec.prime) (format : function.branch.Format tensors) :
    ∃ weights : (rooms.setup 0).Weights, weights.function = some function ∧ Agree ((rooms.files 0).layout.laid.getD 0 []) weights.tensors tensors := by
  obtain ⟨total, each⟩ := Proof.sizes staff.accepted
  obtain ⟨f, b⟩ := Proof.formedAt (rooms.setup 0) (Bool.eq_false_iff.2 total ▸ (each 0).2)
  obtain ⟨z, -⟩ := pair_blank _ _ b 0 Lineup.length_members.1; obtain ⟨x, e, -, k⟩ := pair_onto _ _ f checked z member small format
  exact ⟨Final.Proof.loose (rooms.setup 0) x.1 ((congrArg _ e).mpr unfixed), (congrArg ((rooms.setup 0).functions[·]?) e).trans member, k⟩
section
variable {rooms : Rooms fun _ => false} (staff : rooms.Staff) (one : ∀ room other, (rooms.files other).schedules.terms = (rooms.files room).schedules.terms → staff.first other = staff.first room → other = room)
include one
omit rooms staff one in
/-- **The pick tells one bit** at whole slots or with a classifier, where klr has found at most one first room on each room's terms: the room asked for, or its first. Without first rooms it tells nothing. -/
theorem pickIsOneBit {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) (whole : ∀ room : Fin (rooms.last + 1), kinds room → (rooms.files room).schedules.spans = 0)
    (one : ∀ room other, (rooms.files other).schedules.terms = (rooms.files room).schedules.terms → staff.first other = staff.first room → other = room) (provider : rooms.Provider) (same : provider.toStaff = staff) (asked) : ∃ other, (other = asked ∨ staff.first other.1) ∧ ∀ weights safeguard requests, staff.Admitted asked requests →
    provider.pick weights safeguard asked requests = asked ∨ provider.pick weights safeguard asked requests = other := by
  subst same
  have terms w s l (h : provider.Admitted asked l) : (rooms.files (provider.pick w s asked l).1).schedules.terms = (rooms.files asked.1).schedules.terms := by rw [← provider.sameTerms, (provider.picks w s asked l h).1]
  have room {a b : rooms.Places} (e : a.1 = b.1) : a = b := by obtain ⟨i, a⟩ := a; obtain ⟨_, b⟩ := b; cases e; exact congrArg _ (Final.Proof.onePlace (files := (rooms.setup i).toPublicFiles) (whole i) a b)
  have plain w s l (h : provider.Admitted asked l) (n : ¬provider.first (provider.pick w s asked l).1) := room (one _ _ (terms w s l h) ((Bool.eq_false_iff.2 n).trans (Bool.eq_false_iff.2 h.1).symm))
  refine (em (∃ x : rooms.Places, provider.first x.1 ∧ (rooms.files x.1).schedules.terms = (rooms.files asked.1).schedules.terms)).elim (fun ⟨x, a, b⟩ => ⟨x, .inr a, fun w s l h => ?_⟩)
    fun no => ⟨asked, .inl rfl, fun w s l h => .inl (plain w s l h fun y => no ⟨_, y, terms w s l h⟩)⟩
  exact (em _).symm.imp (plain w s l h) fun y => room (one _ _ ((terms w s l h).trans b.symm) (y.trans a.symm))
end
end KL.Final.Rooms
