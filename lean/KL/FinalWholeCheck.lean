-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalWholeCheck.lean: klr's yeses give the premises of 1 to 3 and 6 for kits on one commitment to the weights, and nothing is empty. -/
import KL.FinalWhole
namespace KL.Final.Beside
open KL.Klv KL.Klp.Rooms VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped Classical
/-- Seats in each kit give seats, at any choice of a kit that takes the text; there is such a choice. -/
theorem seatsOfKits {J : Beside} (seat : ∀ kit, _ → (J.sets kit).Places) (seats : ∀ kit, (J.site kit).provider.Seats (seat kit)) :
    let Takes (pick : List Token × List Token → _) := ∀ text, Sets.Takes J.sets text.1 text.2 → ∃ room, ((J.sets (pick text)).setup room).WellFormed text.1 text.2
    (∀ pick, Takes pick → Seats fun text => ⟨pick text, seat _ text⟩) ∧ ∃ pick, Takes pick :=
  ⟨fun _ k x t => (k x t).elim (seats _ x), fun x => Classical.epsilon fun kit => ∃ room, ((J.sets kit).setup room).WellFormed x.1 x.2, fun _ => Classical.epsilon_spec⟩
/-- **The client's pick is kept**: however numbers name kits and rooms, a request is proved where it asks if that room is total and takes it, else at a seat of its text. -/
theorem seatsAsAsked {J : Beside} (asked : ℕ → Σ kit, (J.sets kit).Room) {seat : J.Seat} (seats : Seats seat) : ∃ seating : J.Seating, ∀ number, Seats (seating number) ∧ ∀ text, let kit := (asked number).1; let room := (asked number).2
    if ¬(J.site kit).provider.first room ∧ ((J.sets kit).setup room).WellFormed text.1 text.2 then ∃ places, seating number text = ⟨kit, room, places⟩ else seating number text = seat text := by
  choose m alone using fun i r (total : ¬(J.site i).provider.first r) => (Rooms.Proof.total ((J.sets i).setup r) (.inr ⟨Rooms.Weights.at (J.site i).provider.tables.model.blank _⟩) (Bool.eq_false_iff.2 total ▸ ((Rooms.Proof.sizes (J.site i).provider.accepted).2 _).2)).2.2
  refine ⟨fun n x => if h : ¬(J.site _).provider.first (asked n).2 ∧ ((J.sets _).setup (asked n).2).WellFormed x.1 x.2 then ⟨_, _, m _ _ h.1⟩ else seat x, fun n => ⟨fun x t => ?_, fun x => ?_⟩⟩
  · let Q (y : Sets.Places J.sets) := ¬(J.site y.1).provider.first y.2.1 ∧ ((J.sets y.1).setup y.2.1).WellFormed x.1 x.2 ∧ ((J.sets y.1).setup y.2.1).Admitted y.2.2 [⟨0, x.1, x.2⟩]
    show Q (dite ..); split; swap; · exact seats x t
    rename_i h; exact ⟨h.1, h.2, alone _ _ _ _ _ h.2⟩
  dsimp only; split; exacts [⟨_, rfl⟩, rfl]
/-- **Kits with first rooms have a stand-in**: weights at which all first programs have tables. -/
theorem someQuiet {J : Beside} (one : Sets.OneFrame J.sets) : ∃ weights : J.Weights, ∀ safeguards, Quiet (secrets safeguards weights) := by
  by_cases c : ∃ j r, (J.site j).provider.first r; swap
  · exact ⟨(Sets.spread one 0 (J.site 0).provider.tables.model.blank).choose, fun _ i r k => absurd ⟨i, r, k⟩ c⟩
  obtain ⟨j, r, k⟩ := c; obtain ⟨w, q⟩ := Rooms.Proof.quiet (J.site j).provider.toStaff; obtain ⟨all, rfl⟩ := Sets.spread one j w
  refine ⟨all, fun _ i s u => ?_⟩
  obtain ⟨_, v⟩ := Rooms.Proof.quiet (J.site i).provider.toStaff
  rw [show (secrets _ all i).1.1 = (all.1 j).1 from (all.2 i).trans (all.2 j).symm]
  exact Sets.Proof.hushed one (q r k) (v s u)
section
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Line}
  (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
  (budget : Fin (last + 1) → LinkBudget) (batches : ∀ kit, (budget kit).batches ≤ min (lines kit 0).serves (2 ^ 15)) (yes : beside (List.ofFn fun kit => (lines kit 0, (budget kit).links))) (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch)
  (kept : Sets.Kept sets) (endTokens : Fin (last + 1) → ClientRequest → List Token)
include lined fit batches yes free kept
/-- **Behind klv's keep of each room (keptAndLined_giveRooms), klr's «alike» and «plans fit» for each kit, and klr beside**: kits without fixed parts, within the printed numbers and each with a safeguard's commitment
of its own, meet all premises of 1 to 6, short of a collision; some statements also ask for one function. Weights exist, and under any weights each room has texts in the language of its function and texts outside it. -/
theorem checkedWhole :
    Sets.OneFrame sets ∧ (∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit, (∀ room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧ (staff kit).endTokens = endTokens kit ∧ 2 ^ 13 ≤ (lines kit 0).serves) ∧
      let J : Beside := ⟨last, last + 1, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, id, id, fun _ => rfl, alike⟩
      J.HasRoom ∧ (∀ kit, ∃ seat, (staff kit).Seats seat) ∧ Nonempty (J.Tables × J.Safeguards) ∧ (∀ (tables : J.Tables) safeguards weights, Tied tables (secrets safeguards weights)) ∧
        ∃ weights : J.Weights, ∀ safeguards, Quiet (secrets safeguards weights)) ∧
    Nonempty (Sets.Weights sets) ∧ ∀ weights kit room, let Takes (text : List Token × List Token) := ((sets kit).setup room).WellFormed text.1 text.2
      (∃ text, Takes text ∧ Sets.ValidAs sets kit weights text.1 text.2) ∧ ∃ text, Takes text ∧ ¬Sets.ValidAs sets kit weights text.1 text.2 := by
  have k kit := roomsChecker_givesStaff (sets kit) (lined kit) (fit kit)
  choose staff a b c using fun kit => (k kit).1 (.inl (free kit 0)) (endTokens kit)
  obtain ⟨alike, room⟩ := checked (fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩) id id (fun _ => rfl) (fun _ _ e => by cases e; rfl) (first := (first · 0)) (fun kit => ⟨lined kit 0, (a kit).1 0⟩) batches yes
  have one := Sets.oneFrame_ofKept kept (fun kit => congrArg (·.2.2.2) (alike kit).1) free
  refine ⟨one, ⟨staff, alike, fun kit => ⟨fun r => ⟨(a kit).1 r, congrFun (a kit).2.1 r⟩, (a kit).2.2, ?_⟩, room, fun kit => Rooms.seatsOfTotals _ fun r => (a kit).2.1 ▸ ((k kit).2 r).1.1, ⟨fun _ => Member.ownTables _, fun kit => (staff kit).tables.blank⟩,
    fun T s w => (standIns T _).1 Function.injective_id w.2, someQuiet (J := ⟨last, last + 1, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, id, id, fun _ => rfl, alike⟩) one⟩, ⟨(Sets.spread one 0 (staff 0).tables.model.blank).choose⟩, fun w kit r => ?_⟩
  · obtain ⟨s, ⟨e, -⟩, ⟨-, many⟩, -⟩ := Rooms.nothingIsEmpty _ _ (staff kit).accepted (.inl (free kit 0)) (endTokens kit)
    rw [← (b kit).1]; unfold Rooms.Staff.serves at *; rwa [← e]
  have iff := (((Sets.kitsShare one kit).2 w r).2 kit rfl).2
  exact (((k kit).2 r).2.2 _).imp (.imp fun _ => (iff ..).1) (.imp fun _ v => ⟨v.1, fun y => v.2 ((iff ..).2 ⟨v.1, y⟩)⟩)
/-- **Statement 6, given these yeses**, at the soundness error of one kit, with one simulator for all weights and safeguards, for kits of one function. Honest proofs lie in total rooms. Weaker form: the simulator reads the provider's rule for its tables; see Top.isCommitAndProveArgument_forKits. -/
theorem behindThePrograms [Lifetime] (function : ∀ kit, Sets.Same sets kit 0) : ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, last + 1, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, id, id, fun _ => rfl, alike⟩; let error committerQueries proverQueries := Rooms.soundnessError (committerQueries + proverQueries)
    ((∃ seat : J.Seat, Seats seat) ∧ Nonempty (J.Tables × J.Safeguards × J.Weights)) ∧ ∃ standIn, ∀ (tables : J.Tables) safeguards, (∀ seat, Seats seat →
      IsZKCPArgWith (Sets.relation sets) (argument tables seat safeguards) (J.argumentExtractor _) (argumentSimulator tables seat standIn) 0 error J.privacyError ∧
      IsZKCPArgUnderQuotas (Single.namingCopy (Sets.relation sets)) (argumentOnCopies tables seat safeguards) (J.argumentExtractor _) (simulatorOnCopies tables seat standIn) (fun x => (seat x.1).1) (·.2) budget 0 error J.privacyErrorOnCopies) ∧
    ∀ seating : J.Seating, (∀ number, Seats (seating number)) →
      IsZKCPArgWith J.relationAsAsked (argumentFor tables seating safeguards id fun _ => 0) (J.argumentExtractor _) (simulatorFor tables seating id (fun _ => 0) (fun request _ => request) standIn) 0 error J.privacyError ∧
      IsZKCPArgUnderQuotas (Single.namingCopy J.relationAsAsked) (argumentFor tables seating safeguards Prod.fst Prod.snd) (J.argumentExtractor _) (simulatorFor tables seating Prod.fst Prod.snd Prod.mk standIn)
        (fun x => (seating.of x.1).1) (·.2) budget 0 error J.privacyErrorOnCopies := by
  obtain ⟨one, ⟨staff, alike, a, room, seats, ⟨t, g⟩, tied, w, quiet⟩, -⟩ := checkedWhole sets lined fit budget batches yes free kept fun _ _ => []
  replace one : Sets.OneModel sets := ⟨one, function⟩
  choose seat seats using seats
  refine ⟨staff, alike, fun kit => (a kit).1, ?_⟩
  intro J error
  have e : error = J.bindingError := funext₂ fun _ _ => by rw [bindingError, if_pos kept]
  obtain ⟨k, pick, takes⟩ := seatsOfKits (J := J) seat seats
  exact ⟨⟨⟨_, k pick takes⟩, ⟨t, g, w⟩⟩, secrets g w, fun T x => e ▸ ⟨fun s v => ⟨isCommitAndProveArgument one room v (tied T x) (quiet g) (tied T g w), isCommitAndProveArgument_onCopies one room v (tied T x) (quiet g) (tied T g w)⟩,
    fun _ => isCommitAndProveArgument_asAsked one room (tied T x) (quiet g) (tied T g w)⟩⟩
end
/-- **The quotas can be kept.** Whatever valid text is asked next, some valid environment keeps order and budgets, and serves it until all copies of its kit have served their share. -/
theorem quotas_inhabited {I X W PP IVK Pf K : Type} {R : IndexedRelation I X W PP} {i} (next : CommitAndProve.View 256 IVK (X × ℕ) Pf → X × W) (valid : ∀ v, R.rel i (next v).1 (next v).2) (kit : X → K) (budget : K → LinkBudget) :
    ∃ Z : ViewEnv 256 IVK (X × ℕ) W Pf, Z.IsValid (Single.namingCopy R) i ∧ (∀ v y u, Z v = some (y, u) → InTurns (kit ·.1) (·.2) budget v.sessions y) ∧
      ∀ v, let own := v.sessions.filter (kit ·.1.1 = kit (next v).1); let share := budget (kit (next v).1)
        own.length < (share.links + 1) * share.batches → own.map (·.1.2) = (List.range own.length).map (· / share.batches) → Z v = some (((next v).1, own.length / share.batches), (next v).2) := by
  choose Z a b c using fun v => Single.quota_inhabited (IVK := IVK) (Pf := Pf) (R := ⟨fun i x w => R.rel i x w ∧ x = (next v).1, R.pp⟩) ⟨valid v, rfl⟩ (budget (kit (next v).1))
  refine ⟨fun v => Z v { v with sessions := v.sessions.filter (kit ·.1.1 = kit (next v).1) }, fun v y u e => (a v _ y u e).1, fun v y u e => ?_, fun v => c v ⟨_, _, _, _⟩⟩
  have := b v _ y u e; rwa [← (a v _ y u e).2] at this
end KL.Final.Beside
