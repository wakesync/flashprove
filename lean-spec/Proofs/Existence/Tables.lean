-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRoomsServe
import Proofs.Existence.Branches
import Proofs.Setup.Admitted
import Proofs.Witnesses.Room

/-! The implementation's providers and staffs give tables that are witnesses in the page's sense. -/

noncomputable section
open scoped Classical
namespace Proofs.Existence
open Statements HashCore.F128 Proofs.Witnesses

section Kernel
variable {S : KL.Spun p128} {H : KL.PairPlans} {W : S.Witnesses}
  (few : S.once.rules.length ≤ 1 ∧ S.guard.once.rules.length ≤ 1) (meets : S.Meets H W)
include few meets

theorem branch_zero (w) : W.model.branch w = 0 :=
  Nat.lt_one_iff.1 ((meets.1 w).1.trans_le ((List.length_map _).trans_le few.1))

theorem safeBranch_zero (s r) : (W.safe s).branch r = 0 :=
  Nat.lt_one_iff.1 ((meets.2.1 s r).1.trans_le ((List.length_map _).trans_le few.2))

theorem once_exists (passes : S.passes) (x : S.Secrets) (s g) :
    ∃ σ, OnceOk S H g s (bif g then S.full x.2.1 (W.index s x) else x.1.1) σ := by
  cases g
  · exact ⟨_, (onceOk_of_meets passes meets x s).1 (branch_zero few meets _)⟩
  · exact ⟨_, (onceOk_of_meets passes meets x s).2 (safeBranch_zero few meets _ _)⟩

theorem fills_exists (passes : S.passes) (x : S.Secrets) (s) {m requests} (admits : W.admits m requests) :
    ∃ σ, Fills (S.at s) H m x.1.1 (S.full x.2.1 (W.index s x)) (Related (S.at s) m x.1.1) (KL.System.texts requests)
      (W.verdict m x (KL.System.texts requests)) σ :=
  ⟨_, fills_of_met (S := S.at s) (W := W.at s x) (x := W.load s x) passes (branch_zero few meets _) (meets.2.2 s x m requests (.inl admits))⟩
end Kernel

/-- One-time tables that obey the page's rules, if there are any. -/
def onceFor (F : KL.Final.PublicFiles) (X : KL.Klv.Scrolls) (g : Bool) (pub : Arrays Scalar) (M : List ℕ → Scalar) : Arrays Scalar :=
  Classical.epsilon fun σ => σ 5 = M ∧ (oneTimeProgramOf F X g false).Rules pub σ

theorem onceFor_spec {F : KL.Final.PublicFiles} {X : KL.Klv.Scrolls} {g s} {M : List ℕ → Scalar}
    (h : ∃ σ, OnceOk F.kernel (X.plans F.schedules.pair) g s M σ) (c) :
    let pub := (formatOf F.schedules g c).arrays s
    onceFor F X g pub M 5 = M ∧ (oneTimeProgramOf F X g false).Rules pub (onceFor F X g pub M) :=
  Classical.epsilon_spec (h.imp fun σ => (onceOk_iff F X g c s M σ).2)

theorem exists_requests (texts : List (List Token × List Token)) : ∃ requests, KL.System.texts requests = texts :=
  ⟨texts.map fun t => ⟨0, t.1, t.2⟩, by simp [KL.System.texts, Function.comp_def]⟩

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls}

theorem fixNothing_iff : files.FixNothing ↔ (files.rooms.setup 0).Unfixed 0 :=
  forall₂_congr fun _ _ => decide_eq_true_iff.symm

theorem tokensAgree (O : files.OutputsAgree) : files.TokensAgree :=
  ⟨fun i => (O.plays i).elim fun _ h => congrArg List.length h.one, O.tokens, O.firstToken⟩

theorem admitted_src {p : files.iop.BatchLayout} {requests} (h : files.iop.Admitted p (requestsOf (KL.System.texts requests))) :
    (files.rooms.setup p.1).Admitted (files.placeEquiv p.1 p.2) requests :=
  (files.src_admitted_iff p.1 p.2 requests).2 ((congrArg _ List.map_map).mp h.1)

variable (O : files.OutputsAgree) (V : files.VerdictsAgree)
include O V

theorem tables_of_witnesses [files.Faithful] (A : Accepted files contents) {W : (files.rooms.setup 0).kernel.Witnesses}
    (meets : (files.rooms.setup 0).kernel.Meets ((contents 0).plans (files.contents 0).schedules.pair) W)
    {batches : files.iop.Secrets → files.iop.BatchLayout → List (List Token × List Token) → Prop}
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts))
    (fills : ∀ secrets p requests s, batches secrets p (KL.System.texts requests) →
      ∃ σ, FillsAt contents secrets p (KL.System.texts requests) s (W.load s (src secrets)).2.1 σ) :
    ∃ T : Tables files, (∀ secrets s, T.spareRows secrets s = W.index s (src secrets)) ∧ T.AllWitnesses contents batches := by
  have few := oneBranch (files.rooms.setup 0) ((tokensAgree O).one 0)
  have some : 0 < (files.contents 0).schedules.model.part.rules.length :=
    (Nat.zero_lt_of_lt (meets.1 W.model.blank).1).trans_eq (List.length_map _)
  let T : Tables files := ⟨onceFor (files.rooms.setup 0) (contents 0),
    fun p secrets texts s => Classical.epsilon (FillsAt contents secrets p texts s (W.load s (src secrets)).2.1),
    fun secrets s => W.index s (src secrets)⟩
  refine ⟨T, fun _ _ => rfl, (areWitnesses_iff O V A some T admitted).2 fun secrets s => ⟨fun g => ?_, fun p texts b => ?_⟩⟩
  · have k := once_exists (S := (files.rooms.setup 0).kernel) few meets (Proofs.Setup.passes _) (src secrets) s g
    cases g
    · exact (onceOk_iff (files.rooms.setup 0) (contents 0) false ⊤ s _ _).1 (onceFor_spec k ⊤)
    · rw [matrix_eq]; exact (onceOk_iff (files.rooms.setup 0) (contents 0) true ⊤ s _ _).1 (onceFor_spec k ⊤)
  · obtain ⟨requests, rfl⟩ := exists_requests texts
    rw [matrix_eq]; exact Classical.epsilon_spec (fills secrets p requests s b)

theorem rows_of_provider [files.Faithful] (one : files.last = 0) (provider : KL.Final.Provider (files.rooms.setup 0))
    (same : provider.plans = contents 0) : ∃ T : Tables files,
    (∀ secrets s, T.spareRows secrets s = provider.tables.index s (src secrets)) ∧ T.AllWitnesses contents := by
  have meets := provider.meets; rw [same] at meets
  refine tables_of_witnesses O V (accepted_of_one one (same ▸ provider.accepted)) meets (fun _ _ _ => id) ?_
  rintro secrets ⟨i, p⟩ requests s b
  obtain rfl := files.room_eq_zero i one
  exact (fills_exists (S := (files.rooms.setup 0).kernel) (oneBranch _ ((tokensAgree O).one 0)) meets (Proofs.Setup.passes _) (src secrets) s
    ((provider.admits _ _).2 (admitted_src b))).imp fun _ k => k.congr (fun _ _ => id) fun _ _ => provider.verdicts ..

variable (files) in
/-- The weights for which the implementation's partial programs have witnesses. -/
def Quiet (first : Fin (files.last + 1) → Bool) (secrets : files.iop.Secrets) (i : Fin (files.last + 1)) : Prop :=
  first i → (files.contents i).layout.lineup.hushed ((files.contents i).layout.at (p := p128) .weight (arrayOf secrets.1.1) (arrayOf secrets.1.1))

variable (files) in
/-- Narrow batches. -/
def Narrow (secrets : files.iop.Secrets) (p : files.iop.BatchLayout) : List (List Token × List Token) → Prop :=
  KL.Bridge.narrowBatch (files.contents p.1).schedules (files.contents p.1).layout (arrayOf secrets.1.1) (arrayOf secrets.2.1)
variable (files) in
/-- Texts without further parts. -/
def Open (i : Fin (files.last + 1)) : Prop := (files.variant i).further = none ∧ (files.contents i).schedules.part.door.lets True

theorem rows_of_staff [files.Faithful] (staff : files.rooms.Staff) : ∃ T : Tables files, (∀ secrets s, T.spareRows secrets s = staff.tables.index s (src secrets)) ∧
    T.AllWitnesses staff.plans fun secrets p texts => files.iop.Admitted p (requestsOf texts) ∧ (Quiet files staff.first secrets p.1 ∨ Open files p.1 ∧ Narrow files secrets p texts) := by
  have A := accepted_of_rooms (files := files) staff.accepted
  refine tables_of_witnesses O V A staff.meets (fun _ _ _ => And.left) ?_
  rintro secrets ⟨i, p⟩ requests s b
  obtain ⟨ω, met⟩ := KL.Final.Rooms.Proof.fitted_if staff ⟨i, files.placeEquiv i p⟩ (src secrets) requests b.2 (admitted_src b.1)
  have zero := branch_zero (S := (files.rooms.setup 0).kernel) (oneBranch _ ((tokensAgree O).one 0)) staff.meets (src secrets).1
  have k := fills_cast (KL.Final.Rooms.Proof.own staff i) (m := files.placeEquiv i p) (m' := files.placeEquiv i p) .rfl (s := s)
    (fun passes => (fills_crew staff.troupe (x := src secrets)).1 (fills_of_met passes zero (met s))) (Proofs.Setup.passes _)
  exact ⟨_, (congrArg (Fills _ · _ _ _ _ _ _ _) (A.fit i)).mp k⟩

theorem tables_of_provider [files.Faithful] (one : files.last = 0) (provider : KL.Final.Provider (files.rooms.setup 0))
    (same : provider.plans = contents 0) : ∃ T : Tables files, T.AllWitnesses contents :=
  (rows_of_provider O V one provider same).imp fun _ => And.right

theorem tables_of_staff [files.Faithful] (staff : files.rooms.Staff) : ∃ T : Tables files,
    T.AllWitnesses staff.plans fun secrets p texts => files.iop.Admitted p (requestsOf texts) ∧ Quiet files staff.first secrets p.1 :=
  (rows_of_staff O V staff).imp fun _ k x s => (k.2 x s).imp_right fun y p t b => y p t (b.imp_right .inl)

omit O V in
theorem secrets_of [files.Faithful] (W : (files.rooms.setup 0).kernel.Witnesses) : Nonempty files.iop.Secrets :=
  ⟨files.weightsEquiv.symm W.model.blank, files.safeguardEquiv.symm W.blank⟩

/-- Accepted plans can be completed, if the statement fixes no sizes or if some weights exist. -/
theorem plans_exist [files.Faithful] (some : files.FixNothing ∨ Nonempty files.iop.Weights)
    (accepted : (files.last = 0 ∧ (files.rooms.setup 0).Planned (contents 0)) ∨ files.rooms.Planned contents fun _ => false)
    (classes) : Nonempty files.iop.Secrets ∧ ∃ plans : ProverSetup files, plans.description = contents ∧ plans.scoresToTry = classes ∧
      (files.last = 0 ∧ (files.rooms.setup 0).Planned (contents 0) → ∀ r r', plans.alone r = plans.alone r') := by
  replace some := some.imp fixNothing_iff.1 (Nonempty.map files.weightsEquiv)
  have alone (m : files.rooms.Places) {x y} (well : files.iop.WellFormed x y) (a : (files.rooms.setup m.1).WellFormed x y)
      (b : (files.rooms.setup m.1).Admitted m.2 [⟨0, x, y⟩]) : files.iop.Admitted (files.placementEquiv.symm m) [⟨x.tail, y, 0⟩] :=
    ((tokensAgree O).alone_iff _ well).2 ⟨a, (congrArg ((files.rooms.setup m.1).Admitted · _) ((files.placeEquiv m.1).apply_symm_apply m.2)).mpr b⟩
  by_cases single : files.last = 0 ∧ (files.rooms.setup 0).Planned (contents 0)
  · obtain ⟨-, -, pos, -, -, k⟩ := KL.Final.nothingIsEmpty (files.rooms.setup 0)
    obtain ⟨-, weights, k⟩ := k _ single.2
    obtain ⟨provider, same, -⟩ := k (some.elim (fun u => (weights 0 pos u).nonempty) id) fun _ => []
    obtain ⟨T, ok⟩ := tables_of_provider O V single.1 provider same
    refine ⟨secrets_of provider.tables, ⟨contents, accepted, T, fun s _ => ok s, fun _ => files.placementEquiv.symm ⟨0, provider.somePlaces⟩,
      fun x y well => ?_, .inl fun _ _ => rfl, classes⟩, rfl, rfl, fun _ _ _ => rfl⟩
    have a := ((tokensAgree O).wellFormed_iff_of_one single.1 x y).1 well
    exact alone _ well a (provider.takesAnyOne x y a)
  have planned := accepted.resolve_left single
  obtain ⟨staff, ⟨rfl, first, -⟩, -⟩ := KL.Final.Rooms.nothingIsEmpty (rooms := files.rooms) _ _ planned some fun _ => []
  have total (i) : ¬staff.first i := by rw [first]; nofun
  obtain ⟨T, ok⟩ := tables_of_staff O V staff
  obtain ⟨seat, seats⟩ := KL.Final.Rooms.seatsOfTotals staff fun i => ⟨i, total i, rfl⟩
  refine ⟨secrets_of staff.tables, ⟨staff.plans, accepted, T,
    fun secrets _ s => (ok secrets s).imp_right fun k p texts b => k p texts ⟨b, fun f => (total _ f).elim⟩,
    fun text => files.placementEquiv.symm (seat text), fun x y well => ?_, .inr planned, classes⟩, rfl, rfl, fun h => (single h).elim⟩
  obtain ⟨i, a⟩ := ((tokensAgree O).wellFormed_iff x y).1 well
  exact alone _ well (seats (x, y) i a).2.1 (seats (x, y) i a).2.2

/-- With partial programs: tables for every batch of a total program, and for some secrets, for every batch. -/
theorem partial_exist [files.Faithful] (some : files.FixNothing ∨ Nonempty files.iop.Weights) {first} (accepted : files.rooms.Planned contents first) :
    (∃ secrets, ∀ i, Quiet files first secrets i) ∧ ∃ T : Tables files,
      T.AllWitnesses contents fun secrets p texts => files.iop.Admitted p (requestsOf texts) ∧ Quiet files first secrets p.1 := by
  obtain ⟨staff, ⟨rfl, rfl, -⟩, -⟩ := KL.Final.Rooms.nothingIsEmpty (rooms := files.rooms) _ _ accepted
    (some.imp fixNothing_iff.1 (Nonempty.map files.weightsEquiv)) fun _ => []
  obtain ⟨w, quiet⟩ := KL.Final.Rooms.Proof.quiet staff
  obtain ⟨w, rfl⟩ := files.weightsEquiv.surjective w
  exact ⟨⟨(w, files.safeguardEquiv.symm staff.tables.blank), quiet⟩, tables_of_staff O V staff⟩

theorem narrow_exist [files.Faithful] (some : files.FixNothing ∨ Nonempty files.iop.Weights) {first} (accepted : files.rooms.Planned contents first) : ∃ T : Tables files,
    T.AllWitnesses contents fun secrets p texts => files.iop.Admitted p (requestsOf texts) ∧ (first p.1 → Open files p.1 ∧ Narrow files secrets p texts) := by
  obtain ⟨staff, ⟨rfl, rfl, -⟩, -⟩ := KL.Final.Rooms.nothingIsEmpty (rooms := files.rooms) _ _ accepted
    (some.imp fixNothing_iff.1 (Nonempty.map files.weightsEquiv)) fun _ => []
  exact (rows_of_staff O V staff).imp fun _ k x s => (k.2 x s).imp_right fun y p t b => y p t (b.imp_right fun c => (em' _).imp (fun n => (absurd · n)) c)

end Proofs.Existence
