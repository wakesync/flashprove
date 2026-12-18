-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Holds
import Proofs.Checks.Basics
import Proofs.Earlier.Framings
import Proofs.Earlier.LongExactRequests
import Proofs.Earlier.Together
import Proofs.Keys.Keyed
import Proofs.Serves.Reads
import Proofs.Serves.Renewals

/-! The honest services with bits serve. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Serves Proofs.Prover
variable {I : Interface} {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets} {bound : ChosenProofBound}

/-- A taken request sits at the slot of its position. -/
def AtSlot (P : HolographicProtocol) {M : Type} (mode : M) (r : ClientRequest) (i : ℕ) (own : Option ProofStrings) : Prop :=
  P.TakesIn mode r → ∀ files ∈ own, slotNumber files.slotString = i

theorem number_four {n : ℕ} (lt : n < 256 ^ 4) : number (littleEndian 4 n) = n := PlacementEq.number_le 4 n lt

theorem seated_service (scored : Scored P secrets.1) {admits} (few : ∀ p (l : List ClientRequest), admits p l → l.length ≤ 2 ^ 32) :
    Seated (H.service secrets) admits fun p r i own => AtSlot P p r i (some own) := by
  rintro hash state p requests ok x m i r e wf _ ⟨⟩
  obtain ⟨_, -, m⟩ := mem_bind.1 m; obtain ⟨_, -, m⟩ := mem_bind.1 m; obtain ⟨_, -, m⟩ := mem_bind.1 m; obtain ⟨made, mm, m⟩ := mem_bind.1 m; obtain ⟨_, -, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  have t : (H.scored secrets.1 requests)[i]? = some ((H.score secrets.1 r).getD 0 :: r.prompt, r.output) := by
    rw [HonestProvers.scored, List.getElem?_map, Option.mem_def.1 e]; rfl
  dsimp only
  rw [if_pos ⟨_, t, (valid_score_iff scored _).2 wf⟩, slotNumber, mem_ruled.1 mm, proveBatch_slot]
  exact number_four (((List.getElem?_eq_some_iff.1 e).1.trans_le (few _ _ ok)).trans_eq (by norm_num))

theorem seated_renewing (scored : Scored P secrets.1) {admits} (few : ∀ p (l : List ClientRequest), admits p l → l.length ≤ 2 ^ 32) :
    Seated (H.renewingService bound secrets) admits (AtSlot P) := by
  rintro hash ⟨turns, state⟩ mode requests ok x m i r e wf files own
  dsimp only [HonestProvers.renewingService, Service.withRenewals] at m
  split at m; swap
  · obtain rfl := mem_pure.1 m; cases own
  obtain _ | p := mode <;> obtain ⟨y, my, m⟩ := mem_bind.1 m <;> obtain rfl := mem_pure.1 m <;> cases own
  obtain ⟨z, bare, _, -, rfl⟩ := mem_sealed my
  exact seated_service (admits := fun p => admits (some p)) scored (fun _ => few _) hash state p requests ok z bare i r e wf _ rfl

theorem Seated.keyed {Z : Service I} {admits φ} (k : Seated Z admits φ) (K) : Seated (Z.withKeys K) admits φ := by
  rintro hash ⟨state, s⟩ mode requests ok x m
  obtain ⟨y, my, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  exact k hash state mode requests ok y.1 (Keys.support_turn K my)

theorem Seated.drawn {n} {Z : Fin (n + 1) → Service I} {admits φ} (each : ∀ i, Seated (Z i) admits φ) (keys) : Seated (Service.drawn keys Z) admits φ := by
  have k : Seated (Service.drawn none Z) admits φ := by
    rintro hash ⟨i, state⟩ mode requests ok x m
    obtain ⟨y, my, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    exact each i hash state mode requests ok y my
  cases keys; exacts [k, k.keyed _]

theorem Seated.after {X : Type} {Z : X → Service I} {admits φ} (each : ∀ x, Seated (Z x) admits φ) (A keys) : Seated (Service.after A keys Z) admits φ := by
  have k : Seated (Service.after A none Z) admits φ := by
    rintro hash ⟨i, state⟩ mode requests ok x m
    obtain ⟨y, my, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    exact each i hash state mode requests ok y my
  cases keys; exacts [k, k.keyed _]

theorem reads_client {C p key} {a b : ProofStrings} (e : { a with slotString := [] } = b) (l all) : P.readOpenings C (p, key, a) l all = P.readOpenings C (p, key, b) l all := by
  subst e; rfl

/-- One batch of the view below, with its answer. -/
theorem servesBits {one hash} {below : ServiceView P.interface} (clients : H.ServesClients secrets hash below) (pass : H.OpeningsPass one secrets hash below)
    {n : ℕ} {p key file packages answer} (at' : below.batches[n]? = some (p, (key, file), packages)) (asked : (n, (), answer) ∈ below.asks)
    {own : Set (ClientRequest × ProofStrings × Option Bytes)} {asks : Set (ℕ × Option Bytes)}
    (handed : ∀ r files got, (r, files, got) ∈ own → (r, files) ∈ packages ∧ ∃ i, AtSlot P p r i (some files) ∧ got = if P.TakesIn p r then (answer.elim [] (·.2))[i]? else none)
    (got : ∀ slot x, (slot, x) ∈ asks → x = (answer.elim [] (·.2))[slot]?) :
    ∃ shared l, answer = some (shared, l) ∧ shared.safeguardCommitment = below.published.safeguardCommitment ∧ (one → shared = { below.published with batch := file }) ∧
      H.ServesBits secrets hash below.commitment (p, key, shared) own asks := by
  obtain ⟨shared, l, rfl, reads, each, named, same, alone⟩ := pass n answer asked p key file packages at'
  have single {slot v} (e : (P.readOpenings (below.commitment, below.published.safeguardCommitment) (p, key, shared) l).evaluate hash slot = some v) :
      ∃ o ∈ l[slot]?, (P.readOpenings (below.commitment, shared.safeguardCommitment) (p, key, shared) [o] false).evaluate hash slot = some v := by
    obtain ⟨o, u, w⟩ := named slot (read_small e).1
    exact ⟨o, u, same ▸ read_one (List.mem_of_getElem? u) (w ▸ number_four (read_small e).2) e⟩
  refine ⟨shared, l, rfl, same, alone, fun r files x m => ?_, fun slot x m lt => ?_⟩
  · obtain ⟨m', i, seat, rfl⟩ := handed r files x m
    split; swap; · rfl
    rename_i wf
    obtain rfl := seat wf _ rfl
    obtain ⟨is, c, sc, read⟩ := each r files m' wf
    have k := (clients.2 p key file packages (List.mem_of_getElem? at')).2 r files m'
    dsimp only at k
    rw [if_pos (show P.WellFormed _ _ from wf)] at k
    obtain ⟨⟨c', sc', yes⟩, names⟩ := k
    obtain rfl : c' = c := Option.some.inj (sc'.symm.trans sc)
    obtain ⟨o, u, w⟩ := single read
    exact ⟨by subst is; rfl, o, u, c', sc, checkWithoutTexts_iff.2 w, got _, fun allows => checkAll_iff.2 ⟨allows, names.trans same.symm, yes, checkWithoutTexts_iff.2 (by rw [reads_client is]; exact w)⟩⟩
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (reads slot lt)
    obtain ⟨o, u, w⟩ := single e
    exact ⟨o, (got slot x m).trans u, v, checkWithoutTexts_iff.2 w⟩

theorem Shows.at {Taken what listed φ} {below : ServiceView I} {view} (s : Shows Taken what listed φ below view) {n : ℕ} {mode file packages}
    (e : view.batches[n]? = some (mode, file, packages)) : below.batches[n]? = some (mode, file, packages.map fun (r, own, _) => (r, own)) := by
  rw [← s.batches, ServiceView.withoutBits, List.getElem?_map, e]; rfl

theorem serves {hash below view} (clients : H.ServesClients secrets hash below) (pass : H.ServesOpenings secrets hash below)
    (s : Shows (I := P.interface) P.TakesIn () (·.2) (fun p r i own => AtSlot P p r i (some own)) below view) : H.Serves secrets hash view := by
  refine ⟨?_, fun n p key batch packages e => ?_⟩
  · unfold HonestProvers.ServesClients at clients ⊢
    rwa [← s.batches, ← s.commitment, ← s.published] at clients
  obtain ⟨answer, asked, handed, got⟩ := s.each _ _ _ _ e
  obtain ⟨shared, l, -, -, is, k⟩ := servesBits clients pass (s.at e) asked (own := {own | own ∈ packages}) (asks := {ask | (n, ask) ∈ view.asks})
    (fun r files x m => ⟨List.mem_map.2 ⟨_, m, rfl⟩, handed r files x m⟩) got
  rwa [is trivial, ← s.commitment, ← s.published] at k

theorem plain_at : ∀ (l : List (Shown I.withRenewals)) (t : ℕ) {x y}, (∀ z ∈ l, turnOf z = .batch → (plain z).isSome) → l[t]? = some x → plain x = some y →
    (l.filterMap plain)[((l.map turnOf).take t).count .batch]? = some y
  | a :: l, 0, _, _, _, e, u => by cases e; simp [u]
  | a :: l, t + 1, _, _, k, e, u => by
    have ih := plain_at l t (fun z m => k z (.tail _ m)) e u
    rw [List.map_cons, List.take_succ_cons, List.count_cons]
    by_cases c : turnOf a = .batch
    · obtain ⟨w, v⟩ := Option.isSome_iff_exists.1 (k a (.head _) c)
      rw [List.filterMap_cons_some v, if_pos (by simp [c])]; exact ih
    · rw [List.filterMap_cons_none (by obtain ⟨_ | _, _ | _ | _, _⟩ := a <;> first | rfl | exact (c rfl).elim), if_neg (by simpa using c)]; exact ih

theorem servesEveryTurn {hash below view} (k : H.ServesTurns bound secrets hash below) (s : Shows (I := P.interface.withRenewals) P.TakesIn () (·.2) (AtSlot P) below view) :
    H.ServesEveryTurn bound secrets hash view := by
  obtain ⟨within, strings, clients, pass⟩ := k
  have turns : view.withoutBits.turns = below.turns := by rw [turns_eq, turns_eq, s.batches]
  refine ⟨fun turn mode file packages e => ?_, ?_, fun turn p key shown packages e => ?_⟩
  · simpa only [turns, List.forall_mem_map] using within _ _ _ _ (s.at e)
  · unfold HonestProvers.ServesClients at clients ⊢
    rw [plain_eq] at clients ⊢
    dsimp only [ServiceView.withoutRenewals] at clients ⊢
    rwa [← s.batches, ← s.commitment, ← s.published] at clients
  obtain ⟨answer, asked, handed, got⟩ := s.each _ _ _ _ e
  have at' := plain_at below.batches turn (fun z m c => by
    obtain ⟨j, u⟩ := List.getElem?_of_mem m
    obtain ⟨_ | _, _ | _ | _, _⟩ := z <;> first | rfl | cases c
    have := within _ _ _ _ u
    split at this
    · obtain ⟨⟨_, ⟨⟩, ⟨⟩⟩, -⟩ := this
    · cases this) (s.at e) rfl
  rw [← plain_eq, ← turns_eq] at at'
  have inner : ((below.turns.take turn).count .batch, (), answer) ∈ below.askedBatches.asks :=
    List.mem_filterMap.2 ⟨_, asked, by dsimp only; rw [batchAt, if_pos (by rw [turns_eq, List.getElem?_map, s.at e]; rfl)]; rfl⟩
  obtain ⟨shared, l, rfl, same, -, k⟩ := servesBits (below := below.askedBatches) clients pass at' inner (own := {(r, own, handed) | (r, some own, handed) ∈ packages}) (asks := {ask | (turn, ask) ∈ view.asks})
    (fun r files x m => ⟨List.mem_filterMap.2 ⟨(r, some files), List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩, handed r _ x m⟩) got
  have is := (strings _ _ _ _ (s.at e)).1 _ asked
  rw [← s.batches, ← s.published] at is
  simp only [ServiceView.withoutBits, ← List.map_take, List.filterMap_map, Function.comp_def] at is
  subst is
  exact ⟨same.trans (congrArg _ s.published.symm), s.commitment ▸ k⟩

/-! In every run -/

theorem holds_serves {Z : Service P.interface} {limits : Limits _} (seated : Seated Z limits.admits fun p r i own => AtSlot P p r i (some own)) (room : limits.batches ≤ limits.asks)
    (k : HoldsInEveryRun Z limits fun h v => H.ServesClients secrets h v ∧ H.ServesOpenings secrets h v) (asks) :
    HoldsInEveryRun (Z.withBits P.TakesIn) { limits with asks } (H.Serves secrets) := fun run h v m =>
  let ⟨_, a, b⟩ := holds _ _ _ seated room k asks run h v m; serves a.1 a.2 b

theorem holds_turns {Z : Service P.interface.withRenewals} {limits : Limits _} (seated : Seated Z limits.admits (AtSlot P)) (room : limits.batches ≤ limits.asks)
    (k : HoldsInEveryRun Z limits (H.ServesTurns bound secrets)) (asks) :
    HoldsInEveryRun (Z.withBits P.TakesIn) { limits with asks } (H.ServesEveryTurn bound secrets) := fun run h v m =>
  let ⟨_, a, b⟩ := holds _ _ _ seated room k asks run h v m; servesEveryTurn a b

/-- At a published result. -/
theorem holds_atResult {X : Type} {Z : Service (I.also X)} {limits : Limits I.Mode} {A Taken what listed φ} {Q : X → Hash → ServiceView I → Prop} {Q' : X → Hash → ServiceView I.withBits → Prop}
    (seated : Seated Z limits.admits φ) (room : limits.batches ≤ limits.asks) (k : HoldsInEveryRun Z limits (AtResult A Q))
    (step : ∀ x h below view, Q x h below → Shows (I := I) Taken what listed φ below view → Q' x h view) (asks) :
    HoldsInEveryRun (Z.withBits Taken what listed) { limits with asks } (AtResult (I := I.withBits) A Q') := fun run h v m => by
  obtain ⟨below, ⟨a, b⟩, s⟩ := holds _ _ _ seated room k asks run h v m
  rw [← s.published] at a b
  exact ⟨a, step _ _ _ _ b ⟨s.commitment, rfl, s.batches, s.each⟩⟩

variable {Good : P.BatchLayout → Texts → Prop} (scored : Scored P secrets.1) (pass : BatchesPass H secrets Good)
include scored pass

theorem service_holds {limits : Limits P.BatchLayout} (good : ∀ p requests, limits.admits p requests → Good p (H.scored secrets.1 requests))
    (few : ∀ p (l : List ClientRequest), limits.admits p l → l.length ≤ 2 ^ 32) : HoldsInEveryRun ((H.service secrets).withBits P.TakesIn) limits (H.Serves secrets) :=
  have k := Serves.service_holds (limits := { limits with asks := limits.batches }) scored pass good
  holds_serves (limits := { limits with asks := limits.batches }) (seated_service scored few) le_rfl (fun run h v m => ⟨k.1 run h v m, k.2 run h v m⟩) limits.asks

theorem renewing_holds {limits : Limits (Option P.BatchLayout)} (anew : RenewalsPass H secrets Good)
    (good : ∀ p requests, limits.admits (some p) requests → Good p (H.scored secrets.1 requests)) (few : ∀ p (l : List ClientRequest), limits.admits p l → l.length ≤ 2 ^ 32) :
    HoldsInEveryRun ((H.renewingService bound secrets).withBits P.TakesIn) limits (H.ServesEveryTurn bound secrets) :=
  holds_turns (limits := { limits with asks := limits.batches }) (seated_renewing scored few) le_rfl (Serves.renewing_holds scored pass anew good) limits.asks

end Proofs.Bits
