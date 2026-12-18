-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Serves.Runs

/-! If each batch passes, before and after renewals, the renewing service serves its turns in every run. -/

noncomputable section
open scoped Classical
namespace Proofs.Serves
open Statements Proofs.Prover

section
variable {I : Interface}

def turnOf : Shown I.withRenewals → Turn
  | (_, some (.inl _), _) => .batch
  | (_, some (.inr _), _) => .renewal
  | (_, none, _) => .refused

def plain : Shown I.withRenewals → Option (Shown I)
  | (some mode, some (.inl file), packages) => some (mode, file, packages.filterMap fun own => own.2.map (own.1, ·))
  | _ => none

def plainBitChecks (turns : List Turn) (bitChecks : List (ℕ × I.Ask × Option I.Answer)) : List (ℕ × I.Ask × Option I.Answer) :=
  bitChecks.filterMap fun a => (batchAt turns a.1).map (·, a.2)

def latest (first : I.Published) (batches : List (Shown I.withRenewals)) : I.Published :=
  (batches.filterMap fun shown => shown.2.1.bind (·.getRight?)).getLast?.getD first

theorem turns_eq (view : ServiceView I.withRenewals) : view.turns = view.batches.map turnOf :=
  List.map_congr_left (by rintro ⟨_, _ | _ | _, _⟩ - <;> rfl)

theorem plain_eq (view : ServiceView I.withRenewals) : view.withoutRenewals.batches = view.batches.filterMap plain :=
  List.filterMap_congr (by rintro ⟨_ | _, _ | _ | _, _⟩ - <;> rfl)

theorem plainBitChecks_eq (view : ServiceView I.withRenewals) : view.askedBatches.asks = plainBitChecks (I := I) view.turns view.asks := rfl

theorem plainBitChecks_more {turns : List Turn} {bitChecks : List (ℕ × I.Ask × Option I.Answer)} (h : ∀ a ∈ bitChecks, a.1 < turns.length) (more) :
    plainBitChecks (turns ++ more) bitChecks = plainBitChecks turns bitChecks :=
  List.filterMap_congr fun a m => by
    rw [batchAt, batchAt, List.getElem?_append_left (h a m), List.take_append_of_le_length (h a m).le]

end

/-- Each entry of the list stands in the relation to the entries before it. -/
def Each {α : Type} (Q : List α → α → Prop) (l : List α) : Prop := ∀ i x, l[i]? = some x → Q (l.take i) x

theorem Each.snoc {α : Type} {Q : List α → α → Prop} {l y} (h : Each Q l) (k : Q l y) : Each Q (l ++ [y]) := by
  intro i x e
  rcases lt_trichotomy i l.length with lt | rfl | gt
  · rw [List.getElem?_append_left lt] at e
    rw [List.take_append_of_le_length lt.le]; exact h i x e
  · obtain rfl : y = x := by simpa using e
    simpa using k
  · have := (List.getElem?_eq_some_iff.1 e).1
    simp only [List.length_append, List.length_singleton] at this; omega

variable {P : HolographicProtocol} (H : HonestProvers P) (budget : ChosenProofBound) (secrets : P.Secrets) (Good : P.BatchLayout → Texts → Prop)

/-- The first two parts of `ServesTurns`, for one turn, given the bit checks that the provider keeps. -/
def InTurn (first : ProofStrings) (kept : List (ProofStrings × List Bytes)) (before : List (Shown P.interface.withRenewals))
    (shown : Shown P.interface.withRenewals) : Prop :=
  (if budget.Allows (before.map turnOf) shown.1 then
    (∃ found ∈ shown.2.1, found.isLeft = shown.1.isSome) ∧ (shown.1.isSome → ∀ own ∈ shown.2.2, own.2.isSome)
  else shown.2.1 = none) ∧
  ∀ (p : P.BatchLayout) (file : IndexKey × Bytes), shown.1 = some p → shown.2.1 = some (.inl file) →
    let shared : ProofStrings := { (latest (I := P.interface) first before : ProofStrings) with batch := file.2.drop (96 * P.maxBatchSize p) }
    (∃ bitCheck ∈ kept[(before.map turnOf).count .batch]?, bitCheck.1 = shared) ∧
    ∀ request (files : ProofStrings), (request, some files) ∈ shown.2.2 → P.WellFormed (0 :: request.prompt) request.output →
      files = { shared with slotString := files.slotString }

/-- Any renewal from this state leaves one in which each good batch passes. -/
def Renewable (hash : Hash) (C : Commitment × Commitment) (published : ProofStrings) (ρ : H.Tape) (salts : Salts) : Prop :=
  ∀ b ∈ (salted H.sampleLinkTape 32 hash).support, ∀ later, later = (H.commitOutputs secrets ρ (some b.1) salts b.2).evaluate (ruledHash hash) →
    Honours H secrets Good hash C (publishedStrings (some published) later) ρ (some b.1) later

structure RenewingInv (Renews : Prop) (hash : Hash) (C : Commitment) (first : ProofStrings) (batches : List (Shown P.interface.withRenewals))
    (bitChecks : List (ℕ × Unit × Option (ProofStrings × List Bytes))) (state : List Turn × H.State) : Prop where
  turns : state.1 = batches.map turnOf
  each : Each (InTurn budget first state.2.openings) batches
  latest : state.2.published = latest (I := P.interface) first batches
  count : (batches.filterMap plain).length = state.1.count .batch
  asked : ∀ a ∈ bitChecks, a.1 < state.1.length
  renewable : Renews → Renewable H secrets Good hash (C, first.safeguardCommitment) state.2.published state.2.ρ state.2.salts
  inner : Inv H secrets Good hash C first (batches.filterMap plain) (plainBitChecks (I := P.interface) state.1 bitChecks) state.2

variable {H budget secrets Good}

/-- The seals are 96 bytes a slot, in front of the file of the service without them. -/
theorem mem_sealed {hash state p requests r} (m : r ∈ (((H.serviceWithEnvelopes secrets).batch state p requests).run hash).support) :
    ∃ x ∈ (((H.service secrets).batch state p requests).run hash).support, ∃ file : Bytes,
      file.drop (96 * P.maxBatchSize p) = x.1.2 ∧ r = ((x.1.1, file), x.2) := by
  obtain ⟨x, mx, m⟩ := mem_bind.1 m
  obtain ⟨seals, ms, m⟩ := mem_bind.1 m
  refine ⟨x, mx, seals.flatten ++ x.1.2, List.drop_left' ?_, mem_pure.1 m⟩
  obtain ⟨τ, -, m⟩ := mem_bind.1 mx
  obtain ⟨salts, -, m⟩ := mem_bind.1 m
  obtain ⟨index, -, m⟩ := mem_bind.1 m
  obtain ⟨made, mm, m⟩ := mem_bind.1 m
  obtain ⟨digest, -, m⟩ := mem_bind.1 m
  have long {slot} (lt : slot < P.maxBatchSize p) : 68 ≤ (made.2 slot).2.length := by
    rw [mem_ruled.1 mm]; exact proveBatch_evidence _ _ _ _ _ _ _ lt
  obtain rfl := mem_pure.1 m
  rw [mem_ruled.1 ms, List.length_flatten]
  simp only [List.getLast?_concat, Option.elim_some, DeterministicAlgorithm.evaluate_mapM, List.map_map]
  rw [List.map_congr_left (g := fun _ => 96) fun slot m => ?_]
  · simp [mul_comm]
  have := long (List.mem_range.1 m)
  simp only [Function.comp, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, List.length_append, hash_length,
    List.length_take, List.length_drop]
  omega

theorem InTurn.more {first kept before} {shown : Shown P.interface.withRenewals} (h : InTurn budget first kept before shown) (more) :
    InTurn budget first (kept ++ more) before shown :=
  ⟨h.1, fun p file a b => (h.2 p file a b).imp_left fun ⟨bitCheck, e, same⟩ =>
    ⟨bitCheck, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, same⟩⟩

theorem renewing_keeps {admits : Option P.BatchLayout → List ClientRequest → Prop} (scored : Scored P secrets.1)
    (pass : BatchesPass H secrets Good) (again : (∃ r, admits none r) → RenewalsPass H secrets Good)
    (good : ∀ p requests, admits (some p) requests → Good p (H.scored secrets.1 requests)) (hash) :
    Keeps (H.renewingService budget secrets) admits hash (RenewingInv H budget secrets Good (∃ r, admits none r) hash) where
  start s m := by
    obtain ⟨x, mx, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    refine ⟨rfl, nofun, ?_, rfl, nofun, ?_, inv_start pass mx⟩ <;> obtain ⟨a, ma, rfl⟩ := mem_start mx
    · rfl
    · rintro asks b mb _ rfl; exact again asks hash a ma b mb
  batch := by
    rintro C first batches bitChecks ⟨turns, state⟩ ⟨mode, members⟩ inv ok r m
    have more t := plainBitChecks_more (I := P.interface) inv.asked [t]
    have asked t : ∀ a ∈ bitChecks, a.1 < (turns ++ [t]).length := fun a ma => by
      have := inv.asked a ma; simp only [List.length_append] at this ⊢; omega
    obtain ⟨ts, each, now, count, -, renewable, inner⟩ := inv
    dsimp only at ts now count renewable inner more ok
    dsimp only [HonestProvers.renewingService, Service.withRenewals] at m
    by_cases allowed : budget.Allows turns mode
    swap
    · rw [if_neg allowed] at m
      obtain rfl := mem_pure.1 m
      have e (l) : plain (I := P.interface) (mode, none, l) = none := by cases mode <;> rfl
      refine ⟨by simp [ts, turnOf], each.snoc ⟨by rw [← ts, if_neg allowed], by simp⟩, by simpa [latest] using now,
        by simpa [e] using count, asked _, renewable, ?_⟩
      simpa [e, more] using inner
    rw [if_pos allowed] at m
    rcases mode with _ | p
    · obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      obtain ⟨ρ', mρ, m⟩ := mem_bind.1 mx
      obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
      obtain ⟨later, ml, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      refine ⟨by simp [ts, turnOf], each.snoc ⟨by rw [← ts, if_pos allowed]; simp, by simp⟩, by simp [latest],
        by simpa [plain] using count, asked _, renewable, ?_⟩
      dsimp only
      rw [more, List.filterMap_append]
      erw [List.append_nil]
      exact ⟨inner.opens, rfl, renewable ⟨_, ok⟩ (ρ', fresh) (mem_salted.2 ⟨mρ, mf⟩) later (mem_ruled.1 ml), inner.fair, inner.answers⟩
    · obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      obtain ⟨x, bare, file, dropped, rfl⟩ := mem_sealed mx
      obtain ⟨bitCheck, e, shared, fair⟩ := mem_batch scored inner.empty inner.honours (good _ _ ok) bare
      have all := fair ((members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, x.2.1 member.2)) fun _ _ => member_at
      have next := inner.snoc (shown := (p, (x.1.1, file), _)) (bitCheck := bitCheck) ⟨all.reads, all.served, all.refused, all.key, all.named⟩
      rw [← e] at next
      have kept : (x.2.2 : H.State).openings = state.openings ++ [bitCheck] := by rw [e]
      refine ⟨by simp [ts, turnOf], ?_, ?_, by simpa [plain] using count, asked _, ?_, ?_⟩
      · dsimp only
        rw [kept]
        refine Each.snoc (fun i x e => (each i x e).more _) ⟨?_, ?_⟩
        · rw [← ts, if_pos allowed]
          exact ⟨⟨_, rfl, rfl⟩, fun _ => List.forall_mem_map.2 fun _ _ => rfl⟩
        rintro _ _ ⟨⟩ ⟨⟩
        rw [← now, dropped, ← ts, ← count, inner.fair.length_eq]
        refine ⟨⟨bitCheck, by simp, shared⟩, fun request files own wf => ?_⟩
        obtain ⟨i, at', is⟩ := member_at (package := fun i => some (x.2.1 i)) own
        have := ((fair [(request, files)] (by rintro _ _ (_ | ⟨_, ⟨⟩⟩); exact ⟨i, at', Option.some.inj is⟩)).served request files (.head _) wf).2.1
        rw [shared] at this
        cases files
        simp only [ProofStrings.mk.injEq] at this ⊢
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, trivial⟩
      · dsimp only; rw [e]; simpa [latest] using now
      · dsimp only; rw [e]; exact renewable
      · dsimp only
        rw [more, List.filterMap_append]
        simpa only [List.filterMap_cons, List.filterMap_nil, plain, List.filterMap_map, Function.comp_def, Option.map_some,
          List.filterMap_eq_map'] using next
  bitCheck := by
    rintro C first batches bitChecks ⟨turns, state⟩ k what inv lt r m
    have asked (e) : ∀ a ∈ bitChecks ++ [(k, e)], a.1 < turns.length :=
      List.forall_mem_append.2 ⟨inv.asked, List.forall_mem_singleton.2 (by rwa [show turns = _ from inv.turns, List.length_map])⟩
    dsimp only [HonestProvers.renewingService, Service.withRenewals] at m
    cases e : batchAt turns k with
    | none =>
      rw [e] at m
      obtain rfl := mem_pure.1 m
      exact { inv with asked := asked _, inner := by simpa [plainBitChecks, e] using inv.inner }
    | some i =>
      rw [e] at m
      obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      have small : i < (batches.filterMap plain).length := by
        obtain ⟨is, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
        have := (List.take_sublist (k + 1) turns).count_le .batch
        rw [List.take_add_one, is] at this
        rw [inv.count]
        simpa using this
      have next := (service_keeps (admits := fun p => admits (some p)) scored pass good hash).bitCheck i what inv.inner small x mx
      obtain rfl := mem_pure.1 mx
      exact { inv with asked := asked _, inner := by simpa [plainBitChecks, e] using next }

theorem RenewingInv.serves {Renews hash} {view : ServiceView P.interface.withRenewals} {state}
    (inv : RenewingInv H budget secrets Good Renews hash view.commitment view.published view.batches view.asks state) :
    H.ServesTurns budget secrets hash view := by
  refine ⟨fun turn mode file packages e => ?_, fun turn p file packages e => ?_, Inv.serves (view := view.askedBatches) (Good := Good) (state := state.2) ?_⟩
  · rw [turns_eq, ← List.map_take]; exact (inv.each _ _ e).1
  · obtain ⟨⟨bitCheck, kept, shared⟩, own⟩ := (inv.each _ _ e).2 p file rfl rfl
    refine ⟨fun answer m => ?_, own⟩
    have at' : batchAt state.1 turn = some (((view.batches.take turn).map turnOf).count .batch) := by
      rw [batchAt, inv.turns, List.getElem?_map, e, List.map_take]; exact if_pos rfl
    have := (inv.inner.answers (_, (), some answer) (List.mem_filterMap.2 ⟨_, m, by rw [at']; rfl⟩)).2
    obtain rfl := Option.some.inj (this.trans kept)
    exact shared
  · rw [show view.askedBatches.batches = _ from plain_eq view, plainBitChecks_eq, turns_eq, ← inv.turns]; exact inv.inner

/-- Completeness of the renewing service, at any budget and any limits whose batches are good. -/
theorem renewing_holds {limits : Limits (Option P.BatchLayout)} (scored : Scored P secrets.1)
    (pass : BatchesPass H secrets Good) (again : RenewalsPass H secrets Good)
    (good : ∀ p requests, limits.admits (some p) requests → Good p (H.scored secrets.1 requests)) :
    HoldsInEveryRun (H.renewingService budget secrets) limits (H.ServesTurns budget secrets) :=
  holds_of_keeps (renewing_keeps scored pass (fun _ => again) good) fun _ _ _ inv => inv.serves

end Proofs.Serves
