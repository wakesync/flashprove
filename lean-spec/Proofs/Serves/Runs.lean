-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Serves.Invariant
import Proofs.Serves.Page

/-! If each batch passes, the service serves its clients and its bit check in every run. -/

noncomputable section
open scoped Classical
namespace Proofs.Serves
open Statements Proofs.Prover
variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets) (Good : P.BatchLayout → Texts → Prop)

/-- One batch as shown, and the bit check that is kept for it, are as `ServesClients` and `ServesBits` ask. -/
structure Fair (hash : Hash) (C : Commitment × Commitment) (shown : Shown P.interface) (bitCheck : ProofStrings × List Bytes) : Prop where
  reads : ∀ slot < P.maxBatchSize shown.1, ((P.readOpenings C (shown.1, shown.2.1.1, bitCheck.1) bitCheck.2).evaluate hash slot).isSome
  served : ∀ request files, (request, files) ∈ shown.2.2 → P.WellFormed (0 :: request.prompt) request.output →
    files.safeguardCommitment = C.2 ∧ { files with slotString := [] } = bitCheck.1 ∧ ∃ c ∈ H.score secrets.1 request,
      (P.verify C.1 (c :: request.prompt) request.output (shown.1, shown.2.1.1, files)).evaluate hash = true ∧
      (P.readOpenings C (shown.1, shown.2.1.1, bitCheck.1) bitCheck.2).evaluate hash (number ((files.slotString.drop 1).take 4)) =
        some (P.bits shown.1 secrets.1 secrets.2 (c :: request.prompt) request.output)
  refused : ∀ request files, (request, files) ∈ shown.2.2 → ¬P.WellFormed (0 :: request.prompt) request.output →
    files.slotString.length = 100 ∧ files = { ProofStrings.empty with slotString := files.slotString }
  key : shown.2.1.1 = (P.indexer.evaluate (ruledHash hash) shown.1).key
  named : (∀ slot < P.maxBatchSize shown.1, ∃ e ∈ bitCheck.2[slot]?, e.take 4 = littleEndian 4 slot) ∧ bitCheck.1.safeguardCommitment = C.2

structure Inv (hash : Hash) (C : Commitment) (published : ProofStrings) (batches : List (Shown P.interface))
    (bitChecks : List (ℕ × Unit × Option (ProofStrings × List Bytes))) (state : H.State) : Prop where
  opens : P.Opens secrets hash (C, published.safeguardCommitment) ∧ published.weights.key = (P.weights.indexer.evaluate (ruledHash hash)).key ∧
    published.safeguard.key = (P.safeguard.indexer.evaluate (ruledHash hash)).key
  empty : state.published.slotString = []
  honours : Honours H secrets Good hash (C, published.safeguardCommitment) state.published state.ρ state.ρ' state.releases
  fair : List.Forall₂ (Fair H secrets hash (C, published.safeguardCommitment)) batches state.openings
  answers : ∀ a ∈ bitChecks, a.1 < state.openings.length ∧ a.2.2 = state.openings[a.1]?

variable {H secrets Good}

theorem score_of_wellFormed {weights} (scored : Scored P weights) {r : ClientRequest} (wf : P.WellFormed (0 :: r.prompt) r.output) :
    ∃ c, H.score weights r = some c ∧ P.ValidOutput weights (c :: r.prompt) r.output := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 (show (H.score weights r).isSome from
    List.find?_isSome.2 ⟨20, List.mem_append_right _ (.head _), decide_eq_true ((scored _ _).1 wf)⟩)
  exact ⟨d, e, by simpa using List.find?_some e⟩

theorem valid_score_iff {weights} (scored : Scored P weights) (r : ClientRequest) :
    P.ValidOutput weights ((H.score weights r).getD 0 :: r.prompt) r.output ↔ P.WellFormed (0 :: r.prompt) r.output := by
  refine ⟨(scored _ _).2 _, fun wf => ?_⟩
  obtain ⟨c, e, v⟩ := score_of_wellFormed (H := H) scored wf
  rwa [e]

theorem mem_ruled {α : Type} {a : DeterministicAlgorithm α} {hash y} :
    y ∈ ((withWorkFallback a).run hash).support ↔ y = a.evaluate (ruledHash hash) := by
  simp [withWorkFallback]

theorem mem_salted {α : Type} {tape : RandomizedAlgorithm α} {first hash a} :
    a ∈ (salted tape first hash).support ↔ a.1 ∈ (tape.run hash).support ∧ a.2 ∈ ((drawSalts first).run hash).support := by
  rw [salted]
  generalize (drawSalts first).run hash = μ
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨by rintro ⟨x, mx, y, my, rfl⟩; exact ⟨mx, my⟩, fun k => ⟨_, k.1, _, k.2, rfl⟩⟩

/-- What a start can give. -/
theorem mem_start {hash s} (m : s ∈ ((H.service secrets).start.run hash).support) :
    ∃ a ∈ (salted H.sampleTape 32 hash).support, let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)
      s = (first.1.commitment, publishedStrings none first, (⟨a.1, a.2, none, first, publishedStrings none first, []⟩ : H.State)) := by
  obtain ⟨ρ, mρ, m⟩ := mem_bind.1 m
  obtain ⟨salts, ms, m⟩ := mem_bind.1 m
  obtain ⟨first, mf, m⟩ := mem_bind.1 m
  obtain rfl := mem_ruled.1 mf
  exact ⟨(ρ, salts), mem_salted.2 ⟨mρ, ms⟩, mem_pure.1 m⟩

theorem release_keys (s ρ ρ' a b h) : ((H.commitOutputs s ρ ρ' a b).evaluate h).1.key = (P.weights.indexer.evaluate h).key ∧
    ((H.commitOutputs s ρ ρ' a b).evaluate h).2.key = (P.safeguard.indexer.evaluate h).key := by
  simp only [HonestProvers.commitOutputs, Encoding.commitOutput, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, and_self]

theorem inv_start (pass : BatchesPass H secrets Good) {hash s} (m : s ∈ ((H.service secrets).start.run hash).support) :
    Inv H secrets Good hash s.1 s.2.1 [] [] s.2.2 := by
  obtain ⟨a, ma, rfl⟩ := mem_start m
  have c := release_commitments H secrets hash a.1 none a.2 a.2
  exact ⟨⟨⟨⟨_, c.1⟩, _, c.2⟩, release_keys ..⟩, rfl, pass hash a ma, .nil, nofun⟩

theorem member_at {members : List (ClientRequest × Bool)} {α : Type} {package : ℕ → α} {request files}
    (m : (request, files) ∈ (members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, package member.2)) :
    ∃ i, (members.map (·.1))[i]? = some request ∧ files = package i := by
  obtain ⟨x, mx, e⟩ := List.mem_map.1 m
  cases e
  exact ⟨x.2, by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mx).1]; rfl, rfl⟩

/-- What a batch can give. -/
theorem mem_batch (scored : Scored P secrets.1) {hash C} {state : H.State} (empty : state.published.slotString = [])
    (honours : Honours H secrets Good hash C state.published state.ρ state.ρ' state.releases) {p requests}
    (good : Good p (H.scored secrets.1 requests)) {r} (m : r ∈ (((H.service secrets).batch state p requests).run hash).support) :
    ∃ bitCheck, r.2.2 = { state with openings := state.openings ++ [bitCheck] } ∧ bitCheck.1 = { state.published with batch := r.1.2 } ∧
      ∀ packages : List (ClientRequest × ProofStrings),
        (∀ request files, (request, files) ∈ packages → ∃ i, requests[i]? = some request ∧ files = r.2.1 i) →
        Fair H secrets hash C (p, r.1, packages) bitCheck := by
  obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
  obtain ⟨salts, ms, m⟩ := mem_bind.1 m
  obtain ⟨index, mi, m⟩ := mem_bind.1 m
  obtain rfl := mem_ruled.1 mi
  obtain ⟨made, mm, m⟩ := mem_bind.1 m
  obtain ⟨digest, md, m⟩ := mem_bind.1 m
  have pass := honours p _ good (τ, salts) (mem_salted.2 ⟨mτ, ms⟩)
  have long := proveBatch_length (ruledHash hash) p (P.indexer.evaluate (ruledHash hash) p) state.releases (H.scored secrets.1 requests)
    (H.onlineProver p secrets state.ρ state.ρ' τ (H.scored secrets.1 requests)) salts
  dsimp only at pass long
  rw [← mem_ruled.1 mm] at pass long
  have dl : digest.length = 32 := by rw [mem_ruled.1 md, hash_length]
  have named i : (made.2 i).2.take 4 = littleEndian 4 i := by rw [mem_ruled.1 mm, opening_slot]
  obtain rfl := mem_pure.1 m
  have text {i : ℕ} {request} (e : requests[i]? = some request) : (H.scored secrets.1 requests)[i]? =
      some ((H.score secrets.1 request).getD 0 :: request.prompt, request.output) := by
    rw [HonestProvers.scored, List.getElem?_map, e]; rfl
  refine ⟨_, rfl, rfl, fun packages all => ⟨pass.reads, fun request files mem wf => ?_, fun request files mem bad => ?_, rfl, fun i lt => ⟨_, by simp [lt], named i⟩, pass.same⟩⟩
  · obtain ⟨i, e, rfl⟩ := all _ _ mem
    obtain ⟨c, sc, v⟩ := score_of_wellFormed (H := H) scored wf
    have t := text e
    rw [sc, Option.getD_some] at t
    dsimp only
    rw [if_pos ⟨_, t, v⟩]
    have yes := pass.accepts i _ t v
    have verdict := pass.verdict i _ t v
    dsimp only [reading] at yes verdict ⊢
    exact ⟨pass.same, by simp only [empty], c, sc, yes, verdict⟩
  · obtain ⟨i, e, rfl⟩ := all _ _ mem
    dsimp only
    rw [if_neg (by rw [text e]; rintro ⟨_, ⟨⟩, v⟩; exact bad ((valid_score_iff scored _).1 v))]
    refine ⟨?_, rfl⟩
    have := long.2 i ((List.getElem?_eq_some_iff.1 (text e)).1.trans_le pass.few)
    have := long.1
    simp only [List.length_append, List.length_take, List.length_drop]
    omega

theorem Inv.snoc {hash C published batches bitChecks state shown bitCheck} (inv : Inv H secrets Good hash C published batches bitChecks state)
    (fair : Fair H secrets hash (C, published.safeguardCommitment) shown bitCheck) :
    Inv H secrets Good hash C published (batches ++ [shown]) bitChecks { state with openings := state.openings ++ [bitCheck] } := by
  refine ⟨inv.opens, inv.empty, inv.honours, List.rel_append inv.fair (.cons fair .nil), fun a ma => ?_⟩
  obtain ⟨lt, e⟩ := inv.answers a ma
  exact ⟨by simp only [List.length_append]; omega, e.trans (List.getElem?_append_left lt).symm⟩

theorem service_keeps {admits} (scored : Scored P secrets.1) (pass : BatchesPass H secrets Good)
    (good : ∀ p requests, admits p requests → Good p (H.scored secrets.1 requests)) (hash) :
    Keeps (H.service secrets) admits hash (Inv H secrets Good hash) where
  start _ := inv_start pass
  batch batch inv ok r m := by
    obtain ⟨bitCheck, e, -, fair⟩ := mem_batch scored inv.empty inv.honours (good _ _ ok) m
    rw [e]
    exact inv.snoc (fair _ fun _ _ => member_at)
  bitCheck k a inv lt r m := by
    obtain rfl := mem_pure.1 m
    exact { inv with answers := List.forall_mem_append.2 ⟨inv.answers, List.forall_mem_singleton.2 ⟨inv.fair.length_eq ▸ lt, rfl⟩⟩ }

theorem Inv.serves {hash} {view : ServiceView P.interface} {state}
    (inv : Inv H secrets Good hash view.commitment view.published view.batches view.asks state) :
    H.ServesClients secrets hash view ∧ H.OpeningsPass False secrets hash view := by
  have each {i : ℕ} {shown} (e : view.batches[i]? = some shown) : ∃ bitCheck, state.openings[i]? = some bitCheck ∧
      Fair H secrets hash (view.commitment, view.published.safeguardCommitment) shown bitCheck := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨_, List.getElem?_eq_getElem (inv.fair.length_eq ▸ lt), inv.fair.get lt _⟩
  refine ⟨⟨by simpa only [evaluate_workRuled] using inv.opens, fun p key file packages m => ?_⟩, fun batch answer m p key file packages e => ?_⟩
  · obtain ⟨i, e⟩ := List.getElem?_of_mem m
    obtain ⟨bitCheck, -, fair⟩ := each e
    refine ⟨fair.key.trans (by rw [evaluate_workRuled]), fun request files own => ?_⟩
    dsimp only
    split
    · obtain ⟨same, -, c, sc, yes, -⟩ := fair.served _ _ own ‹_›
      exact ⟨⟨c, sc, yes⟩, same⟩
    · have k := fair.refused _ _ own ‹_›
      exact ⟨verify_without_setup _ _ _ _ _ _ _ (by rw [k.2]; rfl), k⟩
  · obtain ⟨bitCheck, at', fair⟩ := each e
    refine ⟨bitCheck.1, bitCheck.2, (inv.answers _ m).2.trans at', fair.reads, fun request files own wf => ?_, fair.named.1, fair.named.2, nofun⟩
    obtain ⟨-, shared, c, sc, -, verdict⟩ := fair.served _ _ own wf
    exact ⟨shared, c, sc, verdict⟩

/-- On one copy, an answer has the published files. -/
theorem service_shares {limits : Limits P.BatchLayout} : HoldsInEveryRun (H.service secrets) limits fun _ view =>
    ∀ (n : ℕ) answer, (n, (), some answer) ∈ view.asks → ∀ shown ∈ view.batches[n]?, answer.1 = { view.published with batch := shown.2.1.2 } := by
  refine holds_of_keeps (Inv := fun _ _ first batches asks (state : H.State) => state.published = first ∧
    state.openings.map (·.1) = batches.map (fun shown => { first with batch := shown.2.1.2 }) ∧ ∀ n answer, (n, (), some answer) ∈ asks → state.openings[n]? = some answer)
    (fun hash => ⟨fun s m => ?_, fun batch inv _ r m => ?_, fun k a inv lt r m => ?_⟩) fun _ view state inv n answer m shown e => ?_
  · obtain ⟨a, -, rfl⟩ := mem_start m; exact ⟨rfl, rfl, nofun⟩
  · obtain ⟨_, -, m⟩ := mem_bind.1 m; obtain ⟨_, -, m⟩ := mem_bind.1 m; obtain ⟨_, -, m⟩ := mem_bind.1 m; obtain ⟨_, -, m⟩ := mem_bind.1 m; obtain ⟨_, -, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    refine ⟨inv.1, by simp only [List.map_append, inv.2.1, inv.1]; rfl, fun n answer u => ?_⟩
    have := inv.2.2 n answer u
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1).trans this
  · obtain rfl := mem_pure.1 m
    refine ⟨inv.1, inv.2.1, fun n answer u => (List.mem_append.1 u).elim (inv.2.2 _ _) fun u => ?_⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at u
    exact u.1 ▸ u.2.2.symm
  · have := congrArg (·[n]?) inv.2.1
    simpa only [List.getElem?_map, inv.2.2 n answer m, Option.mem_def.1 e, Option.map_some, Option.some.injEq] using this

/-- Completeness of the service, at any limits whose batches are good. -/
theorem service_holds {limits : Limits P.BatchLayout} (scored : Scored P secrets.1) (pass : BatchesPass H secrets Good)
    (good : ∀ p requests, limits.admits p requests → Good p (H.scored secrets.1 requests)) :
    HoldsInEveryRun (H.service secrets) limits (H.ServesClients secrets) ∧
      HoldsInEveryRun (H.service secrets) limits (H.ServesOpenings secrets) :=
  ⟨holds_of_keeps (service_keeps scored pass good) fun _ _ _ inv => inv.serves.1,
    fun run h v m n answer u p key file packages e =>
      let ⟨s, l, a, b, c, d, f, _⟩ := holds_of_keeps (service_keeps scored pass good) (fun _ _ _ inv => inv.serves.2) run h v m n answer u p key file packages e
      ⟨s, l, a, b, c, d, f, fun _ => service_shares run h v m n (s, l) (a ▸ u) _ e⟩⟩

end Proofs.Serves
