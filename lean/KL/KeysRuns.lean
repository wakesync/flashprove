-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysRuns.lean: runs of the service of KL/Keys: what every run shows, and services that write alike. -/
import KL.KeysShadow
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
section
variable {I : Interface} (S : Service I) {limits : Limits I.Mode} (run : Run I limits) (h : Hash)
/-- As holds_of_invariant; parts are asked of past batches only. -/
theorem invariant (Inv : ServiceView I → S.State → Prop) (start : ∀ x ∈ (S.start.run h).support, Inv { commitment := x.1, published := x.2.1 } x.2.2)
    (log : ∀ view state queries samples, Inv view state → Inv { view with queryLog := queries, randomSamples := samples } state)
    (batch : ∀ view state (b : VerifiableInference.Batch I.Mode), limits.admits b.mode (b.members.map (·.1)) → Inv view state → ∀ made ∈ ((S.batch state b.mode (b.members.map (·.1))).run h).support,
      Inv { view with batches := view.batches ++ [(b.mode, made.1, (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, made.2.1 member.2))] } made.2.2)
    (part : ∀ view state index ask, index < view.batches.length → Inv view state → ∀ made ∈ ((S.part state index ask).run h).support, Inv { view with parts := view.parts ++ [(index, ask, made.1)] } made.2) :
    ∀ view ∈ ((S.world.experiment run.scheduler run.adversary run.batchCount).run h).support, ∃ state, Inv view state := by
  have steps : ∀ (A : Adversary I) (n : ℕ) view state q p, A.Bounded q p view.batches.length → Inv view state → ∀ last ∈ ((S.world.steps run.scheduler A n view state).run h).support, ∃ state, Inv last state := by
    intro A
    induction A with
    | «stop» => exact fun n view state _ _ _ inv last mem => ⟨state, Proof.mem_done mem ▸ inv⟩
    | query input next ih => exact fun n view state _ _ c inv last mem => ih _ n { view with queryLog := view.queryLog ++ [(input, h input)] } _ _ _ (c.2 _) (log _ _ _ _ inv) last mem
    | sample bound next ih => exact fun n view state _ _ c inv last mem => let ⟨j, _, m⟩ := (PMF.mem_support_bind_iff ..).1 mem; ih j n { view with randomSamples := view.randomSamples ++ [j.val] } _ _ _ (c _) (log _ _ _ _ inv) last m
    | askPart index ask next ih =>
      intro n view state _ _ c inv last mem
      obtain ⟨made, source, mem⟩ := mem_bind mem
      exact ih _ n { view with parts := view.parts ++ [(index, ask, made.1)] } _ _ _ (c.2.2 _) (part _ _ _ _ c.2.1 inv made source) last mem
    | nextBatch next ih =>
      rintro (_ | n) view state _ _ c inv last mem; · exact ⟨state, Proof.mem_done mem ▸ inv⟩
      rw [World.steps] at mem
      split at mem; · exact ⟨state, Proof.mem_done mem ▸ inv⟩
      rename_i b e
      obtain ⟨_, source, mem⟩ := mem_bind mem; obtain ⟨made, inner, rfl⟩ := mem_map_run source
      exact ih _ n _ _ _ _ (by rw [List.length_append]; exact c _) (batch _ _ b (run.fits view b e) inv made inner) last mem
  intro view mem
  obtain ⟨x, source, mem⟩ := mem_bind mem
  exact steps _ _ _ _ _ _ (run.bounded ..) (start x source) view mem
/-- Batches that agree on all states that are reached give one law of views. -/
theorem alike (other) (Inv : S.State → Prop) (start : ∀ x ∈ (S.start.run h).support, Inv x.2.2)
    (batch : ∀ σ m l, limits.admits m l → Inv σ → (other σ m l).run h = (S.batch σ m l).run h ∧ ∀ y ∈ ((S.batch σ m l).run h).support, Inv y.2.2) (part : ∀ σ i a, Inv σ → ∀ y ∈ ((S.part σ i a).run h).support, Inv y.2) :
    (({ S with batch := other } : Service I).world.experiment run.scheduler run.adversary run.batchCount).run h = (S.world.experiment run.scheduler run.adversary run.batchCount).run h := by
  have same {α β : Type} {μ : PMF α} {f g : α → PMF β} (k : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := PMF.ext fun b => by
    simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
    by_cases m : a ∈ μ.support; · rw [k a m]
    rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]
  have steps : ∀ (A : Adversary I) (n : ℕ) view σ, Inv σ → (({ S with batch := other } : Service I).world.steps run.scheduler A n view σ).run h = (S.world.steps run.scheduler A n view σ).run h := by
    intro A
    induction A with
    | «stop» => exact fun _ _ _ _ => rfl
    | query i k ih => exact fun _ _ _ e => ih _ _ _ _ e
    | sample b k ih => exact fun _ _ _ e => congrArg (PMF.bind _) (funext fun d => ih d _ _ _ e)
    | askPart i a k ih => exact fun _ _ _ e => (Ride.run_bind ..).trans ((same fun y m => ih _ _ _ _ (part _ _ _ e y m)).trans (Ride.run_bind ..).symm)
    | nextBatch k ih =>
      rintro (_ | n) view σ e; · rfl
      simp only [World.steps]; cases u : run.scheduler view; · rfl
      rename_i x
      obtain ⟨a, b⟩ := batch σ _ _ (run.fits view x u) e
      simp only [Service.world, bind, pure, Ride.run_bind, a, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact same fun y m => ih _ _ _ _ (b y m)
  exact (Ride.run_bind ..).trans ((same fun y m => steps _ _ _ _ (start y m)).trans (Ride.run_bind ..).symm)
end
theorem proveOn_twin {W G V : Type} {P : Protocol W G V} {lengths both s} (q : P.Prover) {tries} (h : Hash)
    (k : ∀ label statement trees, ((tries s (both.1.data q.copy) (both.2.data q.copy)).write true label statement trees).evaluate h = ((q.attempts s (both.1.data q.copy) (both.2.data q.copy)).write true label statement trees).evaluate h) :
    (proveOn P lengths both s { q with attempts := tries }).evaluate h = (proveOn P lengths both s q).evaluate h := by
  simp only [proveOn, writeOn, evaluate_bind, evaluate_pure, k]
variable {V Report : Type} (K : Keys V Report) (x : K.Secrets) (h : Hash)
/-- What the start keeps. -/
def Begun (y : K.Kept) : Prop := y.1 = (drawString K.pieces).evaluate h ∧ (y.2.1.1.2.Full 32 ∧ y.2.1.2 = (K.model.release x.1 y.2.1.1).evaluate h) ∧
  ∀ k, (y.2.2 k).1.2.Full 32 ∧ (y.2.2 k).2 = ((K.guard k).release (x.2 k) (y.2.2 k).1).evaluate h
variable {K x h}
theorem begun (free : K.model.draw.QueryBound 0 ∧ ∀ k, (K.guard k).draw.QueryBound 0) {y} (m : y ∈ ((K.begin x).run h).support) : K.Begun x h y := by
  have one {A : Store} {z a} (free : A.draw.QueryBound 0) (m : a ∈ ((A.make K.trees K.leaves z).run h).support) : a.1.2.Full 32 ∧ a.2 = (A.release z a.1).evaluate h := by
    obtain ⟨d, u, m⟩ := mem_bind m; obtain ⟨_, v, rfl⟩ := mem_map_run m; rw [Ride.run_step, PMF.mem_support_pure_iff] at v; exact ⟨KL.salts_full free u, v⟩
  obtain ⟨a, u, m⟩ := mem_bind m; obtain ⟨b, v, m⟩ := mem_bind m; obtain ⟨_, z, rfl⟩ := mem_map_run m; rw [Ride.run_step, PMF.mem_support_pure_iff] at z
  exact ⟨z, one free.1 u, fun k => one (free.2 k) (mem_each v k)⟩
variable (K x h)
/-- The files of one batch, by slot. -/
def files (y : K.Kept) (m : K.Mode) (t : (K.desk m.1).Tape m.2 × Salts) (requests : List ClientRequest) := (proveOn (K.protocol m) (K.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (K.prover x y m t (Desk.texts requests))).evaluate h
theorem files_on (y m t l) : let f := (K.files x h y m t l 0).1; y.shown.2.1 = (y.shown.1, f.weights, f.names) ∧ y.shown.2.2 m.1 = (f.safeguardCommitment, f.safeguardWeights, f.safeguardNames) := by
  simp only [files, proveOn, writeOn, evaluate_bind, evaluate_pure]; exact ⟨rfl, rfl⟩
/-- **What a run shows**: a start, and for each batch the files that were written; each corrupted client gets its slot's file if its request is in the relation, and each ask gets the bit check. -/
def Shows (Q : K.Kept → K.Mode → List ClientRequest → (ℕ → ProofFiles × Bytes) → Prop) (view : ServiceView K.face) : Prop :=
  ∃ y, K.Begun x h y ∧ (view.commitment, view.published) = y.shown ∧ ∀ i shown, view.batches[i]? = some shown → let m := shown.1; let B := K.desk m.1; ∃ requests files reports, (K.admits m requests ∧ reports = B.reports (x.1, x.2 m.1) m.2 requests) ∧ Q y m requests files ∧
    shown.2.1.1 = { (files 0).1 with client := [] } ∧ (∀ part, (i, (), part) ∈ view.parts → part = some (shown.2.1.1, (List.range (B.Q m.2).slots).map fun slot => (files slot).2, reports)) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → ∃ j, requests[j]? = some request ∧ slot = B.slot m.2 j ∧
      own = if B.relation (x.1, x.2 m.1) m.2 request.prompt request.output then some (files slot).1.client else none
variable {K x}
omit h in
theorem showing (free : (K.model.draw.QueryBound 0 ∧ ∀ k, (K.guard k).draw.QueryBound 0) ∧ ∀ k m, ((K.desk k).tape m).QueryBound 0) {b q p} {Good : Hash → Prop} {Q : Hash → K.Kept → K.Mode → List ClientRequest → (ℕ → ProofFiles × Bytes) → Prop}
    (made : ∀ h y m (t : _ × Salts) requests, Good h → K.Begun x h y → t.2.Full 40 → K.admits m requests → Q h y m requests (K.files x h y m t requests)) :
    HoldsInEveryRun (K.service x) ⟨K.admits, b, q, p⟩ fun h view => Good h → K.Shows x h (Q h) view := fun run h view seen good => by
  let P (y : K.Kept) (shown : Shown K.face) (bitCheck : ProofFiles × List Bytes × List Report) : Prop := let m := shown.1; let B := K.desk m.1; ∃ requests files reports, (K.admits m requests ∧ reports = B.reports (x.1, x.2 m.1) m.2 requests) ∧ Q h y m requests files ∧
    shown.2.1.1 = { (files 0).1 with client := [] } ∧ bitCheck = (shown.2.1.1, (List.range (B.Q m.2).slots).map fun slot => (files slot).2, reports) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → ∃ j, requests[j]? = some request ∧ slot = B.slot m.2 j ∧ own = if B.relation (x.1, x.2 m.1) m.2 request.prompt request.output then some (files slot).1.client else none
  obtain ⟨⟨y, bitChecks⟩, start, shown, batches, parts⟩ := invariant (K.service x) run h (fun u σ => K.Begun x h σ.1 ∧ (u.commitment, u.published) = σ.1.shown ∧ List.Forall₂ (P σ.1) u.batches σ.2 ∧ ∀ a ∈ u.parts, a.1 < σ.2.length ∧ a.2.2 = σ.2[a.1]?)
    (fun _ m => by obtain ⟨y, u, rfl⟩ := mem_map_run m; exact ⟨begun free.1 u, rfl, .nil, nofun⟩) (fun _ _ _ _ k => k)
    (fun u ⟨y, bitChecks⟩ ⟨m, members⟩ ok ⟨start, shown, batches, parts⟩ s w => by
      obtain ⟨t, drawn, w⟩ := mem_bind w; obtain ⟨f, z, rfl⟩ := mem_map_run w; rw [Ride.run_step, PMF.mem_support_pure_iff] at z; obtain rfl : K.files x h y m t _ = f := z.symm
      refine ⟨start, shown, List.rel_append batches (.cons ⟨_, _, _, ⟨ok, rfl⟩, made h y m t _ good start (KL.salts_full (free.2 ..) drawn) ok, rfl, rfl, fun request s mine z => ?_⟩ .nil), fun a z =>
        ⟨(parts a z).1.trans_le (by simp), (parts a z).2.trans (List.getElem?_append_left (parts a z).1).symm⟩⟩
      obtain ⟨⟨⟨r, bit⟩, j⟩, mem, e⟩ := List.mem_map.1 z
      cases e
      have at' : (members.map (·.1))[j]? = some r := by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mem).1]; rfl
      refine ⟨j, at', rfl, ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl⟩
      rw [Desk.texts, List.getElem?_map, at']; simp)
    (fun u ⟨y, bitChecks⟩ i ask lt ⟨start, shown, batches, parts⟩ s w => by
      obtain rfl := Proof.mem_done w
      exact ⟨start, shown, batches, fun a m => (List.mem_append.1 m).elim (parts a) fun e => List.mem_singleton.1 e ▸ ⟨batches.length_eq ▸ lt, rfl⟩⟩) view seen
  refine ⟨y, start, shown, fun i s e => ?_⟩
  obtain ⟨bitCheck, kept, requests, files, reports, a, b, c, d, f⟩ := Proof.forall₂_at batches e
  exact ⟨requests, files, reports, a, b, c, fun part m => (parts _ m).2.trans (kept.trans (congrArg some d)), f⟩
end FlashProve.Compiler.Keys
