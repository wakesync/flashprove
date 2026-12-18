-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLinkRuns.lean: runs of the service of KL/KeysLinked. As KL/KeysRuns. -/
import KL.KeysRuns
import KL.KeysLinked
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
theorem alike_within {I : Interface} {F : Type} (S : LinkingService I F) (budget) {limits : Limits I.Mode} (run : Run (I.withLinks F) limits.withLinks) (h : Hash) (other) (Inv : S.State → Prop) (start : ∀ x ∈ (S.start.run h).support, Inv x.2.2)
    (batch : ∀ σ m l, limits.admits m l → Inv σ → (other σ m l).run h = (S.batch σ m l).run h ∧ ∀ y ∈ ((S.batch σ m l).run h).support, Inv y.2.2) (part : ∀ σ i a, Inv σ → ∀ y ∈ ((S.part σ i a).run h).support, Inv y.2)
    (link : ∀ σ n, Inv σ → ∀ y ∈ ((S.link σ n).run h).support, Inv y.2) :
    ((({ S with batch := other } : LinkingService I F).within budget).world.experiment run.scheduler run.adversary run.batchCount).run h = ((S.within budget).world.experiment run.scheduler run.adversary run.batchCount).run h := by
  refine alike (S.within budget) run h (({ S with batch := other } : LinkingService I F).within budget).batch (fun σ => Inv σ.2) (fun _ m => by obtain ⟨y, u, rfl⟩ := mem_map_run m; exact start y u) (fun ⟨t, σ⟩ m l ok z => ?_) fun ⟨t, σ⟩ i a z y u => ?_
  · simp only [LinkingService.within]; split; swap; · exact ⟨rfl, fun _ u => by obtain rfl := Proof.mem_done u; exact z⟩
    cases m; · exact ⟨rfl, fun _ u => by obtain ⟨y, v, rfl⟩ := mem_map_run u; exact link _ _ z y v⟩
    exact ⟨(Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (batch _ _ _ ok z).1).trans (Ride.run_bind ..).symm), fun _ u => by obtain ⟨y, v, rfl⟩ := mem_map_run u; exact (batch _ _ _ ok z).2 y v⟩
  simp only [LinkingService.within] at u; revert u; cases batchAt t i <;> intro u; · obtain rfl := Proof.mem_done u; exact z
  obtain ⟨y, v, rfl⟩ := mem_map_run u; exact part _ _ _ z y v
variable {V Report : Type} {K : Keys V Report} (R : K.Links) (x : K.Secrets) (h : Hash)
/-- What is kept now: what the start made, or what a link made from it. -/
def Links.Now (first y : K.Kept) : Prop := y = first ∨ y.1 = first.1 ∧ (∃ f : _ × Salts, f.2.Full 32 ∧ y.2.1 = (R.model.relinked x.1 first.2.1 f).evaluate h) ∧
  ∀ k, ∃ f : _ × Salts, f.2.Full 32 ∧ y.2.2 k = ((R.guard k).relinked (x.2 k) (first.2.2 k) f).evaluate h
variable {R x h} in
theorem Links.now (free : K.model.draw.QueryBound 0 ∧ ∀ k, (K.guard k).draw.QueryBound 0) {first y} (m : y ∈ ((R.relink x first).run h).support) : R.Now x h first y := by
  have one {A : Store} {L : A.Renewal} {z a b} (free : A.draw.QueryBound 0) (m : b ∈ ((L.relink K.trees K.leaves z a).run h).support) : ∃ f : _ × Salts, f.2.Full 32 ∧ b = (L.relinked z a f).evaluate h := by
    obtain ⟨f, u, v⟩ := mem_bind m; rw [Ride.run_step, PMF.mem_support_pure_iff] at v; exact ⟨f, KL.salts_full free u, v⟩
  obtain ⟨a, u, m⟩ := mem_bind m; obtain ⟨b, v, rfl⟩ := mem_map_run m
  exact .inr ⟨rfl, one free.1 u, fun k => one (free.2 k) (mem_each v k)⟩
/-- The files lie on the posted ones of the model and of this safeguard. -/
def On {n : ℕ} (posts : Posted × (Fin n → Posted)) (k : Fin n) (f : ProofFiles) : Prop := posts.1.2 = (f.weights, f.names) ∧ posts.2 k = (f.safeguardCommitment, f.safeguardWeights, f.safeguardNames)
variable (K) in
/-- **What a run with links shows**, as Keys.Shows; a batch lies on the files of the last link. -/
def ShowsLinked (budget : LinkBudget) (Q : K.Kept → K.Mode → List ClientRequest → (ℕ → ProofFiles × Bytes) → Prop) (view : ServiceView K.linked) : Prop :=
  ∃ y, K.Begun x h y ∧ (view.commitment, view.published) = y.shown ∧ view.ServedWithin budget ∧
    (∀ turn m file own more, view.batches[turn]? = some (some m, some (.inl file), own :: more) → On ((view.linkBefore turn).getD view.published) m.1 file.1) ∧
    ∀ i shown, view.withoutLinks.batches[i]? = some shown → let m := shown.1; let B := K.desk m.1; ∃ requests files reports, (K.admits m requests ∧ reports = B.reports (x.1, x.2 m.1) m.2 requests) ∧ Q y m requests files ∧
    shown.2.1.1 = { (files 0).1 with client := [] } ∧ (∀ part, (i, (), part) ∈ view.withoutLinks.parts → part = some (shown.2.1.1, (List.range (B.Q m.2).slots).map fun slot => (files slot).2, reports)) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → ∃ j, requests[j]? = some request ∧ slot = B.slot m.2 j ∧
      own = if B.relation (x.1, x.2 m.1) m.2 request.prompt request.output then some (files slot).1.client else none
variable {R x}
omit h in
theorem Links.served (free : (K.model.draw.QueryBound 0 ∧ ∀ k, (K.guard k).draw.QueryBound 0) ∧ ∀ k m, ((K.desk k).tape m).QueryBound 0) {budget b q p} {Good : Hash → Prop} {Q : Hash → K.Kept → K.Mode → List ClientRequest → (ℕ → ProofFiles × Bytes) → Prop}
    (made : ∀ h first y m (t : _ × Salts) requests, Good h → K.Begun x h first → R.Now x h first y → t.2.Full 40 → K.admits m requests → Q h first m requests (K.files x h y m t requests)) :
    HoldsInEveryRun (R.service budget x) (Limits.withLinks ⟨K.admits, b, q, p⟩) fun h view => Good h → K.ShowsLinked x h budget (Q h) view := fun run h view seen good => by
  let P (y : K.Kept) (shown : Shown K.face) (bitCheck : ProofFiles × List Bytes × List Report) : Prop := let m := shown.1; let B := K.desk m.1; ∃ requests files reports, (K.admits m requests ∧ reports = B.reports (x.1, x.2 m.1) m.2 requests) ∧ Q h y m requests files ∧
    shown.2.1.1 = { (files 0).1 with client := [] } ∧ bitCheck = (shown.2.1.1, (List.range (B.Q m.2).slots).map fun slot => (files slot).2, reports) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → ∃ j, requests[j]? = some request ∧ slot = B.slot m.2 j ∧ own = if B.relation (x.1, x.2 m.1) m.2 request.prompt request.output then some (files slot).1.client else none
  obtain ⟨⟨⟨first, y, bitChecks⟩, start, shown, -, batches, parts⟩, lies⟩ := VerifiableInference.Links.within_keeps (R.linking x) budget ⟨K.admits, b, q, p⟩ b h
    (fun u l σ => K.Begun x h σ.1 ∧ (u.commitment, u.published) = σ.1.shown ∧ (R.Now x h σ.1 σ.2.1 ∧ l.getLast?.getD u.published = σ.2.1.shown.2) ∧ List.Forall₂ (P σ.1) u.batches σ.2.2 ∧ ∀ a ∈ u.parts, a.1 < σ.2.2.length ∧ a.2.2 = σ.2.2[a.1]?)
    (fun c l s => On (l.getD c.2) s.1.1 s.2.1.1)
    (fun _ m => by obtain ⟨y, u, rfl⟩ := mem_map_run m; exact ⟨begun free.1 u, rfl, ⟨.inl rfl, rfl⟩, .nil, nofun⟩) (fun _ _ _ _ _ k => k)
    (fun u l ⟨first, y, bitChecks⟩ ⟨m, members⟩ ⟨start, shown, now, batches, parts⟩ ok s w => by
      obtain ⟨_, w₁, rfl⟩ := mem_map_run w
      obtain ⟨t, drawn, w₂⟩ := mem_bind w₁; obtain ⟨f, z, rfl⟩ := mem_map_run w₂; rw [Ride.run_step, PMF.mem_support_pure_iff] at z; obtain rfl : K.files x h y m t _ = f := z.symm
      refine ⟨⟨start, shown, now, List.rel_append batches (.cons ⟨_, _, _, ⟨ok, rfl⟩, made h first y m t _ good start now.1 (KL.salts_full (free.2 ..) drawn) ok, rfl, rfl, fun request s mine z => ?_⟩ .nil), fun a z =>
        ⟨(parts a z).1.trans_le (by simp), (parts a z).2.trans (List.getElem?_append_left (parts a z).1).symm⟩⟩, ?_⟩
      · obtain ⟨⟨⟨r, bit⟩, j⟩, mem, e⟩ := List.mem_map.1 z
        cases e
        have at' : (members.map (·.1))[j]? = some r := by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mem).1]; rfl
        refine ⟨j, at', rfl, ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl⟩
        rw [Desk.texts, List.getElem?_map, at']; simp; rfl
      · have := K.files_on x h y m t (members.map (·.1))
        exact (congrArg (On · _ _) now.2).mpr ⟨congrArg Prod.snd this.1, this.2⟩)
    (fun u l ⟨first, y, bitChecks⟩ i ask ⟨start, shown, now, batches, parts⟩ lt s w => by
      obtain ⟨_, w₁, rfl⟩ := mem_map_run w; obtain rfl := Proof.mem_done w₁
      exact ⟨start, shown, now, batches, fun a m => (List.mem_append.1 m).elim (parts a) fun e => List.mem_singleton.1 e ▸ ⟨batches.length_eq ▸ lt, rfl⟩⟩)
    (fun u l ⟨first, y, bitChecks⟩ ⟨start, shown, now, batches, parts⟩ _ s w => by
      obtain ⟨z, w₁, rfl⟩ := mem_map_run w
      exact ⟨start, shown, ⟨Links.now free.1 w₁, by rw [List.getLast?_concat]; rfl⟩, batches, parts⟩) run view seen
  have served := VerifiableInference.Links.served _ run h view seen
  refine ⟨first, start, shown, served, fun turn mode file own more e => ?_, fun i s e => ?_⟩
  · obtain ⟨s, u, k⟩ | k := lies turn _ e
    · obtain ⟨_, _, _⟩ := s; cases (Prod.mk.inj u).1; cases (Prod.mk.inj (Prod.mk.inj u).2).1; exact k
    have := served turn _ e
    split at this
    exacts [absurd (this.2 own (.head _)) (by rw [k own (.head _)]; nofun), nomatch this]
  obtain ⟨bitCheck, kept, requests, files, reports, a, b, c, d, f⟩ := Proof.forall₂_at batches e
  exact ⟨requests, files, reports, a, b, c, fun part m => (parts _ m).2.trans (kept.trans (congrArg some d)), f⟩
end FlashProve.Compiler.Keys
