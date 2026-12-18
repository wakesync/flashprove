-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalServe.lean: lemmas under the final statements on the honest provider. -/
import KL.FinalProof
namespace KL.Final.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted PublicFiles
open scoped ENNReal NNRat Classical
variable {setup : Setup} (provider : Provider setup)
theorem planned : honest setup.schedules provider.plans setup.certificates (tier setup.schedules.pair) := by
  have := provider.accepted; revert this; generalize provider.plans = X; obtain ⟨⟨_, _ | _, _ | _⟩, _⟩ := setup <;> exact fun k => (Bool.and_eq_true_iff.1 k).1
theorem offered : type_of% (Spun.offered (whole := fun _ => False) (checked setup.accepted).1 (planned provider) rfl rfl rfl provider.meets provider.somePlaces nofun) :=
  Spun.offered (checked setup.accepted).1 (planned provider) rfl rfl rfl provider.meets provider.somePlaces nofun
theorem score_eq : setup.kernel.scoreFrom provider.firstClass = fun w _ => provider.score w := by
  funext w m r; simp only [Guarded.scoreFrom, Provider.score, relation_iff, show setup.kernel.classes = 42 from (facts setup).1]
theorem classes (path : PublicFiles) (m requests) (b c : ClientRequest → ℕ) (h : path.Admitted m (List.map (fun r => withClass (b r) r) requests)) : path.Admitted m (requests.map fun r => withClass (c r) r) := by
  obtain ⟨_, _, _ | _⟩ := path
  · simp only [Admitted, List.length_map, List.forall_mem_map] at h ⊢; exact h
  simp only [Admitted, Says.Further.placed, roomy, List.length_map, System.texts, List.map_map, List.forall_mem_map] at h ⊢
  refine h.imp_right fun h => ?_
  split at h <;> rename_i z <;> [(rw [if_pos z]; exact h); rw [if_neg z]]
  intro i _ m; obtain ⟨r, k, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m); exact (h i _ (List.getElem?_map.trans (congrArg (Option.map _) k)) :)
theorem limits_eq (n) : (setup.kernel.scoredTerms provider.planned provider.tables n (2 ^ 64) (2 ^ 64) provider.firstClass).limits = { provider.limits with batches := n } :=
  congrArg (Limits.mk · _ _ _) (funext₂ fun _ _ => propext ⟨fun h => (provider.admits ..).1 (h (fun _ => 0) fun _ => (by decide : 0 < 42).trans_eq (facts setup).1.symm),
    fun h c _ => (provider.admits ..).2 (classes _ _ _ (fun _ => 0) c h)⟩)
theorem serves : Serves provider.compiled provider.simulators (zeroKnowledgeError setup) :=
  have ⟨a, b⟩ := (offered provider).1 provider.batchLimit (min_le_left ..) (2 ^ 64) (2 ^ 64)
  have small := (add_le_add_left (b (2 ^ 64 + (1 + provider.batchLimit))) _).trans (Proof.tiers setup (min_le_right ..))
  have k := a.scored provider.firstClass
  ⟨k.1, fun s w run => ⟨(k.2 s w run).1.trans small, (k.2 s w run).2⟩, k.3, fun s w run => ⟨(k.4 s w run).1.trans small, (k.4 s w run).2⟩⟩
/-- The class that the service claims, by whether the request is well formed. -/
theorem claimed (w m) (r : ClientRequest) : let c := (setup.kernel.scoreFrom provider.firstClass w m r).getD 0
    if setup.WellFormed (0 :: r.prompt) r.output then c ∈ provider.score w r ∧ setup.kernel.relation w m (c :: r.prompt) r.output else c = 0 ∧ ¬setup.kernel.relation w m (c :: r.prompt) r.output := by
  rw [score_eq]; dsimp only; split <;> rename_i fit
  · obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (show (provider.score w r).isSome from List.find?_isSome.2 ⟨20, List.mem_rotate.2 (by decide), decide_eq_true ((files setup).weakest (Weights.plain w) ⟨by simp [request], fit.2⟩)⟩)
    rw [e]; exact ⟨rfl, (relation_iff ..).2 (by simpa using List.find?_some e)⟩
  · rw [show provider.score w r = none from List.find?_eq_none.2 fun c _ v => fit ⟨by simp [request], (of_decide_eq_true v).1.2⟩]
    exact ⟨rfl, fun v => fit ((relation_iff ..).1 v).1⟩
omit provider in
theorem linked_at (h cc p o) (π : setup.Proof) (evidence) : let P := setup.protocols.linked π.1; let yes := (Check.at (endRule.on h) (P.checkLinked P.links false cc.1 p o π.2.1 π.2.2)).isSome
    (setup.verify cc.1 p o π).evaluate h = yes ∧ (setup.bitCheck.check cc p o π).evaluate h = decide (yes ∧ π.2.1.safeguardCommitment = cc.2) ∧
    Provider.readings h cc π evidence = fun slot => ((Check.at (endRule.on h) (P.bitCheckLinked P.links cc { π.2.1 with client := [] } π.2.2 evidence)).bind (·.lookup slot)).map (π.1, ·) :=
  ⟨(evaluate_underRule ..).trans (some_eq ..), (evaluate_underRule ..).trans (evaluate_bind ..),
    (evaluate_underRule ..).trans ((evaluate_bind ..).trans (congrArg (fun (r : ℕ → Option ℕ) slot => (r slot).map (π.1, ·)) (read_linked (setup.protocols.linked π.1) ..)))⟩
theorem plain_at (h cc p o m f evidence) : let A := provider.compiled.bitCheck m false
    (setup.verify cc.1 p o (m, f, none, none)).evaluate h = (provider.compiled.verify m cc.1 p o f).evaluate h ∧ (setup.bitCheck.check cc p o (m, f, none, none)).evaluate h = (A.check cc p o f).evaluate h ∧
    Provider.readings h cc (m, f, none, none) evidence = fun slot => ((A.read cc (A.shared f) evidence).evaluate h slot).map (m, ·) := by
  obtain ⟨a, b, c⟩ := linked_at h cc p o (m, f, none, none) evidence
  have k {β} := unlinked (setup.protocols.linked m) (fun _ _ k => if_neg k) _ rfl (fun _ _ k => if_neg k) (β := β) (endRule.on h)
  have one := congrArg Option.isSome (show Check.at _ ((setup.protocols.linked m).checkLinked _ false cc.1 p o f (none, none)) = Check.at _ ((setup.protocols.linked m).checkClient false cc.1 p o f) from k _ _ _ rfl)
  refine ⟨a.trans (one.trans ((evaluate_underRule ..).trans (some_eq ..)).symm), b.trans ?_, c.trans ?_⟩
  · rw [one]; symm; exact (evaluate_underRule ..).trans (evaluate_bind ..)
  · rw [show Check.at _ ((setup.protocols.linked m).bitCheckLinked _ cc _ (none, none) evidence) = Check.at _ ((setup.protocols.linked m).bitCheck cc { f with client := [] } evidence) from k cc _ _ rfl]
    refine congrArg (fun (r : ℕ → Option ℕ) slot => (r slot).map (m, ·)) (.symm ?_); exact (evaluate_underRule ..).trans (evaluate_bind ..)
theorem opens {s w h c c'} (k : setup.kernel.Opens provider.planned provider.tables (w, s) (endRule.on h) c c') : Provider.Opens s w h (c, c') :=
  let ⟨⟨r, a⟩, b⟩ := k; let ⟨t, b⟩ := b provider.somePlaces
  ⟨⟨((setup.kernel.staff provider.planned provider.tables).randomness r, ((setup.kernel.lots provider.planned).salts r).1), (a provider.somePlaces).trans (evaluate_underRule ..).symm⟩, (t.1, t.2.1), b.trans (evaluate_underRule ..).symm⟩
theorem reports_eq (s w m) (members : List (ClientRequest × Bool)) : setup.kernel.reports provider.tables (w, s) m (members.map fun x => withClass ((provider.score w x.1).getD 0) x.1) = provider.shownVerdicts s w m members := by
  rw [Spun.reports, show provider.tables.verdict m (w, s) _ = _ from funext (provider.verdicts m w s _), System.texts, List.map_map]; rfl
theorem leaks_eq (s w) : provider.compiled.clientLeak () w = provider.clientLeak w ∧ provider.compiled.leakWithBits s w = provider.leakWithBits s w := by
  refine ⟨funext fun b => ?_, funext fun b => ?_⟩; · show PMF.pure ((List.map (setup.kernel.scoreFrom _ w b.mode) _, _), ()) = _; rw [score_eq]; rfl
  show PMF.pure ((List.map (setup.kernel.scoreFrom _ w b.mode) _, _), setup.kernel.reports provider.tables (w, s) b.mode (List.map (fun m : ClientRequest × Bool => withClass ((setup.kernel.scoreFrom _ w b.mode m.1).getD 0) m.1) _)) = _
  rw [score_eq, reports_eq]; rfl
theorem hidden {service simulators ε} (k : Serves { provider.compiled with service } simulators ε) (s w) :
    ZeroKnowledgeBy (I := setup.interface) (simulators.forClients ()) (service s w) (provider.clientLeak w) { provider.limits with parts := 0 } ε ∧
    ZeroKnowledgeBy (I := setup.interface) (simulators.forBits ()) (service s w) (provider.leakWithBits s w) provider.limits ε := by
  have a := k.hidesFromClients s w; have b := k.hidesWithBits s w
  erw [FlashProve.Final.Proof.showing_id] at a
  rw [show provider.compiled.limits = provider.limits from limits_eq provider _] at a b
  exact ⟨(leaks_eq provider s w).1 ▸ a, (leaks_eq provider s w).2 ▸ b⟩
theorem hides (s w) : ZeroKnowledgeBy provider.simulatorForClients (provider.service s w) (provider.clientLeak w) { provider.limits with parts := 0 } (zeroKnowledgeError setup) ∧
    ZeroKnowledgeBy provider.simulatorForBits (provider.service s w) (provider.leakWithBits s w) provider.limits (zeroKnowledgeError setup) := hidden provider (serves provider) s w
variable (budget) (renews : provider.Renews budget) (s w)
theorem leak_eq : (setup.kernel.scores provider.firstClass w).leak (leakWithLinks (setup.kernel.tells provider.tables (w, s))) = provider.leakWithLinks s w := by
    funext ⟨m, members⟩; cases m; · exact PMF.pure_map ..
    rename_i m
    have t : ∀ r, decide (setup.kernel.relation w m ((provider.score w r).getD 0 :: r.prompt) r.output) = (provider.score w r).isSome := fun r => by
      have := Guarded.scoreFrom_iff (S := setup.kernel) provider.firstClass (w := w) (mode := m) (request := r); rw [score_eq] at this; simp [this]
    simp only [Labels.leak, Labels.batch, Labels.tag, leakWithLinks, Spun.tells, Guarded.scores, PMF.pure_map, Option.bind_some, score_eq, List.map_map, Function.comp_def, Provider.leakWithLinks,
      Provider.scores, Provider.numbers, List.zipIdx_map, List.filter_map, Prod.map, withClass, t, id]
    erw [reports_eq]; congr 5
    conv_rhs => rw [VerifiableInference.Batch.corrupted, ← List.zipIdx_map_fst 0 members]
    simp only [List.filter_map, List.map_map, Function.comp_def]
include renews
omit s w in
theorem linkError_le [Lifetime] : setup.kernel.linkError provider.planned (1 / 2 ^ 180) budget Lifetime.turns (2 ^ 64) + 1 / 2 ^ 250 ≤ zeroKnowledgeErrorWithLinks setup := by
  refine (add_le_add_left ((offered provider).2 renews.1 budget renews.2.1 renews.2.2.2 Lifetime.turns (2 ^ 64) (2 ^ 64)).2 _).trans ?_
  exact Lifetime.links_le renews.2.2.1
theorem hidesLinked [Lifetime] : ZeroKnowledgeBy (provider.simulatorWithLinks budget) (provider.serviceWithLinks budget s w) (provider.leakWithLinks s w) provider.limitsWithLinks (zeroKnowledgeErrorWithLinks setup) := by
  have k := ((offered provider).2 renews.1 budget renews.2.1 renews.2.2.2 Lifetime.turns (2 ^ 64) (2 ^ 64)).1.scored provider.firstClass (w, s)
  rw [limits_eq] at k; dsimp only at k; rw [leak_eq] at k
  exact fun run => ⟨(k run).1.trans (linkError_le provider budget renews), (k run).2⟩
omit renews in
theorem untagged {I : Interface} {F} (f) (v : ServiceView (I.withLinks F)) : (v.onRequests f).turns = v.turns ∧ (v.onRequests f).withoutLinks = v.withoutLinks.onRequests (f ∘ some) ∧ (v.onRequests f).linkBefore = v.linkBefore := by
  have a : (v.onRequests f).turns = v.turns := List.map_map.trans (List.map_congr_left (by rintro ⟨_, _ | _ | _, _⟩ - <;> rfl))
  refine ⟨a, ?_, by funext; simp only [ServiceView.linkBefore, ServiceView.links, ServiceView.onRequests, ← List.map_take, List.filterMap_map, Function.comp_def]⟩
  simp only [ServiceView.withoutLinks, a]; simp only [ServiceView.onRequests, List.filterMap_map, List.map_filterMap]
  congr 2; funext ⟨m, x, l⟩; rcases m with _ | _ <;> rcases x with _ | _ | _ <;> simp [List.filterMap_map, List.map_filterMap, Function.comp_def]
omit renews in
theorem servedLinked {hash view} (k : setup.kernel.Shows provider.planned provider.tables (provider.plans.links setup.schedules.pair) provider.somePlaces provider.trees (w, s) budget (endRule.on hash)
    (ServiceView.onRequests (setup.kernel.scores provider.firstClass w).tag view)) : provider.ServedWithLinks budget s w hash view := by
  obtain ⟨first, m, a, b, c, d⟩ := k
  obtain ⟨u₁, u₂, u₃⟩ := untagged (setup.kernel.scores provider.firstClass w).tag view
  refine ⟨first, m, opens provider a, fun t x e => ?_, fun t p f own more e => u₃ ▸ c t p f _ _ (List.getElem?_map.trans (congrArg _ e)), fun i places file packages e => ?_⟩
  · have := b t _ (List.getElem?_map.trans (congrArg _ e)); erw [u₁] at this; simpa only [List.forall_mem_map] using this
  erw [u₂] at d
  obtain ⟨⟨_, evidence, reports⟩, ⟨rfl, empty, same, v, read, all⟩, parts⟩ := d i _ (List.getElem?_map.trans (congrArg _ e))
  dsimp only at *
  have held (client) : let x := besideSetup (first.weights, first.safeguardWeights) { file.1 with client }; let y := besideSetup (first.weights, first.safeguardWeights) file.1
      ({ x.1 with client := [] }, x.2) = y ∧ x.1.client = client ∧ x.1.safeguardCommitment = first.safeguardCommitment := by
    unfold besideSetup; rw [← empty, ← same]; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  have reads (slot) (lt : slot < setup.schedules.slots) : Provider.readings hash (view.commitment, first.safeguardCommitment) (places, besideSetup (first.weights, first.safeguardWeights) file.1) evidence slot = some (places, v slot) := by
    rw [(linked_at hash _ [] [] _ evidence).2.2]; dsimp only
    have := congrArg Prod.fst (held file.1.client).1; dsimp only at this; erw [this, read]
    refine congrArg (Option.map _) (show List.lookup slot ((List.range setup.schedules.slots).map _) = some _ from ?_)
    have := List.mem_range.2 lt; revert this; induction List.range _ <;> simp_all [List.lookup_cons]; rename_i ih; rintro (rfl | h); simp; split <;> simp_all
  refine ⟨evidence, reports, parts, fun slot lt => by rw [reads slot lt]; rfl, fun member slot own m => ?_⟩
  have g := all _ slot own (List.mem_map_of_mem m)
  have z := claimed provider w places member
  dsimp only at z; split <;> rename_i fit
  · rw [if_pos fit] at z; erw [if_pos z.2] at g
    obtain ⟨⟨lt, -⟩, right, client, o, n, yes⟩ := g
    obtain ⟨p, q, -⟩ := linked_at hash (view.commitment, first.safeguardCommitment) (_ :: member.prompt) member.output (places, besideSetup (first.weights, first.safeguardWeights) { file.1 with client }) []
    have yes' := congrArg Option.isSome yes
    refine ⟨client, o, _, z.1, p.trans yes', q.trans (decide_eq_true ⟨yes', (held client).2.2⟩), ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨congrArg (places, ·) ((held client).1.trans (held file.1.client).1.symm), (places, v slot), ?_, (right_iff ..).1 right⟩
    exact (congrArg _ ((congrArg (fun l : Bytes => number ((l.drop 1).take 4)) (held client).2.1).trans n)).trans (reads slot lt)
  · rw [if_neg fit] at z; erw [if_neg z.2] at g; exact g
omit renews
omit provider in
theorem unthin (F : Says.Further) (T : Papers) (L once batch) : F.sharedFaults T.thin.unfed L once batch = F.sharedFaults T.unfed L once batch := F.thin_shared ..
omit provider in
set_option maxHeartbeats 1600000 in
theorem formed {X} (ok : setup.Planned X) : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = [] := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, F, shared⟩, yes, _⟩ := setup
  unfold PublicFiles.Accepted at yes; rw [ahead_eq] at yes; obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes; replace h := (before_ok h).2.2.2.2
  rcases F with _ | ⟨F, a⟩ <;> cases shared <;> replace ok := List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2) <;>
    have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1 <;> refine ⟨?_, ok.2⟩
  · exact pair_format T.unfed L r ok.1
  · exact shared_format T.unfed L r ok.1
  · replace r : F.allFaults T.unfed L once batch = [] := (F.thin_faults T L once batch false).symm.trans r
    exact Says.Further.formed (T := T.unfed) r (List.append_eq_nil_iff.1 ok.1).1
  replace r : F.sharedFaults T.thin.unfed L once batch = [] := r; rw [unthin] at r
  exact Says.Further.formed_shared (T := T.unfed) r (List.append_eq_nil_iff.1 ok.1).1
omit provider in
def loose (path : PublicFiles) (w : (files path).Index) (free : path.Unfixed (path.layout.branch w.1)) : path.Weights :=
  ⟨w.1, w.2.1, by obtain ⟨_, _ | _, _⟩ := path; exacts [w.2.2, Says.Further.loose w.2.2 (free _ rfl)]⟩
omit provider in
theorem provides (setup : Setup) (plans) (ok : setup.Planned plans) : 2 ^ 13 ≤ plans.serves setup.schedules.pair ∧ Nonempty setup.Safeguard ∧ ∀ (_ : setup.Weights) endTokens,
    ∃ provider : Provider setup, provider.plans = plans ∧ provider.endTokens = endTokens := by
  refine ⟨by revert ok; obtain ⟨⟨_, _ | _, _ | _⟩, _⟩ := setup <;> exact fun k => of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).2).1).2, ?_⟩
  have any (w : setup.Weights) {m} (k : ∀ p o, setup.ValidOutput w p o → setup.Admitted m [⟨0, p, o⟩]) (p o) (fit : setup.WellFormed p o) : setup.Admitted m [⟨0, p, o⟩] := by
    obtain _ | ⟨d, p⟩ := p; · exact absurd fit.2.2.1 (by simp [request])
    exact classes _ _ [⟨0, p, o⟩] (fun _ => 20) (fun _ => d) (k _ o ((files setup).weakest w.plain ⟨by simp [request], fit.2⟩))
  have at' {α : Type} {o : Option α} {x} (m : x ∈ o) (f : α → ℕ) : f x = o.elim 0 f := by cases m; rfl
  have rel := relation_iff setup; obtain ⟨-, -, wide, sized⟩ := facts setup; have plain := unclassified setup
  have slots : 0 < setup.schedules.slots := by
    revert ok; obtain ⟨⟨_, _ | _, _ | _⟩, _⟩ := setup <;> exact fun k => (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).1).2).1.1
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨F, a⟩, _ | _⟩, yes, listed⟩ := setup
  · obtain ⟨-, n, s, W, a, b, c⟩ := Cards.Thin.serves _ _ _ _ _ _ yes ok
    exact ⟨(s 0 Lineup.length_members.1).elim fun x _ => ⟨x.2⟩, fun _ e => ⟨⟨plans, ok, W, a, b, fun m w s texts slot => let ⟨_, m, e⟩ := c m (w, s) texts slot; e.trans (at' m (·.verdict _ _ _)), e, (),
      fun _ _ v => ⟨slots, List.forall_mem_singleton.2 (v.2.2.more sized.1.2.1)⟩⟩, rfl, rfl⟩⟩
  · obtain ⟨⟨n, s⟩, ⟨W, ⟨m, alone⟩, a, b, c⟩, -⟩ := Cards.Thin.Packed.serves _ _ _ _ _ _ yes ok
    have nz : T.spans ≠ 0 := by have := (Single.sized_shared yes).2.1; dsimp only at this; omega
    replace b m r := Says.Further.placed_eq nz m ▸ b m r; replace c m x := Says.Further.wholes_eq L nz m ▸ c m x
    exact ⟨(s 0 Lineup.length_members.1).elim fun x _ => ⟨x.2⟩, fun w e => ⟨⟨plans, ok, W, a, b, fun m w s texts slot => let ⟨_, m, e⟩ := c m (w, s); (congrFun₂ e ..).trans (at' m (· _ _ texts slot)), e, m,
      any w fun p o v => (b ..).1 (alone w p o ((rel w m p o).2 v))⟩, rfl, rfl⟩⟩
  · obtain ⟨-, n, ⟨s⟩, -, k⟩ := F.serves _ _ _ _ _ _ _ yes ok
    exact ⟨⟨s⟩, fun w e => let ⟨W, a, b, c⟩ := k (w, s); ⟨⟨plans, ok, W, a, b, fun m w s texts slot => let ⟨_, m, e⟩ := c m (w, s) texts slot; e.trans ((congrArg (F.share F.place) (at' m (·.verdict _ _ _))).trans (congrFun (PublicFiles.shownAt_eq _ (plain nofun) _) _).symm), e, (),
      fun _ _ v => ⟨slots, List.forall_mem_singleton.2 (v.2.2.more sized.1.2.1)⟩⟩, rfl, rfl⟩⟩
  · obtain ⟨⟨n, ⟨s⟩, -⟩, k, -⟩ := F.serves_shared _ _ _ _ _ _ _ yes ok
    refine ⟨⟨s⟩, fun w e => ?_⟩; obtain ⟨W, ⟨m, alone⟩, a, b, c⟩ := k (w, s)
    have b' m r := b m r
    refine ⟨⟨plans, ok, W, a, b', fun m w s texts slot => ?_, e, m, any w fun p o v => (b' ..).1 (alone w p o ((rel w m p o).2 v))⟩, rfl, rfl⟩
    obtain ⟨_, u, e⟩ := c m (w, s)
    exact (congrFun₂ e ..).trans (congrArg (F.shownAt T slot) (at' u (· _ _ texts slot)))
theorem arguesFinely (s) : CommitAndProve.IsZKCPArgWith setup.relation (provider.argumentAtPlaces s) setup.argumentExtractor provider.simulatorAtPlaces 0
    (fun a b => soundnessError (a + b)) (Single.Files.finePrivacyError { files setup with X := provider.plans }) := by
  have c := checked setup.accepted; have h := planned provider
  have k := (Spun.offered c.1 h rfl rfl rfl provider.meets provider.somePlaces fun _ => id).1
  have := Single.closed { files setup with X := provider.plans } (S := setup.kernel) (H := provider.planned) (W := provider.tables) (s := s) (first := provider.somePlaces) (mode := provider.somePlaces)
    (whole := fun m => ∀ w p o, setup.kernel.relation w m p o → provider.tables.admits m [⟨0, p, o⟩]) (fun w p o v => (provider.admits ..).2 (provider.takesAnyOne p o ((relation_iff ..).1 v).1))
    (fun n le q => (k n le q 0).1.closed _ _ _ _ c.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2).1 fun _ => id) (fun n le => (k n le 0 0).2) c.2.1
  rw [show Single.bindingError = _ from funext₂ Single.bindingError_eq] at this
  exact (show (Single.system setup.kernel provider.planned provider.tables s provider.somePlaces).asRelation (setup.kernel.relation · provider.somePlaces) = setup.relation from
    congrArg (CommitAndProve.IndexedRelation.mk · _) (funext₃ fun w x _ => propext (relation_iff setup w _ x.1 x.2))).subst (motive := (CommitAndProve.IsZKCPArgWith · (provider.argumentAtPlaces s) setup.argumentExtractor provider.simulatorAtPlaces 0 _ _)) this
include provider in
theorem shownRight (w s m requests) (ok : setup.Admitted m requests) (slot) (lt : slot < setup.schedules.slots) : let v := setup.shownAt slot (setup.wholeVerdict m w s (System.texts requests) slot)
    let text := (System.texts requests).getD slot ([], []); v < setup.schedules.verdicts ∧ (setup.ValidOutput w text.1 text.2 → setup.IsVerdict w s text.1 text.2 v) := by
  have c := (checked setup.accepted).1; let S := setup.kernel; let W := provider.tables
  have met := provider.meets.2.2 [] (w, s) m requests (.inl ((provider.admits ..).2 ok))
  rw [← provider.verdicts]
  refine ⟨(met.2.2.2 slot lt).1, fun v => (right_iff ..).1 ?_⟩
  have := (S.at []).verdict_at provider.planned _ c.passes (c.forces []).2.2 (S.branch_lt _ W (honest_plain (S := S) (planned provider) rfl rfl rfl).1.1 provider.meets w) met lt ((relation_iff ..).2 v)
  show S.IsRight m w.1 s.1 _ _ _
  erw [← Guarded.bare_full (S := S) s (W.index [] (w, s)), (c.blind (S.full _ _) (clip_clip _ _)).2]; exact this
omit provider
variable (setup)
theorem question : setup.schedules.terms.question ≠ 0 := by
  have side {T L once} (c : sideFaults T L once = []) : T.terms.question ≠ 0 := by
    have all := of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)
    obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pairAt T L oneSlot) Lineup.length_members.1
    have k := (all _ (List.mem_map_of_mem m)).2
    simp only [pairAt, Bridge.Setup.members, Lineup.members, List.mem_append, List.mem_map, Option.mem_toList] at m
    obtain ⟨_, -, rfl⟩ | ⟨_, n, rfl⟩ := m; · exact k
    revert n k; cases L.lineup <;> rintro ⟨⟩ <;> exact id
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, F, shared⟩, yes, -⟩ := setup
  unfold PublicFiles.Accepted at yes; rw [ahead_eq] at yes; obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes; replace h := (before_ok h).2.2.2.2
  rcases F with _ | ⟨F, a⟩
  · cases shared <;> have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
    · exact side (T := T.unfed) (List.append_eq_nil_iff.1 r).2
    · exact side (T := T.unfed) (List.append_eq_nil_iff.1 r).2
  have t := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2; unfold Says.Further.takes at t; split_ifs at t
  · replace t := (of_decide_eq_true t).2.1; unfold Says.Menu.suits at t; split at t; exacts [(of_decide_eq_true t).1.2.2.1, nomatch t]
  · exact (of_decide_eq_true (of_decide_eq_true t).2.1.1).1.2.2.1
theorem allRows (whole : ¬setup.shared) : Single.rows setup.schedules setup.layout = setup.schedules.terms.rows := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | _, _ | _⟩, yes, _⟩ := setup <;> try exact absurd rfl whole
  · exact (Single.sized_alone yes).2.2.1.1
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  exact (Single.sized_flat (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1)).1).1).2.2.1.1
theorem someSlot (whole : ¬setup.shared) : 0 < setup.schedules.slots := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | _, _ | _⟩, yes, _⟩ := setup <;> try exact absurd rfl whole
  · exact (Single.sized_alone yes).2.1
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  exact (Single.sized_flat (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1)).1).1).2.1
theorem honest_of {d : ℕ} {P} (m : P ∈ setup.functions[d]?) : ∃ h ∈ (honests setup.schedules setup.layout)[d]?, ∀ w g text, h.verdict w g text < 2 ^ P.ends.flags ∧
    ((request text.1 text.2).Valid P.ends.toTerms → P.ends.question ≠ 0 → ∀ v, P.branch.IsRight w g text.1 text.2 v ↔ v = h.verdict w g text) := by
  rw [PublicFiles.functions, pair, ← honesty_fst, Option.mem_def, List.getElem?_append] at m
  simp only [honests, honesty, Option.mem_def, List.getElem?_append, List.length_map, List.getElem?_map] at m ⊢
  split at m <;> rename_i lt <;> simp only [lt, if_true, if_false] <;> obtain ⟨x, k, rfl⟩ := Option.map_eq_some_iff.1 m <;> refine ⟨_, congrArg _ k, fun w g text => ?_⟩
  · refine ⟨Model.verdict_lt (S := x.1.worked) .., fun v q n => ?_⟩
    obtain ⟨S, j, e⟩ := honesty_mem _ _ (List.mem_of_getElem? k)
    show x.1.IsRight w g _ _ n ↔ _
    rw [← Model.Agrees.valid (e ▸ Lineup.agrees S j) v]
    simp only [Model.right_cool v.2.2.1, Model.honest, show (request text.1 text.2).Valid x.1.worked.toTerms from v, if_true]; exact forall_prop_of_true q
  · obtain ⟨W, u, rfl⟩ | ⟨X, u, rfl⟩ | ⟨W, u, rfl⟩ := Lineup.late_cases (Option.mem_toList.1 (List.mem_of_getElem? k)); rotate_right
    · rw [(Lineup.late_blend u).2.1]
      refine ⟨W.verdict_lt .., fun v q n => ?_⟩
      show W.IsRight w g _ _ n ↔ _
      simp only [Bf16.Mix.Whole.IsRight, Bf16.Mix.Whole.honest, show (request text.1 text.2).Valid W.ends.toTerms from v, if_true]; exact forall_prop_of_true q
    · rw [(Lineup.late_whole u).2.2]
      refine ⟨W.verdict_lt .., fun v q n => ?_⟩
      show W.IsRight w g _ _ n ↔ _
      simp only [Bf16.Whole.IsRight, Bf16.Whole.honest, show (request text.1 text.2).Valid W.ends.toTerms from v, if_true]; exact forall_prop_of_true q
    · rw [(Lineup.late_distant u).2.2.1]
      refine ⟨X.verdict_lt .., fun v q n => ?_⟩
      show X.IsRight w g _ _ n ↔ _
      simp only [Far.Whole.IsRight, Far.Whole.honest, show (request text.1 text.2).Valid X.ends.toTerms from v, if_true]; exact forall_prop_of_true q
theorem sole {d : ℕ} {P} (m : P ∈ setup.functions[d]?) (q : P.ends.question ≠ 0) (w g p r) : ∃! v, P.branch.IsRight w g p r v := by
  rw [PublicFiles.functions, pair, ← honesty_fst, Option.mem_def, List.getElem?_append] at m
  simp only [List.length_map, List.getElem?_map] at m
  split at m <;> obtain ⟨x, k, rfl⟩ := Option.map_eq_some_iff.1 m
  · show ∃! v, x.1.IsRight w g p r v; unfold Model.IsRight; exact ⟨_, fun _ => rfl, fun _ h => h q⟩
  obtain ⟨W, u, rfl⟩ | ⟨X, u, rfl⟩ | ⟨X, u, rfl⟩ := Lineup.late_cases (Option.mem_toList.1 (List.mem_of_getElem? k))
  · show ∃! v, W.IsRight w g p r v; unfold Bf16.Whole.IsRight; exact ⟨_, fun _ => rfl, fun _ h => h q⟩
  · show ∃! v, X.IsRight w g p r v; unfold Far.Whole.IsRight; exact ⟨_, fun _ => rfl, fun _ h => h q⟩
  · show ∃! v, X.IsRight w g p r v; unfold Bf16.Mix.Whole.IsRight; exact ⟨_, fun _ => rfl, fun _ h => h q⟩
theorem oneVerdict (w : setup.Weights) (s : setup.Safeguard) {p o} (fit : setup.WellFormed p o) : ∃! v, setup.IsVerdict w s p o v := by
  obtain ⟨_, m, -⟩ := w.plain.2.2.1.1
  obtain ⟨P, m, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  obtain ⟨h, -, all⟩ := honest_of setup m
  have z := (facts setup).2.2.2; have t := z.2.2 P (List.mem_of_getElem? m)
  have k := (all w.tensors (s.tensors w) (p, o)).2 ((t ▸ fit.2.2 :).more (min_le_left ..)) ((congrArg (·.question) t).trans_ne (question setup))
  have q := (congrArg (·.question) t).trans_ne (question setup)
  obtain ⟨v, hv, uv⟩ : ∃! v, setup.IsFullVerdict w s p o v := by
    unfold PublicFiles.IsFullVerdict; rcases setup.classifier with _ | n
    · exact ⟨_, ⟨P, m, (k _).2 rfl⟩, by rintro v ⟨_, n, r⟩; cases Option.mem_unique m n; exact (k v).1 r⟩
    obtain ⟨more, hm, um⟩ := sole setup m q w.tensors (s.tensors w) (Behind.marked P.ends (Behind.joined ((List.range n).map fun k => (P.ends.number (s.tensors w) (3 + P.ends.question + k)).toNat) p)) o
    exact ⟨_, ⟨P, m, _, (all ..).1, more, (k _).2 rfl, hm, rfl⟩, by rintro v ⟨_, n', a, -, b, ra, rb, rfl⟩; cases Option.mem_unique m n'; rw [(k a).1 ra, um b rb]⟩
  exact ⟨_, ⟨fun _ => fit.2.2.more z.1.2.1, v, hv, rfl⟩, by rintro _ ⟨-, v', h', rfl⟩; exact congrArg _ (uv v' h')⟩
theorem wholeRight (whole : ¬setup.shared) (w s m texts slot) : let v := setup.wholeVerdict m w s texts slot; let text := texts.getD slot ([], [])
    (setup.further = none → v < setup.schedules.verdicts) ∧ (setup.WellFormed text.1 text.2 → setup.IsVerdict w s text.1 text.2 (setup.shown v)) := by
  obtain ⟨_, k, -⟩ := w.plain.2.2.1.1
  obtain ⟨P, k, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans k)
  obtain ⟨h, e, all⟩ := honest_of setup k
  have z := (facts setup).2.2.2; have t := z.2.2 P (List.mem_of_getElem? k)
  rw [show setup.wholeVerdict m w s texts slot = h.verdict w.tensors (s.tensors w) (texts.getD slot ([], [])) by
    obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup; exacts [congrArg (Option.elim · 0 _) e, absurd rfl whole]]
  refine ⟨fun stock => (all ..).1.trans_eq ?_, fun fit => ⟨fun _ => fit.2.2.more z.1.2.1, _, ⟨P, k, by rw [unclassified setup whole]; exact ((all ..).2 ((t ▸ fit.2.2 :).more (min_le_left ..)) ((congrArg (·.question) t).trans_ne (question setup)) _).2 rfl⟩, rfl⟩⟩
  obtain ⟨⟨_, _, _ | _⟩, yes, _⟩ := setup; swap; · exact absurd rfl whole
  cases stock; obtain ⟨_, y⟩ := Option.isSome_iff_exists.1 yes
  exact ((of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1
    (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok y).2.2.2.2).2).1)).1).1).1)).2.2.2.2.2.1 P (List.mem_of_getElem? k)).2.1
end KL.Final.Proof
