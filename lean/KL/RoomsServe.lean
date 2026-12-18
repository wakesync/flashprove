-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsServe.lean: lemmas under KL/FinalRoomsServe. After KL/FinalServe. -/
import KL.RoomsFit
namespace KL.Final.Rooms.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open scoped ENNReal NNRat Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (staff : rooms.Staff)
theorem same {S S' : Guarded p128} (e : S = S') {m m'} (h : m ≍ m') {w : S.model.Weights} {w' : S'.model.Weights} (k : w.1 = w'.1) :
    S.relation w m = S'.relation w' m' ∧ S.IsRight m = S'.IsRight m' := by cases e; cases h; cases Subtype.ext k; exact ⟨rfl, rfl⟩
theorem relation_iff (w : rooms.Weights) (i) (y : (rooms.setup i).Places) (p o) : (staff.troupe.room i).relation w y p o ↔ (rooms.setup i).ValidOutput (w.at i) p o :=
  (iff_of_eq (congrFun₂ (same (own staff i) (m := y) (m' := y) .rfl (w := w) (w' := w.at i) rfl).1 p o)).trans (Final.Proof.relation_iff ..)
theorem score_eq (w : rooms.Weights) (i) (y : (rooms.setup i).Places) : (staff.troupe.room i).scoreFrom staff.firstClass w y = staff.score w i := by
  funext r; simp only [Guarded.scoreFrom, Staff.score, relation_iff, show (staff.troupe.room i).classes = 42 from (Final.Proof.facts (rooms.setup i)).1]
theorem tag_eq (w : rooms.Weights) (i) (y : (rooms.setup i).Places) : (Cards.Rooms.scores staff.troupe staff.firstClass w).tag (some ⟨i, y⟩) = fun r => withClass ((staff.score w i r).getD 0) r := by rw [← score_eq staff w i y]; rfl
theorem idle : ∀ m, staff.troupe.Fits staff.blank m [] :=
  have none {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  Classical.epsilon_spec (p := fun x => ∀ m, staff.troupe.Fits x m []) ((somewhere staff).imp fun _ h m => h m [] (none _))
theorem fits (w s m l) (h : staff.Admitted m l) : staff.Fits w s m l := fitted staff m (w, s) _ (absurd · h.1) (Final.Proof.classes _ _ l (fun _ => 0) _ h.2)
noncomputable def linkedBy (S : Guarded p128) (b l) := Iop.Family.linked (T := typesBy S.model.Weights Unit) (S.oneTime.family fun _ => b) (S.oneTime.layout fun _ => l) ()
theorem linked_by {I} (C : Troupe p128 I) (J first blank m) : Cards.Rooms.linkedAt C J first blank m = linkedBy C.S ((C.room m.1).strings.batch m.2) ((C.room m.1).spun.batch m.2) := rfl
theorem linked_eq (i) (y : (rooms.setup i).Places) : Cards.Rooms.linkedAt staff.troupe staff.links staff.somePlaces staff.blank ⟨i, y⟩ = rooms.protocols.linked ⟨i, y⟩ :=
  have k := Guarded.batch_congr (own staff i) (m := y) (m' := y) .rfl
  have e : linkedBy (rooms.setup 0).kernel ((rooms.setup i).kernel.strings.batch y) ((rooms.setup i).kernel.spun.batch y) = rooms.protocols.linked ⟨i, y⟩ := rfl
  (linked_by ..).trans ((congrArg₂ (linkedBy _) k.1 k.2).trans e)
theorem linked_at (h cc p o) (π : rooms.Proof) (evidence) : let P := staff.troupe.best.firstAt π.1; let links := (Cards.Rooms.renewals staff.troupe staff.links staff.somePlaces staff.blank).links π.1
    let yes := (Check.at (endRule.on h) (P.checkLinked links false cc.1 p o π.2.1 π.2.2)).isSome
    (rooms.verify cc.1 p o π).evaluate h = yes ∧ (rooms.bitCheck.check cc p o π).evaluate h = decide (yes ∧ π.2.1.safeguardCommitment = cc.2) ∧
    Provider.readings h cc π evidence = fun slot => ((Check.at (endRule.on h) (P.bitCheckLinked links cc { π.2.1 with client := [] } π.2.2 evidence)).bind (·.lookup slot)).map (π.1, ·) := by
  let Q (P : LinkedProtocol rooms.Weights rooms.Safeguard ℕ) := let yes := (Check.at (endRule.on h) (P.checkLinked P.links false cc.1 p o π.2.1 π.2.2)).isSome
    (rooms.verify cc.1 p o π).evaluate h = yes ∧ (rooms.bitCheck.check cc p o π).evaluate h = decide (yes ∧ π.2.1.safeguardCommitment = cc.2) ∧
    Provider.readings h cc π evidence = fun slot => ((Check.at (endRule.on h) (P.bitCheckLinked P.links cc { π.2.1 with client := [] } π.2.2 evidence)).bind (·.lookup slot)).map (π.1, ·)
  exact (congrArg Q (linked_eq staff π.1.1 π.1.2)).mpr ⟨(evaluate_underRule ..).trans (some_eq ..), (evaluate_underRule ..).trans (evaluate_bind ..),
    (evaluate_underRule ..).trans ((evaluate_bind ..).trans (congrArg (fun (r : ℕ → Option ℕ) slot => (r slot).map (π.1, ·)) (read_linked (rooms.protocols.linked π.1) ..)))⟩
theorem opens {w s h c c'} (k : staff.troupe.best.Opens staff.somePlaces (w, s) (endRule.on h) c c') : Final.Provider.Opens (setup := rooms.setup 0) s w h (c, c') := by
  let Q (P : LinkedProtocol rooms.Weights rooms.Safeguard ℕ) := (∃ r, c = (P.model.commit P.randomString w r).evaluate (endRule.on h)) ∧ ∀ part ∈ P.safeguard, ∃ r, c' = (part.commit P.randomString s r).evaluate (endRule.on h)
  obtain ⟨⟨r, a⟩, b⟩ := (congrArg Q (linked_eq staff _ staff.somePlaces.2)).mp k; obtain ⟨r', b⟩ := b _ rfl
  exact ⟨⟨r, a.trans (evaluate_underRule ..).symm⟩, r', b.trans (evaluate_underRule ..).symm⟩
theorem claimed (w i) (y : (rooms.setup i).Places) (r : ClientRequest) : let c := (staff.score w i r).getD 0
    if (rooms.setup i).WellFormed (0 :: r.prompt) r.output then c ∈ staff.score w i r ∧ (staff.troupe.room i).relation w y (c :: r.prompt) r.output else ¬(staff.troupe.room i).relation w y (c :: r.prompt) r.output := by
  dsimp only; split <;> rename_i fit
  · obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (show (staff.score w i r).isSome from List.find?_isSome.2 ⟨20, List.mem_rotate.2 (by decide), decide_eq_true ((Final.Proof.files (rooms.setup i)).weakest (w.at i).plain ⟨by simp [request], fit.2⟩)⟩)
    rw [e]; exact ⟨rfl, (relation_iff ..).2 (by simpa using List.find?_some e)⟩
  · exact fun v => fit ⟨by simp [request], ((relation_iff ..).1 v).1.2⟩
omit staff
variable (provider : rooms.Provider)
theorem formed (i) : (rooms.setup (provider.standsFor i).1).WellFormed = (rooms.setup i.1).WellFormed := by
  funext p o; simp only [PublicFiles.WellFormed, setup, Single.rows, provider.sameTerms, (rooms.alike (provider.standsFor i).1).long.trans (rooms.alike i.1).long.symm]
theorem picks (s w i l) (h : provider.Admitted i l) : provider.Fits w s (provider.pick w s i l) l ∧ provider.standsFor (provider.pick w s i l) = i :=
  have k := provider.picks w s i l h; ⟨k.2.elim (fun e => e.symm ▸ fits _ w s i l h) id, k.1⟩
variable (budget) (renews : provider.Renews budget) (s w) {admits : _ → _ → Prop} (ok : ∀ i l, admits i l → provider.Fits w s (provider.pick w s i l) l ∧ provider.standsFor (provider.pick w s i l) = i)
include renews ok
theorem routes [Lifetime] : let labels := Cards.Rooms.scores provider.troupe provider.firstClass w
    (HoldsInEveryRun (provider.service budget s w) (limitsFor admits) fun hash view => provider.troupe.best.Shows provider.links provider.somePlaces provider.blank (fun _ => True) (2 ^ 26) (w, s) budget (endRule.on hash) ((asRun view).onRequests labels.tag) ∧
      ∀ shown ∈ view.batches, shown.2.1.1.map provider.standsFor = shown.1) ∧
    ZeroKnowledgeBy (provider.simulator budget) (provider.service budget s w) (routedLeak (I := rooms.interfaceAsRun) (provider.route s w) (labels.leak (leakWithLinks (provider.troupe.best.tells (w, s))))) (limitsFor admits)
      (linkBound budget.links Lifetime.turns (2 ^ 64) (2 ^ 51) + 1 / 2 ^ 250) := by
  obtain ⟨r, q, p⟩ := steady provider.toStaff
  have a := Cards.Rooms.routes_of _ _ _ _ _ (fun t u v x => (Cards.Rooms.found_of (C := provider.troupe) (first := provider.somePlaces) r.1 r.2 q p (idle _) renews.1 renews.2.2 t u v x).imp (Compiler.Proof.underRule_of_found · fun _ _ _ => id) (·.underRule endRule_rare))
    Lifetime.turns (2 ^ 64) (2 ^ 64) (w, s) provider.firstClass admits
    (provider.pick w s) provider.standsFor fun i l h => ⟨(congrArg (provider.troupe.Fits (w, s) (provider.pick w s i l) <| l.map ·) (tag_eq _ w _ (provider.pick w s i l).2)).mpr (ok i l h).1, (ok i l h).2⟩
  exact a
omit renews ok
theorem leak_eq : routedLeak (I := rooms.interfaceAsRun) (provider.route s w) ((Cards.Rooms.scores provider.troupe provider.firstClass w).leak (leakWithLinks (provider.troupe.best.tells (w, s)))) = provider.leak s w := by
  funext ⟨m, members⟩; cases m; · exact (congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)
  simp only [routedLeak, rerouted, Provider.route, Provider.leak, Option.map_some]; generalize provider.pick .. = i; obtain ⟨i, y⟩ := i
  have t (r : ClientRequest) : decide (provider.troupe.best.relation w ⟨i, y⟩ ((provider.score w i r).getD 0 :: r.prompt) r.output) = (provider.score w i r).isSome := by
    have := Guarded.scoreFrom_iff (S := provider.troupe.room i) provider.firstClass (w := w) (mode := y) (request := r); rw [score_eq] at this; exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans this)
  have u : (Cards.Rooms.scores provider.troupe provider.firstClass w).label (some ⟨i, y⟩) = provider.score w i := score_eq ..
  have v texts : provider.troupe.best.verdict ⟨i, y⟩ (w, s) texts = fun slot => (rooms.setup i).shownAt slot ((rooms.setup i).wholeVerdict y (w.at i) (s.at i) texts slot) := rfl
  simp only [Labels.leak, Labels.batch]; erw [tag_eq, u]
  simp only [leakWithLinks, Troupe.tells, Troupe.reports, System.texts, PMF.pure_map, List.map_map, Function.comp_def, Final.Provider.numbers, List.zipIdx_map, List.filter_map, Prod.map, withClass, id]
  erw [v]; refine congrArg (fun l => PMF.pure ((_, _, some (l, _)), _)) ((List.map_congr_left fun x _ => t x.1.1).trans ?_)
  conv_rhs => rw [VerifiableInference.Batch.corrupted, ← List.zipIdx_map_fst 0 members]
  simp only [List.filter_map, List.map_map, Function.comp_def]
theorem served_of (hash) (asked : ServiceView rooms.interface) (shows : provider.troupe.best.Shows provider.links provider.somePlaces provider.blank (fun _ => True) (2 ^ 26) (w, s) budget (endRule.on hash)
    ((asRun asked).onRequests (Cards.Rooms.scores provider.troupe provider.firstClass w).tag)) (back : ∀ shown ∈ asked.batches, shown.2.1.1.map provider.standsFor = shown.1) : provider.Served budget s w hash asked := by
  obtain ⟨first, m, a, b, c, d⟩ := shows
  refine ⟨back, ?_⟩
  generalize asRun asked = view at *
  obtain ⟨u₁, u₂, u₃⟩ := Final.Proof.untagged (Cards.Rooms.scores provider.troupe provider.firstClass w).tag view
  refine ⟨first, m, opens _ a, fun t x e => ?_, fun t p f own more e => u₃ ▸ c t p f _ _ (List.getElem?_map.trans (congrArg _ e)), fun i ⟨room, y⟩ file packages e => ?_⟩
  · have := b t _ (List.getElem?_map.trans (congrArg _ e)); erw [u₁] at this; simp only [List.forall_mem_map] at this; exact this
  erw [u₂] at d
  obtain ⟨⟨_, evidence, reports⟩, ⟨rfl, empty, same', v, read, all⟩, parts⟩ := d i _ (List.getElem?_map.trans (congrArg _ e))
  dsimp only at *
  have held (client) : let x := besideSetup (first.weights, first.safeguardWeights) { file.1 with client }; let y := besideSetup (first.weights, first.safeguardWeights) file.1
      ({ x.1 with client := [] }, x.2) = y ∧ x.1.client = client ∧ x.1.safeguardCommitment = first.safeguardCommitment := by
    unfold besideSetup; rw [← empty, ← same']; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  have reads (slot) (lt : slot < (rooms.files room).schedules.slots) : Provider.readings hash (view.commitment, first.safeguardCommitment) (⟨room, y⟩, besideSetup (first.weights, first.safeguardWeights) file.1) evidence slot = some (⟨room, y⟩, v slot) := by
    rw [(linked_at provider.toStaff hash _ [] [] _ evidence).2.2]; dsimp only
    have := congrArg Prod.fst (held file.1.client).1; dsimp only at this; erw [this, read]
    refine congrArg (Option.map _) (show List.lookup slot ((List.range (rooms.files room).schedules.slots).map _) = some _ from ?_)
    have := List.mem_range.2 lt; clear * - this; revert this; induction List.range _ <;> simp_all [List.lookup_cons]; rename_i ih; rintro (rfl | h); simp; split <;> simp_all
  refine ⟨evidence, reports, parts, fun slot lt => by rw [reads slot lt]; rfl, fun member slot mine m => ?_⟩
  have g := all _ slot mine (List.mem_map_of_mem m)
  have z := claimed provider.toStaff w room y member
  erw [Function.comp, tag_eq] at g; rw [formed]
  dsimp only at z; split <;> rename_i fit
  · rw [if_pos fit] at z; erw [if_pos z.2] at g
    obtain ⟨⟨lt, -⟩, right, client, o, n, yes⟩ := g
    obtain ⟨p, q, -⟩ := linked_at provider.toStaff hash (view.commitment, first.safeguardCommitment) (_ :: member.prompt) member.output (⟨room, y⟩, besideSetup (first.weights, first.safeguardWeights) { file.1 with client }) []
    have yes' := congrArg Option.isSome yes
    refine ⟨client, o, _, z.1, p.trans yes', q.trans (decide_eq_true ⟨yes', (held client).2.2⟩), congrArg (Prod.mk _) ((held client).1.trans (held file.1.client).1.symm), (⟨room, y⟩, v slot), ?_,
      (Final.Proof.right_iff _ (w.at room) (s.at room) ..).1 ((congrFun₃ (congrFun₂ (same (own provider.toStaff room) (m := y) (m' := y) .rfl (w := w) (w' := w.at room) rfl).2 w.1 s.1) ..).mp right)⟩
    exact (congrArg _ ((congrArg (fun l : Bytes => number ((l.drop 1).take 4)) (held client).2.1).trans n)).trans (reads slot lt)
  · rw [if_neg fit] at z; erw [if_neg z] at g; exact g
include renews ok
theorem hides [Lifetime] : ZeroKnowledgeBy (provider.simulator budget) (provider.service budget s w) (provider.leak s w) (limitsFor admits) (Lifetime.error (2 ^ 51)) := by
  have k := (routes provider budget renews s w ok).2
  rw [leak_eq] at k; exact fun run => (k run).imp_left (·.trans (Lifetime.links_le renews.2.1))
end KL.Final.Rooms.Proof
