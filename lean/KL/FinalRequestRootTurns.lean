-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestRootTurns.lean: requests with bits under a root, where sites name commitments, twins and proofs at any time. The teller of root and safeguards sees no decision. After KL/FinalRootTurns. -/
import KL.FinalRequestRoot
import KL.FinalRootTurns
noncomputable section
namespace KL.Final
open KL.Klv KL.Visit KL.Bond FlashProve FlashProve.Compiler VerifiableInference OnRequest
open scoped ENNReal Classical
attribute [local irreducible] PublicFiles.outer Rooms.outer
open Once.Proof in
open Final.Keyed.Proof (Seat Brought) in
theorem OnRequests.Proof.bench {J : Type} {f : J → Setup} (kin : Kin f) (some : Nonempty J) (one : ∀ i j, (f i).schedules.model = (f j).schedules.model ∧ (f i).schedules.guard = (f j).schedules.guard)
    {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) (B : BitCheck) (pick : B.ClientFiles → Brought f) (told : B.Evidence → List Bytes) (back : Seat f → ℕ → B.Reading)
    (same : ∀ h, endRule.on h = h → ∀ c π, let own := (f _).outer.bitCheck false
      (∀ p o, (B.check c p o π).evaluate h = (own.check c p o (pick π).2).evaluate h) ∧ ∀ y, (B.read c (B.shared π) y).evaluate h =
        fun slot => (((Check.at h ((f _).outer.readSome c (((f _).sealing.bitCheck false).shared (pick π).2) (told y))).filter fun _ => true).bind (·.lookup slot)).map (back ⟨_, (pick π).2.1.1⟩))
    (slot : ∀ π, B.slot π = number (((pick π).2.2.2.1.client.drop 1).take 4)) {W G : Type} (d : _ → _ → Option W) (d' : _ → _ → Option G) (right)
    (gives : ∀ c c' log (m : Seat f) p o x, ∀ w ∈ (f m.1).extractor c log, ∀ s ∈ (f m.1).safeguardExtractor c' log, (f m.1).ValidOutput w p o → (f m.1).IsVerdict w s p o x → ∃ v ∈ d c log, ∃ t ∈ d' c' log, right v t p o (back m x)) :
    Bench (B.answer variants) fun log l => ∃ y ∈ l, Readings B d d' right y.1 log y.2.1 y.2.2 := by
  obtain ⟨wide, front, fronts, R, near, k, -⟩ := close kin some one
  refine (R.bench near few (F := Brought f) (seat f) (·.2.2.2)).map (fun c x => let π := pick x.2.2.1; (c, x.1, x.2.1, ⟨π.1, π.2.1, π.2.2.1, { π.2.2.2.1 with safeguardCommitment := c.2 }, π.2.2.2.2⟩, told x.2.2.2))
      (fun c x s => let π := pick x.2.2.1; (s.1.map fun y => (y.1, decide (π.2.2.2.1.safeguardCommitment = c.2) && y.2), fun slot => ((s.2.filter fun _ => true).bind (·.lookup slot)).map (back ⟨_, π.2.1.1⟩))) (fun h ruled c x => ?_) ?_
  · obtain ⟨p, o, π, y⟩ := x
    simp only [evaluate_answer, AnyFiles.heard, evaluate_bind, evaluate_pure, FlashProve.Proof.TryingEach.evaluate_checkEach, List.map_map, if_true]
    refine Prod.ext (List.map_congr_left fun v _ => congrArg (Prod.mk v) (((same h ruled c π).1 v o).trans ((evaluate_bind ..).trans ?_))) (((same h ruled c π).2 y).trans (funext fun slot => congrArg (Option.map _) ?_))
    · by_cases e : (pick π).2.2.2.1.safeguardCommitment = c.2; swap; · exact (decide_eq_false fun z => e z.2).trans (by simp only [decide_eq_false e]; rfl)
      simp only [decide_eq_true e, Bool.true_and]; rw [← e]
      exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans ((evaluate_bind ..).symm.trans ((k h _).1 c v _))
    · have t := ((congrFun (evaluate_bind ..) slot).symm.trans ((k h ⟨_, (pick π).2.1, (pick π).2.2.1, { (pick π).2.2.2.1 with safeguardCommitment := c.2 }, (pick π).2.2.2.2⟩).2 c (told y) slot) :)
      have (r : Option (List (ℕ × ℕ))) (k) : ((Option.some (r.getD [])).filter k).bind (·.lookup slot) = (r.filter k).bind (·.lookup slot) := by
        cases r; swap; · rfl
        simp only [Option.getD_none, Option.filter]; split <;> rfl
      replace t := Option.some.inj ((if_pos rfl).symm.trans ((congrArg (·.2.1) (Option.some.inj t)).trans (if_pos rfl)))
      rw [← blind _ _ (((f _).sealing.bitCheck false).shared (pick π).2) _ c.2, ← this]; exact congrArg (fun r => ((Option.some r).filter _).bind _) t
  rintro log l ⟨_, m, p, yes, r, got, no⟩; obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨z, mz, e⟩ := List.mem_map.1 yes; obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 got; obtain ⟨u, n', i⟩ := Option.bind_eq_some_iff.1 n
  refine ⟨_, List.mem_map_of_mem m', z.1, (Bool.and_eq_true_iff.1 e').2 ▸ mz, fun ⟨w, a, v, b⟩ => ?_⟩
  obtain ⟨s, j, b⟩ := b u (Option.filter_eq_some_iff.1 n').1
  exact no (gives _ _ _ _ _ _ _ w a s j ((Final.Proof.relation_iff ..).1 v) ((Final.Proof.right_iff ..).1 (b x (mem_of_lookup (slot _ ▸ i)))))
variable {last : ℕ} (variants : List Token → List (List Token)) (roots : Fin (last + 1) → Bond.Root) {rows} (same : ∀ site, rowsOfRoot (roots site) = rows) (few : ∀ prompt, (variants prompt).length ≤ 42)
include same few
/-- **Commitments and twins at any time.** One choice of weights for each site and commitment makes all requests hold that were accepted there, and the rule on their scores. Equal frames of the root give the premise on rows (OneRoot.rows). -/
theorem OnRequests.underRootInTurns (setups : Fin (last + 1) → Setup) (formed : ∀ site, (setups site).FormedOnce) (shaped : ∀ site, TwinFormed (setups site) (roots site)) :
    Verifier.AlwaysInTurns (fun site => (setups site).requestVerifier) (fun site => twinToOnce (setups site) (roots site)) variants
      (fun told queryLog accepted => ∃ weights : ∀ site, Commitment → Option (setups site).Weights, ∀ site own, let setup := setups site
        TrueOfRows (OfTheRoot setup (roots site)) (fun _ => setup.Holds) setup.Gaps (rows told.1 queryLog) (weights site own) (setup.safeguardExtractor (told.2 site) queryLog) (accepted site own)) (errorUnderRootInTurns last) := by
  obtain ⟨_, still⟩ := Final.Proof.stillRoot same
  have steady i c log later (k : Stays [_] c log later) : ∀ x ∈ (setups i).safeguardExtractor c later, x ∈ (setups i).safeguardExtractor c log := k (setups i).safeguardPart _ trivial (.head _)
  refine (Verifier.inTurns (H := fun i _ => (setups i).Holds) (fun i => same i ▸ Final.Proof.twinBench (shaped i) (Final.Proof.rows _).1) still (fun i => (setups i).follows.bench (right := Proof.Both (setups i)) ?_) steady).imp
    fun _ _ _ => .imp fun _ all i own => (all i own).rule (fun _ _ _ _ h => h.2.1) (Final.Proof.nearAt _)
  exact Proof.bench (Once.Proof.alone (formed i)) ⟨()⟩ (fun _ _ => ⟨rfl, rfl⟩) few (setups i).onceBitCheckSome (⟨(), ·⟩) id (fun m x => (m.2, x)) (fun h ruled c π => ⟨fun _ _ => (evaluate_underRule ..).trans (by rw [ruled]; rfl),
    fun y => (evaluate_underRule ..).trans (by rw [ruled]; exact (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) (Keyed.Proof.all_kept _)))⟩) (fun _ => rfl) _ _ _ fun _ _ _ _ _ _ _ w a g b u v => ⟨w, a, g, b, u, v⟩
/-- **The same for sites with rooms.** -/
theorem Rooms.OnRequests.underRootInTurns {kinds : Fin (last + 1) → ℕ → Bool} (kits : ∀ site, Rooms (kinds site)) (formed : ∀ site, (kits site).FormedOnce) (room : ∀ site, (kits site).Room) (shaped : ∀ site, TwinFormed ((kits site).setup (room site)) (roots site)) :
    let setup site := (kits site).setup (room site)
    Verifier.AlwaysInTurns (fun site => (kits site).requestVerifier) (fun site => twinToOnce (setup site) (roots site)) variants
      (fun told queryLog accepted => ∃ weights : ∀ site, Commitment → Option (kits site).Weights, ∀ site own, let rooms := kits site
        TrueOfRows (fun rows (weights : rooms.Weights) => OfTheRoot (setup site) (roots site) rows (weights.at (room site))) rooms.Holds (fun weights line gap => ∃ other, (rooms.setup other).Gaps (Rooms.Weights.at weights other) line gap)
          (rows told.1 queryLog) (weights site own) (rooms.safeguardExtractor (told.2 site) queryLog) (accepted site own)) (errorUnderRootInTurns last) := by
  obtain ⟨_, still⟩ := Final.Proof.stillRoot same
  have steady i c log later (k : Stays [_] c log later) : ∀ x ∈ (kits i).safeguardExtractor c later, x ∈ (kits i).safeguardExtractor c log := k ((kits i).setup 0).safeguardPart _ trivial (.head _)
  have alike i a b : ((kits i).setup a).schedules.model = ((kits i).setup b).schedules.model ∧ ((kits i).setup a).schedules.guard = ((kits i).setup b).schedules.guard :=
    ⟨((kits i).alike a).programs.1.trans ((kits i).alike b).programs.1.symm, ((kits i).alike a).programs.2.1.trans ((kits i).alike b).programs.2.1.symm⟩
  refine (Verifier.inTurns (H := fun i => (kits i).Holds) (fun i => same i ▸ Final.Proof.twinBench (shaped i) (Rooms.Proof.rows (kits i) (room i)).1) still (fun i => (kits i).follows.bench (right := Final.OnRequests.Proof.BothIn (kits i)) ?_) steady).imp
    fun _ _ _ => .imp fun _ all i own => (all i own).rule (fun _ _ _ _ h => h.2.1) (Final.Proof.nearIn _)
  exact Final.OnRequests.Proof.bench (Once.Proof.kin (kits i) (formed i)) ⟨0⟩ (alike i) few (kits i).onceBitCheckSome (Final.OnRequests.Proof.pick _) id (fun m x => (m, x)) (fun h ruled c π =>
    let a := Final.OnRequests.Proof.atRoom (kits i) (formed i) h c π; ⟨fun p o => (evaluate_underRule ..).trans (by rw [ruled]; exact a.1 p o), fun y => (evaluate_underRule ..).trans (by rw [ruled]; exact a.2 y)⟩) (fun _ => rfl) _ _ _ (Final.OnRequests.Proof.found _)
end KL.Final
