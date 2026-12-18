-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceMany.lean: many proofs under keys for batch and one-time files, at setups that are fixed ahead. After KL/FinalKeyedMany. -/
import KL.FinalKeyedMany
import KL.FinalOnceSystem
import KL.OnceMember
noncomputable section
namespace KL.Final
open VerifiableInference
/-- The reading is a right verdict. -/
def PublicFiles.IsOnceReading (files : PublicFiles) (weights : files.Weights) (safeguard : files.Safeguard) (prompt output : List Token) (reading : files.Places × ℕ) : Prop := files.IsVerdict weights safeguard prompt output reading.2
def Rooms.IsOnceReading {shared} (rooms : Rooms shared) (weights : rooms.Weights) (safeguard : rooms.Safeguard) (prompt output : List Token) (reading : rooms.Places × ℕ) : Prop :=
  (rooms.setup reading.1.1).IsVerdict (weights.at reading.1.1) (safeguard.at reading.1.1) prompt output reading.2
end KL.Final
namespace KL.Final.Once.Proof
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Keyed.Proof (Seat Brought errorAt toldAt weightsAt Right)
open scoped ENNReal NNRat Classical
variable {J : Type} (f : J → Setup)
/-- Beside Keyed.Proof.Kin: the one-time programs of a side all have an index or none, first bytes of one length, and one index for a frame. -/
structure Kin : Prop extends Keyed.Proof.Kin f where
  once : ∃ fronts, Guarded.OnceKin (fun j => (f j).kernel) (fun j => (f j).indexFrame) (fun j => (f j).onceFrame) fronts
/-- The member for a proof. -/
def seat (π : Brought f) : (Seat f × Guarded.Seals) × Tag × Bytes := let u := (f π.1).kernel.unpacked π.2.2.1; ((⟨π.1, π.2.1.1⟩, u.1), π.2.1.2, u.2)
/-- What a check asks. -/
abbrev asked : ℕ := 2 ^ 48 + 2 * (47 + 2 ^ 45) + 2 ^ 47 + 9
/-- It reads something at every slot. -/
def marked {A : Type} (guard : A → J → Commitment) : BitCheck A := ⟨Brought f, Brought f, List Bytes, Seat f × Option (List (ℕ × ℕ)) × ℕ, fun π => ⟨π.1, ((f π.1).sealing.bitCheck false).shared π.2⟩, fun π => number ((π.2.2.2.1.client.drop 1).take 4),
  fun c p o π => do pure (← ((f π.1).outer.check false c.1 p o π.2).run).isSome,
  fun c π y => do let r ← ((f π.1).outer.readSome (c.1, guard c.2 π.1) π.2 y).run; pure fun slot => .some (⟨π.1, π.2.1.1⟩, if π.2.2.2.1.safeguardCommitment = guard c.2 π.1 then .some (r.getD []) else none, slot)⟩
theorem summed {total : ℚ≥0} {q n a : ℕ} {s} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + n * (4 * up (1 / 2 ^ 128) + up (total + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)) + s + collisionErrorAt (10 + 1) (q + n * a) ≤ errorAt total q n + s := by
  have le : (4 / 2 ^ 128 + (total + 3 / 2 ^ 140) + 3 / 2 ^ 256 : ℚ≥0) ≤ total + 65 / 2 ^ 132 := by rw [← NNRat.cast_le (K := ℚ)]; push_cast; linarith [show (4 / 2 ^ 128 + 3 / 2 ^ 140 + 3 / 2 ^ 256 : ℚ) ≤ 65 / 2 ^ 132 by norm_num]
  rw [errorAt, add_right_comm _ s]
  gcongr ?_ + _ * ?_ + ?_ + _
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) (up_mono le)
  · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_num
variable {f} (kin : Kin f) {total : ℚ≥0} (count : ∀ j, (f j).kernel.bounded (1 / 2 ^ 128) total)
include kin
theorem Kin.seats : ∃ fronts, Guarded.OnceKin (fun m : Seat f => (f m.1).kernel) (fun m => (f m.1).indexFrame) (fun m => (f m.1).onceFrame) fronts :=
  let ⟨n, K⟩ := kin.once; ⟨n, (K.formed ·.1), fun i j => K.has i.1 j.1, (K.long ·.1), fun i j => K.index i.1 j.1, fun i j => K.apart i.1 j.1⟩
theorem Kin.one (i j : Seat f) (x : (f i.1).indexFrame = (f j.1).indexFrame) : let S (m : Seat f) := (f m.1).kernel
    ((S i).indexSizes, (S i).index.words, (S i).pt) = ((S j).indexSizes, (S j).index.words, (S j).pt) ∧ ∀ σ, (Guarded.strungAt S i σ).trueRows i.2 = (Guarded.strungAt S j σ).trueRows j.2 := by
  obtain ⟨l, a, b⟩ := kin.index _ _ x
  exact ⟨congrArg (fun q => (q.1, q.2, Word.point)) a, fun σ => by
    have : (f i.1).kernel.index.pieces = (f j.1).kernel.index.pieces := congrArg (List.flatMap _) l
    unfold Guarded.strungAt; rw [this]; exact b ..⟩
include count
theorem roster : ∃ wide front fronts, (∀ j, front = (f j).schedules.describe.length) ∧ AnyFiles.Roster (Guarded.underAll (fun m : Seat f => (f m.1).kernel) (·.2) wide front (fun m => (f m.1).indexFrame) fun m => (f m.1).onceFrame)
    (up (1 / 2 ^ 128)) (up (total + 3 / 2 ^ 140)) Final.Proof.Fine (Guarded.allPlace front fronts) fun _ _ _ => True := by
  obtain ⟨wide, k⟩ := kin.alike; obtain ⟨fronts, K⟩ := kin.seats
  let front := ⨆ j, (f j).schedules.describe.length
  have e j : front = (f j).schedules.describe.length := by have : Nonempty J := ⟨j⟩; exact (iSup_congr (kin.front · j)).trans ciSup_const
  exact ⟨wide, front, fronts, e, Guarded.underAll_roster (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (fun m => (Final.Proof.checked (f m.1).accepted).1.within (count _)) (fun m => kin.formed m.1) K
    (fun m => by rw [e m.1, (Final.Proof.at_seats _ m.2).1]; simp) k kin.one (fun m => toldAt _ m.2) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)⟩
omit count in
theorem brief {wide front} (q) : (Guarded.underAll (fun m : Seat f => (f m.1).kernel) (·.2) wide front (fun m => (f m.1).indexFrame) (fun m => (f m.1).onceFrame) q).Brief (2 ^ 48) (47 + 2 ^ 45) (2 ^ 47) :=
  let ⟨_, K⟩ := kin.seats; let ⟨a, b, l, k⟩ := Guarded.underAll_brief (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (front := front) (fun m => (Final.Proof.checked (f m.1).accepted).1) (fun m => kin.formed m.1) K q
  ⟨a, b, l, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.trans (Final.Proof.checked (f q.1.1.1).accepted).2.1⟩
omit count in
theorem batch_at {wide} (h cs) (π : Brought f) : let front := (f π.1).schedules.describe.length
    Check.at h ((Guarded.underAll (fun m : Seat f => (f m.1).kernel) (·.2) wide front (fun m => (f m.1).indexFrame) (fun m => (f m.1).onceFrame) (seat f π)).batch cs π.2.2.2.1 π.2.2.2.2) = Check.at h ((f π.1).outer.batch cs π.2) :=
  let ⟨_, K⟩ := kin.seats; Guarded.underAll_batch (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (f π.1).kernel.bareKinds id (fun m => kin.formed m.1) K h ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1 cs _ _
attribute [local irreducible] PublicFiles.outer
omit kin count in
theorem blind (s : PublicFiles) (c π y x) : s.outer.readSome c (π.1, π.2.1, { π.2.2.1 with safeguardCommitment := x }, π.2.2.2) y = s.outer.readSome c π y := by
  simp only [Paths.Outer.readSome, Paths.Outer.batch, Paths.Outer.front, Paths.resolve, bind_assoc, pure_bind]; rfl
theorem seen {A : Type} (guard : A → J → Commitment) : ∃ wide front fronts, let M := Guarded.underAll (fun m : Seat f => (f m.1).kernel) (·.2) wide front (fun m => (f m.1).indexFrame) fun m => (f m.1).onceFrame
    AnyFiles.Roster M (up (1 / 2 ^ 128)) (up (total + 3 / 2 ^ 140)) Final.Proof.Fine (Guarded.allPlace front fronts) (fun _ _ _ => True) ∧ (∀ q c files links, Few ((M q).batch c files links) asked Any ∧ ∀ σ, Few (((M q).at σ).batch c files links) asked Any) ∧
    ∀ h (π : Brought f), let m := M (seat f π)
      (∀ c p o, ((marked f guard).check c p o π).evaluate h = (Check.at h (m.client c.1 p o π.2.2.2)).isSome) ∧ ∀ c y slot, ((marked f guard).read c ((marked f guard).shared π) y).evaluate h slot =
        some (⟨π.1, π.2.1.1⟩, if π.2.2.2.1.safeguardCommitment = guard c.2 π.1 then some ((Check.at h (m.opened (c.1, guard c.2 π.1) π.2.2.2 y)).getD []) else none, slot) := by
  obtain ⟨wide, front, fronts, e, R⟩ := roster kin count
  refine ⟨wide, front, fronts, R, fun q _ _ _ => ⟨(brief kin q).few .., fun σ => ((brief kin q).at σ).few ..⟩, fun h π => ?_⟩
  obtain rfl := e π.1
  refine ⟨fun c p o => (evaluate_bind ..).trans (congrArg _ (.trans (Check.at_bind ..) (.symm ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ π)))))), fun c y slot => (congrFun (evaluate_bind ..) slot).trans ?_⟩
  rw [AnyFiles.Member.opened, Check.at_bind, ← AnyFiles.Member.batch_client]
  exact congrArg (fun x : Option _ => some (_, ite _ (some (x.getD [])) none, slot)) ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ ((marked f guard).shared π)).symm))
variable {A : Type} (guard : A → J → Commitment) (aim : A → Commitment) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42)
include few
theorem watched : VerdictsSoundAdaptiveAtEach (marked f guard) variants (weightsAt f) (fun c log => some (c, fun j => (f j).safeguardExtractor (aim c) log))
      (fun w g p o r => guard g.1 r.1.1 = aim g.1 → Right w g.2 p o r) fun q n => errorAt total q n + setupError := by
  obtain ⟨wide, front, fronts, R, brief, k⟩ := seen kin count guard
  refine (R.someSlots Final.Proof.rare few (brief · · · · |>.1) (fields := 1) (fun _ => le_rfl) (F := Brought f) (A := A) (fun c π => (c.1, guard c.2 π.1)) (fun c => (c.1, aim c.2)) (seat f) (·.2.2.2)
    (fun π r slot => ((⟨π.1, π.2.1.1⟩ : Seat f), r, slot)) (fun h c p o π => (k h π).1 c p o) (fun h c π y slot => (k h π).2 c y slot) fun c log π p o r slot k => ⟨_, rfl, _, rfl, fun z => ?_⟩).fromOne fun q n _ => summed (by norm_num)
  obtain ⟨w, a, b, k⟩ := k (congrArg _ z)
  refine ⟨w, a, (Final.Proof.relation_iff _ w π.2.1.1 p o).1 b, fun u m => ?_⟩
  obtain ⟨s, d, k⟩ := k u m
  exact ⟨s, d, fun x y => (Final.Proof.right_iff ..).1 (k x y)⟩
/-- The same at given values of the string. -/
theorem watchedAt {g} (good : Listed.Good g) : VerdictsSoundAdaptiveAtEach ((marked f guard).withValues (shown g)) variants (weightsAt f) (fun c log => some (c, fun j => (f j).safeguardExtractor (aim c) log))
      (fun w g p o r => guard g.1 r.1.1 = aim g.1 → Right w g.2 p o r) (errorAt total) := by
  obtain ⟨wide, front, fronts, R, brief, k⟩ := seen kin count guard
  let σ x := HashCore.Game.fn g (tagged 11 x)
  have ok : Final.Proof.Fine σ := ⟨g, good, fun _ _ => (evaluate_hash ..).symm⟩
  have e q := R.checks_shown (σ := σ) g (i := q) (e := .symm ((evaluate_mapM ..).trans (List.map_congr_left fun _ _ => evaluate_hash ..)))
  refine ((R.at ok).someSlots (string := 0) (by simp) few (fun q c x y => (brief q c x y).2 σ) (fields := 1) (fun _ => le_rfl) (F := Brought f) (A := A) (fun c π => (c.1, guard c.2 π.1)) (fun c => (c.1, aim c.2)) (seat f) (·.2.2.2)
    (fun π r slot => ((⟨π.1, π.2.1.1⟩ : Seat f), r, slot)) (fun h c p o π => (Compiler.Proof.evaluate_withValues ..).trans (((k _ π).1 c p o).trans (congrArg _ ((e _ h _).1 ..))))
    (fun h c π y slot => (congrFun (Compiler.Proof.evaluate_withValues ..) slot).trans (((k _ π).2 c y slot).trans (by rw [(e _ h _).2]))) fun c log π p o r slot k => ⟨_, rfl, _, rfl, fun z => ?_⟩).fromOne fun q n _ => (summed (by norm_num)).trans (add_zero _).le
  obtain ⟨w, a, b, k⟩ := k (congrArg _ z)
  refine ⟨w, a, (Final.Proof.relation_iff _ w π.2.1.1 p o).1 b, fun u m => ?_⟩
  obtain ⟨s, d, k⟩ := k u m
  exact ⟨s, d, fun x y => (Final.Proof.right_iff ..).1 (k x y)⟩
omit kin count few in
/-- From the marked bit check on one pair of commitments to a check and a bit check that are the setups' own. -/
theorem spread (t : Hash → Hash) {check read ε} (via : ∀ h, (∀ c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((marked f fun c _ => c).check c p o π).evaluate (t h)) ∧
      ∀ c π y, DeterministicOracleAlgorithm.evaluate h (read c π y) = ((marked f fun c _ => c).read c π y).evaluate (t h))
    (k : VerdictsSoundAdaptiveAtEach { marked f fun c _ => c with check, read } variants (weightsAt f) (fun c log => some (c, fun j => (f j).safeguardExtractor c log)) (fun w g p o r => g.1 = g.1 → Right w g.2 p o r) ε) :
    (∀ (B : ArgumentSystem) (pick : B.Proof → Brought f), (∀ h c p o π, (B.verify c p o π).evaluate h = (Check.at (t h) ((f _).outer.check false c p o (pick π).2)).isSome) →
      ∀ found claim, (∀ c log j p o, ∀ w ∈ (f j).extractor c log, (f j).ValidOutput w p o → ∃ v, found c log = some v ∧ claim v p o) → SoundAdaptiveAtEachWith B found claim variants ε) ∧
    ∀ (B : BitCheck) (pick : B.ClientFiles → Brought f) (told : B.Evidence → List Bytes) (keep : J → List (ℕ × ℕ) → Bool) (back : Seat f → ℕ → B.Reading), (∀ h c π, let own := (f _).outer.bitCheck false
        (∀ p o, (B.check c p o π).evaluate h = (own.check c p o (pick π).2).evaluate (t h)) ∧ B.slot π = number (((pick π).2.2.2.1.client.drop 1).take 4) ∧ ∀ y, (B.read c (B.shared π) y).evaluate h =
          fun slot => (((Check.at (t h) ((f _).outer.readSome c (((f _).sealing.bitCheck false).shared (pick π).2) (told y))).filter (keep (pick π).1)).bind (·.lookup slot)).map (back ⟨_, (pick π).2.1.1⟩)) →
      ∀ {W G : Type} (d : _ → _ → Option W) (d' : _ → _ → Option G) right, (∀ c c' log (m : Seat f) p o x, ∀ w ∈ (f m.1).extractor c log, ∀ s ∈ (f m.1).safeguardExtractor c' log, (f m.1).ValidOutput w p o → (f m.1).IsVerdict w s p o x →
        ∃ v ∈ d c log, ∃ t ∈ d' c' log, right v t p o (back m x)) → VerdictsSoundAdaptiveAtEach B variants d d' right ε := by
  refine ⟨fun B pick same found claim gives => Among.replies k (A := B) id (pick ·, []) (fun h c p o π => (same h c p o π).trans (((via h).1 (c, c) p o (pick π)).trans (evaluate_bind ..)).symm)
    (fun h c x y slot => congrArg Option.isSome (congrFun (((via h).2 c x y).trans (evaluate_bind ..)) slot))
    (by rintro _ _ _ _ _ _ ⟨⟩ _ ⟨⟩ r; obtain ⟨v, a, b, -⟩ := r rfl; exact gives _ _ _ _ _ v a b), fun B pick told keep back same _ _ d d' right gives => ?_⟩
  refine Among.follows k (A := B) (fun c x => (let π := pick x.1; ⟨π.1, π.2.1, π.2.2.1, { π.2.2.2.1 with safeguardCommitment := c.2 }, π.2.2.2.2⟩, told x.2)) (fun c π => (pick π).2.2.2.1.safeguardCommitment = c.2)
    (fun r => ((r.2.1.filter (keep r.1.1)).bind (·.lookup r.2.2)).map (back r.1)) (fun h c π y => ⟨fun p o => ?_, ?_, ?_⟩) ?_
  · refine ((same h c π).1 p o).trans ((evaluate_bind ..).trans ?_)
    by_cases e : (pick π).2.2.2.1.safeguardCommitment = c.2; swap; · exact (decide_eq_false fun z => e z.2).trans (by rw [decide_eq_false e]; rfl)
    rw [decide_eq_true e, Bool.true_and]; dsimp only; rw [← e]
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans (.symm (((via h).1 ..).trans ((evaluate_bind ..).trans rfl)))
  · exact (same h c π).2.1
  · refine ((same h c π).2.2 y).trans (funext fun slot => .symm ((congrArg (Option.bind · _) (congrFun (((via h).2 ..).trans (evaluate_bind ..)) slot)).trans ?_))
    rw [← blind _ _ (((f _).sealing.bitCheck false).shared (pick π).2) _ c.2]
    have (r : Option (List (ℕ × ℕ))) (k) : ((some (r.getD [])).filter k).bind (·.lookup slot) = (r.filter k).bind (·.lookup slot) := by
      cases r; swap; · rfl
      simp only [Option.getD_none, Option.filter]; split <;> rfl
    simp only [evaluate_pure, Paths.Outer.bitCheck, Paths.Sealing.bitCheck, if_true, Option.bind_some, marked, this]; rfl
  · rintro c c' log p o r u m _ ⟨⟩ _ ⟨⟩ k
    obtain ⟨v, a, b, k⟩ := k rfl
    obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨l, n, y⟩ := Option.bind_eq_some_iff.1 n
    obtain ⟨s, i, k⟩ := k l (Option.filter_eq_some_iff.1 n).1
    exact gives _ _ _ _ _ _ _ v a s i b (k x (mem_of_lookup y))
end KL.Final.Once.Proof
