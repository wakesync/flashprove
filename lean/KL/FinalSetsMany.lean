-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSetsMany.lean: 1 and 3 for kits on one commitment to the weights, over many proofs. For files that klv read, the errors of 1 don't add up. After KL/FinalAny. -/
import KL.FinalSetsSound
import KL.SetsApart
import KL.SetsMove
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- klv keep read each room from texts, and no two of the files, tapes, layouts and indices that it hashed collide under BLAKE2b. -/
def Kept : Prop := ∃ texts : ∀ kit, (sets kit).Room → Sources, (∀ kit room, ∃ pin statement tokens, ((sets kit).setup room).Read pin (texts kit room) statement tokens) ∧
  Set.InjOn hexDigest {x | ∃ kit room, x ∈ Tie.digested (texts kit room) ((sets kit).files room).schedules ((sets kit).files room).layout}
theorem Kept.named {sets : ∀ kit, Rooms (kinds kit)} (kept : Kept sets) (kit room) : indexTied ((sets kit).setup room).schedules := let ⟨_, r, _⟩ := kept; let ⟨_, _, _, r⟩ := r kit room; r.named
def errorForMany (queries checks : ℕ) : ℝ≥0∞ := queries / 2 ^ 128 + 47 * checks / 2 ^ 125 + 2 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + setupError
namespace Proof
abbrev place (π : Proof sets) : Places sets := ⟨π.1, π.2.1⟩
abbrev room (m : Places sets) : Setup := (sets m.1).setup m.2.1
abbrev plain (m : Places sets) := compileBitCheckLinked ((room sets m).protocols.linked m.2.2) false
def marked : BitCheck (Fin (last + 1) → Commitment) := ⟨Proof sets, Proof sets, List Bytes, Places sets × Option (Option ℕ), (bitCheck sets).shared, fun π => number ((π.2.2.1.client.drop 1).take 4),
  fun c p o π => (room sets (place sets π)).check c.1 p o (π.2.1.2, π.2.2),
  fun c π y => do let r ← (plain sets (place sets π)).read (c.1, c.2 π.1) π.2.2 y; pure fun slot => .some (place sets π, if π.2.2.1.safeguardCommitment = c.2 π.1 then .some (r slot) else none)⟩
theorem summed {q n a : ℕ} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + n * ((0 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up perCheck + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt (10 + 0) (q + n * a) + 1 / 2 ^ 250 ≤ errorForMany q n := by
  have le : (4 / 2 ^ 128 + perCheck + 3 / 2 ^ 256 : ℚ≥0) ≤ 47 / 2 ^ 125 := by rw [← NNRat.cast_le (K := ℚ)]; norm_num
  rw [errorForMany, add_right_comm _ (1 / 2 ^ 250), add_right_comm _ (2 * _)]
  gcongr ?_ + ?_ + _ + ?_ + _
  · simp [up, div_eq_mul_inv]
  · rw [mul_comm (47 : ℝ≥0∞), mul_div_assoc]; gcongr
    exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono le).trans_eq (by simp [up]))
  · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_num
theorem blind {W G V} (P : Protocol W G V) (links c files l y x) : P.bitCheckLinked links c files l y = P.bitCheckLinked links c { files with safeguardCommitment := x } l y := by
  simp only [Protocol.bitCheckLinked, Protocol.resolve, bind_assoc, pure_bind]; rfl
theorem reads (S : PublicFiles) (m h c f l y slot x) : (S.bitCheck.read c (m, f, l) y).evaluate h slot = (((compileBitCheckLinked (S.protocols.linked m) false).read c ({ f with safeguardCommitment := x }, l) y).evaluate (endRule.on h) slot).map (m, ·) := by
  refine (congrFun ((evaluate_underRule ..).trans (evaluate_bind ..)) slot).trans ?_
  simp only [compileBitCheckLinked, ← blind]; rfl
/-- As Final.Proof.oneReading, for any second commitments. -/
theorem oneReading {C W S} {A : BitCheck C} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right ε} (h : VerdictsSoundAdaptiveAtEach A ([·]) e e' right ε) : VerdictsSound A e e' right (ε · 1) := by
  intro a b St c bc p bp
  refine le_trans ?_ (h a b 1 St c bc (fun s => Final.Proof.once (p s)) fun s => Final.Proof.once_bound _ _ (bp s))
  refine le_of_le_of_eq ?_ (congrArg (fun f => Prob (c.withQueryLog.bind f) _) (funext fun x => (Final.Proof.once_eq (A.answer ([·]) x.1.1) (fun l => .done (e x.1.1.1 x.2, e' x.1.1.2 x.2, l)) (p x.1.2)).symm))
  refine FlashProve.Proof.prob_two_stages c.withQueryLog (fun x => p x.1.2) _ _ _ _ (fun h x y => (FlashProve.Proof.run_step h _ _).trans (FlashProve.Proof.run_step h _ _))
    (fun h x y => by rw [HashCore.Sh.Game.ro_bind_assoc]; exact FlashProve.Proof.run_step h _ _) _ _ ?_
  rintro h x y ⟨yes, no⟩
  refine ⟨y.1, y.2.1, y.2.2.1, y.2.2.2, _, _, y.1, List.mem_singleton.2 rfl, ?_, ?_⟩ <;> simp only [BitCheck.answer, checkEach, evaluate_bind, evaluate_pure]
  · exact List.mem_singleton.2 (congrArg (y.1, ·) (Eq.symm yes))
  · exact no
variable {sets}
theorem roster (kept : Kept sets) : ∃ wide, AnyFiles.Roster (Guarded.member (fun m => (room sets m).kernel) (·.2.2) wide) (up (1 / 2 ^ 128)) (up perCheck) Final.Proof.Fine (fun _ => []) fun _ _ _ => True := by
  obtain ⟨texts, read, apart⟩ := kept; choose _ _ _ read using read
  let f (m : Places sets) : Final.Proof.Chair := let T := (room sets m).schedules; let a := read m.1 m.2.1
    ⟨⟨room sets m, texts _ m.2.1, (room sets m).meaning, ⟨a.read.1, Final.Proof.first a, a.kind⟩, Final.Proof.unfed _, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩, m.2.2⟩
  let all := (List.finRange _).flatMap fun i => (List.finRange _).flatMap fun r => Tie.digested (texts i r) ((sets i).files r).schedules ((sets i).files r).layout
  have k := Final.Proof.fixedAlike (K := all.map fun x => (x, HashCore.Game.fn blake2b x)) (fun x y d u v => ?_) f fun m => Tie.known (Final.Proof.first (read ..)) (Final.Proof.tie (room sets m)) (read ..).named fun x u =>
    List.mem_map_of_mem (List.mem_flatMap.2 ⟨m.1, List.mem_finRange _, List.mem_flatMap.2 ⟨m.2.1, List.mem_finRange _, u⟩⟩)
  · refine ⟨_, Guarded.roster (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (fun m => (Final.Proof.checked (room sets m).accepted).1) k fun m => ?_⟩
    obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 (room sets m).accepted; rw [Final.Proof.ahead_eq] at yes
    refine Final.Proof.told (f m).1 (Final.Proof.checked (room sets m).accepted).1 yes ⟨show grants (room sets m).schedules from ?_, (room sets m).listed⟩ m.2.2
    have := (before_ok yes).2.2.2.2; clear * - this; revert this; obtain ⟨⟨_, _ | _, _ | _⟩, _⟩ := room sets m <;> exact fun this => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 this).2).2
  obtain ⟨_, a, ⟨⟩⟩ := List.mem_map.1 u; obtain ⟨_, b, e⟩ := List.mem_map.1 v; obtain ⟨rfl, z⟩ := Prod.mk.inj e
  simp only [all, List.mem_flatMap, List.mem_finRange, true_and] at a b
  exact apart a b (by rw [← Tie.hex_blake, ← Tie.hex_blake, evaluate_hash', evaluate_hash', z])
theorem watched (one : OneFrame sets) (kept : Kept sets) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) (kit) : VerdictsSoundAdaptiveAtEach ((marked sets).underRule endRule) variants (fun c log => .some (extractor sets c log))
    (fun told log => .some (told, fun i => (sets i).safeguardExtractor (told i) log)) (fun w g p o r => g.1 r.1.1 = g.1 kit → ∃ v ∈ w, ValidAs sets r.1.1 v p o ∧ ∀ u ∈ r.2, ∀ x ∈ u, IsReading sets v g.2 p o ⟨r.1.1, r.1.2, x⟩) errorForMany := by
  obtain ⟨_, R⟩ := roster kept; have c m := Final.Proof.checked (room sets m).accepted
  have all := R.anyUnder Final.Proof.rare few (fun m => Final.Proof.brief (c m).1.passes (c m).2.1 (room sets m).kernel.bareKinds id m.2.2) (fields := 0) (fun _ => le_rfl) (fun _ => pure true) (tests := 0) (fun _ => Counted.done trivial) (fun _ _ _ _ _ _ => trivial)
    (F := Proof sets) (A := Fin (last + 1) → Commitment) (fun c π => (c.1, c.2 π.1)) (fun c => (c.1, c.2 kit)) (place sets) (·.2.2) (fun π r => (place sets π, r)) (shared := (marked sets).shared) (check := (marked sets).check) (read := (marked sets).read)
    (e := fun c log => .some (extractor sets c log)) (e' := fun told log => .some (told, fun i => (sets i).safeguardExtractor (told i) log))
    (IsRight := fun w g p o r => g.1 r.1.1 = g.1 kit → ∃ v ∈ w, ValidAs sets r.1.1 v p o ∧ ∀ u ∈ r.2, ∀ x ∈ u, IsReading sets v g.2 p o ⟨r.1.1, r.1.2, x⟩) (fun _ _ _ _ _ => ?_) (fun _ _ _ _ _ => ?_)
    fun c log π p o r k => ⟨_, rfl, _, rfl, fun z => ?_⟩
  · exact (Final.Proof.offRule (A := (marked sets).underRule endRule) all fun h k => ⟨fun _ _ _ _ => (evaluate_underRule ..).trans (by rw [k]), fun _ _ _ => (evaluate_underRule ..).trans (by rw [k])⟩).fromOne fun q n _ => summed (by norm_num)
  · simp only [marked, PublicFiles.check, evaluate_bind, evaluate_pure]; rfl
  · simp only [marked, evaluate_bind, evaluate_pure, if_true]; rfl
  let S := (sets π.1).setup π.2.1.1
  replace k : ∃ w ∈ S.extractor c.1 log, S.ValidOutput w p o ∧ ∀ u ∈ r, ∃ s ∈ S.safeguardExtractor (c.2 kit) log, ∀ x ∈ u, S.IsVerdict w s p o x := by
    obtain ⟨w, a, b, k⟩ := k (congrArg _ z)
    refine ⟨w, a, (Final.Proof.relation_iff S w π.2.1.2 p o).1 b.2, fun u m => ?_⟩
    obtain ⟨-, s, d, k⟩ := k u m
    exact ⟨s, d, fun x y => (Final.Proof.right_iff ..).1 (k x y)⟩
  obtain ⟨w, a, b, k⟩ := k
  have f := Rooms.Proof.finds (sets π.1) π.2.1.1
  obtain ⟨_, a', rfl⟩ := Option.map_eq_some_iff.1 ((f c.1 log).1.symm.trans a); obtain ⟨v, a'', rfl⟩ := lifts one a'
  refine ⟨v, a'', validAs one rfl (Rooms.Proof.valid b), fun u m x y => ?_⟩
  obtain ⟨s, d, k⟩ := k u m
  obtain ⟨s, d', rfl⟩ := Option.map_eq_some_iff.1 ((f (c.2 kit) log).2.symm.trans d)
  exact ⟨s, (congrArg ((sets π.1).safeguardExtractor · log) z).trans d', k x y⟩
end Proof
variable {sets}
/-- **1 and 3 over many proofs, for kits of several functions**, in one game with one extractor: after a yes the output is valid under the function of the proof's kit. The errors are those for one function. -/
theorem soundnessByKit (one : OneFrame sets) (kept : Kept sets) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach (bitCheckOfKit sets) variants (extractor sets) (fun _ _ => some ()) (fun weights _ prompt output kit => ValidAs sets kit weights prompt output) errorForMany ∧
    VerdictsSoundAdaptiveAtEach (bitCheck sets) variants (extractor sets) (safeguardExtractor sets) (IsReading sets) ((last + 1) * errorForMany · ·) := by
  have k := Proof.watched one kept variants few
  refine ⟨Among.names (k 0) (A := bitCheckOfKit sets) (fun c _ => c) (fun x => (x.1, [])) (·.1.1) (fun h c π y => ⟨fun p o => congrArg (fun x => (DeterministicOracleAlgorithm.underRule endRule x).evaluate h) (Rooms.Proof.check_eq ..),
    by simp only [bitCheckOfKit, BitCheck.underRule, evaluate_underRule, Proof.marked, evaluate_bind, evaluate_pure]; rfl⟩) (by rintro _ _ _ _ _ _ ⟨⟩ _ ⟨⟩ r; exact (r rfl).imp fun _ => And.imp_right And.left), ?_⟩
  refine Among.follows ((Among.sides (B := (Proof.marked sets).underRule endRule) (·.1.1) k fun _ _ _ _ _ r => r rfl).fromOne fun _ _ _ => by simp) (A := bitCheck sets) (fun c x => (⟨x.1.1, x.1.2.1, { x.1.2.2.1 with safeguardCommitment := c.2 x.1.1 }, x.1.2.2.2⟩, x.2 x.1.1)) (fun c π => π.2.2.1.safeguardCommitment = c.2 π.1)
    (fun r => r.2.join.map (⟨r.1.1, r.1.2, ·⟩)) (fun h c π y => ⟨fun p o => ?_, rfl, ?_⟩) ?_
  · refine (congrArg _ ((Rooms.Proof.bitCheck_eq _ h _ π.2).1 p o)).trans (((evaluate_underRule ..).trans (evaluate_bind ..)).trans ?_)
    by_cases e : π.2.2.1.safeguardCommitment = c.2 π.1; swap; · exact (decide_eq_false fun z => e z.2).trans (by rw [decide_eq_false e]; rfl)
    rw [decide_eq_true e, Bool.true_and]; dsimp only; rw [← e]
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans (.symm ((evaluate_underRule ..).trans ((evaluate_bind ..).trans rfl)))
  · refine (through_evaluate_bind ..).trans (funext fun slot => ?_)
    refine (congrArg (Option.map _ <| · slot) ((Rooms.Proof.bitCheck_eq _ h _ _).2 _)).trans (.symm ((congrArg (fun r : ℕ → _ => Option.bind (r slot) _) ((evaluate_underRule ..).trans (evaluate_bind ..))).trans (.symm ?_)))
    refine (congrArg (Option.map _ <| Option.map _ ·) (Proof.reads _ _ h _ _ _ _ slot (c.2 π.1))).trans ?_
    refine ((Option.map_map ..).trans (Option.map_map ..)).trans ?_
    show _ = Option.map _ (Option.join (@ite _ _ (_) _ _))
    rw [if_pos (by rfl)]; rfl
  · rintro c c' log p o r u m _ ⟨⟩ _ ⟨⟩ ⟨v, a, -, b⟩
    obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 m
    exact ⟨v, a, _, rfl, b _ (Option.join_eq_some_iff.1 n) x rfl⟩
variable (one : OneModel sets) (kept : Kept sets)
include one kept
/-- **1 and 3 over many proofs**, each at a kit and room of the prover's choice. The error of 1 doesn't grow with the kits; that of 3 counts once for each. -/
theorem soundnessForManyProofs (prover : Prover sets) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    SoundAdaptiveAtEachWith (system sets prover) (extractor sets) (ValidOutput sets) variants errorForMany ∧
    VerdictsSoundAdaptiveAtEach (bitCheck sets) variants (extractor sets) (safeguardExtractor sets) (IsReading sets) ((last + 1) * errorForMany · ·) :=
  ⟨Among.replies (Proof.watched one kept variants few 0) (A := system sets prover) (fun c _ => c) (·, []) (fun h c p o π => congrArg (fun x => (DeterministicOracleAlgorithm.underRule endRule x).evaluate h) (Rooms.Proof.check_eq ..))
    (fun _ _ _ _ slot => (congrArg Option.isSome (congrFun ((evaluate_underRule ..).trans (evaluate_bind ..)) slot)).trans rfl)
    (by rintro _ _ _ _ _ _ ⟨⟩ _ ⟨⟩ r; exact (r rfl).imp fun _ => And.imp_right fun v => (validAs_iff one.function _).2.1 ▸ v.1), (soundnessByKit one kept variants few).2⟩
omit one kept in
theorem Proof.once (q) : errorForMany q 1 ≤ Rooms.soundnessError q := by
  unfold errorForMany Rooms.soundnessError Rooms.errorForMany Final.errorForMany Rooms.collisions
  have : (47 * (1 : ℕ) / 2 ^ 125 + setupError : ℝ≥0∞) ≤ 23 * (1 : ℕ) / 2 ^ 124 + stringError := by
    rw [stringError, ← add_assoc]; gcongr ?_ + _
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num
  generalize collisionError _ = c at *
  calc _ = q / 2 ^ 128 + 2 * c + 1 / 2 ^ 250 + (47 * (1 : ℕ) / 2 ^ 125 + setupError) := by ring
    _ ≤ _ := (add_le_add_right this _).trans (le_of_le_of_eq (le_self_add (b := c)) (by ring))
/-- **1 at the error of one kit.** -/
theorem soundness_kept (prover : Prover sets) : SoundForWith (system sets prover) (extractor sets) (ValidOutput sets) Rooms.soundnessError ∧ BindsWith (system sets prover) (extractor sets) Rooms.soundnessError :=
  ⟨fun a b c d e f g => (soundFor_of_each (soundnessForManyProofs one kept prover ([·]) (by simp)).1.oneProof a b c d e f g).trans (Proof.once _),
    Among.binds (B := system sets prover) (A := (sets 0).system (Proof.idle 0)) (·.1 0) id (fun _ _ => rfl) (fun _ _ _ => Proof.found.2) (Rooms.soundness (sets 0) _).2⟩
omit one in
/-- Kept kits under one frame, whose statements fix no part, have one format. -/
theorem oneFrame_ofKept (frame : ∀ kit, ((sets kit).files 0).schedules.model.frame = ((sets 0).files 0).schedules.model.frame) (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) : OneFrame sets :=
  let ⟨_, _, apart⟩ := kept; oneFrame_ofUnfixed frame (fun i => apart ⟨0, 0, List.mem_append_right _ (.head _)⟩ ⟨i, 0, List.mem_append_right _ (.head _)⟩) free
end KL.Final.Sets
