-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondOnceSound.lean: a bond or twin that passes under a key ties the rows, as in KL/BondKlv. -/
import KL.OncePlain
import KL.FinalKeyed
noncomputable section
namespace KL
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open scoped ENNReal NNRat Classical
theorem Guarded.Far.format {p} [Big p] {S : Guarded p} (yes : S.passes) {s} (far : S.Far s) (F) : ∀ f ∈ S.index.far, ∀ data, f.Says { S.toGround with Format := F } (S.feed s data) 0 := fun f m data => by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.1 f m)
  replace h := (Option.ite_none_right_eq_some.1 h).2
  have := far f m data
  cases f <;> first | exact this | cases h
/-- **A bond or twin under a key**: a lucky round, the check with its seal, collisions, the end rule, a poor string. -/
def twinError (queries : ℕ) : ℝ≥0∞ := queries / 2 ^ 128 + 47 / 2 ^ 125 + 2 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250 + stringError
theorem twinError_grows : Monotone twinError := fun _ _ _ => by unfold twinError collisionError; gcongr
/-- The same for many proofs. -/
def twinErrors (queries proofs : ℕ) : ℝ≥0∞ := queries / 2 ^ 128 + proofs * (47 / 2 ^ 125) + 2 * collisionError (queries + 2 ^ 49 * proofs) + 1 / 2 ^ 250 + stringError
theorem twinsSummed {q a n : ℕ} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + n * ((0 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + up strung + collisionErrorAt (10 + 1) (q + n * a) + 1 / 2 ^ 250 ≤ twinErrors q n := by
  have le : (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256 : ℚ≥0) ≤ 47 / 2 ^ 125 := by rw [← NNRat.cast_le (K := ℚ)]; norm_num
  rw [twinErrors, add_right_comm _ (up strung), add_right_comm _ (up strung)]
  gcongr ?_ + _ * ?_ + ?_ + _ + ?_
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono le).trans_eq (by simp [up, div_eq_mul_inv]))
  · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc, mul_comm _ n]; gcongr; norm_num
  · exact up_strung.le
namespace Guarded
variable {S : Guarded p128} (c : S.Vouched (1 / 2 ^ 128) perCheck) (few : S.calls ≤ 2 ^ 48) (G : S.FormedOnce) {guard : Bool} (other : ¬ S.hasIndex (!guard)) (U : ServiceTypes) (proof : U.Package → ProofFiles) (m : S.Mode) (frame : Bytes)
  (told : ∀ F mode s, ∀ f ∈ S.index.granted, f.Says { S.toGround with Format := F } (S.feed s (S.batchData mode)) 0)
include c few G other told in
/-- One system with one stack under any key. -/
theorem verdictsOnceMany : VerdictsSoundAdaptiveAtEach ((Paths.bitCheckOnce (S.relinked U proof m) (S.takeOnce (fun _ => frame) guard) fun stamp => let key := S.onceKey guard stamp; bif guard then (none, key) else (key, none)).underRule endRule) ([·])
    (S.weightsOf U proof) (S.bareOf U proof) (fun w s p o v => S.IsRight m w.1 s.1 p o v) twinErrors := by
  have K : OnceKin (fun _ : Unit => S) (fun _ => 0 :: frame) (fun _ _ => frame) fun b => (S.stack b).bound.length :=
    ⟨fun _ => G, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ b b' u v _ => by cases guard <;> cases b <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | exact (other u).elim | exact (other v).elim, fun _ _ _ _ e => by simpa using congrArg List.length e⟩
  have k : Alike (fun _ : Unit => S) (fun _ => m) (fun _ => S.inputs m) (fun _ => []) fun _ _ _ => True := ⟨fun _ => ⟨c.distance.2.2.1 m, fun _ _ _ => id⟩, fun _ _ _ _ _ _ _ _ _ => id, fun i _ σ b _ _ _ _ _ _ => itself _ i σ b,
    fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, fun _ _ _ => id, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩⟩
  have R := underOnce_roster (fine := fun σ => S.Far (S.index.pieces.map (σ · |>.bytes))) U proof (fun _ => c) K k (fun _ σ far F =>
    List.forall_mem_append.2 ⟨fed (S := { S with Format := F }) c.passes (fun m => ⟨told F m, (c.granted m).2⟩) _ m, fun f a => far.format c.passes F f a _⟩) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
  let B := Paths.bitCheckOnce (S.relinked U proof m) (S.takeOnce (fun _ => frame) guard) fun stamp => let key := S.onceKey guard stamp; bif guard then (none, key) else (key, none)
  let M := underOnce (fun _ : Unit => S) (fun _ => m) (fun _ => S.inputs m) fun _ _ => frame
  have same h cs x y (t : Tag × Bytes) : Check.at h ((M ((), fun _ => t)).batch cs x y) =
      Check.at h (Paths.batchOnce (S.relinked U proof m) (S.takeOnce (fun _ => frame) guard) (fun stamp => let key := S.onceKey guard stamp; bif guard then (none, key) else (key, none)) cs (x, y) t) := by
    refine (underOnce_batch U proof h () (fun _ => t) (G := G) cs x y).trans ?_
    have a : S.takeOnce (fun _ => frame) (!guard) t = pure () := if_neg other
    have b : S.onceKey (!guard) t = none := if_neg other
    cases guard <;> simp only [Paths.batchOnce, Bool.not_false, Bool.not_true, cond_false, cond_true] at a b ⊢ <;> simp only [a, b, pure_bind, bind_pure_unit] <;> rfl
  have rare := ((lintegral_string (pieces_ok c.passes).2.2 fun s => ¬ S.Far s).trans (Iop.Proof.chance_distinct (pieces_ok c.passes).2.1 (pieces_ok c.passes).1 _)).le.trans (c.far.trans (up_mono c.count.2))
  have all := R.memberKeys (variants := ([·])) (n := 1) (le_trans (le_of_eq (by congr!)) rare) (fun _ => le_rfl) (fun q _ _ _ => few_le ((underOnce_brief (fun _ => c) K (fun _ => few) q).few ..) (show _ ≤ 2 ^ 48 + 2 * (47 + 2 ^ 45) + 2 ^ 47 + 9 by gcongr))
    (fields := 1) (fun _ => le_rfl) (fun _ => pure true) (tests := 0) (fun _ => Counted.done trivial) (fun _ _ _ _ _ _ => trivial) (F := B.ClientFiles) (fun π => ((), fun _ => π.2)) (·.1) (fun _ r => r) (shared := id)
    (check := fun cs p o π => do pure (← ((M ((), fun _ => π.2)).client cs.1 p o π.1).run).isSome) (read := fun cs π y => do let r ← (M ((), fun _ => π.2)).unveil cs π.1 y; pure fun slot => some (if π.1.1.safeguardCommitment = cs.2 then some (r slot) else none))
    (e := S.weightsOf U proof) (e' := fun c l => some (S.bareOf U proof c l)) (IsRight := fun w g p o r => ∀ u ∈ r, ∃ s ∈ g, ∀ v ∈ u, S.IsRight m w.1 s.1 p o v)
    (fun _ _ _ _ _ => by simp only [evaluate_bind, evaluate_pure, Bool.true_and]; rfl) (fun _ _ _ _ _ => by simp only [evaluate_bind, evaluate_pure, if_true, id]; rfl) fun c c' log π p o r w a _ k => ⟨w, a, _, rfl, fun u y => (k u y).2⟩
  have one : VerdictsSoundAdaptiveAtEach B ([·]) (S.weightsOf U proof) (S.bareOf U proof) (fun w s p o v => S.IsRight m w.1 s.1 p o v) _ := Among.follows all (A := B) (fun c x => ((({ x.1.1.1 with safeguardCommitment := c.2 }, x.1.1.2), x.1.2), x.2)) (fun c π => π.1.1.safeguardCommitment = c.2) Option.join (fun h cs π y => ⟨fun p o => ?_, rfl, ?_⟩) ?_
  · exact fun a b n c d e f g => (Final.Proof.ruled one a b n c d e f g).trans (twinsSummed (by norm_num))
  · obtain ⟨⟨x, l⟩, t⟩ := π
    simp only [B, Paths.bitCheckOnce, evaluate_bind, evaluate_pure, id, AnyFiles.Member.client]
    by_cases e : x.safeguardCommitment = cs.2; swap; · simp [e]
    obtain ⟨c₁, c₂⟩ := cs; cases e
    simp only [and_true, decide_true, Bool.true_and, Bool.decide_eq_true]
    exact congrArg Option.isSome ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (same ..).symm).trans (Check.at_bind ..).symm))
  · obtain ⟨⟨x, l⟩, t⟩ := π
    have k (N : AnyFiles.Member ℕ (System.Outcome p128) ℕ) : N.batch cs { x with safeguardCommitment := cs.2 } l = N.batch cs { x with client := [] } l := by
      simp only [AnyFiles.Member.batch_eq, AnyFiles.Member.resolve, Paths.resolve, bind_assoc, pure_bind]; rfl
    simp only [B, Paths.bitCheckOnce, evaluate_bind, evaluate_pure, id, AnyFiles.Member.unveil, if_true, Option.bind_some, Option.join_some, k]
    exact funext fun _ => congrArg (Option.bind · _) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (same ..).symm).trans (Check.at_bind ..).symm))
  · rintro _ _ _ _ _ r u y w a _ ⟨⟩ k
    obtain ⟨z, x, y⟩ := Option.bind_eq_some_iff.1 y; obtain ⟨s, i, k⟩ := k z x
    exact ⟨w, a, s, i, k u y⟩
include c few G other told in
theorem verdictsOnce : VerdictsSound ((Paths.bitCheckOnce (S.relinked U proof m) (S.takeOnce (fun _ => frame) guard) fun stamp => let key := S.onceKey guard stamp; bif guard then (none, key) else (key, none)).underRule endRule)
    (S.weightsOf U proof) (S.bareOf U proof) (fun w s p o v => S.IsRight m w.1 s.1 p o v) twinError := fun a b s d e f g =>
  (Final.Proof.oneReading (verdictsOnceMany c few G other U proof m frame told) a b s d e f g).trans_eq (by simp only [twinErrors, twinError, Nat.cast_one, one_mul, mul_one])
end Guarded
namespace Bond
theorem Holds.via {F F' R W : Type} {hold : Commitment → Commitment → F → Test} {r : Reader R} {e : Reader W} {P ε} (f : F' → F) (j : Holds hold r e P ε) : Holds (fun a b x => hold a b (f x)) r e P ε := fun q a ha => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (j q (a.bind fun x => .done (x.1, f x.2)) (ManyProofsKit.qb_bind (n := 0) ha fun _ => trivial))
  simp only [ManyProofsKit.log_map, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact ep_bind_le fun _ => ManyProofsKit.ep_pure_le id
theorem gatedOnce {W S : Type} {ok A} {e : Reader W} {e' : Reader S} {right} (h : ok = true → VerdictsSound (BitCheck.underRule endRule A) e e' right twinError) : VerdictsSound ((gateBitCheck ok A).underRule endRule) e e' right twinError := by
  cases ok; swap; · exact h rfl
  have s : VerdictsSound (gateBitCheck false A) e e' right 0 := gate_verdicts fun h => nomatch h
  exact fun a b c d e f g => (s.underRule endRule_rare a b c d e f g).trans ((zero_add _).trans_le (le_add_right le_add_self))
variable {R : Root} {T : Papers} {Y : Setup} {guard : Bool} {F₀} (U : ServiceTypes) (proof : U.Package → ProofFiles) (owed : Owed T F₀)
variable (R T guard) in
/-- The plan's one-time program has the form that a key asks, if it has an index, and the root's has none. -/
def Root.FormedOnce : Prop := (R.system T guard).FormedOnce ∧ ¬ (R.system T guard).hasIndex (!guard)
include owed
theorem Root.soundOnce (formed : R.FormedOnce T guard) : let S := R.system T guard; VerdictsSound (R.bitCheckOnce T Y guard U proof) (S.weightsOf U proof) (S.bareOf U proof)
    (fun w s _ _ _ => R.fits T Y guard ∧ Equal R.pairs w.1 (clip (R.on T guard).pair.bare s.1)) twinError := by
  refine gatedOnce fun yes => ?_
  obtain ⟨k, few, fits⟩ := Root.vouched owed yes
  obtain ⟨_, ready⟩ := Option.isSome_iff_exists.1 yes
  have g : grants (R.on T guard) := (Bool.and_eq_true_iff.1 (before_ok ready).2.2.2.2).2
  simp only [fits, true_and]
  exact Guarded.verdictsOnce k few formed.1 formed.2 U proof () _ fun _ _ _ => grants_ok _ g rfl _ _ (blank_plain _ _)
theorem Root.twinOnce (formed : R.FormedOnce T false) {W : Type} {e : Reader W} {value} (k : Reads e value T.model T.model.shape) : Holds (R.checkOnce T Y false U proof) (rowsOf R.papers.guard) e (fun x w => R.Weighs T Y x (value w)) twinError := by
  refine Holds.via (fun x : Given × Tag × Bytes => (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)) (holds_of (Root.soundOnce (guard := false) U proof owed formed) .swap fun c l x a y b ⟨fits, eq⟩ s m => ?_)
  obtain ⟨u, a, e⟩ := (reads (R.on T false) _ U proof).1 _ _ x a; obtain ⟨v, b, e'⟩ := (reads (R.on T false) _ U proof).2 _ _ y b; obtain ⟨u', m, e''⟩ := k _ _ s m
  obtain rfl : u = u' := Option.some.inj (a.symm.trans m)
  obtain ⟨t, all, word⟩ := of_decide_eq_true fits
  replace eq : Equal R.pairs (value s) v := (congrArg₂ (Equal R.pairs) (e.trans e''.symm) (((congrArg _ e').trans (clip_clip _ _)).trans (rows_clip b))).mp eq
  exact ⟨v, b, t, fun d => carries_ok eq (each all rfl d), fun n => congrArg ZMod.val (terms_ok eq (word.resolve_left n) ok_zero)⟩
/-- **Twins that pass tie the rows under both IDs.** -/
theorem Root.twinsOnce (yes : (R.ahead T Y false ()).isSome) (formed : R.FormedOnce T false) :
    VerdictsSoundAdaptiveAtEach (R.bitCheckOnce T Y false U proof) ([·]) (rowsOf T.model) (rowsOf R.papers.guard) (fun w x _ _ _ => R.Weighs T Y x w) twinErrors := by
  obtain ⟨k, few, fits⟩ := Root.vouched owed yes
  obtain ⟨_, ready⟩ := Option.isSome_iff_exists.1 yes
  have g : grants (R.on T false) := (Bool.and_eq_true_iff.1 (before_ok ready).2.2.2.2).2
  have all := Guarded.verdictsOnceMany k few formed.1 formed.2 U proof () T.model.indexFrame fun _ _ _ => grants_ok _ g rfl _ _ (blank_plain _ _)
  unfold Root.bitCheckOnce; rw [yes]
  intro a b n St c bc p bp
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (all a b n St c bc p bp)
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_done]
  refine ep_bind_le fun ⟨⟨cs, _⟩, l⟩ => ep_bind_le fun _ => ManyProofsKit.ep_pure_le fun ⟨p, o, f, e, es, rs, v, m, y, r, read, no⟩ => ⟨p, o, f, e, es, rs, v, m, y, r, read, fun ⟨x, a, y, b, eq⟩ => no ?_⟩
  obtain ⟨u, a, e⟩ := (reads (R.on T false) _ U proof).1 _ _ x a; obtain ⟨v, b, e'⟩ := (reads (R.on T false) _ U proof).2 _ _ y b
  obtain ⟨t, all, word⟩ := of_decide_eq_true fits
  replace eq : Equal R.pairs u v := (congrArg₂ (Equal R.pairs) (e.trans (rows_clip a)) (((congrArg _ e').trans (clip_clip _ _)).trans (rows_clip b))).mp eq
  exact ⟨u, a, v, b, t, fun d => carries_ok eq (each all rfl d), fun n => congrArg ZMod.val (terms_ok eq (word.resolve_left n) ok_zero)⟩
end Bond
end KL
