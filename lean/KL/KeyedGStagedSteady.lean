-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGStagedSteady.lean: the tree extractor finds the same under a digest at all times after the digest is named, but for a collision.
A named digest is told to the analysis by a mark, a query that is no byte string; the marks follow HashCoreProof/FS/Marked, without its families. -/
import KL.KeyedGStagedCore
import FaceProof.RoundBind
noncomputable section
open scoped Classical ENNReal
namespace KL.Keyed.Staged
open FlashProve FlashProve.Compiler VerifiableInference MeasureTheory HashCore HashCore.Game
open CommitAndProve.Preprocessing (Argument Naming CommitmentNames Steady)
variable {α C : Type} {h : Hash}
namespace Proof
def markOf (d : Dig) : BitString := bitsOfBytes d.bytes ++ [true]
theorem markOf_inj {d d' : Dig} (e : markOf d = markOf d') : d = d' := by
  have a := congrArg bytesOfBits (List.append_cancel_right e)
  rw [bytesOfBits_bitsOfBytes, bytesOfBits_bitsOfBytes] at a
  rw [← Dig.ofBytes_bytes d, a, Dig.ofBytes_bytes]
theorem logOf_mark (d : Dig) (xs : Qs) : logOf h (markOf d :: xs) = logOf h xs := by
  rw [logOf_cons, if_neg fun n => ?_]
  have := congrArg List.length n.1
  rw [length_bitsOfBytes, markOf, List.length_append, length_bitsOfBytes] at this
  simp only [List.length_cons, List.length_nil] at this; omega
def marked (xs : Qs) : Finset Dig := Finset.univ.filter (markOf · ∈ xs)
theorem card_marked : ∀ xs : Qs, (marked xs).card ≤ xs.length := fun xs =>
  (Finset.card_le_card_of_injOn markOf (t := xs.toFinset) (fun d m => by simpa [marked] using m) fun _ _ _ _ => markOf_inj).trans (List.toFinset_card_le _)
/-- No new answer was marked before. -/
def Unhit (h : Hash) (ys : Qs) : Prop := ∀ x xs, x :: xs <:+ ys → New h x xs → digOfDigest (h x) ∉ marked xs
theorem Unhit.found {d : Dig} {xs : Qs} : ∀ {t : Qs}, Unhit h (t ++ markOf d :: xs) → ∀ {y}, (y, d) ∈ logOf h (t ++ markOf d :: xs) → (y, d) ∈ logOf h xs
  | [], _, y, q => by rwa [List.nil_append, logOf_mark] at q
  | x :: t, u, y, q => by
    rw [List.cons_append, logOf_cons] at q
    have u' : Unhit h (t ++ markOf d :: xs) := fun a b s => u a b (s.trans (List.suffix_cons _ _))
    split at q; swap; · exact u'.found q
    next n => exact (List.mem_cons.1 q).elim (fun z => absurd (by simp [marked]) ((Prod.mk.inj z).2 ▸ u x _ List.suffix_rfl n)) u'.found
theorem le_tot (Φ : Wt) {x : BitString} {xs : Qs} : ∀ {ys : Qs}, x :: xs <:+ ys → Φ h x xs ≤ tot Φ h ys
  | [], s => by simp at s
  | _ :: _, s => (List.suffix_cons_iff.1 s).elim (fun q => by cases q; exact le_self_add) fun q => (le_tot Φ q).trans le_add_self
variable {X : HashCore.Bytes → List Dig} {k N : ℕ}
/-- The digests that a new answer must miss. -/
def taken (X : HashCore.Bytes → List Dig) (h : Hash) (x : BitString) (xs : Qs) : Finset Dig := (places X (bytesOfBits x)).toFinset ∪ seen X (logOf h xs) ∪ marked xs
theorem good_of : ∀ {ys : Qs}, (∀ x xs, x :: xs <:+ ys → New h x xs → digOfDigest (h x) ∉ taken X h x xs) → Good X (logOf h ys)
  | [], _ => trivial
  | x :: xs, miss => by
    have ih := good_of (ys := xs) fun a b s => miss a b (s.trans (List.suffix_cons _ _))
    rw [logOf_cons]; split
    · next n => exact ⟨n.2, fun m => miss x xs List.suffix_rfl n (Finset.mem_union_left _ m), ih⟩
    · exact ih
/-- **An event that needs a log that is not good, or a new answer that was marked.** -/
theorem marked_le (few : ∀ x, (X x).length ≤ k) {a : Alg α} {E : Set α} (len : ∀ h r ys, Reach h a [] r ys → ys.length ≤ N)
    (cover : ∀ h r ys, Reach h a [] r ys → r ∈ E → Good X (logOf h ys) → Unhit h ys → False) : Prob a E ≤ (((k + 12) * (N * (N + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  let Φ : Wt := fun h x xs => if New h x xs ∧ digOfDigest (h x) ∈ taken X h x xs then 1 else 0
  let Ψ : Wt := fun _ _ xs => (((k + 12) * (xs.length + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256
  have mΦ x xs : Measurable fun h => Φ h x xs := measurable_of_local (S := {y | y ∈ x :: xs}) (List.finite_toSet _) fun a b e => by
    simp only [Φ, New, taken, logOf_congr fun y m => e y (List.mem_cons_of_mem _ m), e x List.mem_cons_self]; congr
  refine (Game.prob_le (Φ := Φ) (Ψ := Ψ) (T := fun _ => 0) mΦ (fun _ _ => measurable_const) measurable_const (fun x xs h₀ => ?_) (fun h r ys q m => ?_) fun h r ys q => ?_).trans_eq (by rw [lintegral_zero, zero_add])
  · have lg h : logOf (ov xs h₀ h) xs = logOf h₀ xs := logOf_congr fun y m => if_pos m
    by_cases n : New h₀ x xs; swap
    · refine le_of_eq_of_le (b := 0) ?_ zero_le
      rw [New] at n; simp only [Φ, New, lg, n, false_and, if_false, lintegral_zero]
    have nx : x ∉ xs := fun m => n.2 (asked_logOf.2 (n.1.symm ▸ m))
    have lg1 d h : logOf (ov (x :: xs) (Function.update h₀ x d) h) xs = logOf h₀ xs := logOf_congr fun y m => by
      rw [ov, if_pos (List.mem_cons_of_mem _ m), Function.update_of_ne (by rintro rfl; exact nx m)]
    have val d h : ov (x :: xs) (Function.update h₀ x d) h x = d := by simp [ov]
    refine (ov_fresh nx h₀ (mΦ x xs)).trans_le ?_
    rw [New] at n
    simp only [Φ, Ψ, New, taken, lg1, n.1, n.2, val, not_false_eq_true, true_and, lintegral_const, measure_univ, mul_one]
    refine le_of_eq_of_le (Eq.trans ?_ (avg_mem (taken X h₀ x xs) (q := fun d => digOfDigest d ∈ taken X h₀ x xs) fun _ => Iff.rfl)) (ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _)
    · congr 1; funext d; congr
    have := card_seen few (logOf h₀ xs); have := card_places few (bytesOfBits x); have := card_marked xs; have l := length_logOf (h := h₀) xs
    have := Nat.mul_le_mul_left (k + 11) l
    refine (Finset.card_union_le _ _).trans ((add_le_add (Finset.card_union_le _ _) le_rfl).trans ?_)
    nlinarith
  · rw [zero_add]; by_contra no
    have miss x xs (s : x :: xs <:+ ys) (n : New h x xs) : digOfDigest (h x) ∉ taken X h x xs := fun m => no (le_trans (if_pos ⟨n, m⟩).ge (le_tot Φ s))
    exact cover h r ys q m (good_of miss) fun x xs s n m => miss x xs s n (Finset.mem_union_right _ m)
  · have all : ∀ xs : Qs, tot Ψ h xs = (((k + 12) * (xs.length * (xs.length + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 := fun xs => by
      induction xs with
      | nil => simp [tot]
      | cons x xs ih =>
        rw [tot, ih, ← ENNReal.add_div, ← Nat.cast_add, ← mul_add, List.length_cons, show (xs.length + 1) * (xs.length + 1 + 1) = xs.length * (xs.length + 1) + 2 * (xs.length + 1) by ring,
          Nat.add_mul_div_left _ _ two_pos, add_comm (xs.length + 1)]
    have := len h r ys q
    rw [all]; gcongr
variable (told : C → List Commitment)
def asking (l : List BitString) (a : Alg α) : Alg α := l.foldr (fun x rest => .query x fun _ => rest) a
theorem asking_run (a : Alg α) : ∀ l, (asking l a).run h = a.run h
  | [] => rfl
  | _ :: l => asking_run a l
theorem asking_reach {a : Alg α} {r ys} : ∀ {l xs}, Reach h (asking l a) xs r ys → Reach h a (l.reverse ++ xs) r ys
  | [], _, e => e
  | _ :: l, _, e => by simpa using asking_reach (l := l) e
/-- The run of a naming provider, with a mark for each digest that it names. -/
def marking : Naming 256 C α → QueryLog → Alg (α × List (C × QueryLog))
  | .pure a, _ => .done (a, [])
  | .query q k, log => .query q fun r => marking (k r) (log ++ [(q, r)])
  | .sample n k, log => .sample n fun r => marking (k r) log
  | .name c k, log => asking ((told c).map (markOf <| digOfDigest ·)) ((marking k log).bind fun out => .done (out.1, (c, log) :: out.2))
theorem marking_run (P : Naming 256 C α) (log) : (marking told P log).run h = (P.run log).run h := by
  induction P generalizing log with
  | pure => rfl
  | query q k ih => exact ih ..
  | sample n k ih => exact congrArg _ (funext fun _ => ih ..)
  | name c k ih => rw [marking, asking_run, VerifiableInference.run_bind, ih, Naming.run, CommitAndProve.run_bind]; rfl
theorem logOf_marks (xs : Qs) : ∀ l : List Dig, logOf h (l.map markOf ++ xs) = logOf h xs
  | [] => rfl
  | _ :: l => (logOf_mark ..).trans (logOf_marks xs l)
variable {told} {m : ℕ} (few : ∀ c, (told c).length ≤ m)
include few in
theorem marking_reach {r ys} : ∀ {P : Naming 256 C α} {log xs t n}, P.Bound t n → mkLog log.reverse = logOf h xs → Reach h (marking told P log) xs r ys →
    (xs <:+ ys ∧ ys.length ≤ xs.length + t + m * n) ∧ ∀ x ∈ r.2, ∀ d ∈ told x.1, ∃ zs, markOf (digOfDigest d) :: zs <:+ ys ∧ mkLog x.2.reverse = logOf h zs
  | .pure _, _, _, _, _, _, _, ⟨a, b⟩ => by subst a b; exact ⟨⟨List.suffix_rfl, by omega⟩, nofun⟩
  | .query _ _, _, _, 0, _, b, _, _ => by simp [Naming.Bound] at b
  | .query q k, log, xs, t + 1, n, b, e, run => by
    simp only [Naming.Bound] at b
    obtain ⟨⟨u, v⟩, w⟩ := marking_reach (P := k _) (xs := q :: xs) (b _) (by rw [List.reverse_append, logOf, List.map_cons]; simp only [List.reverse_singleton, List.singleton_append, mkLog, e, logOf]) run
    exact ⟨⟨(List.suffix_cons ..).trans u, by rw [List.length_cons] at v; omega⟩, w⟩
  | .sample _ k, _, _, _, _, b, e, ⟨i, run⟩ => by simp only [Naming.Bound] at b; exact marking_reach (P := k i) (b i) e run
  | .name _ _, _, _, _, 0, b, _, _ => by simp [Naming.Bound] at b
  | .name c k, log, xs, t, n + 1, b, e, run => by
    simp only [Naming.Bound] at b
    obtain ⟨o, _, run, rfl, rfl⟩ := reach_bind (asking_reach run)
    have all (l : List Commitment) : logOf h ((l.map (markOf <| digOfDigest ·)).reverse ++ xs) = logOf h xs := by simpa only [List.map_reverse, List.map_map, Function.comp_def] using logOf_marks (h := h) xs (l.map digOfDigest).reverse
    obtain ⟨⟨u, v⟩, w⟩ := marking_reach (P := k) b (e.trans (all _).symm) run
    refine ⟨⟨(List.suffix_append ..).trans u, ?_⟩, List.forall_mem_cons.2 ⟨fun d md => ?_, w⟩⟩
    · have := few c; simp only [List.length_append, List.length_reverse, List.length_map] at v; rw [mul_add]; omega
    · obtain ⟨a, z, p⟩ := List.append_of_mem md
      refine ⟨(a.map (markOf <| digOfDigest ·)).reverse ++ xs, .trans ?_ u, e.trans (all _).symm⟩
      rw [p]; simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]; exact List.suffix_append ..
end Proof
/-- All tree extractors that read their root at one of these places find the same in both logs. -/
def FindAlike (at' : List ℕ) (c : Commitment) (log later : QueryLog) : Prop := ∀ ⦃N S F : Type⦄ (part : Committed N S) (x : Oracle → Option F), part.anchor.2.Regular →
  part.frame.length + 32 * part.publicFiles.length ∈ at' → part.extractor x c log = part.extractor x c later
open Proof
theorem Proof.found {at' : List ℕ} {ys zs c log} (good : Good (fun y => at'.map (Game.digAt y)) (logOf h ys)) (unhit : Unhit h ys) (s : markOf (digOfDigest c) :: zs <:+ ys) (e : mkLog log.reverse = logOf h zs)
    {N S F : Type} (part : Committed N S) (x : Oracle → Option F) (ok : part.anchor.2.Regular) (m : part.frame.length + 32 * part.publicFiles.length ∈ at') :
    part.extractor x c log = (pre (digOfDigest c) (logOf h ys)).bind fun y => x (part.openAt (logOf h ys) (Game.digAt y (part.frame.length + 32 * part.publicFiles.length))) := by
  have s' := suffix_logOf (h := h) ((List.suffix_cons ..).trans s)
  rw [Committed.extractor, preimage_eq_all, e, ofBits_digest, preAt_toNat]
  cases found : pre (digOfDigest c) (logOf h ys) with
  | none =>
    cases found' : pre (digOfDigest c) (logOf h zs) with
    | none => rfl
    | some y => exact absurd found (pre_ne_none (s'.subset (pre_some found')))
  | some y =>
    obtain ⟨t, rfl⟩ := s
    have m' := unhit.found (pre_some found)
    rw [(good.mono s').pre m', Option.bind_some, Option.bind_some, openAt_stable good s' (seen_place m' (extra_mem (List.mem_map_of_mem m))) ok]
    simp only [digestAt_eq, preAt_toNat]
    rfl
/-- **Steady**, for an extractor that reads a few digests of a name with tree extractors. -/
theorem steady {Key Model Safeguards Request D : Type} {A : Argument 256 Key Model Safeguards Request} {E : CommitAndProve.Preprocessing.Extractor A} {N : CommitmentNames A D} {first m : ℕ} (index : A.index.QueryBound first)
    (told : D → List Commitment) (few : ∀ c, (told c).length ≤ m) (at' : List ℕ)
    (model : ∀ key c c' log later, N.model c' = N.model c → (∀ d ∈ told (N.model c), FindAlike at' d log later) → E.model key c log = E.model key c' later)
    (safeguards : ∀ key c c' log later, N.safeguards c' = N.safeguards c → (∀ d ∈ told (N.safeguards c), FindAlike at' d log later) → E.safeguards key c log = E.safeguards key c' later) :
    Steady E N fun t n => ((at'.length + 12 : ℕ) : ℝ≥0∞) / 16 * collisionError (first + t + m * n) := by
  intro t n P bound
  let a : Alg (Option (Bool × A.Keys × List (D × QueryLog) × Unit)) := (RandomizedOracleAlgorithm.ofCommitAndProve A.index).withQueryLog.bind fun
    | (none, _) => .done none
    | (some keys, log) => (marking told (P keys) log).bind fun o => .done (some (true, keys, o.2, o.1))
  have cut h r ys (e : Reach h a [] r ys) : ∃ xs : Qs, xs.length ≤ first ∧ (r = none ∧ ys = xs ∨ ∃ keys, ∃ o : Unit × List (D × QueryLog), r = some (true, keys, o.2, o.1) ∧ (xs <:+ ys ∧ ys.length ≤ xs.length + t + m * n) ∧
      ∀ x ∈ o.2, ∀ d ∈ told x.1, ∃ zs, markOf (digOfDigest d) :: zs <:+ ys ∧ mkLog x.2.reverse = logOf h zs) := by
    obtain ⟨⟨keys, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨e1, e0⟩ := reach_log e1
    refine ⟨xs, by simpa using (e1.bound ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve _ _).2 index)).2, ?_⟩
    obtain _ | keys := keys; · exact .inl e
    obtain ⟨o, _, run, rfl, rfl⟩ := reach_bind e
    exact .inr ⟨keys, o, rfl, marking_reach few (bound keys) (by rw [logOf, e0]; simp) run⟩
  refine le_trans (le_of_eq (lintegral_congr fun h => congrArg (CommitAndProve.prob · _) ?_) : _ ≤ Prob a _) ((marked_le (X := fun y => at'.map (Game.digAt y)) (k := at'.length) (N := first + t + m * n) (fun _ => by simp) (fun h r ys e => ?_) fun h r ys e won good unhit => ?_).trans ?_)
  · rw [Argument.withKeysAndTrace, CommitAndProve.run_bind, VerifiableInference.run_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog]
    refine congrArg _ (funext fun | (none, _) => rfl | (some keys, log) => ?_)
    simp only [VerifiableInference.run_bind, marking_run, CommitAndProve.bind_eq, CommitAndProve.pure_eq, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  · obtain ⟨xs, short, ⟨-, rfl⟩ | ⟨keys, o, -, k⟩⟩ := cut h r ys e; · omega
    have := k.1.2; omega
  · obtain ⟨xs, -, ⟨rfl, -⟩ | ⟨keys, o, rfl, k⟩⟩ := cut h r ys e; · simp at won
    obtain ⟨_, ⟨⟩, -, name, log, later, c, c', u, v, no⟩ := won
    have same : ∀ d ∈ told name, FindAlike at' d log later := fun d md _ _ _ part x ok m => by
      obtain ⟨_, s, e⟩ := k.2 _ u d md; obtain ⟨_, s', e'⟩ := k.2 _ v d md
      rw [found good unhit s e part x ok m, found good unhit s' e' part x ok m]
    obtain ⟨rfl, e, no⟩ | ⟨rfl, e, no⟩ := no; exacts [no (model _ _ _ _ _ e same), no (safeguards _ _ _ _ _ e same)]
  · beta_reduce; clear * -; generalize first + t + m * n = N
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by unfold collisionError; finiteness), collisionError]
    have : ((N * (N + 1) / 2 : ℕ) : ℝ) ≤ (N + 1) * (N + 2) / 2 := Nat.cast_div_le.trans (by push_cast; gcongr <;> linarith)
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast, Nat.cast_mul]
    rw [← mul_div_assoc]; gcongr ?_ / _
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
end KL.Keyed.Staged
