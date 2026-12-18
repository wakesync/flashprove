-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsSetups.lean: the game over runs, at setups that are fixed ahead. Each run pays one sample for each index that it makes. After KL/OnceTight. -/
import KL.ArchRunsGame
import KL.ArchKeyFiles
noncomputable section
namespace KL.Arch
open KL.Final FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open Final.Keyed.Proof (Seat paysIndex tiedGives)
open scoped ENNReal NNRat Classical
/-- For runs that make up to so many indexes, with so many queries. -/
def errorBy (indexes asks queries namings runs : ℕ) : ℝ≥0∞ :=
  queries / 2 ^ 128 + 47 / 2 ^ 125 + (indexes * runs - 96 : ℕ) / 2 ^ 140 + 2 * collisionError (queries + namings + asks * runs + 2 ^ 50) + 1 / 2 ^ 250 + setupError
namespace Proof
theorem errorBy_eq : errorBy 3 (2 ^ 49) = runsError := funext₃ fun _ _ r => by
  rw [errorBy, runsError, show 3 * r - 96 = 3 * (r - 32) by omega, Nat.cast_mul, Nat.cast_ofNat]
theorem collides {k a b : ℕ} (few : k ≤ 32) (le : a ≤ b) : ((k * (a * (a + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ 2 * collisionError b := by
  rw [← collision_eq, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  have : k * (a * (a + 1) / 2) ≤ 2 * ((5 + 11) * ((b + 1) * (b + 1 + 1) / 2)) := by rw [← mul_assoc]; gcongr <;> omega
  exact_mod_cast this
theorem added {a w t n r : ℕ} : let N := t + n + w * r + 2 + (Final.Once.Proof.asked + 35 + 2 ^ 32 * 34)
    t * up (1 / 2 ^ 128) + (r * (a * up (1 / 2 ^ 140)) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError + (((10 + 1 + 12) * (N * (N + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 + 1 / 2 ^ 250 ≤ errorBy a w t n r := by
  intro N
  have le : (96 / 2 ^ 140 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) : ℚ≥0) ≤ 47 / 2 ^ 125 := by rw [← NNRat.cast_le (K := ℚ)]; norm_num
  have le' : 96 / 2 ^ 140 + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)) ≤ (47 / 2 ^ 125 : ℝ≥0∞) := le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono le).trans_eq (by simp [up, div_eq_mul_inv]))
  have one : (r * (a * up (1 / 2 ^ 140)) : ℝ≥0∞) ≤ (a * r - 96 : ℕ) / 2 ^ 140 + 96 / 2 ^ 140 := by
    rw [← ENNReal.add_div, show up (1 / 2 ^ 140) = 1 / 2 ^ 140 by simp [up], ← mul_assoc, ← mul_div_assoc, mul_one]
    refine ENNReal.div_le_div_right ?_ _
    have : r * a ≤ a * r - 96 + 96 := by rw [mul_comm]; omega
    exact_mod_cast this
  have two := collides (k := 10 + 1 + 12) (a := N) (b := t + n + w * r + 2 ^ 50) (by omega) (by unfold N Final.Once.Proof.asked; omega)
  rw [errorBy, add_right_comm _ setupError, add_right_comm _ setupError, add_assoc (_ / 2 ^ 128) (47 / 2 ^ 125), add_comm (47 / 2 ^ 125)]
  gcongr ?_ + ?_ + ?_ + _ + _
  · simp [up, div_eq_mul_inv]
  · exact (add_le_add one le_rfl).trans (by rw [add_assoc]; exact add_le_add le_rfl le')
end Proof
variable {J I : Type} {P : I → Type} {f : J → Setup} {pre : ∀ i, DeterministicOracleAlgorithm (P i)}
open Final.Once.Proof in
/-- One-time files alone, or all files of a request, under any seals that pass. Each run makes some indexes of batches, and the one-time indexes of some setups. -/
theorem acrossBy (kin : Kin f) (made : I → List (Seat f)) (once : I → List J) {a w} (count : ∀ i, (made i).length + 2 * (once i).length ≤ a) (short : ∀ i, FewAlg (pre i) w Any) (plain : ∀ i, (pre i).underRule endRule = pre i)
    (runs : ∀ i h, Compiler.asks h (pre i) = ((made i).flatMap fun m => Compiler.asks h ((f m.1).sealing.make m.2)) ++ (once i).flatMap fun j => Compiler.asks h (f j).outer.make) :
    Across pre (fun h c named log (x : Σ j, _ ⊕ _ × _ × (f j).KeyedProof × _) => let s := f x.1
      s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart (steadyBy s.extractor named) (steadyBy s.safeguardExtractor named) (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log x.2) (errorBy a w) := by
  have c (m : Seat f) := Final.Proof.checked (f m.1).accepted
  obtain ⟨wide, front, fronts, e, R⟩ := roster kin fun j => (Final.Proof.checked (f j).accepted).1.count.1
  obtain ⟨_, K⟩ := kin.seats
  let some' (j : J) : Seat f := ⟨j, (Final.Proof.facts (f j)).2.1.some⟩
  refine (R.across Final.Proof.rare (fields := 1) (e := a * up (1 / 2 ^ 140)) (fun _ => le_rfl) (fun q _ _ _ => (brief kin q).few ..) (fun q c a b => ?_)
    (fun _ => ⟨fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩, fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩⟩)
    (tiedGives (S := fun q : (Seat f × Guarded.Seals) × Tag × Bytes => (Guarded.taggedBy (fun m : Seat f => (f m.1).kernel) q.1).tagged front) (m := fun q => (q.1.1.2, q.2.1)) (wide := (wide ·.1.1))
      fun q => ((c q.1.1).1.onceTagged _).pointed (kin.formed _).free (kin.formed _).none) plain short fun i h H good bad logged => ?_).via
    (fun x => x.2.map (fun y => (((some' x.1, fun b => ((y.1 b).tag, (y.1 b).sealed)), someTag, []), y.2)) fun y => (seat f ⟨x.1, y.2.2.1⟩, y.1, y.2.1, y.2.2.1.2.2, y.2.2.2)) ?_ fun _ _ _ => Proof.added
  · have one {A} {k} {part : Committed ℕ A} {x c file n} (u : ∀ file, Few (loneBy k part x c file) n Any) : Few (perhapsBy k part x c file) n Any := by
      cases file; exacts [Counted.done trivial, Counted.step (u _) (fun _ _ => Counted.done trivial) le_rfl]
    exact Counted.step (one fun _ => ((brief kin q).lone ..).1) (fun _ _ => Counted.step (one fun _ => ((brief kin q).lone ..).2) (fun _ _ => Counted.done trivial) (by omega)) (by omega)
  · rw [runs, logged_append] at logged; rw [runs, List.map_append, List.sum_append, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine (add_le_add (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun m mm => paysIndex (kin.formed _) _ (fun _ => Family.weight_silent _ _ H)
        (fun r l => R.sample_costs good bad (s := none) (i := ((m, fun _ => (someTag, [])), someTag, [])) rfl l) fun y hy => logged.1 y (List.mem_flatMap.2 ⟨m, mm, hy⟩)))
      (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun j mm => paysOnce (K.formed (some' j)) _ (fun _ => Family.weight_silent _ _ H)
        (fun b has r l => R.sample_costs good bad (s := some b) (i := ((some' j, fun _ => (someTag, [])), someTag, [])) (congrArg (Option.map _) (if_pos has)) l) fun y hy => logged.2 y (List.mem_flatMap.2 ⟨j, mm, hy⟩)))).trans ?_
    rw [List.length_map, List.length_map, nsmul_eq_mul, nsmul_eq_mul, ← two_mul, ← mul_assoc, ← add_mul]
    gcongr; have := count i; rw [mul_comm] at this; exact_mod_cast this
  rintro h cs named log ⟨j, ⟨seals, a, b⟩ | ⟨p, o, π, y⟩⟩ ⟨yes, no⟩ <;> obtain rfl := e j
  · obtain ⟨t, t'⟩ := (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans yes.1)).choose_spec
    obtain ⟨_, u, -, v⟩ := Guarded.model_at (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' j) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    obtain ⟨_, u', -, v'⟩ := Guarded.guard_at (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' j) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    exact ⟨[], (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, perhaps_of u t v yes.2.1, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, perhaps_of u' t' v' yes.2.2, rfl⟩)⟩), no⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨l, (Check.at_bind ..).trans (.trans ?_ ((Check.at_bind ..).symm.trans pass)), yes, fun ⟨w, a, g, b, valid, right⟩ => no ⟨w, a, g, b, (Final.Proof.relation_iff _ w π.1.1 p o).1 valid, fun v m => (Final.Proof.right_iff ..).1 (right v m)⟩⟩
  obtain ⟨c₁, c₂⟩ := cs; cases yes
  exact congrArg (Option.bind · _) (batch_at kin h _ ⟨j, π⟩)
/-- Openings. No form is asked of the setups. -/
theorem opensAcrossBy {a w} (short : ∀ i, FewAlg (pre i) w Any) (plain : ∀ i, (pre i).underRule endRule = pre i) :
    Across pre (fun h c named log (x : Σ j, ((f j).Weights × (f j).protocols.model.Randomness) ⊕ ((f j).Safeguard × (f j).safeguardPart.Randomness)) => let s := f x.1
    x.2.elim (fun y => (s.protocols.model.commit s.protocols.randomString y.1 y.2).evaluate h = c.1 ∧ steadyBy s.extractor named c.1 log ≠ some y.1)
      fun y => (s.safeguardPart.commit s.protocols.randomString y.1 y.2).evaluate h = c.2 ∧ steadyBy s.safeguardExtractor named c.2 log ≠ some y.1) (errorBy a w) := by
  have opens {N A} {scheme : Iop.Scheme N A} {one : Iop.SchemeLayout N} (decodes : scheme.Decodes) (regular : (scheme.word.2.tree one.word).Regular) : (scheme.dress one).salted.Opens scheme.extract :=
    ⟨regular, fun string secret randomness => ⟨(decodes string secret randomness.1).1, fun point p => ⟨((decodes string secret randomness.1).2 point p).1, (Iop.Proof.extract_sampled _ p _ _).trans ((decodes string secret randomness.1).2 point p).2⟩⟩⟩
  let S : J × Bool → Type := fun | (j, false) => (f j).Weights | (j, true) => (f j).Safeguard
  let part : ∀ l, Committed ℕ (S l) := fun | (j, false) => (f j).protocols.model | (j, true) => (f j).safeguardPart
  let extract : ∀ l, Oracle → Option (S l) := fun | (j, false) => (f j).kernel.model.scheme.extract | (j, true) => (f j).kernel.indexScheme.extract
  have yes j := (Final.Proof.checked (f j).accepted).1.passes
  refine (AnyFiles.opensAcross (part := part) (pieces := fun l => (f l.1).protocols.randomString) (extract := extract) (·.2) (v := 2 ^ 48) ?_ (by rintro ⟨_, _ | _⟩ <;> rfl) ?_ plain fun i => (short i).queryBound).via
    (fun x => x.2.elim (⟨(x.1, false), ·⟩) (⟨(x.1, true), ·⟩)) (by rintro _ _ _ _ ⟨_, _ | _⟩ k <;> exact k) fun t n r => ?_
  · rintro ⟨j, _ | _⟩; exacts [opens (one := (f j).kernel.spun.model) ((f j).kernel.model.decodes (Guarded.sides (yes j)).1) trivial, opens (one := (f j).kernel.spun.safeguard) (Guarded.index_decodes (yes j)) trivial]
  · rintro ⟨j, g⟩
    obtain ⟨-, calls, -⟩ := Final.Proof.checked (f j).accepted; let T := (f j).kernel
    have a : 41 * T.code.n + 46 ≤ T.queries := le_max_right _ _; have b : 41 * T.guard.code.n + 46 ≤ T.guard.queries := le_max_right _ _; have n := T.index.length_pieces
    replace calls : T.queries + T.guard.queries + 2 * T.index.counts.sum ≤ 2 ^ 48 := calls
    cases g
    · exact fun _ _ => FewAlg.queryBound (few_le (few_commit _ (small_salted (T.model.sizes (Guarded.sides (yes j)).1).1) rfl (Nat.zero_le _) ..) (show 41 * T.code.n + 46 + T.index.pieces.length ≤ 2 ^ 48 by omega))
    · exact fun _ _ => FewAlg.queryBound (few_le (few_commit _ (small_salted (T.safe.sizes (Guarded.sides (yes j)).2).1) rfl (Nat.zero_le _) ..) (show 41 * T.guard.code.n + 46 + T.index.pieces.length ≤ 2 ^ 48 by omega))
  exact le_add_right (add_le_add_left (le_add_left (Proof.collides (by omega) (by omega))) _)
section
variable (kin : Final.Once.Proof.Kin f) (seat : I → Seat f) (short : ∀ i, FewAlg (pre i) (2 ^ 49) Any) (plain : ∀ i, (pre i).underRule endRule = pre i)
  (asks : ∀ i h, Compiler.asks h (pre i) = Compiler.asks h ((f (seat i).1).sealing.make (seat i).2) ++ Compiler.asks h (f (seat i).1).outer.make)
include kin short plain asks in
/-- One-time files alone, or all files of a request, under any seals that pass. -/
theorem across : Across pre (fun h c named log (x : Σ j, _ ⊕ _ × _ × (f j).KeyedProof × _) => let s := f x.1
    s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart (steadyBy s.extractor named) (steadyBy s.safeguardExtractor named) (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log x.2) runsError :=
  Proof.errorBy_eq ▸ acrossBy kin ([seat ·]) (fun i => [(seat i).1]) (fun _ => le_rfl) short plain fun i h => by rw [asks, List.flatMap_singleton, List.flatMap_singleton]
include short plain in
/-- Openings. -/
theorem opensAcross : Across pre (fun h c named log (x : Σ j, ((f j).Weights × (f j).protocols.model.Randomness) ⊕ ((f j).Safeguard × (f j).safeguardPart.Randomness)) => let s := f x.1
    x.2.elim (fun y => (s.protocols.model.commit s.protocols.randomString y.1 y.2).evaluate h = c.1 ∧ steadyBy s.extractor named c.1 log ≠ some y.1)
      fun y => (s.safeguardPart.commit s.protocols.randomString y.1 y.2).evaluate h = c.2 ∧ steadyBy s.safeguardExtractor named c.2 log ≠ some y.1) runsError :=
  Proof.errorBy_eq ▸ opensAcrossBy short plain
end
end KL.Arch
