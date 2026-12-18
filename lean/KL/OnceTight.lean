-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceTight.lean: the one game under keys for batch and one-time files, after the honest indexers. They pay one sample for each index. After KL/PathsTight. -/
import KL.PathsTight
import KL.FinalOnce
import KL.OnceWrong
noncomputable section
namespace KL.Final.Once.Proof
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 AnyFiles Counted Credit
open Final.Keyed.Proof (Seat Brought paysIndex tiedGives)
open scoped ENNReal NNRat Classical
section
variable {S : Guarded p128} (formed : S.FormedOnce) (frames : Bool → Bytes)
include formed
theorem evenRows {b} (has : S.hasIndex b) (s : List ℕ → ZMod p128) (i) : (column (S.stack b).onceSizes.2.2 s i).length % 2 = 0 := (congrArg (· % 2) (column_length (formed.1 b has).positive.2.2.2 ..)).trans (by omega)
theorem plainOnce : Only (HashCore.Game.use · ≠ 44) (S.makeOnce frames) Any := by
  have k {α} {x : DeterministicOracleAlgorithm α} {Q} (a : Only Only.Hushed x Q) : Only (HashCore.Game.use · ≠ 44) x Any := a.mono (fun _ => And.right) fun _ _ => trivial
  have one b : Only (HashCore.Game.use · ≠ 44) (S.makeOne frames b) Any := by
    unfold Guarded.makeOne; split; swap; · trivial
    exact (k (Only.tree (evenRows formed ‹_› _))).seq fun _ _ => (Only.sampled ..).seq fun _ _ => (k (Only.named ..)).seq fun _ _ => trivial
  exact (one false).seq fun _ _ => (one true).seq fun _ _ => trivial
theorem paysOnce {h H} {W : Bytes → ℝ≥0∞} {e} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0)
    (one : ∀ b, S.hasIndex b → ∀ r : Bytes, r.length = 32 → Logged h H (Compiler.asks h (sampleOf (frames b) r)) → ((Compiler.asks h (sampleOf (frames b) r)).map W).sum ≤ e)
    (logged : Logged h H (Compiler.asks h (S.makeOnce frames))) : ((Compiler.asks h (S.makeOnce frames)).map W).sum ≤ e + e := by
  have each b (logged : Logged h H (Compiler.asks h (S.makeOne frames b))) : ((Compiler.asks h (S.makeOne frames b)).map W).sum ≤ e := by
    unfold Guarded.makeOne at logged ⊢; split at logged <;> rename_i has; swap; · rw [if_neg has]; exact zero_le
    simp only [if_pos has, System.indexerOnce, asks_bind, asks_pure, List.append_nil, logged_append, List.map_append, List.sum_append] at logged ⊢
    rw [quiet _ ((Only.tree (evenRows formed has _)).asked h), quiet _ ((Only.named ..).asked h), zero_add, add_zero]
    exact one b has _ (TreeShape.length_root ..) logged.2.1
  simp only [Guarded.makeOnce, asks_bind, asks_pure, List.append_nil, logged_append, List.map_append, List.sum_append] at logged ⊢
  exact add_le_add (each _ logged.1) (each _ logged.2)
end
theorem added {q : ℕ} : q * up (1 / 2 ^ 128) + (96 * up (1 / 2 ^ 140) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError +
    collisionErrorAt (10 + 1) (2 ^ 54 + q + (asked + 35 + 2 ^ 32 * 34)) + 1 / 2 ^ 250 ≤ indexedError q := by
  have le : (96 / 2 ^ 140 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) : ℚ≥0) ≤ 47 / 2 ^ 125 := by rw [← NNRat.cast_le (K := ℚ)]; norm_num
  rw [indexedError, add_right_comm _ setupError, add_right_comm _ setupError]
  gcongr ?_ + ?_ + ?_ + _ + _
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono le).trans_eq (by simp [up, div_eq_mul_inv]))
  · have : 2 ^ 54 + q + (asked + 35 + 2 ^ 32 * 34) ≤ q + 2 ^ 55 := by unfold asked; omega
    revert this; generalize 2 ^ 54 + q + _ = a, q + 2 ^ 55 = b; intro _
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_num
theorem perhaps_of {N A B : Type} [DecidableEq N] {h P K K' pieces c file} {part : Committed N A} {part' : Committed N B} {take : Check Unit} [Decidable P]
    (taken : Check.at h take = (Check.at h (Option.elim K (pure ()) Key.check)).bind fun _ => if P then some () else none) (yes : Check.at h take = some ())
    (same : ∀ c file, P → let s := (drawString pieces).evaluate h; Check.at h (Paths.firstWith part (rootOf K).toList s c file) = Check.at h (Option.elim K' (part'.first s c file none) (Paths.Once.first · part' s c file)))
    (passes : Check.at h (Paths.Once.perhaps K' part' pieces c file) = some ()) : Check.at h (perhapsBy K part pieces c file) = some () := by
  cases file; · rfl
  obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 (taken.symm.trans yes)
  split at b <;> cases b
  simp only [Paths.Once.perhaps, Paths.Once.lone, perhapsBy, loneBy, Option.elim_some, Check.at_bind, Check.at_liftM, Option.bind_some, a] at passes ⊢
  rwa [same _ _ ‹_›]
/-- **The one game** at setups that are fixed ahead, after indexers that make up to 32 indexes of batches and the one-time indexes of up to 32 setups. -/
theorem after {J P : Type} {f : J → Setup} (kin : Kin f) {made : List (Seat f)} (few : made.length ≤ 32) {once : List J} (few' : once.length ≤ 32) {pre : DeterministicOracleAlgorithm P} (short : FewAlg pre (2 ^ 54) Any)
    (runs : ∀ h, Compiler.asks h pre = (made.flatMap fun m => Compiler.asks h ((f m.1).sealing.make m.2)) ++ once.flatMap fun j => Compiler.asks h (f j).outer.make) :
    After pre (fun h c log (x : Σ j, _ ⊕ _ × _ × (f j).KeyedProof × _) => let s := f x.1
      s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart s.extractor s.safeguardExtractor (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log x.2) indexedError := by
  have c (m : Seat f) := Final.Proof.checked (f m.1).accepted
  obtain ⟨wide, front, fronts, e, R⟩ := roster kin fun j => (Final.Proof.checked (f j).accepted).1.count.1
  obtain ⟨_, K⟩ := kin.seats
  let some' (j : J) : Seat f := ⟨j, (Final.Proof.facts (f j)).2.1.some⟩
  refine (R.after Final.Proof.rare (fields := 1) (extra := 96 * up (1 / 2 ^ 140)) (fun _ => le_rfl) (fun q _ _ _ => (brief kin q).few ..) (fun q c a b => ?_)
    (fun _ => ⟨fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩, fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩⟩)
    (tiedGives (S := fun q : (Seat f × Guarded.Seals) × Tag × Bytes => (Guarded.taggedBy (fun m : Seat f => (f m.1).kernel) q.1).tagged front) (m := fun q => (q.1.1.2, q.2.1)) (wide := (wide ·.1.1))
      fun q => ((c q.1.1).1.onceTagged _).pointed (kin.formed _).free (kin.formed _).none) short fun h H good bad logged => ?_).via
    (fun x => x.2.map (fun y => (((some' x.1, fun b => ((y.1 b).tag, (y.1 b).sealed)), someTag, []), y.2)) fun y => (seat f ⟨x.1, y.2.2.1⟩, y.1, y.2.1, y.2.2.1.2.2, y.2.2.2)) ?_ fun _ => added
  · have one {A} {k} {part : Committed ℕ A} {x c file n} (u : ∀ file, Few (loneBy k part x c file) n Any) : Few (perhapsBy k part x c file) n Any := by
      cases file; exacts [Counted.done trivial, Counted.step (u _) (fun _ _ => Counted.done trivial) le_rfl]
    exact Counted.step (one fun _ => ((brief kin q).lone ..).1) (fun _ _ => Counted.step (one fun _ => ((brief kin q).lone ..).2) (fun _ _ => Counted.done trivial) (by omega)) (by omega)
  · rw [runs, logged_append] at logged; rw [runs, List.map_append, List.sum_append, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine (add_le_add (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun m mm => paysIndex (kin.formed _) _ (fun _ => Family.weight_silent _ _ H)
        (fun r l => R.sample_costs good bad (s := none) (i := ((m, fun _ => (someTag, [])), someTag, [])) rfl l) fun y hy => logged.1 y (List.mem_flatMap.2 ⟨m, mm, hy⟩)))
      (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun j mm => paysOnce (K.formed (some' j)) _ (fun _ => Family.weight_silent _ _ H)
        (fun b has r l => R.sample_costs good bad (s := some b) (i := ((some' j, fun _ => (someTag, [])), someTag, [])) (congrArg (Option.map _) (if_pos has)) l) fun y hy => logged.2 y (List.mem_flatMap.2 ⟨j, mm, hy⟩)))).trans ?_
    rw [List.length_map, List.length_map, nsmul_eq_mul, nsmul_eq_mul, show (96 : ℝ≥0∞) * up (1 / 2 ^ 140) = 32 * up (1 / 2 ^ 140) + 32 * (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) by ring]
    gcongr; exacts [mod_cast few, mod_cast few']
  rintro h cs log ⟨j, ⟨seals, a, b⟩ | ⟨p, o, π, y⟩⟩ ⟨yes, no⟩ <;> obtain rfl := e j
  · obtain ⟨t, t'⟩ := (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans yes.1)).choose_spec
    obtain ⟨_, u, -, v⟩ := Guarded.model_at (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' j) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    obtain ⟨_, u', -, v'⟩ := Guarded.guard_at (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' j) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    exact ⟨[], (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, perhaps_of u t v yes.2.1, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, perhaps_of u' t' v' yes.2.2, rfl⟩)⟩), no⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨l, (Check.at_bind ..).trans (.trans ?_ ((Check.at_bind ..).symm.trans pass)), yes, fun ⟨w, a, g, b, valid, right⟩ => no ⟨w, a, g, b, (Final.Proof.relation_iff _ w π.1.1 p o).1 valid, fun v m => (Final.Proof.right_iff ..).1 (right v m)⟩⟩
  obtain ⟨c₁, c₂⟩ := cs; cases yes
  exact congrArg (Option.bind · _) (batch_at kin h _ ⟨j, π⟩)
theorem afterOne (s : Setup) (formed : s.FormedOnce) {made : List s.Places} (few : made.length ≤ 32) {P} {pre : DeterministicOracleAlgorithm P} (short : FewAlg pre (2 ^ 54) Any)
    (runs : ∀ h, Compiler.asks h pre = (made.flatMap fun m => Compiler.asks h (s.sealing.make m)) ++ Compiler.asks h s.outer.make) :
    After pre (s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart s.extractor s.safeguardExtractor (fun _ => s.ValidOutput) fun _ => s.IsVerdict) indexedError :=
  (after (alone formed) (made := made.map (⟨(), ·⟩)) (by simpa) (once := [()]) (by simp) short fun h => by rw [runs, List.flatMap_map, List.flatMap_singleton]).via (⟨(), ·⟩) (fun _ _ _ _ => id) fun _ => le_rfl
theorem afterRooms {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) {made : List rooms.Room} (few : made.length ≤ 32) (places : ∀ i, (rooms.setup i).Places) {P} {pre : DeterministicOracleAlgorithm P} (short : FewAlg pre (2 ^ 54) Any)
    (runs : ∀ h, Compiler.asks h pre = (made.flatMap fun i => Compiler.asks h ((rooms.setup i).sealing.make (places i))) ++ Compiler.asks h rooms.outer.make) : let first := rooms.setup 0
    After pre (rooms.outer.Wrong (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart rooms.extractor rooms.safeguardExtractor (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1)) fun m w s => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) indexedError := by
  refine (after (Rooms.Once.Proof.kin rooms formed) (made := made.map fun i => ⟨i, places i⟩) (by simpa) (once := [0]) (by simp) short fun h => by rw [runs, List.flatMap_map, List.flatMap_singleton]; rfl).via
    (Sum.elim (fun x => ⟨0, .inl x⟩) fun x => ⟨x.2.2.1.1.1.1, .inr (x.1, x.2.1, ((x.2.2.1.1.1.2, x.2.2.1.1.2), x.2.2.1.2), x.2.2.2)⟩) ?_ fun _ => le_rfl
  rintro h c log (⟨z, a, b⟩ | ⟨p, o, π, y⟩) ⟨yes, no⟩
  · exact ⟨yes, fun k => no ⟨fun x => Option.isSome_map.symm.trans ((Rooms.Proof.finds rooms 0 c.1 log).1 ▸ k.1 x), fun x => Option.isSome_map.symm.trans ((Rooms.Proof.finds rooms 0 c.2 log).2 ▸ k.2 x)⟩⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨yes, l, (congrArg (Check.at h <| · >>= _) (Rooms.Once.Proof.batch_eq rooms formed c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms _ c.1 log).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms _ c.2 log).2.symm.trans b)
  exact ⟨w, a', g, b', k⟩
end KL.Final.Once.Proof
