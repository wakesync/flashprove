-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterStep.lean: KL/KitsStep under a table of given answers: salts and roots miss the table. -/
import KL.AfterAhead
import KL.AfterSpine
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
open Star.At (Seldom Thread strand thread_rare spine_facts each_anew list_anew salt_anew)
open Function (update update_self update_of_ne)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => Star.At.Chance
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) {limits : Limits K.face.Mode} (run : Run K.face limits)
variable {α β : Type} {h : Hash} {ok : BitString → Prop} {labels : Set String}
variable (once : ℕ) (x : K.Secrets) (u : Fin K.k → List Bytes → Tail) (L : Key K.k → Digest) (L' : Key (K.n * 2) → Digest)
variable {φ once} {bounds sizes moves asks T} (good : K.Good bounds sizes moves once asks) (tame : Tame φ T)
local notation "𝐐" => total K once T (VerifiableInference.Limits.batches limits) (VerifiableInference.Limits.queries limits)
def Spiced (s : Bytes) (y : BitString) : Prop := s.length = 32 ∧ ∃ u v : Bytes, v.length = 6 ∧ y = bitsOfBytes (tagged 1 (u ++ s ++ v))
theorem spiced {s y} : Spiced s y → table y ≠ none → s ∈ seen Spiced := mem_seen fun _ _ _ ⟨l, _, _, p, e⟩ ⟨l', _, _, p', e'⟩ =>
  (List.append_inj' (List.append_inj' (hashInput_inj (by norm_num) (by norm_num) (e.symm.trans e')).2 (p.trans p'.symm)).1 (l.trans l'.symm)).2
theorem seal_spiced {s y} (l : List.length s = 32) : Spiced s (bitsOfBytes (sealInput s y)) := ⟨l, _, _, by simp [littleEndian], congrArg (bitsOfBytes <| tagged 1 ·) (List.append_assoc ..)⟩
theorem upto {Ω} {μ : PMF Ω} {E F c} (k : eventProbability μ F ≤ c) (sub : ∀ a ∈ μ.support, a ∈ E → a ∈ F) : eventProbability μ E ≤ c := (event_mono _ sub).trans k
theorem among {Ω k} {μ : PMF Ω} {v : Ω → Fin k → Bytes} (small : ∀ j s, eventProbability μ {ω | v ω j = s} ≤ 1 / 2 ^ 256) : eventProbability μ {ω | ∃ j, v ω j ∈ seen Spiced} ≤ (k * size : ℕ) * (1 / 2 ^ 256) :=
  upto ((union_le μ (List.finRange k ×ˢ seen Spiced) (fun z => {ω | v ω z.1 = z.2}) fun _ _ => small ..).trans_eq (by simp [List.length_product, seen])) fun ω _ ⟨j, m⟩ => ⟨(j, v ω j), List.mem_product.2 ⟨List.mem_finRange j, m⟩, rfl⟩
/-- A digest behind given bytes at the start of a transcript. -/
def Behind (label : String) (n : ℕ) (d : Digest) (y : BitString) : Prop := ∃ a rest : Bytes, a.length = n ∧ y = chainInput zeros label (a ++ digestBytes d ++ rest)
theorem behind {label n d y} (fit : Ride.Fit label) : Behind label n d y → table y ≠ none → d ∈ seen (Behind label n) := mem_seen fun _ _ _ ⟨_, _, l, e⟩ ⟨_, _, l', e'⟩ =>
  CodeToy.digestBytes_injective (List.append_inj (List.append_inj (chainInput_inj length_zeros length_zeros fit fit (e.symm.trans e')).2.2 (by simp [l, l', length_digestBytes])).1 (l.trans l'.symm)).2
include good
theorem salts_new : (∀ ω ∈ (K.draws.run h).support, ∀ j, (ω.2.1 j 0).length = 32 ∧ (ω.2.2 j).length = 32) ∧ eventProbability (K.draws.run h) {ω | ∃ j, ω.2.1 j 0 ∈ seen Spiced} ≤ (K.k * size : ℕ) * (1 / 2 ^ 256) ∧
    eventProbability (K.draws.run h) {ω | ∃ j, ω.2.2 j ∈ seen Spiced} ≤ (K.k * size : ℕ) * (1 / 2 ^ 256) := by
  have some j : 0 < (K.first j).anchor.2.leaves := ((good.life _).long _ (K.blank _) (Classical.arbitrary _) (K.life _).any.1.1 [] ⟨default, default, default⟩).1.2.1
  refine ⟨fun ω m j => ?_, among fun j s => ?_, among fun j s => ?_⟩
  · obtain ⟨_, -, m'⟩ := mem_bind m; obtain ⟨a, u, v⟩ := mem_bind m'; obtain ⟨b, w, rfl⟩ := mem_map_run v
    exact ⟨ghost_length (always_of_quiet h (Twin2.drawList_quiet ..) (mem_each u j)) 0 (some j), length_of_drawBytes (mem_each w j)⟩
  all_goals simp only [draws, Ride.run_bind, RandomizedOracleAlgorithm.run]; refine bind_le_on fun r _ => ?_
  · rw [PMF.bind_comm]
    refine bind_le_on fun b _ => (event_map' ..).trans_le (one_of j fun o => ?_)
    rw [run_quiet h (fun _ _ => false) _ (Twin2.drawList_quiet ..)]
    exact HashCore.Hide.Twin2.drawList_fresh (some j) fun _ _ _ _ _ v v' => by simp_all
  exact bind_le_on fun a _ => (event_map' ..).trans_le (one_of j fun o => salt_fresh fun _ v _ v' _ _ => by simp_all)
theorem draws_anew : let anew (set : _ → Bytes → _) := lawOf K.draws = (lawOf K.draws).bind fun ω => (lawOf (drawBytes 32)).map (set ω)
    (∀ e c, anew fun ω s => (update ω.1 e ((ω.1 e).1, update (ω.1 e).2 (bif c then 5 else 1, 1, 0) s), ω.2)) ∧ ∀ j, (anew fun ω s => (ω.1, update ω.2.1 j (update (ω.2.1 j) 0 s), ω.2.2)) ∧ anew fun ω s => (ω.1, ω.2.1, update ω.2.2 j s) := by
  simp only [draws, lawOf, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine ⟨fun e c => ?_, fun j => ⟨congrArg _ (funext fun r => ?_), congrArg _ (funext fun r => congrArg _ (funext fun a => ?_))⟩⟩
  · have two := (good.life e).within.two
    conv_lhs => rw [each_anew (f := fun e => (K.life e).honest.sample) e (salt_anew _ (i := (bif c then 5 else 1, 1, 0)) (mem_indices (by cases c <;> decide) two.1 (by omega))), PMF.bind_bind]
    exact congrArg _ (funext fun r => (PMF.bind_map ..).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun a => PMF.bind_comm ..))))
  · conv_lhs => rw [each_anew (f := fun j => drawList (K.first j).anchor.2.leaves 32) j (list_anew ((good.life _).long _ (K.blank _) (Classical.arbitrary _) (K.life _).any.1.1 [] ⟨default, default, default⟩).1.2.1), PMF.bind_bind]
    exact congrArg _ (funext fun a => (PMF.bind_map ..).trans (PMF.bind_comm ..))
  · conv_lhs => rw [each_anew (f := fun _ => drawBytes 32) j (set := fun _ b => b) ((PMF.bind_const ..).symm.trans (congrArg _ (funext fun _ => (PMF.map_id _).symm))), PMF.bind_bind]
    exact congrArg _ (funext fun a => PMF.bind_map ..)
theorem anchor_salted (j) : Salted (0, (K.first j).anchor.2, fun p => ([], wordOf K.blank (fun _ _ => Classical.arbitrary _) (fun _ => []) j p)) := ((good.life _).long _ _ _ (K.life _).any.1.1 _ ⟨default, default, default⟩).1
theorem few_string (e) : Counted.Few (drawString (K.life e).pieces) once Any := few_le (few_strings _) (good.life e).plain.2.1
theorem few_build (S a j) : Counted.Few (build x u S a j) once Any := ((plain good (K.maker j)).2.2.2 _ (.head _)).2.2 _
/-- The root of a master misses a list that doesn't read its first salt. -/
theorem root_new (j) (Z : _ → DA (List Digest)) (few : ∀ ω, Counted.Few (Z ω) (3 * once) (·.length ≤ size + 1)) (blind : ∀ ω s, Z (ω.1, update ω.2.1 j (update (ω.2.1 j) 0 s), ω.2.2) = Z ω) :
    Seldom (lawOf K.draws) (fun h => {ω | ((build x u (K.strings h) ω.2.1 j).evaluate h).root ∈ ((Z ω).evaluate h).map digestBytes}) (strand once size * (1 / 2 ^ 256)) := by
  have long := anchor_salted good j
  refine thread_rare (draws_quiet good) ((draws_anew good).2 j).1 (fun ω => do let s ← drawString (K.life (K.maker j).1).pieces; pure (← Star.At.spine (K.first j).anchor.2 (wordOf x u (fun _ => s) j) (ω.2.1 j), ← Z ω))
    (fun ω => step (few_string good _) (fun _ _ => step (spine_facts (h := fun _ => default) long ..).1 (fun _ a => step (few ω) (fun _ b => done ⟨a.mono, b⟩) (by omega)) (by omega)) (by omega)) fun h ω _ s _ m => ?_
  simp only [Set.mem_ofPred_eq, blind, build, update_self, evaluate_bind, evaluate_pure] at m ⊢
  erw [(spine_facts long ..).2] at m
  exact (List.mem_map_of_injective CodeToy.digestBytes_injective).1 m
theorem points_new : Pr (grown x u) {w | ∃ j, table (sampling w.2.2 j).first ≠ none} ≤ (K.k * strand once size : ℕ) * (1 / 2 ^ 256) := by
  refine ((Seldom.some fun j => root_new x u good j (fun _ => pure (seen (Behind (K.first j).sampleLabel 0))) (fun _ => done (by simp [seen])) fun _ _ => rfl).chance fun h => ?_).trans_eq (by simp [mul_assoc])
  rw [grown_run, event_map', run_quiet h (fun _ _ => false) _ (draws_quiet good)]
  refine event_mono _ fun ω m ⟨j, t⟩ => ⟨j, ?_⟩
  have e := Star.At.root_digest (h := h) (anchor_salted good j) (wordOf x u (K.strings h) j) (ω.2.1 j)
  exact List.mem_map.2 ⟨_, behind (good.labels _ _ _ false (K.life (K.maker j).1).bare.first).1.2.1 ⟨[], (K.first j).sampleFrame, rfl, by rw [e]; rfl⟩ t, e⟩
theorem proofs_new : Pr ((grown x u).bind fun w => (closed x u (points L) w).bind fun a => .done (w, a))
    {w | ∃ v, table (proving x u w.1.2.1 w.1.2.2 w.1.1.2 (points L) w.1.1.1 w.2.1 w.2.2 (spot v)).first ≠ none} ≤ (K.n * 2 * strand once size : ℕ) * (1 / 2 ^ 256) := by
  let Z v := seen (Behind (K.at' (spot v)).label ((K.at' (spot v)).configuration.length + 2))
  have one v : Seldom (lawOf K.draws) (fun h => {ω | h (sealing x u (K.strings h) (fun j => (build x u (K.strings h) ω.2.1 j).evaluate h) ω.2.2 (points L) (K.of (spot v).1 (spot v).2)) ∈ Z v}) (strand once size * (1 / 2 ^ 256)) := by
    generalize K.of .. = j
    refine thread_rare (draws_quiet good) ((draws_anew good).2 j).2 (fun ω => do
        let s ← drawString (K.life (K.maker j).1).pieces; let tree ← build x u (fun _ => s) ω.2.1 j; pure ((fun b => bitsOfBytes (sealInput b (content x u (fun _ => s) (fun _ => tree) (points L) j)), []), Z v))
      (fun ω => step (few_string good _) (fun _ _ => step (few_build x u good ..) (fun _ a => done ⟨⟨fun _ _ a b e => seal_inj e (a.trans b.symm), nofun, Nat.zero_le _⟩, by simp [Z, seen]⟩) (by omega)) (by omega)) fun h ω _ s _ m => ?_
    simp only [Set.mem_ofPred_eq, sealing, update_self, evaluate_bind, evaluate_pure] at m ⊢
    exact m
  refine ((Seldom.some one).chance fun h => ?_).trans_eq (by simp [mul_assoc])
  simp only [Ride.run_bind, grown_run, closed_run, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_map, run_quiet h (fun _ _ => false) _ (draws_quiet good)]
  refine (event_map' ..).trans_le (event_mono _ fun ω m ⟨v, t⟩ => ⟨v, behind (good.labels _ _ _ false (K.life (spot v).1).bare.first).1.1 ⟨_, _, ?_, congrArg (chainInput _ _) ((List.append_assoc ..).symm.trans (congrArg (· ++ _) (List.append_assoc ..).symm))⟩ t⟩)
  exact (List.length_append ..).trans (congrArg _ ((((good.life _).neat ..).choose_spec.2 _).2 false).1)
omit good in
theorem half_update (c c' σ s) : (fun place => half c' (update σ (bif c then 5 else 1, 1, 0) s) (1, 1, place)) = if c' = c then update (fun place => half c σ (1, 1, place)) 0 s else fun place => half c' σ (1, 1, place) :=
  funext fun place => by cases c <;> cases c' <;> by_cases place = 0 <;> simp [half, KL.upper, *]
/-- Roots of masters, and the roots over copies, differ. -/
theorem roots_apart : Seldom (lawOf K.draws) (fun h => {ω | ¬((fun j => ((build x u (K.strings h) ω.2.1 j).evaluate h).root).Injective ∧ (fun p : Fin K.n × Bool => (((K.life p.1).copied p.2 (x p.1) (ω.1 p.1) (K.strings h p.1)).evaluate h).2).Injective)})
    (((K.k * K.k + K.n * 2 * (K.n * 2)) * strand once size : ℕ) * (1 / 2 ^ 256)) := by
  have a (i : Fin K.k × Fin K.k) := root_new x u good i.1 (fun ω => if i.2 = i.1 then pure [] else do let s ← drawString (K.life (K.maker i.2).1).pieces; pure [digestIn (← build x u (fun _ => s) ω.2.1 i.2).root 0])
    (fun ω => by split; exacts [done (Nat.zero_le _), step (few_string good _) (fun _ _ => step (few_build x u good ..) (fun _ a => done (Nat.le_add_left ..)) (by omega)) (by omega)]) fun ω s => ite_congr rfl (fun _ => rfl) fun n => by simp only [build, update_of_ne n]
  let top h (ω : K.Own × (Fin K.k → ℕ → Bytes) × (Fin K.k → Bytes)) (p : Fin K.n × Bool) := (((K.life p.1).copied p.2 (x p.1) (ω.1 p.1) (K.strings h p.1)).evaluate h).2
  have b (i : (Fin K.n × Bool) × Fin K.n × Bool) : Seldom (lawOf K.draws) (fun h => {ω | i.2 ≠ i.1 ∧ top h ω i.1 = top h ω i.2}) (strand once size * (1 / 2 ^ 256)) := by
    obtain ⟨⟨e, c⟩, e', c'⟩ := i
    have long := ((good.life e).long c (x _) (Classical.arbitrary _) (K.life _).any.1.1 [] ⟨default, default, default⟩).2.2
    refine thread_rare (draws_quiet good) ((draws_anew good).1 e c) (fun ω => do
        let s ← drawString (K.life e).pieces; let y ← Star.At.spine (K.at' (e, c)).copy.2 ((K.life e).copy c (x e) (ω.1 e).1 s) fun place => half c (ω.1 e).2 (1, 1, place)
        pure (y.more (hashInput 21 ∘ digestBytes), [digestIn (← (K.life e').copied c' (x e') (ω.1 e') (← drawString (K.life e').pieces)).2 0]))
      (fun ω => step (few_string good _) (fun _ _ => step (spine_facts (h := fun _ => default) long ..).1 (fun _ a => step (few_string good _) (fun _ _ => step (Life.few_copied (good.life _) ..) (fun _ _ =>
        done ⟨a.more fun _ _ e => CodeToy.digestBytes_injective (hashInput_inj (by decide) (by decide) e).2, Nat.le_add_left ..⟩) (by omega)) (by omega)) (by omega)) (by omega)) fun h ω _ s _ ⟨ne, m⟩ => ?_
    have other : top h (update ω.1 e ((ω.1 e).1, update (ω.1 e).2 (bif c then 5 else 1, 1, 0) s), ω.2) (e', c') = top h ω (e', c') := by
      by_cases k : e' = e; swap; · simp only [top, update_of_ne k]
      subst k; simp only [top, Life.copied, update_self, congrFun (half_update c c' _ s), if_neg fun k : c' = c => ne (k ▸ rfl)]
    rw [other] at m
    simp only [top, evaluate_bind, evaluate_pure, List.mem_singleton, Thread.last, Thread.more, Star.At.chained_more] at m ⊢
    erw [← m]
    simp only [Life.copied, update_self, congrFun (half_update c c _ s), if_true, evaluate_bind, evaluate_pure]
    erw [(spine_facts long ..).2]
    exact (Twin2.Seals.digestIn_digestBytes _).symm
  refine ((Seldom.some a).or (.some b)).mono (fun h ω _ m => (not_and_or.1 m).imp (fun m => ?_) fun m => ?_) (by simp [add_mul, mul_assoc]) <;> obtain ⟨i, j, e, n⟩ := Function.not_injective_iff.1 m
  · refine ⟨(i, j), ?_⟩
    simp only [Set.mem_ofPred_eq, if_neg n.symm, evaluate_bind, evaluate_pure, List.map_singleton, List.mem_singleton]
    exact e.trans (Star.At.root_digest (anchor_salted good j) ..).symm
  exact ⟨(i, j), n.symm, e⟩
include tame
/-- **Points are drawn ahead.** -/
theorem pointed_le (E) : expect (labLaw (box K.k 1)) (fun L => Pr (pointed φ run x u L) (Keyed.Gives E)) ≤ Pr ((grown x u).bind fun w => (each fun j => (sampling w.2.2 j).made.asExperimentStep).bind fun y =>
    later φ run x u (y · |>.2) w [] True) (Keyed.Gives E) + ((K.k * 3 * (3 * 𝐐 + K.k * 3 + 2 * size) : ℕ) * (1 / 2 ^ 256) + (K.k * strand once size : ℕ) * (1 / 2 ^ 256)) := by
  have names j := good.labels (K.maker j).1 (K.maker j).2
  refine laid_ahead (labels := {l | ∃ j, (K.first j).sampleLabel = l}) (c := 2) ?_ (fun _ j => ⟨j, rfl⟩) ⟨grown_asks x u good, fun _ _ t => ?_, fun _ _ => later_asks run x u good tame .., by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once)]⟩
    (fun _ => qb_mono _ (ManyProofsKit.qb_bind (grown_asks x u good) fun _ => later_asks run x u good tame ..) (by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once)]))
    (fun _ _ k => avoids_grown x u good k.free) (points_new x u good) fun L h ok clear => ?_
  · rintro _ ⟨j, rfl⟩; exact (names j _ false (K.life (K.maker j).1).bare.first).imp (·.2.1) (·.1.2)
  · simp only [sampling, Strategy.run, Transcript.flush]; split
    exacts [⟨by omega, fun _ => trivial⟩, ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩]
  erw [Ride.run_bind, event_bind]
  refine expect_mono _ fun w => le_min (event_le_one ..) ?_
  by_cases one : (fun j => (sampling w.2.2 j).first).Injective; swap
  · simp only [later, ending, one, false_and, if_false, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_const]; exact gives_none
  refine le_iSup₂_of_le (fun j => (([], points L j), [(cellInput (digestBytes (L (j, .inl 0))) (.coin 0), points L j), ((sampling w.2.2 j).first, L (j, .inl 0))])) ⟨one, fun j => ⟨[], [], fun _ _ => [], fun _ => trivial, ⟨by decide, fun _ _ => trivial⟩, le_rfl, (Twin2.Seals.digestIn_digestBytes _).symm, by rintro _ _ _ _ (_ | ⟨_, ⟨⟩⟩), rfl⟩⟩ (le_iInf fun off => le_of_eq (congrArg (eventProbability · _) ?_))
  have none := none_of off
  simp only [later, Ride.run_bind, (avoids_closed x u good clear ..).values none, each_sure, PMF.pure_bind, ending, one]
  refine congrArg _ (funext fun a => ?_)
  have same v := same_value (d := (proving x u w.2.1 w.2.2 w.1.2 (points L) w.1.1 a.1 a.2 (spot v)).made) (have m := good.labels (spot v).1 (spot v).2; have k := chain' (h := h) (clear.first _ _ (m _ false (K.life (spot v).1).bare.first).1.1
    fun ⟨j, e⟩ => (m _ _ (K.life _).bare.first).2.2.1 e.symm); k.1.bind (clear.free.run _ (aside x u good ..) _ _ _ k.2)) none
  simp only [same]
  split; swap; · rfl
  rw [Ride.run_map, Ride.run_map, tame.shift run clear.free (fun e m ⟨j, k⟩ => (names j e false m).2.2.2.2 k) off]; rfl
/-- **Proofs are laid along coins that are drawn ahead.** -/
theorem proved_le (E) : let N := K.n * 2 * (2 * moves + 1)
    expect (labLaw (box (K.n * 2) moves)) (fun L' => Pr (proved φ run once x u L L') (Keyed.Gives E)) ≤ Pr (pointed φ run x u L) (Keyed.Gives E) +
    ((N * (3 * 𝐐 + N + 2 * size) : ℕ) * (1 / 2 ^ 256) + (K.n * 2 * strand once size : ℕ) * (1 / 2 ^ 256)) := by
  have names (p : Fin K.n × Bool) := good.labels p.1 p.2
  refine (laid_ahead (labels := {l | ∃ p, (K.at' p).label = l}) (pre := (grown x u).bind fun w => (closed x u (points L) w).bind fun a => .done (w, a)) (job := fun w v => proving x u w.1.2.1 w.1.2.2 w.1.1.2 (points L) w.1.1.1 w.2.1 w.2.2 (spot v))
    (rest := fun w => ending φ run x u (points L) w.2.1 w.2.2 w.1 (sampled L w.1.2.2) (fun j => (sampling w.1.2.2 j).first).Injective) (E := Keyed.Gives E) (Q := 𝐐) ?_ (fun _ v => ⟨spot v, rfl⟩)
    ⟨ManyProofsKit.qb_bind (grown_asks x u good) fun _ => qb_done (closed_asks x u good ..) _, fun _ _ _ => Life.few_attempts (good.life _) .., fun _ _ => ending_asks run x u tame .., by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once)]⟩
    (fun _ => qb_mono _ (ManyProofsKit.qb_bind (grown_asks x u good) fun _ => ManyProofsKit.qb_bind (asked_asks _) fun _ => after_asks run x u good tame (finish_asks _ _ _ _ _ _ _) ..) (by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once)]))
    (fun _ _ k => (avoids_grown x u good k.free).bind fun _ _ => (avoids_closed x u good k ..).map _) (proofs_new x u L good) fun L' h ok clear => ?_).trans_eq (by simp only [pointed, later, Ride.assoc]; rfl)
  · rintro _ ⟨p, rfl⟩; exact (names p _ false (K.life p.1).bare.first).imp (·.1) (·.1.1)
  simp only [proved, Ride.run_bind, event_bind, expect_bind, grown_run, expect_map, asked_run, closed_run, expect_pure, RandomizedOracleAlgorithm.run, ends, after_run, finish_run, PMF.pure_bind]
  refine expect_mono _ fun ω => le_min (event_le_one ..) ?_
  split; swap; · exact gives_none
  split; swap; · exact gives_none
  rename_i kept sound
  generalize are : (fun v => DeterministicOracleAlgorithm.evaluate h (piece _ _ _ _ _ _ _ v)) = ys
  unfold packed; split; swap; · exact gives_none
  rename_i all
  refine le_iSup₂_of_le (fun v => ((((ys v).getD default).1, result x u (K.strings h) (points L) (tosses L') ω.1 (spot v)), ((ys v).getD default).2)) ⟨sound.2.1.comp spot.injective, fun v => ?_⟩ (le_iInf fun off => le_of_eq (congrArg (eventProbability · _) ?_)); rotate_left
  · rw [ending, if_pos ⟨sound.1, fun _ => kept _⟩, Ride.run_map, tame.shift run clear.free (fun e m ⟨p, k⟩ => (names p e false m).2.2.2.1 k) off]
    simp only [Option.elim_some, List.append_nil, Equiv.apply_symm_apply]; rfl
  obtain ⟨⟨e, c⟩, rfl⟩ := spot.symm.surjective v
  have made := (congrFun are _).trans (Option.getD_of_ne_none (Option.isSome_iff_ne_none.1 (all (spot.symm (e, c)))) default).symm
  have k := kept (e, c)
  let y := (K.life e).held c (x e) (u (K.of e c) (K.strings h e)) (ω.1 e).1 (K.strings h e) ⟨default, points L (K.of e c), tosses L' e c⟩
  obtain ⟨a, b, -⟩ := play_salted (tosses L' e c) (given := [y.anchor, y.sealed]) rfl (y.attempts false).2 (half c (ω.1 e).2 ⟨2, ·⟩) [] (sent := []) rfl
  have neat := (((good.life e).neat c (x e) (u (K.of e c) (K.strings h e)) (ω.1 e).1 (K.strings h e)).choose_spec.2 (digestBytes (points L (K.of e c)))).1
  simp only [piece, Equiv.apply_symm_apply] at made ⊢
  refine ⟨[y.anchor, y.sealed], _, _, (Aside.salted default (aside x u good ..)).2, Strategy.regular_salted _ _ _ _ neat.regular, (congrArg _ a).trans_le (neat.short ..).1, b.symm, fun names places _ _ m => ⟨fun n => if_pos ?_, fun _ => rfl⟩, made⟩
  exact List.mem_flatMap.2 ⟨(e, c), by cases c <;> simp, by rw [if_pos rfl]; exact (((good.life e).opened c _ _ _ _ ⟨default, _, _⟩).2 k).2.2 _ (a ▸ m :) n⟩
omit good tame
include good tame
/-- **Seals of nothing give the roots.** -/
theorem middle_le (E) : Pr (middle φ run x u (points L) (tosses L') (more once x u L L')) (Keyed.Gives E) ≤ Pr (proved φ run once x u L L') (Keyed.Gives E) +
    ((K.k * size : ℕ) * (1 / 2 ^ 256) + 0) + ((K.k * size : ℕ) * (1 / 2 ^ 256) + (K.k * (𝐐 + K.k) : ℕ) * (1 / 2 ^ 256)) := by
  let own := each fun e => (K.life e).honest.sample
  let next r (ρ : Fin K.k → Digest) := after φ run x u (points L) (tosses L') (more once x u L L') r (digestBytes ∘ ρ)
  have free {h} : Free ∅ h Unsealed := unsealed
  have quiet : own.QueryBound 0 := qb_each (c := 0) fun e => (Life.quiet (good.life e)).1
  have real := marks (ok := Unsealed) (x := fun w j => sealing x u w.2.1 w.2.2 w.1.2 (points L) j) (fun _ _ k => k _ _ rfl) (fun _ => avoids_grown x u good free) (rest := ends φ run once x u L L') (mid := fun ρ => own.bind (next · ρ))
    (E := Keyed.Gives E) (E' := Keyed.Gives E) (c := 0) (fun h => by
      rw [grown_run, event_map']; exact upto (salts_new good).2.2 fun ω m ⟨j, t⟩ => ⟨j, spiced (seal_spiced ((salts_new good).1 ω m j).2) t⟩) fun ρ h => by
      have trees (w : Fin K.k → ℕ → Bytes) := each_map (h := h) (h' := h) (f := fun j => drawList (K.first j).anchor.2.leaves 32) (g := fun j => shownTree (K.first j).anchor.2 (K.lists (tosses L') j) (w j))
        (fun j a => cut (K.lists (tosses L') j) (((K.first j).anchor.2.build fun place => (a place, w j place)).evaluate h)) fun j => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..))
      simp only [next, own, add_zero, Ride.run_bind, event_bind, grown_run, draws, expect_map, expect_bind, expect_pure, RandomizedOracleAlgorithm.run, after_run]
      refine expect_mono _ fun r => ?_
      split; swap; · exact gives_none
      rename_i kept
      simp only [more, Ride.run_bind, trees, event_bind, expect_bind, expect_map, finish_run, expect_pure]
      refine expect_mono _ fun a => expect_mono _ fun b => ?_
      split; swap; · exact gives_none
      rename_i sound
      erw [if_pos sound.2.2.1]
      have root j d : digestIn ((told x u (K.strings h) (points L) h (tosses L') r (digestBytes ∘ ρ) d (K.maker j).1).2 (K.maker j).2).1 2 = ρ j :=
        (Twin2.Seals.digestIn_of _ _ _ rfl ((((good.life _).neat ..).choose_spec.2 _).2 false).1).trans (congrArg ρ (good.makes j))
      simp only [root]
      generalize are : flat (fun j => [(sealing x u (K.strings h) (fun j => (build x u (K.strings h) a j).evaluate h) b (points L) j, ρ j)]) = es
      have off : ∀ z ∈ es, ¬ Unsealed z.1 := fun z m k => by
        obtain ⟨l, m, n⟩ := List.mem_flatten.1 (are ▸ m :); obtain ⟨j, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 m)
        exact k _ _ (congrArg Prod.fst (List.mem_singleton.1 n))
      have none := none_of off
      have s : K.strings (hashWithValues (es.lookup ·) h) = K.strings h := funext fun _ => same_value (free.string _) none
      have t S d : told x u S (points L) (hashWithValues (es.lookup ·) h) (tosses L') r (digestBytes ∘ ρ) d = told x u S (points L) h (tosses L') r (digestBytes ∘ ρ) d :=
        funext fun _ => Prod.ext rfl (funext fun _ => Prod.ext rfl (same_value (free.steps _ _ _ _ (aside x u good ..) _ _) none))
      have p trees told v := same_value (d := piece x u L L' trees b told v) (h := h) (free.lay _ _ _ _) none
      simp only [ends, after_run, s, t, same_value (only_copied x good free _ _ _ _) none, kept, implies_true, if_true, finish_run, PMF.pure_bind, p]
      erw [if_pos sound, are]
      unfold packed; split; swap; · exact gives_none
      erw [if_pos ‹_›]
      simp only [Option.elim_some, List.append_nil, tame.shift run free (fun _ _ => id) off]; rfl
  have toy h a : Only h Unsealed (nothing a) := have k d := chain' (h := h) (free.first (h := h) "" d ⟨by decide, nofun⟩ id)
    Only.bind (only_hash (free.leaf (h := h) _ _ _ (by decide))) ((k _).1.bind ((free.value (k _).2 _).bind (only_pure _)))
  have made := marks (ok := Unsealed) (pre := own.bind fun r => (each fun _ : Fin K.k => (drawBytes 32).bind fun a => (drawBytes 32).bind fun b => (nothing a).asExperimentStep.bind fun y => .done (b, y)).bind fun y => .done (r, y))
    (x := fun w j => bitsOfBytes (sealInput (w.2 j).1 (w.2 j).2)) (fun _ _ k => k _ _ rfl) (fun h => (Avoids.quiet quiet).bind fun _ _ => (Avoids.each fun _ => by exact fun _ _ => Avoids.map (.step (toy _ _)) _).map _)
      (rest := fun w => next w.1) (mid := fun ρ => own.bind (next · ρ))
    (E := (Keyed.Gives E)ᶜ) (E' := (Keyed.Gives E)ᶜ) (c := (K.k * (𝐐 + K.k) : ℕ) * (1 / 2 ^ 256)) (δ := (K.k * size : ℕ) * (1 / 2 ^ 256)) (fun h => by
      rw [Ride.run_bind]
      refine bind_le_on fun r _ => (congrArg (eventProbability · _) (Ride.run_map ..)).trans_le ((event_map' ..).trans_le (upto (among (v := fun (y : Fin K.k → Bytes × Bytes) j => (y j).1) fun j s => one_of j fun o => ?_) fun y m ⟨j, t⟩ => ⟨j, spiced (seal_spiced ?_) t⟩)); swap
      · obtain ⟨_, -, a⟩ := mem_bind (mem_each m j :); obtain ⟨_, b, c⟩ := mem_bind a; obtain ⟨_, -, e⟩ := mem_map_run c
        exact (congrArg (·.1.length) e).trans (length_of_drawBytes b)
      simp only [Ride.run_bind, Ride.run_step, PMF.pure_bind]
      exact bind_le_on fun a _ => (event_map' ..).trans_le (salt_fresh fun _ v _ v' _ _ => by simp_all)) fun ρ h => by
      simp only [Ride.run_bind, event_bind, expect_bind, expect_pure, RandomizedOracleAlgorithm.run]
      rw [← expect_const (own.run h) (_ * _), ← expect_add]
      refine expect_mono _ fun r => ?_
      generalize e : RandomizedOracleAlgorithm.run h (each _) = μ
      have fresh j (F : Set (Fin K.k → Bytes × Bytes)) (one : ∀ (o : Fin K.k → Bytes × Bytes) y s s', Function.update o j (s, y) ∈ F → Function.update o j (s', y) ∈ F → s.length = s'.length → s = s') : eventProbability μ F ≤ 1 / 2 ^ 256 := e ▸ one_of j fun o => by
        simp only [Ride.run_bind, Ride.run_step, PMF.pure_bind]
        exact bind_le_on fun a _ => (event_map' ..).trans_le (salt_fresh fun s v s' v' l l' => one _ _ _ _ v v' (l.trans l'.symm))
      have apart := pairs (μ := μ) (v := fun y j => bitsOfBytes (sealInput (y j).1 (y j).2)) fun i j n => fresh i _ fun o y s s' v v' => by
        simp only [Set.mem_ofPred_eq, Function.update_self, Function.update_of_ne n.symm] at v v'; exact seal_inj (v.trans v'.symm)
      refine (unmet (μ := μ) (v := fun y => ((flat fun j => [(bitsOfBytes (sealInput (y j).1 (y j).2), ρ j)]).lookup ·)) (δ := (List.finRange K.k).length * (1 / 2 ^ 256)) (fun z => le_trans (event_mono _ fun y _ m => by_contra fun n => m (lookup_none fun w k c => ?_))
        (union_le μ _ (fun j => {y | bitsOfBytes (sealInput (y j).1 (y j).2) = z}) fun j _ => fresh j _ fun o y s s' v v' => ?_)) _ _ 𝐐 (qb_mono _ (after_asks run x u good tame (more_asks x u L L' good) ..)
        (by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once)]))).trans ?_
      · obtain ⟨l, k, k'⟩ := List.mem_flatten.1 k; obtain ⟨j, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 k)
        exact n ⟨j, List.mem_finRange j, (congrArg Prod.fst (List.mem_singleton.1 k')).symm.trans c⟩
      · simp only [Set.mem_ofPred_eq, Function.update_self] at v v'; exact seal_inj (v.trans v'.symm)
      refine (add_le_add (le_trans ?_ (add_le_add le_rfl apart)) le_rfl).trans_eq (by rw [add_assoc]; congr 1; simp; ring)
      rw [event_eq μ, ← expect_add]
      refine expect_mono _ fun y => ?_
      split; exacts [le_self_add, (event_le_one ..).trans (by rw [Set.indicator_of_mem (by assumption)]; exact le_add_self)]
  refine (flip (fun _ => prob_compl ..) (prob_compl ..) (made.trans_eq (congrArg (· + _) (MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · _) ?_)))).trans (add_le_add real le_rfl)
  simp only [middle, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, asked_run]
  refine congrArg _ (funext fun r => Eq.symm ((congrArg (PMF.bind · _) (each_map (h := h) (fun _ (y : Bytes × Bytes) => digestBytes (h (bitsOfBytes (sealInput y.1 y.2)))) fun _ => ?_)).trans (PMF.bind_map ..)))
  simp only [Ride.run_bind, Ride.run_step, PMF.pure_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (evaluate_bind ..)))
end FlashProve.Compiler.Kits.At
end
