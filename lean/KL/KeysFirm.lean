-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysFirm.lean: the steps of KL/KeysModel under any names that hit the copies in use. -/
import KL.KeysModel
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {V Report : Type} {h : Hash}
variable (K : Keys V Report) (x : K.Secrets)
/-- Party and toy hold copies that fit, and the names hit their statements. -/
def Firm (h : Hash) (z : K.model.Root) (ι : BitString → BitString) (σ : K.Above) (y : (K.toy x).Kept) : Prop := σ.string = y.1 ∧ K.model.Holds h z y.2.1 ∧
  (∀ k, (K.guard k).Holds h (x.2 k) (σ.guards k) ∧ σ.theirs k = (said (K.guard k).part.indexLength (posted (σ.guards k).2)).evaluate h ∧ Hits ι false σ.mine (σ.theirs k) σ.last) ∧
  σ.mine = (said K.model.part.indexLength (posted y.2.1.2)).evaluate h ∧ σ.data = y.2.1.2.data 1 ∧ σ.last = (said 0 (posted (y.2.2 0).2)).evaluate h ∧ ∃ T, (y.2.2 0).2.trees 1 = [(K.second, T)]
variable {K x} (any : K.model.Made × ∀ k, Pub (K.guard k) (x.2 k)) {bounds sizes once asks} (good : K.Good x bounds sizes once asks)
def realUp (u : K.Above × ((K.toy x).service (x.1, fun _ => ())).State) : (K.service x).State := (u.1.kept u.2.1, u.2.2.mapIdx fun i a => (u.1.files.getD i CodeToy.Argument.noFiles, a.2))
def raised (files : List ProofFiles) (l : List (Draft (K.toy x).Outcome × Option (List Bytes))) := l.mapIdx fun i a => (lifted (K := K) (files.getD i CodeToy.Argument.noFiles) a.1, a.2)
def madeUp {z} (u : K.Above × (((K.toy x).program (z, fun _ => ())).layer ((K.toy x).told (x.1, fun _ => ()))).State) : ((K.program (z, x.2)).layer (K.told x)).State :=
  ((u.1.kept u.2.1.1, u.2.1.2.1, raised u.1.files u.2.1.2.2), u.2.2)
include good
theorem Firm.batch {z ι σ y} (r : Renames First ι) (k : K.Firm x h z ι σ y) (m : K.Mode) (t) (long : ∀ i, i.1 ≠ 0 → (Prod.snd t i).length = 32) (l seals retry) : let m' : (K.toy x).Mode := ⟨0, m.1, m.2, .of (any.2 _) (σ.guards _) (σ.theirs m.1)⟩; let g := σ.guards m.1
    let whole := (writeOn (K.protocol m) (K.lengths m.1) (y.2.1.2, g.2) σ.string (K.prover (z, x.2) (σ.kept y) m t l) seals retry).evaluate (fun y => h (ι y))
    let cut := (writeOn ((K.toy x).protocol m') ((K.toy x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((K.toy x).prover (z, fun _ => ()) y m' t l) seals retry).evaluate h
    cut.2 = whole.2 ∧ whole.1 = onto y.2.1.2 g.2 whole.1.batch ∧ (cut.1.batch.drop 2).take 32 = (whole.1.batch.drop 2).take 32 ∧
    (K.mending false (fun k => (good.formed k).form) x m σ.string any.1 g (σ.data, g.2.data 1) σ.mine (σ.theirs m.1) σ.last cut.1.batch).evaluate h = (whole.1.batch, some whole.2.2) := by
  obtain ⟨s, gs, th, mi, la, da, fi⟩ := σ; obtain ⟨_, a', w⟩ := y; obtain ⟨⟨⟩, a, g, ⟨⟩, ⟨⟩, ⟨⟩, T, junk⟩ := k
  obtain ⟨g, e, hit⟩ := g m.1; dsimp only at g e hit ⊢; rw [e] at hit ⊢
  have := mend_any good false r (z, x.2) (s, a', gs) m t l a g long K.model.part K.second _ (w 0).2 (T := T) junk ((K.desk m.1).seat m.2 (z, x.2 m.1) t.1 l) seals retry rfl hit
  rw [Pub.of, dif_pos ⟨g.1, length_said ..⟩]
  exact this
theorem Firm.prove {z ι σ y} (r : Renames First ι) (k : K.Firm x h z ι σ y) (m : K.Mode) (t) (long : ∀ i, i.1 ≠ 0 → (Prod.snd t i).length = 32) (l) : let m' : (K.toy x).Mode := ⟨0, m.1, m.2, .of (any.2 _) (σ.guards _) (σ.theirs m.1)⟩; let g := σ.guards m.1
    let cut := (proveOn ((K.toy x).protocol m') ((K.toy x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((K.toy x).prover (z, fun _ => ()) y m' t l)).evaluate h
    ∃ batch out, (proveOn (K.protocol m) (K.lengths m.1) (y.2.1.2, g.2) σ.string (K.prover (z, x.2) (σ.kept y) m t l)).evaluate (fun y => h (ι y)) = (fun slot => ({ onto y.2.1.2 g.2 batch with client := (cut slot).1.client }, (cut slot).2)) ∧
      ((cut 0).1.weights = y.2.1.2.weightsFile ∧ (cut 0).1.names = y.2.1.2.namesFile 1) ∧ (((cut 0).1.batch.drop 2).take 32 = (batch.drop 2).take 32) ∧
      (K.mending false (fun k => (good.formed k).form) x m σ.string any.1 g (σ.data, g.2.data 1) σ.mine (σ.theirs m.1) σ.last (cut 0).1.batch).evaluate h = (batch, some out) := by
  have sealed := (lets (h := h)).2
  have seals : ((List.range (K.protocol m).slots).mapM fun slot => (K.protocol m).seals ((K.prover (z, x.2) (σ.kept y) m t l).seat slot) zeros).evaluate (fun y => h (ι y)) = DeterministicOracleAlgorithm.evaluate h _ :=
    Only.named r (only_mapM fun _ _ => (only_hash (sealed 23 (by simp) _)).bind ((only_hash (sealed 6 (by simp) _)).bind ((only_hash (sealed 26 (by simp) _)).bind ((only_hash (sealed 24 (by simp) _)).bind (only_pure _)))))
  obtain ⟨a, b, c, d⟩ := k.batch any good r m t long l (List.map (fun (request, name, verdict) => request ++ name ++ verdict) (DeterministicOracleAlgorithm.evaluate h
    ((List.range (K.protocol m).slots).mapM fun slot => (K.protocol m).seals ((K.prover (z, x.2) (σ.kept y) m t l).seat slot) zeros))) true
  refine ⟨_, _, ?_, ?_, ?_, Eq.trans ?_ d⟩ <;> simp only [proveOn, evaluate_bind, evaluate_pure]
  · rw [seals]; funext slot; erw [congrArg (·.1) a]; refine Prod.ext ?_ rfl; dsimp only; conv_lhs => erw [b]
    rfl
  · simp only [writeOn, evaluate_bind, evaluate_pure]; exact ⟨trivial, rfl⟩
  exacts [c, rfl]
theorem real_batch {ι σ y bitChecks} (r : Renames First ι) (k : K.Firm x h x.1 ι σ y) (len : σ.files.length = bitChecks.length) {Inv} (keeps : ∀ f a, Inv ({ σ with files := σ.files ++ [f] }, y, bitChecks ++ [a])) (a m members) :
    Mirrors realUp Inv ((((K.veil x (fun k => (good.formed k).form) any).world (plainly ((K.toy x).service (x.1, fun _ => ()))) a).batch (σ, y, bitChecks) ⟨m, members⟩).run h) (((plainly (K.service x)).batch (realUp (σ, y, bitChecks)) ⟨m, members⟩).run fun y => h (ι y)) := by
  unfold realUp
  have quiet := withSalts_noQuery ((good.desk m.1).quiet m.2) K.trees K.leaves 40
  simp only [Veil.world, plainly, Service.world, service, veil, Option.elim, values_none, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  erw [run_quiet (fun y => h (ι y)) h _ quiet]
  refine ⟨(PMF.map_bind ..).trans (bind_on fun t u => (PMF.pure_map ..).trans (congrArg _ ?_)), fun _ u => ?_⟩; swap
  · obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; rw [(PMF.mem_support_pure_iff ..).1 u]; exact keeps ..
  obtain ⟨batch, out, a, b, c, d⟩ := k.prove any good r m t (reel_long ((good.desk m.1).quiet m.2) u) (Desk.texts (members.map (·.1)))
  erw [a, d]
  simp only [Prod.map, id, b, c]
  exact Prod.ext rfl (Prod.ext rfl (relaid (fun f (a : ProofFiles × List Bytes × List Report) => (f, a.2)) len ..))
omit good in
theorem real_part {form σ y bitChecks} {Inv} (keeps : Inv (σ, y, bitChecks)) (a t u h') :
    Mirrors realUp Inv ((((K.veil x form any).world (plainly ((K.toy x).service (x.1, fun _ => ()))) a).part (σ, y, bitChecks) t u).run h) (((plainly (K.service x)).part (realUp (σ, y, bitChecks)) t u).run h') := by
  simp only [Veil.world, plainly, service, veil, Option.elim, values_none, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  exact ⟨(PMF.pure_map ..).trans (congrArg (fun p => PMF.pure (p, _)) (List.getElem?_mapIdx (f := fun i (a : ProofFiles × List Bytes × List Report) => (σ.files.getD i CodeToy.Argument.noFiles, a.2))).symm), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ keeps⟩
theorem made_batch {ι σ y table drafts heard} (r : Renames First ι) (k : K.Firm x h K.model.blank ι σ y) (len : σ.files.length = drafts.length) (sealed : ∀ y, table y ≠ none → Seal y) {Inv}
    (keeps : ∀ f table drafts' heard, drafts'.length = drafts.length + 1 → (∀ y, table y ≠ none → Seal y) → Inv ({ σ with files := σ.files ++ [f] }, (y, table, drafts'), heard)) (a m members) :
    let L := K.toy x; let told := L.told (x.1, fun _ => ()); let P := L.program (K.model.blank, fun _ => ())
    Mirrors madeUp Inv ((((K.veil x (fun k => (good.formed k).form) any).world (P.layer told) a).batch (σ, (y, table, drafts), heard) ⟨m, members⟩).run h)
      ((((K.program (K.model.blank, x.2)).layer (K.told x)).batch (madeUp (σ, (y, table, drafts), heard)) ⟨m, members⟩).run fun y => h (ι y)) := by
  intro L told P; unfold madeUp
  have quiet := (good.desk m.1).quiet m.2
  have blind {α : Type} {d : DA α} {T} (o : Only h (¬Seal ·) d) (s : ∀ y, T y ≠ none → Seal y) : d.asExperimentStep.run (hashWithValues T h) = PMF.pure (d.evaluate h) :=
    ((Avoids.step o).values fun y n => by_contra fun c => n (s y c)).trans (run_step ..)
  simp only [P, Veil.world, Star.Layer.world, Program.layer, program, veil, Option.elim, run_withValues, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  have blind' m d r t f z a b c e g i j k l := blind (d := K.mending false f z a b c e g i j k l) (T := (L.fitting (table, drafts) m d r t).2.2.1) mend_open ((laid_seals (h := h) (σ := (table, drafts)) sealed).1 m d r t)
  simp only [blind', PMF.pure_bind]
  erw [draft_law (K := L) (by exact quiet), draft_law quiet]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def]
  refine ⟨(PMF.map_bind ..).trans (congrArg _ (funext fun t => (PMF.map_bind ..).trans (bind_on fun s u => (PMF.map_bind ..).trans (congrArg _ (funext fun drawn => (PMF.pure_map ..).trans (congrArg _ ?_)))))), fun _ u => ?_⟩; swap
  · obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u
    rw [(PMF.mem_support_pure_iff ..).1 u]; exact keeps _ _ _ _ (by simp [fitting]) ((laid_seals (h := h) (σ := (table, drafts)) sealed).1 _ _ _ _)
  obtain ⟨a, b, -, d⟩ := k.batch any good r m (t, s) (fun i n => (length_tableOver u).trans (if_neg n)) [] ((List.range (K.protocol m).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (digestIn (drawn (4 * slot + kind)) 0)) false
  let d' := L.drafted h (K.model.blank, fun _ => ()) y ⟨0, m.1, m.2, .of (any.2 _) (σ.guards _) (σ.theirs m.1)⟩ (t, s) drawn
  let d₀ := K.drafted (fun y => h (ι y)) (K.model.blank, x.2) (σ.kept y) m (t, s) drawn
  have e : d₀ = lifted (onto y.2.1.2 (σ.guards m.1).2 d₀.files.batch) d' := by
    simp only [d₀, d', drafted, lifted]; erw [← congrArg (·.1) a, ← congrArg (·.2) a, ← b]; rfl
  have w : d'.files.weights = y.2.1.2.weightsFile ∧ d'.files.names = y.2.1.2.namesFile 1 ∧ d'.files.client = [] := by simp only [d', drafted, writeOn, evaluate_bind, evaluate_pure]; exact ⟨trivial, rfl, trivial⟩
  simp only [d₀, d'] at e w
  erw [d, e]
  simp only [Prod.map, id]
  erw [w.1, w.2.1, w.2.2]
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl (relaid (fun f (a : Draft L.Outcome × _) => (lifted (K := K) f a.1, a.2)) len ..))) rfl)
omit good in
theorem made_part {form σ y table drafts heard} (sealed : ∀ y, table y ≠ none → Seal y) {Inv} (keeps : ∀ table drafts', drafts'.length = drafts.length → (∀ y, table y ≠ none → Seal y) → Inv (σ, (y, table, drafts'), heard)) (a t u h') :
    let L := K.toy x; let told := L.told (x.1, fun _ => ()); let P := L.program (K.model.blank, fun _ => ())
    Mirrors madeUp Inv ((((K.veil x form any).world (P.layer told) a).part (σ, (y, table, drafts), heard) t u).run h) ((((K.program (K.model.blank, x.2)).layer (K.told x)).part (madeUp (σ, (y, table, drafts), heard)) t u).run h') := by
  intro L told P; unfold madeUp
  simp only [P, Veil.world, Star.Layer.world, Program.layer, program, veil, Option.elim, run_withValues, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  cases heard[t]?
  · exact ⟨(congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..), fun _ u => (PMF.mem_support_pure_iff ..).1 ((PMF.pure_bind ..) ▸ u :) ▸ keeps _ _ rfl sealed⟩
  rename_i later
  simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, run_quiet _ h _ (Guard.opening_quiet ..)]
  refine ⟨?_, fun _ u => ?_⟩; swap
  · obtain ⟨w, p, u⟩ := (PMF.mem_support_bind_iff ..).1 u; rw [(PMF.mem_support_pure_iff ..).1 u]
    refine keeps _ _ (Eq.symm ?_) ((laid_seals (σ := (table, drafts)) sealed).2 _ _ w p)
    unfold opening at p; split at p
    iterate 2 rw [(PMF.mem_support_pure_iff ..).1 p]
    obtain ⟨_, -, rfl⟩ := mem_map_run p; exact List.length_set.symm
  simp only [opening, raised, List.getElem?_mapIdx]
  rcases drafts[t]? with _ | ⟨d, _ | _⟩ <;> simp only [Option.map, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map, Ride.run_bind, PMF.bind_bind, PMF.map_bind]
  exacts [rfl, congrArg _ (funext fun z => congrArg (fun l => PMF.pure (_, (_, _, l), _)) (List.mapIdx_set ..)), rfl]
end FlashProve.Compiler.Keys
