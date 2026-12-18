-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysModel.lean: with all safeguards public, the weights may be blank. -/
import KL.KeysGuard
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {V Report : Type} {h : Hash}
/-! ## The toy and the party above it -/
section
variable (K : Keys V Report) (x : K.Secrets)
abbrev deskAt : Desk (K.model.Root × Unit) (K.model.Drawn × Unit) V Report := Desk.all fun k =>
  (K.desk k).fixing (P := Pub (K.guard k) (x.2 k)) K.second (fun _ a => (a.1, x.2 k)) (fun π d => (d.1, π.1.1)) (fun π a => (a, π.1.2.1)) (·.1.2.2) (K.desk k).admits
abbrev toy := lone K.model K.second (K.deskAt x) K.verdictOf K.pieces K.trees K.leaves
structure Above where
  string : List Bytes
  guards : ∀ k, (K.guard k).Made
  theirs : Fin K.n → Bytes
  (mine last : Bytes)
  data : Data
  files : List ProofFiles
variable (form : ∀ k m, List Bytes → Bytes → Data → Data → Rounds ℕ ((K.desk k).Q m).Outcome) (any : K.model.Made × ∀ k, Pub (K.guard k) (x.2 k))
def veil : Veil (K.toy x).face K.face where
  State := K.Above
  start c p := (each fun k => (K.guard k).make K.trees K.leaves (x.2 k)).bind fun g => (each fun k => (said (K.guard k).part.indexLength (posted (g k).2)).asExperimentStep).bind fun s =>
    (do pure (c, (p.1, fun k => posted (g k).2), ⟨← drawString K.pieces, g, s, ← said K.model.part.indexLength p.1, ← said 0 (p.2 0), dataIn K.model.part.indexLength p.1, []⟩) : DA _).asExperimentStep
  laid _ _ := none
  name σ := named false σ.last
  call σ b := some ⟨⟨0, b.mode.1, b.mode.2, .of (any.2 _) (σ.guards _) (σ.theirs b.mode.1)⟩, b.members⟩
  batch σ b o := o.elim (.done ((b.mode, (CodeToy.Argument.noFiles, [], default), []), σ)) fun y => let g := σ.guards b.mode.1
    (K.mending false form x b.mode σ.string any.1 g (σ.data, g.2.data 1) σ.mine (σ.theirs b.mode.1) σ.last y.2.1.1.batch).asExperimentStep.bind fun r =>
      let f := { y.2.1.1 with batch := r.1, safeguardCommitment := g.2.commitment, safeguardWeights := g.2.weightsFile, safeguardNames := g.2.namesFile 1 }
      .done ((b.mode, (f, y.2.1.2), y.2.2), { σ with files := σ.files ++ [f] })
  ask _ t a := some (t, a)
  part σ t _ p := .done (p.map fun q => (σ.files.getD t CodeToy.Argument.noFiles, q.2), σ)
abbrev Hollow : Type := (Fin 1 → (empty K.second).Made) × Bytes
def hollows : RA K.Hollow := (each fun _ : Fin 1 => (empty K.second).make K.trees K.leaves ()).bind fun e => (said 0 (posted (e 0).2)).asExperimentStep.bind fun D => .done (e, D)
def above (h : Hash) (y : K.Kept) (D : Bytes) : K.Above :=
  ⟨y.1, y.2.2, fun k => (said (K.guard k).part.indexLength (posted (y.2.2 k).2)).evaluate h, (said K.model.part.indexLength (posted y.2.1.2)).evaluate h, D, dataIn K.model.part.indexLength (posted y.2.1.2), []⟩
variable {K x} in
def Above.kept (σ : K.Above) (y : (K.toy x).Kept) : K.Kept := (σ.string, y.2.1, σ.guards)
/-- Party and toy hold what one start made. -/
def Sound (h : Hash) (z : K.model.Root) (v : K.Hollow) (σ : K.Above) (y : (K.toy x).Kept) : Prop := σ = { K.above h (σ.kept y) v.2 with files := σ.files } ∧ y = (σ.string, y.2.1, v.1) ∧
  K.model.At h z y.2.1 ∧ (∀ k, (K.guard k).At h (x.2 k) (σ.guards k)) ∧ v ∈ (K.hollows.run h).support
variable {K x} {bounds sizes once asks} (good : K.Good x bounds sizes once asks)
include good
theorem veil_start (z) {c : Star.Layer (K.toy x).face} {a} (φ : (K.toy x).Kept → c.State) (e : a.run h = (((K.toy x).begin (z, fun _ => ())).run h).map fun y => (y.shown.1, y.shown.2, φ y)) (none : ∀ y, c.laid (φ y) = fun _ => none) :
    ((K.veil x form any).world c a).start.run h = (K.hollows.run h).bind fun v => ((K.begin (z, x.2)).run h).map fun y => (y.shown.1, y.shown.2, ((K.above h y v.2, φ (y.1, y.2.1, v.1)) : (K.veil x form any).State × c.State)) := by
  simp only [Veil.world, Ride.run_bind, e, PMF.bind_map, comp_def, none, values_none, veil, begin, hollows, run_step, each_sure, PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, evaluate_bind, evaluate_pure]
  rw [PMF.bind_comm]; rfl
theorem sound_start {z v y} (m : v ∈ (K.hollows.run h).support) (u : y ∈ ((K.begin (z, x.2)).run h).support) : K.Sound x h z v (K.above h y v.2) (y.1, y.2.1, v.1) := by
  obtain ⟨a, p, u⟩ := mem_bind u; obtain ⟨g, q, u⟩ := mem_bind u; obtain ⟨s, -, rfl⟩ := mem_map_run u
  exact ⟨rfl, rfl, Store.at_make good.model p, fun k => Store.at_make (good.guard k) (mem_each q k), m⟩
/-- One batch, above and below. -/
theorem Sound.batch {z v σ y} (k : K.Sound x h z v σ y) (m : K.Mode) (t) (long : ∀ i, i.1 ≠ 0 → (Prod.snd t i).length = 32) (l seals retry) : let m' : (K.toy x).Mode := ⟨0, m.1, m.2, .of (any.2 _) (σ.guards _) (σ.theirs m.1)⟩; let g := σ.guards m.1
    let whole := (writeOn (K.protocol m) (K.lengths m.1) (y.2.1.2, g.2) σ.string (K.prover (z, x.2) (σ.kept y) m t l) seals retry).evaluate (under h false v.2)
    let cut := (writeOn ((K.toy x).protocol m') ((K.toy x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((K.toy x).prover (z, fun _ => ()) y m' t l) seals retry).evaluate h
    cut.2 = whole.2 ∧ whole.1 = onto y.2.1.2 g.2 whole.1.batch ∧ (cut.1.batch.drop 2).take 32 = (whole.1.batch.drop 2).take 32 ∧
    (K.mending false (fun k => (good.formed k).form) x m σ.string any.1 g (σ.data, g.2.data 1) σ.mine (σ.theirs m.1) σ.last cut.1.batch).evaluate h = (whole.1.batch, some whole.2.2) := by
  obtain ⟨e, f, a, g, hv⟩ := k
  obtain ⟨w, p, u⟩ := mem_bind hv; rw [step_map, PMF.mem_support_pure_iff] at u; subst u
  obtain ⟨d, -, q⟩ := mem_bind (mem_each p 0); rw [step_map, PMF.mem_support_pure_iff] at q
  obtain ⟨T, junk⟩ := empty_trees (h := h) K.second d
  obtain ⟨s, gs, th, mi, la, da, fi⟩ := σ; obtain ⟨_, r, _⟩ := y; cases f
  simp only [above, Above.kept, Above.mk.injEq, true_and, and_true, heq_eq_eq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  replace g : (K.guard m.1).At h (x.2 m.1) (gs m.1) := g m.1
  have fit : (K.guard m.1).Fit (x.2 m.1) (gs m.1).1.1 ((gs m.1).2.data 1) := g.1 ▸ ((good.guard m.1).made _ _).1
  have da : dataIn K.model.part.indexLength (posted r.2) = r.2.data 1 := a.1 ▸ good.model.read _ _
  have := mend_on good false (z, x.2) (s, r, gs) m t l a g long K.model.part K.second _ (w 0).2 (T := T) (by rw [q]; exact junk) ((K.desk m.1).seat m.2 (z, x.2 m.1) t.1 l) seals retry rfl
  dsimp only
  rw [Pub.of, dif_pos ⟨fit, length_said ..⟩, da]
  exact this
theorem Sound.prove {z v σ y} (k : K.Sound x h z v σ y) (m : K.Mode) (t) (long : ∀ i, i.1 ≠ 0 → (Prod.snd t i).length = 32) (l) : let m' : (K.toy x).Mode := ⟨0, m.1, m.2, .of (any.2 _) (σ.guards _) (σ.theirs m.1)⟩; let g := σ.guards m.1
    let cut := (proveOn ((K.toy x).protocol m') ((K.toy x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((K.toy x).prover (z, fun _ => ()) y m' t l)).evaluate h
    ∃ batch out, (proveOn (K.protocol m) (K.lengths m.1) (y.2.1.2, g.2) σ.string (K.prover (z, x.2) (σ.kept y) m t l)).evaluate (under h false v.2) = (fun slot => ({ onto y.2.1.2 g.2 batch with client := (cut slot).1.client }, (cut slot).2)) ∧
      ((cut 0).1.weights = y.2.1.2.weightsFile ∧ (cut 0).1.names = y.2.1.2.namesFile 1) ∧ (((cut 0).1.batch.drop 2).take 32 = (batch.drop 2).take 32) ∧
      (K.mending false (fun k => (good.formed k).form) x m σ.string any.1 g (σ.data, g.2.data 1) σ.mine (σ.theirs m.1) σ.last (cut 0).1.batch).evaluate h = (batch, some out) := by
  have sealed := (lets (h := h)).2
  have seals : ((List.range (K.protocol m).slots).mapM fun slot => (K.protocol m).seals ((K.prover (z, x.2) (σ.kept y) m t l).seat slot) zeros).evaluate (under h false v.2) = DeterministicOracleAlgorithm.evaluate h _ :=
    Only.same (only_mapM fun _ _ => (only_hash (sealed 23 (by simp) _)).bind ((only_hash (sealed 6 (by simp) _)).bind ((only_hash (sealed 26 (by simp) _)).bind ((only_hash (sealed 24 (by simp) _)).bind (only_pure _)))))
  obtain ⟨a, b, c, d⟩ := k.batch any good m t long l (List.map (fun (request, name, verdict) => request ++ name ++ verdict) (DeterministicOracleAlgorithm.evaluate h
    ((List.range (K.protocol m).slots).mapM fun slot => (K.protocol m).seals ((K.prover (z, x.2) (σ.kept y) m t l).seat slot) zeros))) true
  refine ⟨_, _, ?_, ?_, ?_, Eq.trans ?_ d⟩ <;> simp only [proveOn, evaluate_bind, evaluate_pure]
  · rw [seals]; funext slot; erw [congrArg (·.1) a]; refine Prod.ext ?_ rfl; dsimp only; conv_lhs => erw [b]
    rfl
  · simp only [writeOn, evaluate_bind, evaluate_pure]; exact ⟨trivial, rfl⟩
  exacts [c, rfl]
omit good in
theorem Sound.files {z v σ y} (k : K.Sound x h z v σ y) (files) : K.Sound x h z v { σ with files } y := ⟨congrArg ({ · with files }) k.1, k.2⟩
omit good in
theorem Sound.last {z v σ y} (k : K.Sound x h z v σ y) : σ.last = v.2 ∧ y.1 = σ.string := ⟨congrArg (·.last) k.1, congrArg (·.1) k.2.1⟩
omit good in
theorem hollows_avoid : Avoids h (¬First ·) K.hollows := (Avoids.each fun _ => empty_avoids ..).bind fun _ _ => (Avoids.step Guard.only_said).map _
omit good in
theorem relaid {α β : Type} (f : ProofFiles → α → β) {l : List α} {files : List ProofFiles} (e : files.length = l.length) (a g d) :
    ((l ++ [a]).mapIdx fun i u => f ((files ++ [g]).getD i d) u) = (l.mapIdx fun i u => f (files.getD i d) u) ++ [f g a] := by
  rw [List.mapIdx_concat, ← e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  exact congrArg (· ++ _) (List.ext_getElem (by simp) fun i u _ => by simp only [List.getElem_mapIdx]; rw [List.getD_append _ _ _ _ (by simpa [e] using u)])
/-- **Party and toy are the service.** -/
theorem mirror_real (limits) : let s := (K.toy x).service (x.1, fun _ => ()); let W' := (K.veil x (fun k => (good.formed k).form) any).world (plainly s) s.start
    Below (K.service x).world W' limits 0 ∧ Below W' (K.service x).world limits 0 := by
  intro s W'
  refine mirrored (W := (K.service x).world) (W' := W') (d := K.hollows) (ι := fun v => named false v.2) (fun _ => names _ _) (fun _ => hollows_avoid)
    (fun u => (u.1.kept u.2.1, u.2.2.mapIdx fun i a => (u.1.files.getD i CodeToy.Argument.noFiles, a.2))) (fun h v u => K.Sound x h x.1 v u.1 u.2.1 ∧ u.1.files.length = u.2.2.length) (fun _ => ⟨rfl, rfl⟩) (fun h => ?_) ?_
  · refine ⟨_, veil_start _ any good x.1 (c := plainly s) (·, []) (Ride.run_map ..) fun _ => rfl, fun v m => ⟨?_, fun _ u => ?_⟩⟩
    · exact (PMF.map_comp ..).trans (Eq.symm ((Ride.run_map ..).trans (congrArg _ (Guard.begin_same good ..))))
    · obtain ⟨y, p, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact ⟨sound_start good m p, rfl⟩
  rintro h v ⟨σ, y, bitChecks⟩ ⟨k, len⟩
  refine ⟨fun z => ?_, fun b _ => ?_, fun t _ => ?_⟩
  · exact ⟨(PMF.pure_map ..).trans (congrArg (fun D => PMF.pure (h (named false D z), _)) k.last.1), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ ⟨k, len⟩⟩
  · obtain ⟨m, members⟩ := b
    have quiet := withSalts_noQuery ((good.desk m.1).quiet m.2) K.trees K.leaves 40
    simp only [W', s, Veil.world, plainly, Service.world, service, veil, Option.elim, values_none, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    erw [run_quiet (under h false v.2) h _ quiet]
    refine ⟨(PMF.map_bind ..).trans (bind_on fun t u => (PMF.pure_map ..).trans (congrArg _ ?_)), fun _ u => ?_⟩; swap
    · obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; rw [(PMF.mem_support_pure_iff ..).1 u]; exact ⟨k.files _, by simp [len]⟩
    obtain ⟨batch, out, a, b, c, d⟩ := k.prove any good m t (reel_long ((good.desk m.1).quiet m.2) u) (Desk.texts (members.map (·.1)))
    erw [a, d]
    simp only [Prod.map, id, b, c]
    exact Prod.ext rfl (Prod.ext rfl (relaid (fun f (a : ProofFiles × List Bytes × List Report) => (f, a.2)) len ..))
  · simp only [W', s, Veil.world, plainly, Service.world, service, veil, Option.elim, values_none, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    exact ⟨(PMF.pure_map ..).trans (congrArg (fun p => PMF.pure (p, _)) (List.getElem?_mapIdx (f := fun i (a : ProofFiles × List Bytes × List Report) => (σ.files.getD i CodeToy.Argument.noFiles, a.2))).symm), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ ⟨k, len⟩⟩
omit good in
theorem laid_seals {K : Keys V Report} {σ : K.Drafts} (k : ∀ y, σ.1 y ≠ none → Seal y) : (∀ m d r t y, (K.fitting σ m d r t).2.2.1 y ≠ none → Seal y) ∧ ∀ t r, ∀ u ∈ ((K.opening σ t r).run h).support, ∀ y, u.2.1 y ≠ none → Seal y := by
  have all (p : List (Bytes × Digest)) (a : ∀ q ∈ p, Seal (HashCore.bitsOfBytes q.1)) y (c : programAll σ.1 p y ≠ none) : Seal y := (program_some _ _ _ c).elim (k y) fun m => let ⟨q, u, e⟩ := List.mem_map.1 m; e ▸ a q u
  refine ⟨fun m d r t => all _ fun q u => ?_, fun t r u m => ?_⟩
  · obtain ⟨slot, -, u⟩ := List.mem_flatMap.1 u
    generalize e : List.lookup slot _ = o at u
    rcases o with _ | _ | w; · cases u
    · cases u
    obtain ⟨⟨⟨r, c⟩, s⟩, -, e⟩ := List.mem_map.1 (KL.mem_of_lookup e); cases c; · cases e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 (Prod.mk.inj e).2; cases e
    rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [⟨23, by simp, _, rfl⟩, ⟨6, by simp, _, rfl⟩]
  unfold opening at m; split at m
  iterate 2 exact (PMF.mem_support_pure_iff ..).1 m ▸ k
  obtain ⟨z, p, rfl⟩ := mem_map_run m; obtain ⟨_, -, p⟩ := mem_bind p; obtain ⟨_, -, rfl⟩ := mem_map_run p
  refine all _ fun q u => (List.mem_append.1 u).elim (fun u => ?_) fun u => ?_
  · rw [List.map_map] at u; obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; exact ⟨24, by simp, _, rfl⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; exact ⟨26, by simp, _, rfl⟩
omit good in
/-- A draft of the toy, with the woven file. -/
def lifted (f : ProofFiles) (d : Draft (K.toy x).Outcome) : Draft K.Outcome := ⟨f, d.root, ⟨⟨d.outcome.1.2.1, d.outcome.1.2.2.1⟩, d.outcome.2⟩, d.slot⟩
/-- **Party and the toy's simulator are the simulator's program at blank weights.** -/
theorem mirror_made (limits) : let L := K.toy x; let told := L.told (x.1, fun _ => ()); let P := L.program (K.model.blank, fun _ => ())
    let W := (K.program (K.model.blank, x.2)).world (K.told x); let W' := (K.veil x (fun k => (good.formed k).form) any).world (P.layer told) (P.begin told)
    Below W W' limits 0 ∧ Below W' W limits 0 := by
  intro L told P W W'
  let up (files : List ProofFiles) (l : List (Draft L.Outcome × Option (List Bytes))) := l.mapIdx fun i a => (lifted (files.getD i CodeToy.Argument.noFiles) a.1, a.2)
  refine mirrored (W := W) (W' := W') (d := K.hollows) (ι := fun v => named false v.2) (fun _ => names _ _) (fun _ => hollows_avoid)
    (fun u => ((u.1.kept u.2.1.1, u.2.1.2.1, up u.1.files u.2.1.2.2), u.2.2)) (fun h v u => K.Sound x h K.model.blank v u.1 u.2.1.1 ∧ u.1.files.length = u.2.1.2.2.length ∧ ∀ y, u.2.1.2.1 y ≠ none → Seal y) (fun _ => ⟨rfl, rfl⟩) (fun h => ?_) ?_
  · refine ⟨_, veil_start _ any good _ (c := P.layer told) (fun y => ((y, fun _ => none, []), [])) ((Ride.run_map ..).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..))) fun _ => rfl, fun v m => ⟨?_, fun _ u => ?_⟩⟩
    · exact (PMF.map_comp ..).trans (Eq.symm ((Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans (congrArg _ (Guard.begin_same good ..)))).trans (PMF.map_comp ..))))
    · obtain ⟨y, p, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact ⟨sound_start good m p, rfl, fun _ c => absurd rfl c⟩
  rintro h v ⟨σ, ⟨y, table, drafts⟩, heard⟩ ⟨k, len, sealed⟩
  refine ⟨fun z => ?_, fun b _ => ?_, fun t _ => ?_⟩
  · have e : table (named false v.2 z) = table z := by
      by_cases f : First z; swap; · rw [(names ..).off z f]
      have none y (f : First y) : table y = none := by_contra fun c => first_open f (sealed y c)
      rw [none _ f, none _ ((names ..).keeps z f)]
    simp only [W, W', Veil.world, Star.Layer.world, run_ask]
    exact ⟨(PMF.pure_map ..).trans (congrArg (fun d => PMF.pure (d, _)) (show (table (named false σ.last z)).getD (h (named false σ.last z)) = (table z).getD _ by rw [k.last.1, e])), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ ⟨k, len, sealed⟩⟩
  · obtain ⟨m, members⟩ := b
    have quiet := (good.desk m.1).quiet m.2
    have blind {α : Type} {d : DA α} {T} (o : Only h (¬Seal ·) d) (s : ∀ y, T y ≠ none → Seal y) : d.asExperimentStep.run (hashWithValues T h) = PMF.pure (d.evaluate h) :=
      ((Avoids.step o).values fun y n => by_contra fun c => n (s y c)).trans (run_step ..)
    simp only [W, W', P, Veil.world, Star.Layer.world, Program.layer, program, veil, Option.elim, run_withValues, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    have blind' m d r t f z a b c e g i j k l := blind (d := K.mending false f z a b c e g i j k l) (T := (L.fitting (table, drafts) m d r t).2.2.1) mend_open ((laid_seals (h := h) (σ := (table, drafts)) sealed).1 m d r t)
    simp only [blind', PMF.pure_bind]
    erw [draft_law (K := L) (by exact quiet), draft_law quiet]
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    refine ⟨(PMF.map_bind ..).trans (congrArg _ (funext fun t => (PMF.map_bind ..).trans (bind_on fun s u => (PMF.map_bind ..).trans (congrArg _ (funext fun drawn => (PMF.pure_map ..).trans (congrArg _ ?_)))))), fun _ u => ?_⟩; swap
    · obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u
      rw [(PMF.mem_support_pure_iff ..).1 u]; exact ⟨k.files _, by simp [fitting, len], (laid_seals (h := h) (σ := (table, drafts)) sealed).1 _ _ _ _⟩
    obtain ⟨a, b, -, d⟩ := k.batch any good m (t, s) (fun i n => (length_tableOver u).trans (if_neg n)) [] ((List.range (K.protocol m).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (digestIn (drawn (4 * slot + kind)) 0)) false
    let d' := L.drafted h (K.model.blank, fun _ => ()) y ⟨0, m.1, m.2, .of (any.2 _) (σ.guards _) (σ.theirs m.1)⟩ (t, s) drawn
    let d₀ := K.drafted (under h false v.2) (K.model.blank, x.2) (σ.kept y) m (t, s) drawn
    have e : d₀ = lifted (onto y.2.1.2 (σ.guards m.1).2 d₀.files.batch) d' := by
      simp only [d₀, d', drafted, lifted]; erw [← congrArg (·.1) a, ← congrArg (·.2) a, ← b]; rfl
    have w : d'.files.weights = y.2.1.2.weightsFile ∧ d'.files.names = y.2.1.2.namesFile 1 ∧ d'.files.client = [] := by simp only [d', drafted, writeOn, evaluate_bind, evaluate_pure]; exact ⟨trivial, rfl, trivial⟩
    simp only [d₀, d'] at e w
    erw [d, e]
    simp only [Prod.map, id]
    erw [w.1, w.2.1, w.2.2]
    exact Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl (relaid (fun f (a : Draft L.Outcome × _) => (lifted (K := K) f a.1, a.2)) len ..))) rfl)
  · simp only [W, W', P, Veil.world, Star.Layer.world, Program.layer, program, veil, Option.elim, run_withValues, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    cases heard[t]?
    · exact ⟨(congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..), fun _ u => (PMF.mem_support_pure_iff ..).1 ((PMF.pure_bind ..) ▸ u :) ▸ ⟨k, len, sealed⟩⟩
    rename_i r
    simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, run_quiet _ h _ (Guard.opening_quiet ..)]
    refine ⟨?_, fun _ u => ?_⟩; swap
    · obtain ⟨w, p, u⟩ := (PMF.mem_support_bind_iff ..).1 u; rw [(PMF.mem_support_pure_iff ..).1 u]
      refine ⟨k, len.trans ?_, (laid_seals (σ := (table, drafts)) sealed).2 _ _ w p⟩
      unfold opening at p; split at p
      iterate 2 rw [(PMF.mem_support_pure_iff ..).1 p]
      obtain ⟨_, -, rfl⟩ := mem_map_run p; exact List.length_set.symm
    simp only [opening, up, List.getElem?_mapIdx]
    rcases drafts[t]? with _ | ⟨d, _ | _⟩ <;> simp only [Option.map, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map, Ride.run_bind, PMF.bind_bind, PMF.map_bind]
    exacts [rfl, congrArg _ (funext fun z => congrArg (fun l => PMF.pure (_, (_, _, l), _)) (List.mapIdx_set ..)), rfl]
theorem veil_fair : (K.veil x (fun k => (good.formed k).form) any).Fair true (Guard.cost K sizes once asks + 2 * K.n) (fun b => (K.toy x).admits b.mode (b.members.map (·.1))) fun b => K.admits b.mode (b.members.map (·.1)) where
  start _ _ := qb_mono _ (ManyProofsKit.qb_bind (qb_each fun j => (good.guard j).asks _) fun _ => ManyProofsKit.qb_bind (qb_each fun _ => FewAlg.queryBound (few_statement ..)) fun _ => FewAlg.queryBound (Q := Any) (n := once.start + 4)
    (step (few_strings _) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => done trivial) (by have := good.pieces; omega)) (by have := good.pieces; omega)) (by have := good.pieces; omega))) (by unfold Guard.cost; nlinarith)
  batch σ b shown := by
    cases shown; · trivial
    exact qb_done (qb_mono _ (FewAlg.queryBound (few_mend fun _ => (good.formed _).costs ..)) (by unfold Guard.cost; omega)) _
  part _ _ _ _ := trivial
  call _ _ k := ⟨fun _ => rfl, by rintro _ ⟨⟩; exact k⟩
  ask := by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩
omit any
/-- **The step for the weights.** -/
theorem at_model {b} (few : b ≤ bounds.serves) (some : Nonempty (Fin K.n)) (q p) : Below (K.service x).world ((K.program (K.model.blank, x.2)).world (K.told x)) ⟨K.admits, b, q, p⟩ (loneError bounds sizes once asks b (q + (b + 1) * (Guard.cost K sizes once asks + 2 * K.n))) := by
  have made (A : Store) (y) : Nonempty A.Made := ⟨((A.make K.trees K.leaves y).run fun _ => default).support_nonempty.some⟩
  let any : K.model.Made × ∀ k, Pub (K.guard k) (x.2 k) := ⟨(made _ x.1).some, fun k => let a := (made _ (x.2 k)).some; ⟨(a.1.1, _, List.replicate 96 0), ((good.guard k).made (h := fun _ => default) _ a.1).1, List.length_replicate⟩⟩
  have ne := good.names.1; have name := good.names.2
  have g := Desk.Good.all (B := fun k => (K.desk k).fixing (P := Pub (K.guard k) (x.2 k)) K.second (fun _ (a : _ × Unit) => (a.1, x.2 k)) (fun π (d : _ × Unit) => (d.1, π.1.1)) (fun π a => (a, π.1.2.1)) (·.1.2.2) (K.desk k).admits)
    (copies := (K.toy x).copies 0) (fun k => (good.desk k).fixing (Runs' := fun v => K.Runs x k v.back) (fun π => ((K.guard k).copy (x.2 k) π.1.1).2)
      (fun _ _ _ => by simp [copies, Store.copy, List.lookup_cons, name, beq_false_of_ne ne]) (fun _ _ _ n c => by simp [copies, Store.copy, List.lookup_cons, name, beq_false_of_ne c]) fun _ => id) (good.desk some.some).quick
    (Runs' := fun v => (v.x.1 = x.1 ∧ (K.deskAt x).admits v.batch.mode (v.batch.members.map Prod.fst) ∨ v.x.1 = K.model.blank ∧ v.batch.members = []) ∧ Coins K.pieces.length v.string ∧ K.model.Fit v.x.1 v.d.1 v.a ∧ v.b = ([], []))
    fun v ⟨r, c, f, _⟩ => ⟨r.elim (fun r => .inl ⟨Prod.ext r.1 rfl, r.2⟩) fun r => .inr ⟨.inl (Prod.ext r.1 rfl), r.2⟩, c, f, v.batch.mode.2.2.2.1⟩
  have lone := alone (B := K.deskAt x) (x := x.1) (z := K.model.blank) ⟨good.model, g.some, ne, good.pieces, (good.some some.some).map fun m => ⟨some.some, m, any.2 _⟩⟩ few (q + (b + 1) * (Guard.cost K sizes once asks + 2 * K.n)) p
  let s := (K.toy x).service (x.1, fun _ => ())
  have near := Veil.near (c := plainly s) (a := s.start) (veil_fair any good) lone
  have := ((mirror_real any good _).1.trans near).trans (mirror_made any good _).2
  rwa [zero_add, add_zero] at this
omit good in
/-- The error: one step for the weights and two for each safeguard. -/
def _root_.FlashProve.Compiler.Keys.error (K : Keys V Report) (bounds : HidingBounds) (sizes once : ProverSizes) (asks b q : ℕ) : ℝ≥0∞ :=
  loneError bounds sizes once asks b (q + (b + 1) * (Guard.cost K sizes once asks + 2 * K.n)) + K.n * (2 * loneError bounds sizes once asks b (q + (b + 1) * Guard.cost K sizes once asks))
/-- **One copy of the weights under the keys of several safeguards hides all**, with one count of batches. -/
theorem hides {b} (few : b ≤ bounds.serves) (some : Nonempty (Fin K.n)) (q p) :
    (K.service x).world.SimulatedBy K.simulator (fun b => PMF.pure (K.told x b)) ⟨K.admits, b, q, p⟩ (K.error bounds sizes once asks b q) := fun run => by
  let z (j : ℕ) : K.Secrets := (K.model.blank, fun k => if k.1 < j then (K.guard k).blank else x.2 k)
  have hops : ∀ j ≤ K.n, Below (K.service x).world ((K.program (z j)).world (K.told x)) ⟨K.admits, b, q, p⟩ (loneError bounds sizes once asks b (q + (b + 1) * (Guard.cost K sizes once asks + 2 * K.n)) + j * (2 * loneError bounds sizes once asks b (q + (b + 1) * Guard.cost K sizes once asks))) := fun j => by
    induction j with
    | zero => exact fun _ => by simpa [z] using at_model good few some q p
    | succ j ih =>
      intro lt
      have := (ih (Nat.le_of_lt lt)).trans (Guard.step (z := z j) (k := ⟨j, lt⟩) good rfl (if_neg (lt_irrefl j)) few q p)
      rw [show ((z j).1, update (z j).2 ⟨j, lt⟩ (K.guard _).blank) = z (j + 1) from Prod.ext rfl (funext fun k => by
        by_cases e : k = ⟨j, lt⟩; · subst e; simp [z]
        have : k.1 ≠ j := fun c => e (Fin.ext c)
        exact (update_of_ne e ..).trans (if_congr (by omega) rfl rfl))] at this
      exact fun run E => (this run E).trans_eq (by push_cast; ring)
  have := (hops K.n le_rfl).near run
  rw [show z K.n = K.blank from Prod.ext rfl (funext fun k => if_pos k.2), Program.lazy] at this
  exact this
end
end FlashProve.Compiler.Keys
