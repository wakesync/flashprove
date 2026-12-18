-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchKeyCommit.lean: the honest commitment to the model as a function of the record of its commit program, and what follows for functions and for the indexer's matrices.
Limits. One setup only; equal tables are a premise. The committer also reads its plan: the acts of the commit proof, the size of its tape and the number of salted trees. For one setup the last two follow the batch too. The number of trees drops out (KL/ArchKeyTrees); runs with other lengths must pick tapes of one size.
The state after the commitment also holds the draw for the block. No such law is stated for the block, whose last rows are picked by the string of the run's index. -/
import KL.ArchKeySame
import KL.FinalSets
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
variable {p : ℕ} [Big p]
theorem act_alike {G G' : Ground p} (pt : G.pt = G'.pt) (format : G.Format = G'.Format) (σ ρ m) : act G σ ρ m = act G' σ ρ m := by
  have e (τ) (P : Props) : P.Holds G τ 0 0 = P.Holds G' τ 0 0 := propext (and_congr_right fun _ => forall₂_congr fun d _ =>
    ⟨fun h => Debt.moved pt h fun x => format ▸ (x ▸ h : Debt.format.Holds G τ), fun h => Debt.moved pt.symm h fun x => format.symm ▸ (x ▸ h : Debt.format.Holds G' τ)⟩)
  cases m <;> first | rfl | skip
  rename_i f; cases f <;> simp only [act, ghostVal, Props.world, pt, e]
theorem prover_alike {cfg : Config} {certs} {G G' : Ground p} (pt : G.pt = G'.pt) (format : G.Format = G'.Format) {α : Type} {ω rand} {out : _ → _ → α} {keeps} : ∀ {acts ms z y y'}, run cfg ms z = some y → run { cfg with certs } ms z = some y' → Draws G G' ms →
    prover cfg G ω rand out keeps acts ms z = prover { cfg with certs } G' ω rand out keeps acts ms z
  | [], _, _, _, _, _, _, _ => rfl
  | .own .. :: _, _, _, _, _, a, b, k => funext₂ fun _ _ => by simp only [prover, prover_alike pt format a b k]
  | .know .. :: _, _, _, _, _, a, b, k | .hope _ :: _, _, _, _, _, a, b, k | .drop _ :: _, _, _, _, _, a, b, k | .next .. :: _, [], _, _, _, a, b, k => funext₂ fun _ _ => by simp only [prover, prover_alike pt format a b k]
  | .next .. :: _, m :: ms, z, _, _, a, b, k => funext₂ fun σ ρ => by
    simp only [run, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at a b
    obtain ⟨u, a, a'⟩ := a; obtain ⟨_, b, b'⟩ := b; obtain rfl := step_certs a b
    simp only [prover, a, b, Option.getD_some, prover_alike pt format a' b' fun m => k (.tail _ m), act_alike pt format]
    cases m <;> first | rfl | simp only [make_congr (k (.head _))]
/-- What the committer reads beside the record: the acts of its two attempts by branch, the size of its tape, and the number of salted trees. -/
structure CommitPlan where
  acts : Bool → List Plan
  (slots size trees : ℕ)
def CommitPlan.plans (plan : CommitPlan) : Plans := let view : View := ⟨[], [], [], ([], []), [], [], []⟩; ⟨plan.acts, fun _ => [], [], [], view, view, plan.slots, plan.size, 0, 0, 0⟩
namespace System
/-- The model's committer at a tape and a table of salts. -/
def committer (M : System p) (H : Plans) (W : Witness M) (w : M.Weights) (tape : M.Drawn H) (salts : Salts) : (M.scheme.dress M.schemeLayout).salted.Prover :=
  (Iop.Scheme.Prover.dress (scheme := M.scheme) ⟨w, M.tailOf _ tape 0, fun _ _ => column M.rows (M.wordOf (M.tailOf _ tape 1) w.1), fun _ => M.attemptOnce _ W false w tape⟩ M.schemeLayout).salted salts
def released (M : System p) (H : Plans) (W : Witness M) (w : M.Weights) (tape : M.Drawn H) (salts : Salts) (string : List Bytes) (h : Hash) : (Commitment × Bytes) × (List ℕ → ZMod p) × Salts :=
  let made := ((M.scheme.dress M.schemeLayout).salted.release string (M.committer H W w tape salts)).evaluate h; ((made.commitment, made.weightsFile), M.tailOf _ tape 0, salts)
theorem SameOnce.released {A B : System p} (k : SameOnce A B) (format : A.Format = B.Format) (a : A.Runs) (b : B.Runs) {H H' : Plans} (acts : H.offline = H'.offline) (slots : H.slots = H'.slots) (size : H.size = H'.size)
    {W W' w w'} (same : Subtype.val w = Subtype.val w') (tables : W.branch w = W'.branch w' ∧ W.once w = W'.once w') {tape tape'} (drawn : tape ≍ tape') (salts s s' h) : A.released H W w tape salts s h = B.released H' W' w' tape' salts s' h := by
  obtain ⟨-, y⟩ := k.ofRuns a b
  have draws := @k.draws false; replace a := a false; replace b := b false
  obtain ⟨⟩ := H; obtain ⟨⟩ := H'; cases acts; cases slots; cases size; cases drawn
  have tries second point : A.attemptOnce _ W false w tape second point = B.attemptOnce _ W' false w' tape second point := by
    have e := fun ω rand out keeps acts => @prover_alike _ _ (A.cfg false) B.certs A.toGround B.toGround k.pt format (Bytes × (ℕ → Bytes)) ω rand out keeps acts (A.offline second).moves (A.start false)
    obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k; cases format
    obtain rfl : w = w' := Subtype.ext same
    unfold attemptOnce; rw [← tables.1, ← tables.2]
    exact congrFun₂ (e _ _ _ _ _ (a second).choose_spec (b second).choose_spec (@draws second)) _ _
  replace tries := funext₂ tries
  have deaf (M : System p) H W w tape s : M.released H W w tape salts s h = M.released H W w tape salts [] h := rfl
  rw [deaf A, deaf B]
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k; cases format
  obtain rfl : w = w' := Subtype.ext same
  unfold System.released committer
  rw [tries, y]
  refine congrArg (fun made : Release ℕ => ((made.commitment, made.weightsFile), _, salts)) ?_
  rfl
end System
namespace CommitKey
variable (key : CommitKey) (plan : CommitPlan) (tables : ℕ × Leaves (ZMod p128)) (weights : key.Weights) (h : Hash)
def witness (tag : Bytes) : Witness (key.system.model.tagged tag) := ⟨fun _ => tables.1, fun _ => tables.2, nofun, nofun, weights, nofun, nofun⟩
/-- **Step 4 for the model**, at a tape and a table of salts: commitment, commit proof and coins. The tables are the branch and the witness of the commit proof. -/
def commitAt (tape : Tape p128 plan.slots plan.size) (salts : Salts) : Keyed.Sealed × Bytes × (List ℕ → ZMod p128) × Salts :=
  let A := key.system.model; let made := (A.indexerOnce key.half.indexFrame).evaluate h
  let tag := if A.once.near.isSome then made.tag.1 else []; let out := (A.tagged tag).released plan.plans (key.witness tables weights tag) weights tape salts [] h
  let file := Keyed.cut (Keyed.headLength key.model.committed) out.1
  (file.1, (Keyed.Once.pasted key.model.committed [] (key.at h, made) file.1 file.2).evaluate h, out.2)
/-- Its law, for a uniform tape and uniform salts. -/
def commitLaw : PMF (Keyed.Sealed × Bytes × (List ℕ → ZMod p128) × Salts) :=
  (PMF.uniformOfFintype _).bind fun tape => ((withSalts (.done ()) plan.trees (2 ^ 35) 32).run h).map fun drawn => key.commitAt plan tables weights h tape drawn.2
end CommitKey
namespace Arch
open KL.Final KL.Klv KL.Bridge KL.Ends
open CommitAndProve.Architecture (Budget)
open Keyed.OneSetup (PublicParameters)
variable [Lifetime]
/-- The plan of the model's committer in these public parameters. -/
def commitPlan (pp : PublicParameters) : CommitPlan := let H := Guarded.plansOf pp.files.kernel pp.planned false; ⟨H.offline, H.slots, H.size, pp.trees⟩
namespace Proof
omit [Lifetime] in
theorem pasted_deaf {Secret : Type} (part : Committed ℕ Secret) (key : CommitKey) (h h' pieces) {made made' : Paths.Indexed Tag} (same : key.system.model.once.near.isSome → made = made') (cm proof) :
    (Keyed.Once.pasted part pieces (key.at h', made) cm proof).evaluate h = (Keyed.Once.pasted part [] (key.at h', made') cm proof).evaluate h := by
  have z : (drawString []).evaluate h = [] := rfl
  have k : ∀ x ∈ key.at h', made = made' ∧ ∀ s, x.rounds s = x.rounds [] := fun x m => by obtain ⟨a, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m; exact ⟨same a, fun _ => rfl⟩
  generalize key.at h' = K at k
  cases K; · rfl
  simp only [Keyed.Once.pasted, Option.elim_some, evaluate_bind, evaluate_pure, z, Paths.Once.paste, Paths.Once.rewrite, (k _ rfl).1, (k _ rfl).2 ((drawString pieces).evaluate h)]
omit [Lifetime] in
theorem salted {α β γ : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (trees h) (g : α → Salts → γ) : ((withSalts (CodeToy.uniform (α × β)) trees (2 ^ 35) 32).run h).map (fun x => g x.1.1 x.2) =
    (PMF.uniformOfFintype α).bind fun a => ((withSalts (.done ()) trees (2 ^ 35) 32).run h).map fun x => g a x.2 := by
  have u : (CodeToy.uniform (α × β)).run h = PMF.uniformOfFintype _ := CodeToy.map_uniform _
  have d {δ} (x : δ) : (RandomizedOracleAlgorithm.done x).run h = PMF.pure x := rfl
  simp only [withSalts, bind, pure, through_run_bind, u, d, uniform_pair, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, Function.comp_def, PMF.bind_const]
omit [Lifetime] in
theorem closing {K : CommitKey} {plan : CommitPlan} {tables w h tape salts} {part : Committed ℕ K.Weights} (e : part = K.model.committed) {x y} : let A := K.system.model; let made := (A.indexerOnce K.half.indexFrame).evaluate h
    let tag := if A.once.near.isSome then made.tag.1 else []; (x, y) = (A.tagged tag).released plan.plans (K.witness tables w tag) w tape salts [] h → ∀ {make : DeterministicOracleAlgorithm (Bool → Paths.Indexed Tag)},
    (A.once.near.isSome → make.evaluate h false = made) → ∀ pieces, let file := Keyed.cut (Keyed.headLength part) x
    (file.1, (make.bind fun made => Keyed.Once.pasted part pieces (K.at h, made false) file.1 file.2).evaluate h, y) = K.commitAt plan tables w h tape salts := by
  intro A made tag out make same pieces file
  subst e
  rw [CommitKey.commitAt, ← out, through_evaluate_bind, pasted_deaf _ K h h _ same]
omit [Lifetime] in
theorem sameOnce (setup : Final.Setup) : let S : Guarded p128 := setup.kernel; let A := setup.modelKey.system.model; S.model.SameOnce A ∧ S.model.Runs ∧ A.Runs := by
  intro S A; have yes := Final.Proof.keyed setup
  exact ⟨⟨rfl, rfl, rfl, rfl, fun l s => by have := @CommitKey.draws _ _ _ (tries_mem setup.schedules.model l s) setup.schedules.model 0 setup.meaning.Format S.toGround setup.modelKey.system.toGround rfl rfl; cases l <;> exact @this⟩,
    (System.runs (Guarded.sides yes).1 :), CommitKey.of_runs yes false⟩
variable {pp : PublicParameters} {passes : Passes pp} (rule : Rule passes) (weights : pp.files.Weights) (h : Hash)
theorem released (made a) : let P := Keyed.Once.OneSetup.provider rule made; let K := pp.files.modelKey; let tables := rule.model weights; let tag := Guarded.tagsOf pp.files.kernel made false
    ((P.releaseModel weights a).evaluate h, P.modelCoins weights a) = (K.system.model.tagged tag).released (commitPlan pp).plans (K.witness (tables.branch weights, tables.once weights) weights tag) weights a.1.1 a.2 [] h := by
  intro P K tables tag
  let S : Guarded p128 := pp.files.kernel; obtain ⟨k, runs, runs'⟩ := sameOnce passes.toPasses.setup
  let W : Witness (S.model.tagged tag) := { tables with }
  have out : ((P.releaseModel weights a).evaluate h, P.modelCoins weights a) = (S.model.tagged tag).released (S.plansOf pp.planned false) W weights a.1.1 a.2 ((drawString S.index.pieces).evaluate h) h :=
    Prod.ext ((evaluate_bind ..).trans ((evaluate_bind ..).trans rfl)) rfl
  exact out.trans ((k.tagged tag).released rfl runs runs' rfl rfl rfl rfl ⟨rfl, rfl⟩ .rfl a.2 _ [] h)
attribute [local irreducible] CommitKey.commitAt CommitKey.at Keyed.cut Keyed.Once.pasted System.released System.indexerOnce in
theorem finished (a) : let made := pp.files.outer.make.evaluate h; let P := Keyed.Once.OneSetup.provider rule made; let K := pp.files.modelKey; let tables := rule.model weights
    let file := Keyed.cut (Keyed.headLength pp.files.tagged.model) ((P.releaseModel weights a).evaluate h)
    (file.1, (pp.files.outer.make.bind fun made => Keyed.Once.pasted (N := ℕ) pp.files.tagged.model pp.files.kernel.index.pieces (K.at h, made false) file.1 file.2).evaluate h, P.modelCoins weights a) =
      K.commitAt (commitPlan pp) (tables.branch weights, tables.once weights) weights h a.1.1 a.2 := by
  intro made P K tables
  let S : Guarded p128 := pp.files.kernel; let A := K.system.model; obtain ⟨k, runs, runs'⟩ := sameOnce passes.toPasses.setup
  have same (has : A.once.near.isSome) : made false = (A.indexerOnce K.half.indexFrame).evaluate h := (Guarded.made_eq (S := S) (guard := false) has h).trans (congrArg (fun x : Bytes → _ => DeterministicOracleAlgorithm.evaluate h (x K.half.indexFrame)) (k.steps runs runs').2.1)
  have tag : S.tagsOf made false = if A.once.near.isSome then ((A.indexerOnce K.half.indexFrame).evaluate h).tag.1 else [] := if_ctx_congr .rfl (fun has => by rw [same has]) fun _ => rfl
  have part : pp.files.tagged.model = K.model.committed := (modelReadsItsKey passes.toPasses.setup).1.1
  have out := released rule weights h made a
  replace out := out.trans (congrArg (fun tag => (A.tagged tag).released (commitPlan pp).plans (K.witness (tables.branch weights, tables.once weights) weights tag) weights a.1.1 a.2 [] h) tag)
  exact closing (K := K) (plan := commitPlan pp) part out same _
end Proof
variable {pp pp' : PublicParameters} {passes : Passes pp} {passes' : Passes pp'} (rule : Rule passes) (rule' : Rule passes') (count count' : Budget Unit (Option Unit))
/-- The law of commitment, commit proof and coins in step 4, under the indexer's key (side_ofCommitFiles). -/
def committed (weights : pp.files.Weights) (f : Hash) : PMF (Keyed.Sealed × Bytes × (List ℕ → ZMod p128) × Salts) := (((steps rule count).commitModel ((), pp.files.modelKey.at (endRule.on f)) weights).run f).map (·.1)
attribute [local irreducible] CommitKey.commitAt CommitKey.at Keyed.cut Keyed.Once.pasted DeterministicOracleAlgorithm.evaluate in
/-- **The honest commitment to the model reads the commit files, the committer's plan and tables, and the hash function.** -/
theorem commit_ofCommitFiles (weights : pp.files.Weights) (f : Hash) : let tables := rule.model weights
    committed rule count weights f = pp.files.modelKey.commitLaw (commitPlan pp) (tables.branch weights, tables.once weights) weights (endRule.on f) := by
  intro tables
  rw [committed, CommitKey.commitLaw, ← Proof.salted (β := (Guarded.safe pp.files.kernel).Drawn (Guarded.plansOf pp.files.kernel pp.planned true))]
  simp only [CommitAndProve.Architecture.FromKeyed.argument, CommitAndProve.Architecture.FromKeyed.Rest.argument, CommitAndProve.Architecture.FromKeyed.rest, Keyed.Once.OneSetup.keyed, Keyed.CommitKeys.named, Keyed.CommitKeys.argument,
    Keyed.Indexed.argumentBy, Keyed.argument, Keyed.ruled, Keyed.Provider.behind, CommitAndProve.run_bind, RandomizedOracleAlgorithm.run_toCommitAndProve, run_underRule, bind, pure, through_run_bind, through_run_step, run_done,
    Keyed.Indexed.Proof.run_reading, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg₂ PMF.bind rfl (funext fun a => congrArg PMF.pure ?_)
  exact Proof.finished rule weights (endRule.on f) a
/-- **So two runs commit alike** to one vector, if they have the same commit files, plan and tables. -/
theorem oneCommitLaw (same : pp.files.modelKey = pp'.files.modelKey) (plan : commitPlan pp = commitPlan pp') (weights : pp.files.Weights) (weights' : pp'.files.Weights) (vector : weights.1 = weights'.1)
    (tables : ((rule.model weights).branch weights, (rule.model weights).once weights) = ((rule'.model weights').branch weights', (rule'.model weights').once weights')) (f : Hash) :
    committed rule count weights f = committed rule' count' weights' f := by
  have k {K K' : CommitKey} (e : K = K') (w : K.Weights) (w' : K'.Weights) (v : w.1 = w'.1) {P P' T T'} (a : P = P') (b : T = T') h : K.commitLaw P T w h = K'.commitLaw P' T' w' h := by subst e a b; rw [Subtype.ext v]
  exact (commit_ofCommitFiles rule count weights f).trans ((k same _ _ vector plan tables _).trans (commit_ofCommitFiles rule' count' weights' f).symm)
omit [Lifetime]
/-- **One frame, one model.** Setups with one frame of the weights, which equal commit files have, read the same tensors in a vector, short of a collision of the two layout texts that the frame names.
With one ending they also have one function, and agree on each request that both take. Short and long bf16 differ in the ending: there one vector has two functions. -/
theorem oneFunction (setup other : Final.Setup) (same : setup.modelKey = other.modelKey)
    (noCollision : let a := reading setup.schedules setup.layout false; let b := reading other.schedules other.layout false; hexDigest a = hexDigest b → a = b)
    (weights : setup.Weights) (weights' : other.Weights) (vector : weights.1 = weights'.1) : weights.tensors = weights'.tensors ∧ (setup.ending = other.ending →
      setup.nextToken weights = other.nextToken weights' ∧ weights.function.map (·.logits weights.tensors) = weights'.function.map (·.logits weights'.tensors) ∧
      ∀ prompt output, setup.WellFormed prompt output ∧ other.WellFormed prompt output → (setup.ValidOutput weights prompt output ↔ other.ValidOutput weights' prompt output)) := by
  have frame : setup.schedules.model.frame = other.schedules.model.frame := congrArg (·.half.frame) same
  have read := noCollision (tied_eq (Final.Proof.tie setup) (Final.Proof.tie other) false frame)
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  refine ⟨((Cards.framed_read U f read frame).2.2.2 weights.1).2.1.trans (congrArg (fun x => other.layout.at .weight x x) vector), fun ending => ?_⟩
  have k := (Cards.fixed_read U f read frame ending).1
  refine ⟨(congrFun k.2.2.2.1 weights.1).trans (congrArg (Cards.next other.schedules other.layout Player.sampled) vector), ?_, fun x y taken => (Final.Proof.readingsFix setup other read weights weights' vector x y taken ending).1⟩
  have := congrArg (Option.map (·.2)) ((k.2.2.1 weights.1).trans (congrArg (Cards.logits other.schedules other.layout) vector))
  simp only [Cards.logits, Option.map_map] at this; exact this
/-- **What still follows the indexer's files.** Each record holds the kinds (shapes) of the matrices that its own programs draw, and no matrix: these come from the proof's coins. The block's record also holds the number of last rows that serve the batch's index; the model's holds none.
The committer of the block picks these rows by the string of its run's index, and the commitment is the record's at the rows so picked. Nothing else of batch, index or lengths is in a record. -/
theorem followsTheIndex (setup : Final.Setup) : let T := setup.schedules
    (setup.modelKey = ⟨T.model, drawnKinds T.kinds (Bridge.movesOf T.model), 0, setup.meaning.Format⟩ ∧ setup.safeguardKey = ⟨T.guard, drawnKinds T.kinds (Bridge.movesOf T.guard), T.index.spare, setup.meaning.Shaped⟩) ∧
    ∀ hash block (tail : List ℕ → ZMod p128) (rows : List Bytes → List ℕ → ZMod p128) (salts : Salts), (setup.safeguardPart.commit T.index.pieces block ((tail, rows), salts)).evaluate hash =
      (setup.safeguardKey.safeguard.commit block ((tail, fun _ => rows ((drawString T.index.pieces).evaluate hash)), salts)).evaluate hash :=
  ⟨⟨rfl, rfl⟩, fun _ _ τ r x => Final.Proof.commit_at (safeguardReadsItsKey setup).1.1 (r₁ := ((τ, r), x)) (.trans (b := ((τ, r), x)) .rfl .rfl) rfl rfl⟩
end Arch
end KL
