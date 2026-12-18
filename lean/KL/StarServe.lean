-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarServe.lean: several services as one serve as each does; the files of bonds on a common root pass. -/
import KL.StarSpun
import KL.RideJoined
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Star
variable {n : ℕ} {I : Interface} {M : Fin n → Type}
/-- What a view shows of one service: its commitment and files, its batches, and the parts of these. -/
def ServiceView.only (v : ServiceView (I.all M)) (i : Fin n) : ServiceView (I.moded (M i)) := let who := v.batches.map (·.1.1)
  { commitment := (v.published i).1
    published := (v.published i).2
    batches := v.batches.filterMap fun b => if e : b.1.1 = i then some (e ▸ b.1.2, b.2) else none
    parts := v.parts.filterMap fun a => if who[a.1]? = some i then some ((who.take a.1).count i, a.2) else none }
theorem into_bind {α β : Type} {h} {x : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {a b} (u : a ∈ (x.run h).support) (v : b ∈ ((f a).run h).support) : b ∈ ((x.bind f).run h).support :=
  (congrArg (fun μ : PMF _ => _ ∈ μ.support) (Ride.run_bind ..)).mpr ((PMF.mem_support_bind_iff ..).2 ⟨a, u, v⟩)
variable {s : ∀ i, Service (I.moded (M i))}
theorem holds_together {admits : ∀ i, M i → List ClientRequest → Prop} {b q p} {P : ∀ i, Hash → ServiceView (I.moded (M i)) → Prop} (k : ∀ i, HoldsInEveryRun (s i) ⟨admits i, b, q, p⟩ (P i)) :
    HoldsInEveryRun (Service.all s) (Limits.all admits b q p) fun h v => ∀ i, P i h (v.only i) := fun run h view m i => by
  obtain ⟨_, u₀, m⟩ := mem_bind m; obtain ⟨a, u, rfl⟩ := mem_map_run u₀
  have steps (A : Adversary (I.all M)) : ∀ n (v : ServiceView (I.all M)) σ q' p', A.Bounded q' p' v.batches.length → (∀ a ∈ v.parts, a.1 < v.batches.length) →
      ∀ w ∈ (((Service.all s).world.steps run.scheduler A n v (σ, v.batches.map (·.1.1))).run h).support, ∃ (B : Adversary (I.moded (M i))) (l : List (Batch (M i))),
      l.length ≤ n ∧ (∀ x ∈ l, admits i x.mode (x.members.map (·.1))) ∧ B.Bounded q p' ((v.batches.map (·.1.1)).count i) ∧ ∀ old : List (Batch (M i)), old.length = (v.only i).batches.length →
        w.only i ∈ (((s i).world.steps (fun y => (old ++ l)[y.batches.length]?) B l.length (v.only i) (σ i)).run h).support := by
    induction A with
    | «stop» => rintro _ _ _ _ _ _ _ _ m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨.stop, [], Nat.zero_le _, nofun, trivial, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
    | query x next ih => exact fun n v σ _ _ c d w m => ih _ n { v with queryLog := v.queryLog ++ [(x, h x)] } σ _ _ (c.2 _) d w m
    | sample x next ih => exact fun n v σ _ _ c d w m => let ⟨j, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih j n { v with randomSamples := v.randomSamples ++ [j.val] } σ _ _ (c _) d w m
    | nextBatch next ih =>
      rintro (_ | n) v σ _ _ c d w m; swap; rw [World.steps] at m; split at m
      on_goal 2 =>
        rename_i x e; obtain ⟨⟨j, mode⟩, members⟩ := x
        obtain ⟨_, u, m⟩ := mem_bind m; obtain ⟨_, u₁, rfl⟩ := mem_map_run u; obtain ⟨y, u₂, rfl⟩ := mem_map_run u₁
        let z : Shown (I.all M) := (⟨j, mode⟩, y.1, (members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, y.2.1 member.2))
        obtain ⟨B, l, few, ok, bounded, mem⟩ := ih z n { v with batches := v.batches ++ [z] } (Function.update σ j y.2.2) _ _ (by simpa using c z) (fun a m => by have := d a m; simp; omega) w (by rw [List.map_append]; exact m)
        have parts : ({ v with batches := v.batches ++ [z] } : ServiceView (I.all M)).only i = { v.only i with batches := (v.only i).batches ++ if e : j = i then [(e ▸ mode, z.2)] else [] } := by
          simp only [ServiceView.only, List.filterMap_append, List.map_append]
          congr 1
          · congr 1; split <;> simp [z, *]
          · exact List.filterMap_congr fun a m => by rw [List.getElem?_append_left (by simpa using d a m), List.take_append_of_le_length (by simpa using (d a m).le)]
        rw [parts] at mem
        by_cases same : j = i
        · subst same
          refine ⟨.nextBatch fun _ => B, ⟨mode, members⟩ :: l, Nat.succ_le_succ few, List.forall_mem_cons.2 ⟨run.fits v _ e, ok⟩, fun _ => by simpa [z] using bounded, fun old len => ?_⟩
          have := mem (old ++ [⟨mode, members⟩]) (by simp [len])
          rw [List.length_cons, World.steps, ← len]
          simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, List.append_assoc, List.singleton_append, dif_pos, Function.update_self] at this ⊢
          exact into_bind (into_bind u₂ ((PMF.mem_support_pure_iff ..).2 rfl)) this
        · simp only [dif_neg same, List.append_nil, Function.update_of_ne (Ne.symm same)] at mem
          exact ⟨B, l, few.trans (Nat.le_succ _), ok, by simpa [z, same] using bounded, mem⟩
      all_goals cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨.stop, [], Nat.zero_le _, nofun, trivial, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
    | askPart t ask next ih =>
      intro n v σ _ _ c d w m
      obtain ⟨_, u, m⟩ := mem_bind m
      obtain ⟨j, e⟩ : ∃ j, (v.batches.map (·.1.1))[t]? = some j := ⟨_, List.getElem?_eq_getElem (by simpa using c.2.1)⟩
      simp only [Service.world, Service.all, e, Option.elim_some] at u
      obtain ⟨y, u₁, rfl⟩ := mem_map_run u
      obtain ⟨B, l, few, ok, bounded, mem⟩ := ih y.1 n { v with parts := v.parts ++ [(t, ask, y.1)] } (Function.update σ j y.2) _ _ (c.2.2 _) (List.forall_mem_append.2 ⟨d, List.forall_mem_singleton.2 c.2.1⟩) w m
      simp only [ServiceView.only, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, e, Option.some.injEq] at mem
      by_cases same : j = i
      · subst same
        simp only [if_true, Function.update_self] at mem
        exact ⟨.askPart _ ask fun _ => B, l, few, ok, ⟨c.1, count_lt e, fun _ => bounded⟩, fun old len => into_bind u₁ (mem old len)⟩
      · simp only [if_neg same, List.append_nil, Function.update_of_ne (Ne.symm same)] at mem
        exact ⟨B, l, few, ok, bounded.mono le_rfl (Nat.sub_le ..), mem⟩
  obtain ⟨B, l, few, ok, bounded, mem⟩ := steps _ _ { commitment := default, published := fun i => ((a i).1, (a i).2.1) } _ _ _ (run.bounded ..) nofun view m
  exact k i ⟨fun y => l[y.batches.length]?, fun _ _ => B, l.length, fun _ x m => ok x (List.mem_of_getElem? m), fun _ _ => bounded, few.trans run.few⟩ h _ (into_bind (mem_each u i) (mem [] rfl))
end VerifiableInference
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted
/-- The first ID, the client's files and the report of a bond, from a service's commitment and first files, the root's, and its own. -/
def filed (front : Bool) (c : Commitment) (f : ProofFiles) (root : Posted) (made : List Bytes) : Commitment × ProofFiles × Bytes := let g := (made.getD · [])
  bif front then (root.1, ⟨root.2.1, root.2.2, g 0, g 1, f.safeguardCommitment, f.safeguardWeights, f.safeguardNames⟩, g 2) else (c, ⟨f.weights, f.names, g 0, g 1, root.1, root.2.1, root.2.2⟩, g 2)
theorem Bond.make_eq {W S V : Type} {P : Protocol W S V} (B : Bond) {c : P.Committers} {q : P.Prover} {h D o s a b} {side : Bool → Side} (name : B.Name = P.Name) (out : B.Outcome = P.Outcome)
    (form : P.slots = 1 ∧ P.safeguard.isSome ∧ P.model.publicFiles = [] ∧ P.configuration = B.configuration ∧ P.label = B.label ∧ q.copy = 1 ∧ q.free = zeros)
    (seat : let a := q.seat 0; B.seat D o = { a with prompt := [], output := [] } ∧ B.head = P.prompts.head a.prompt ∧ B.text = wordBytes (P.prompts.text a.prompt) ++ wordBytes a.output)
    (same : (P.release c).evaluate h = (a, b)) (sides : side false = (sideOf a).evaluate h ∧ side true = (sideOf b).evaluate h)
    (tries : B.tries D o s side ≍ q.attempts ((drawString P.randomString).evaluate h) (side false).data (side true).data) (trees : (∃ t : Tree, a.trees 1 ≍ [((B.copy false).1, t)]) ∧ ∃ t : Tree, b.trees 1 ≍ [((B.copy true).1, t)]) :
    filed false a.commitment (shownBy (a, b)) (b.commitment, b.weightsFile, b.namesFile 1) ((B.make D o s side).evaluate h) = (P.commitment h c, (P.prove c q fun _ => zeros).evaluate h 0) := by
  obtain ⟨a', b', d, e, f, g, i⟩ := form
  rw [← KL.release_commitments.1]
  cases B; cases out; cases name; obtain ⟨seat, u, v⟩ := seat; dsimp only at u v; subst u v; replace tries := eq_of_heq tries
  obtain ⟨⟨t, x⟩, t', y⟩ := trees; replace x := eq_of_heq x; replace y := eq_of_heq y
  rename DecidableEq _ => names; obtain rfl : names = P.names := Subsingleton.elim ..
  simp only [Bond.make, Protocol.prove, Protocol.writeBatch, Protocol.seals, sealing, Committed.fileHashes, a', b', d, e, f, g, i, seat, tries, same, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil,
    evaluate_bind, evaluate_pure, levels_one, neighbours, top, if_true, List.append_nil, List.flatten_nil, List.append_assoc]
  unfold Bond.stated
  simp only [sides, sideOf, evaluate_bind, evaluate_pure, x, y, List.append_assoc, filed, shownBy, cond, List.getD_cons_zero, List.getD_cons_succ, List.getLastD_cons, List.getLastD_nil, List.headD_cons]; rfl
variable {Report : Type} {S : Star Report} (z : S.Secrets)
theorem begins_pass (front : Fin S.k → Bool) (one : ∀ i, (S.node i).first.model.copies = 1) (free : ∀ j, (S.stock j).draw.QueryBound 0) (h) {Q : Fin S.k → Commitment × ProofFiles × Bytes → Prop}
    (each : ∀ e, let A := S.node (S.nodeOf e); let K := S.stock (S.stockOf e); let B := S.bond e; ∀ r ∈ (A.honest.sample.run h).support, ∀ (d : K.Drawn × Salts) (o : B.Tape × Salts), d.2.Full 32 → o.2.Full 40 →
      let both := (released A.honest (z.x _) r).evaluate h; let a := (A.sides (z.x _) r).evaluate h; let b := (K.release (z.y _) d).evaluate h
      Q e (filed (front e) both.1.commitment (shownBy both) b.1 ((B.make (z.data e r d.1) o a.1 (B.order b.2 a.2)).evaluate h))) :
    (S.service z).Begins h fun _ y => ∀ e, ∃ f, (y.1 (S.nodeOf e)).2 = [f] ∧ Q e (filed (front e) (y.1 (S.nodeOf e)).1 f (y.2.1 (S.stockOf e)) (y.2.2 e)) := fun _ m e => by
  obtain ⟨_, u, v⟩ := mem_bind m; obtain ⟨_, v₁, rfl⟩ := mem_map_run v; obtain ⟨a, u₁, rfl⟩ := mem_map_run u
  obtain ⟨s, x, v₂⟩ := mem_bind v₁; obtain ⟨roots, y, v₃⟩ := mem_bind v₂; obtain ⟨made, w, rfl⟩ := mem_map_run v₃
  have step {α : Type} {d : DeterministicOracleAlgorithm α} {y} (m : y ∈ (d.asExperimentStep.run h).support) : y = d.evaluate h := by rwa [Ride.run_step, PMF.mem_support_pure_iff] at m
  obtain ⟨_, d, ea⟩ := mem_map_run (mem_each u₁ (S.nodeOf e)); obtain ⟨_, d₁, rfl⟩ := mem_map_run d; obtain ⟨r, drawn, d₂⟩ := mem_bind d₁; obtain ⟨_, d₃, rfl⟩ := mem_map_run d₂
  obtain ⟨t, full, y₁⟩ := mem_bind (mem_each y (S.stockOf e)); obtain ⟨_, y₂, eb⟩ := mem_map_run y₁
  obtain ⟨o, full', w₁⟩ := mem_bind (mem_each w e)
  have es := step (mem_each x (S.nodeOf e)); cases step d₃; cases step y₂
  have := each e r drawn t o (KL.salts_full (free _) full) (KL.salts_full (x := CodeToy.uniform _) (fun _ => trivial) full')
  dsimp only at es ⊢
  rw [step w₁]; dsimp only; rw [es, eb, ea]
  simp only [Strategies.release, one, evaluate_bind, evaluate_pure]
  exact ⟨_, rfl, this⟩
end FlashProve.Compiler.Star
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
/-- A commitment that the prover of another system with the same one-time programs makes. -/
theorem System.lent {A B : System p} (same : A.SameOnce B) (a : A.accepts) (b : B.accepts) {H W} (plans : H.accepts B.toPrograms) (one : B.OneSetting) (total : B.Total H W) (name) {w : B.Weights} {w' : A.Weights} (e : w'.1 = w.1) (d) :
    let τ := B.tailOf H d; let copy (_ : List Bytes) (_ : ℕ) := column B.rows (B.wordOf (τ 1) w.1); let tries (_ : List Bytes) := B.attemptOnce H W false w d
    (∀ s next, (∀ index, A.CpIndex w' (τ 1) index → next [(name, ⟨(A.codeAt true).n, 16 * A.rows⟩, column A.rows (A.wordOf (τ 1) w'.1))] (index, [])) → (A.renamed name).Accepts s ⟨w', τ 0, copy, tries⟩ 1 next) ∧
    ∀ x y z s s' σ, ((A.renamed name).dress (A.labelled x y z)).salted.release s ((Iop.Scheme.Prover.dress (scheme := A.renamed name) ⟨w', τ 0, copy, tries⟩ _).salted σ) =
      ((B.renamed name).dress (B.labelled x y z)).salted.release s' ((Iop.Scheme.Prover.dress (scheme := B.renamed name) ⟨w, τ 0, copy, tries⟩ _).salted σ) := by
  obtain ⟨k, laid, -⟩ := same.eq a b
  have c s next := System.once_accepts b plans one total name s w d (next := next)
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := same
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'; cases e
  refine ⟨fun s next h => ?_, fun x y z s s' σ => Final.Proof.release_eq σ (congrArg ({ · with label := x, linkLabel := y, sampleLabel := z }) laid) ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨u, v, t⟩ := c s next h
  exact ⟨u, v, fun point second l => ⟨(t point second l).1, Eq.mpr (congrArg (Iop.Verifier.Accepts _ _ · _ _) (congrFun₂ (k false second) ..)) (t point second l).2⟩⟩
theorem hands_of {S : Spun p} {H} {W : S.Witnesses} {x : S.Secrets} {r : S.Both H} {q : S.model.scheme.Prover} {t c a τ τ'} (e : S.model.tailOf (S.plansOf H false) r.1 1 = τ) (e' : S.safe.tailOf (S.plansOf H true) r.2 1 = τ')
    (u : let A := S.model; ∀ s next, (∀ index, A.CpIndex x.1 τ index → next [(given, ⟨(A.codeAt true).n, 16 * A.rows⟩, column A.rows (A.wordOf τ x.1.1))] (index, [])) → (A.renamed given).Accepts s q 1 next)
    (v : ∀ s next, let A := (S.at s).safe; let w := (W.load s x).2; (∀ index, A.CpIndex w τ' index → next [(guardWord, ⟨(A.codeAt true).n, 16 * A.rows⟩, column A.rows (A.wordOf τ' w.1))] (index, [])) → (A.renamed guardWord).Accepts s ⟨w, t, c, a⟩ 1 next) :
    S.Hands H W ⟨q, fun _ h => Option.some.inj h ▸ (⟨x.2, (t, (W.index · x)), c, a⟩ : S.indexScheme.Prover)⟩ x r := by
  subst e e'
  exact fun s next h => u s _ fun i ci => have ⟨a, b, c⟩ := v s (next [_] (i, [])) fun j cj => h [_] [_] i j rfl ⟨ci, cj⟩; ⟨a, b, c⟩
namespace Ridden
variable {Secrets Both : Type} {D : Ridden p Secrets Both}
set_option maxHeartbeats 800000 in
/-- **Complete**, on any two stacks of B. The proof follows Ridden.passes. -/
theorem passes' {V} (ok : D.B.passes ∧ D.H.passes D.B.toPair ∧ D.B.Settled) (one : D.B.slots = 1) (light : ∀ second, D.B.toils second 32) {h} (finds : SearchesFind h) (x r d some)
    (met : Spun.Valid.Meets D.B D.H (D.W x) V ∧ V (D.mix x) ∧ (D.W x).admits D.mode [⟨0, D.text.1, D.text.2⟩] ∧ D.B.relation (D.mix x).1 D.mode D.text.1 D.text.2 ∧ (D.W x).verdict D.mode (D.mix x) [D.text] 0 = 0)
    (o : D.B.Reel D.H × Salts) (full : o.2.Full 40) {s} (string : (drawString D.B.index.pieces).evaluate h = D.rider.pick s) {c} (hands : D.B.Hands D.H (D.W x) c (D.mix x) (D.join r d))
    {σ σ' : Salts} (long : σ.Full 32 ∧ σ'.Full 32) {a b} (made : (D.B.stack D.H c false (D.rider.pick s) σ).evaluate h = a ∧ (D.B.stack D.H c true (D.rider.pick s) σ').evaluate h = b)
    {side : Bool → Star.Side} (sides : side false = (Star.sideOf a).evaluate h ∧ side true = (Star.sideOf b).evaluate h) :
    D.Passes h (Star.filed false a.commitment (shownBy (a, b)) (b.commitment, b.weightsFile, b.namesFile 1) (((D.bond some).make (x, r, d) o s side).evaluate h)) := by
  obtain ⟨yes, plans, settled⟩ := ok; obtain ⟨total, valid, admits, rel, none⟩ := met
  have trees : (∃ t : Tree, a.trees 1 = [(given, t)]) ∧ ∃ t : Tree, b.trees 1 = [(guardWord, t)] := by
    rw [← made.1, ← made.2]; exact ⟨(release_one h (D.B.model.scheme.dress D.B.spun.model).salted rfl _ _).2, (release_one h (D.B.indexScheme.dress D.B.spun.safeguard).salted rfl _ _).2⟩
  let τ : Salts := fun i => if i.1 < 4 then σ i else σ' (i.1 - 4, i.2)
  have whole : τ.Full 32 := fun i => by
    have k {b : Salts} (u : b.Full 32) (j) : (b j).length = (zeroSalts 32 i).length := (u j).trans (by simp [zeroSalts])
    simp only [τ]; split; exacts [k long.1 _, k long.2 _]
  let honest := D.B.dressed D.H (D.W x) D.mode 0; let drawn := (D.join r d, τ)
  let c' : (D.B.firstAt D.H D.mode).Committers := (Iop.Protocol.Committers.dress (iop := D.B.strings.at (T := D.B.honestKinds D.H D.B.bareKinds id) D.mode) _ ⟨c.model, c.safeguard⟩).salted τ
  erw [(D.bond some).make_eq (h := h) (s := s) (D := (x, r, d)) (o := o) (a := a) (b := b) (side := side) (P := D.B.firstAt D.H D.mode) (c := c') (q := honest.strategy D.mode (D.mix x) drawn o [D.text]) rfl rfl ⟨one, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_ sides
    (heq_of_eq (by erw [string]; funext second; cases second <;> rfl)) ⟨trees.1.imp fun _ => heq_of_eq, trees.2.imp fun _ => heq_of_eq⟩]
  · have key := D.B.handed D.H yes plans settled total valid admits hands o.1; have lt : 0 < D.B.slots := one ▸ one_pos
    have fit := D.B.fitsFound D.H (D.W x) D.B.bareKinds id id yes light D.mode (D.mix x) drawn.1 o.1 [D.text] 0 (Nat.zero_le _)
    obtain ⟨outcome, u, reads⟩ := (Iop.Proof.laidOutFoundBatch (key _ fun _ k => (k 0 lt).2) fit ⟨whole, full⟩ fun _ => id).bitCheck h finds rfl (of_decide_eq_true yes).2.1.le
      (fun _ _ => ⟨(full _).trans (by simp [zeroSalts, littleEndian]), writeLeaf_length _ _⟩) (fun _ => zeros) 0
    refine ⟨(Iop.Proof.laidOutFound ⟨lt, key _ fun _ k => ⟨writeLeaf_length _ _, (k 0 lt).1 rel⟩⟩ fit ⟨whole, full⟩).checkClient h finds _, ⟨files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl, by simp only [Protocol.prove, evaluate_bind, evaluate_pure]; rfl⟩, ?_⟩
    erw [show List.range D.B.slots = [0] by rw [one]; rfl] at reads
    have k (g : ℕ → Option ℕ) (e : g 0 = .some 0) : ([0].mapM fun i => (g i).map (i, ·)) = .some [(0, 0)] := by simp [e]
    exact reads.trans (k _ (u.trans (congrArg _ none)))
  erw [← made.1, ← made.2]; rw [← string]
  exact (release_at (P := D.B.firstAt D.H D.mode) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
    (release_low (N := ℕ) (σ := τ) (σ' := σ) _ (fun _ lt _ => if_pos lt) _) (release_low (N := ℕ) (σ := upper τ) (σ' := σ') _ (fun n _ _ => by simp [upper, τ]) _))
end Ridden
end KL
