-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarAlone.lean: a root with batches of one empty slot: any two secrets give near files. -/
import KL.StarFlat
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
open FlashProve.Posting Extending in
/-- One batch without requests, between two programs. -/
theorem under_of_near {I : Interface} {α : Type} {s s' : Service I} {q ε} (f : Commitment → I.BatchFile → α) (near : s.world.Near s'.world ⟨fun _ l => l = [], 1, q, 0⟩ ε) :
    let one (s : Service I) (m : I.Mode) := s.start.bind fun a => (s.batch a.2.2 m []).bind fun y => .done (f a.1 y.1); Under q ε (one s) (one s') := by
  intro one W V pre z k p p' le a b E
  let root (c : Commitment) (_ : I.Published) : Posting.Tree I (Option V) := lift pre fun w => .nextBatch none ⟨z w, []⟩ fun y => lift (k w (f c y.2.1)) fun v => .stop (some v)
  have := near ⟨scheduler root, fun c p => (root c p).erase, 1, fun v x m => Tree.replay_batch (P := fun x => x.members.map (·.1) = []) _ (by
      refine lift_batches (fun _ => ?_) _
      refine ⟨rfl, fun _ => lift_batches (fun _ => ?_) _⟩
      trivial) _ _ _ _ x m,
    fun c _ => by
      refine (lift_bounded (q := 0 + p') (fun w => ?_) _ _ a).mono (by show _ ≤ q; omega) le_rfl
      exact fun y => lift_bounded (fun _ => by exact trivial) _ _ (b ..), le_rfl⟩
  have e (s : Service I) : VerifiableInference.Prob (pre.bind fun w => (one s (z w)).bind (k w)) E = VerifiableInference.Prob (s.world.experiment (scheduler root) (fun c p => (root c p).erase) 1) (back root ⁻¹' (some '' E)) :=
    MeasureTheory.lintegral_congr fun h => by
      have u := congrArg (RandomizedOracleAlgorithm.run h) (experiment_back s.world root 1)
      rw [Extending.run_map] at u
      rw [eventProbability, eventProbability, ← PMF.toOuterMeasure_map_apply, u, ← Set.preimage_image_eq E (Option.some_injective _), ← PMF.toOuterMeasure_map_apply, Set.preimage_image_eq E (Option.some_injective _)]
      congr 2
      simp only [root, lift_real, Tree.out]
      simp only [one, Service.world, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
      exact PMF.bind_comm ..
  rw [e, e, add_comm]
  exact tsub_le_iff_right.1 (max_le_iff.1 (iSup_le_iff.1 this _)).1
theorem Under.through {Z α β : Type} {q c ε} {a b : Z → RA α} {a' b' : Z → RA β} (k : Under (q + c) ε a b) (f : α → RA β) (few : ∀ x, (f x).QueryBound c)
    (u : ∀ z h, (a' z).run h = ((a z).bind f).run h) (v : ∀ z h, (b' z).run h = ((b z).bind f).run h) : Under q ε a' b' := fun pre z g p p' le x y E => by
  have e {a : Z → RA α} {a' : Z → RA β} (u : ∀ z h, (a' z).run h = ((a z).bind f).run h) : VerifiableInference.Prob (pre.bind fun w => (a' (z w)).bind (g w)) E = VerifiableInference.Prob (pre.bind fun w => (a (z w)).bind fun x => (f x).bind (g w)) E :=
    MeasureTheory.lintegral_congr fun h => by simp only [Ride.run_bind, u, PMF.bind_bind]
  rw [e u, e v]
  exact k pre z _ p (c + p') (by omega) x (fun _ _ => ManyProofsKit.qb_bind (few _) (y _)) E
theorem bind_on {α β : Type} {p : PMF α} {f g : α → PMF β} (e : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := PMF.ext fun b => tsum_congr fun a => by
  by_cases z : p a = 0
  · rw [z, zero_mul, zero_mul]
  · rw [e a z]
/-- A root with batches of one empty slot. -/
structure Solo (K : Stock) where
  (X Mode Tape : Type)
  root : X → K.Root
  blank : X
  first : Mode
  tape : RA Tape
  attempt : Mode → X → Tape → Bytes × Bytes → Strategy K.Name (Unit × Bool)
namespace Solo
variable {K : Stock} (F : Solo K)
abbrev types : ServiceTypes := ⟨F.Mode, K.Secret, K.Drawn, Unit, Unit, Unit, Unit, id, id, fun _ => Unit, fun _ => Unit, id, Unit, Unit, Unit, Unit, id⟩
abbrev protocol (K : Stock) : Protocol K.Secret Unit Unit := ⟨K.Name, Unit, ProofFiles, id, [], K.part, none, [], "batch", 1, ⟨id, fun _ => [], id⟩, fun _ _ _ _ => .reject, fun _ => 0, fun _ _ _ _ _ _ _ => false, 0, fun _ _ _ => none⟩
def fixed (K : Stock) (y : K.Root) (d : K.Drawn) : K.part.Prover := { K.committer y d with attempts := fun _ => (K.committer y d).attempts [] }
def bare : Honest (T := F.types) (fun _ => protocol K) F.X (fun _ => F.Tape) Unit where
  committers _ x d := ⟨fixed K (F.root x) d, nofun⟩
  strategy m x _ t _ := ⟨1, zeros, blankSeat default, fun _ a _ _ => ([0, 0], F.attempt m x t a)⟩
  slot _ i := i
  seededTape _ := F.tape
  sample := K.draw
  first := F.first
  relation _ _ _ _ := False
  reports _ _ _ _ := []
  verdictOf _ := none
  Valid _ := True
  blank := F.blank
  masks _ _ _ _ _ := none
  verdictMasks _ _ _ _ := []
abbrev honest := F.bare.ofUnsalted K.trees K.leaves
def play (m x a τ leaves t) := (F.attempt m x t a).play τ [(K.part.copy.1, K.part.copy.2, leaves)] [] []
structure Fine (places : Finset ℕ) (guess : ℝ≥0∞) (sizes : ProverSizes) where
  tape : F.tape.QueryBound 0
  form : ∀ m x t, ∃ shapes, FitTable shapes K.trees K.leaves ∧ ∀ a, let s := F.attempt m x t a; s.Sends shapes ∧ s.Regular [K.part.copy] 0 ∧ s.dropped = 0 ∧ (∀ t trees file, Few (s.run t trees file) (sizes.batch - 1) Any) ∧
    ∀ τ leaves, let p := F.play m x a τ leaves t; p.moves.length ≤ sizes.moves ∧ states p.moves false ≤ sizes.states ∧ p.sent.length ≤ sizes.oracles
  online : F.Mode → Bytes × Bytes → (ℕ → Bytes) → PMF (List (Move K.Name))
  hides : ∀ m x a τ leaves table, (∀ place ∈ places, place < K.part.copy.2.leaves → table place = (leaves place).2) → let p := F.play m x a τ leaves
    (lawOf F.tape).map (p · |>.moves) = online m a table ∧ Unguessable (lawOf F.tape) (fun _ => True) (p · |>.moves) (p · |>.part) (p · |>.Opens) guess
def one (x : F.X) (m : F.Mode) : RA (Posted × Bytes) := (F.honest.service x).start.bind fun a => ((F.honest.service x).batch a.2.2 m []).bind fun y => .done ((a.1, y.1.1.weights, y.1.1.names), y.1.1.batch.drop 66)
variable {F} {room abort once places guess sizes} (good : K.Good room abort once) (fine : F.Fine places guess sizes)
include good fine
theorem under (few : places.card ≤ room) (le : once.moves ≤ sizes.moves ∧ once.states ≤ sizes.states ∧ once.oracles ≤ sizes.oracles ∧ 1 ≤ sizes.slots ∧ once.start ≤ sizes.start ∧ 1 ≤ sizes.batch) (x x' q) :
    Under q (2 * hidingError ⟨room, 1, 0, abort, guess⟩ sizes 1 1 q) (F.one x) (F.one x') := by
  have copies := good.plain.2.2.2
  have none {s} (c : Coins 0 s) : s = [] := List.length_eq_zero_iff.1 c.1
  have empty {b} (run : F.bare.Runs b fun _ l => l = []) : b.batch.members = [] := run.1.elim (fun h => List.map_eq_nil_iff.1 h.2) And.right
  have seen (b : Before F.types F.X) (τ) := fine.hides b.batch.mode b.secrets ((((fixed K (F.root b.secrets) b.randomness).held b.string (b.coins 0)).offline (b.coins 0).tosses).data 1) τ _
    (((((fixed K (F.root b.secrets) b.randomness).held b.string (b.coins 0)).offline (b.coins 0).tosses).at fun _ => places).table 1) fun p m lt => (if_pos m).trans (if_pos ⟨copies.ge, lt⟩)
  have hides : F.bare.Hides (fun _ _ => PMF.pure (([], []), [])) (fun _ l => l = []) ⟨room, 1, 0, abort, guess⟩ :=
    { offline _ c := (good.offline (c 0)).map fun o => [{ o with table n := if n = 1 then o.table 1 else fun _ => [] }]
      places _ _ _ _ := places
      online m _ _ _ data tables := (fine.online m (data.getD 0 default) (tables.getD 0 default)).map (zeros, [0, 0], ·, ())
      abort _ := abort
      commitments x s c at' starts small := by
        obtain rfl := none starts.2
        have zero : at' 0 0 = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (small 0 0))
        let g (o : Offline K.Name) : List (Offline K.Name) := [{ o with table n := if n = 1 then o.table 1 else fun _ => [] }]
        have := dominated_on (kept' := F.bare.KeptOffline F.first x [] c) (v' := fun d => [(((K.committer (F.root x) d).held [] (c 0)).offline (c 0).tosses).at (at' 0)]) g
          (good.hides (F.root x) (c 0) (at' 0 1) ((small 0 1).trans_eq (Nat.mul_one _))) fun d _ k => ⟨k (_, 0) (.head _), congrArg (fun t => [Offline.mk _ _ _ _ t]) (funext₂ fun n p => by
            rcases n with _ | _ | n
            · simp [zero]
            · rfl
            · simp [Held.offline, Committed.Prover.held, copies])⟩
        refine cast (congrArg _ ?_) this
        rw [PMF.map_comp, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun o => congrArg (fun t => [Offline.mk _ _ _ _ t]) (funext₂ fun n p => by by_cases e : n = 1 <;> simp [e, Offline.at, Rider.only]))
      batch := fun ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run => by
        obtain rfl : members = [] := empty run
        have one : (PMF.uniformOfFintype (Fin (K.part.copies - 1 + 1))).map (·.val + 1) = PMF.pure 1 :=
          (congrArg (PMF.map · _) (funext fun j => by have := j.2; show _ = 1; omega)).trans (PMF.map_const _ 1)
        have := dominated_on (kept' := fun t => (F.bare.play ⟨x, s, ⟨m, []⟩, coins, r⟩ t τ).result.2) (v' := (F.bare.view ⟨x, s, ⟨m, []⟩, coins, r⟩ · τ))
          (fun m => ((1, (zeros, [0, 0], m, ()), ([], []), []) : ℕ × Shared (protocol K) × BatchLeak Unit)) ((seen ⟨x, s, ⟨m, []⟩, coins, r⟩ τ).1 ▸ dominated_self _ _) fun _ _ _ => ⟨trivial, rfl⟩
        refine cast (congrArg _ ?_) this
        erw [one]
        simp only [bind, pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
        rfl
      few _ _ _ _ := few
      masks := fun ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run => by
        obtain rfl : members = [] := empty run
        exact fun _ _ _ _ => ⟨nofun, nofun⟩
      rare := (mean_const' ..).le
      abortOffline x s c starts := by obtain rfl := none starts.2; exact le_of_eq_of_le (tsum_congr fun _ => congrArg _ (add_zero _)) (good.drops _ (c 0))
      abortOnline b _ := (le_of_eq (ENNReal.tsum_eq_zero.2 fun t => mul_eq_zero_of_right _ ((fine.form _ _ t).choose_spec.2 _).2.2.1)).trans zero_le
      leavesOffline x s c starts := by
        obtain rfl := none starts.2
        exact KL.unguessable_none fun d ⟨i, p⟩ => by cases i; exacts [good.salted _ d (c 0) p, rfl]
      leavesOnline := fun ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run => by
        obtain rfl : members = [] := empty run
        exact Iop.Proof.unguessable_of (fun m => ((1, (zeros, [0, 0], m, ()), ([], []), []) : ℕ × Shared (protocol K) × BatchLeak Unit)) (seen ⟨x, s, ⟨m, []⟩, coins, r⟩ τ).2 (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl) fun _ _ _ => id }
  have back {α β : Type} {R : α → β → Prop} {x y} (h : SameQueries R x y) : ∀ {n}, Few x n Any → Few y n Any := by
    induction h with
    | done => exact fun _ => trivial
    | query _ ih => exact fun k => ⟨k.1, fun d => ih d (k.2 d)⟩
  have form : F.honest.Form (fun _ l => l = []) sizes := form_ofUnsalted
    { draws := ⟨good.draw, fun _ => fine.tape⟩
      oneRelease _ _ _ := rfl
      slots _ := ⟨Nat.one_pos, le.2.2.2.1⟩
      offline x s c starts d _ := by
        obtain rfl := none starts.2
        obtain ⟨a, b, e, f, -⟩ := good.small (F.root x) d (c 0)
        refine ⟨FewAlg.queryBound (Q := Any) (step (m := DA) (a := once.start) (P := Any) (show Few (K.part.release [] (K.committer (F.root x) d) >>= fun a => pure (a, ({} : Release K.Name))) once.start Any from step (back (.release _ default []) (good.asks _ d _).1) (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) le.2.2.2.2.1),
          List.forall_mem_singleton.2 ⟨⟨a.1, a.2.1, fun τ => ⟨(a.2.2 τ).1.trans le.1, (a.2.2 τ).2.1.trans le.2.1, (a.2.2 τ).2.2.trans le.2.2.1⟩⟩, b, e, Nat.one_pos.trans_eq copies.symm, rfl, fun n u v => ?_⟩⟩
        obtain rfl : n = 1 := le_antisymm (v.trans copies.le) u
        exact f
      online b _ t _ := by
        obtain ⟨_, -, k⟩ := fine.form b.batch.mode b.secrets t
        refine ⟨⟨rfl, (k _).2.1, fun τ => (k _).2.2.2.2 τ _⟩, fun _ _ => FewAlg.queryBound (Q := Any) (step (m := DA) (a := sizes.batch) (P := Any) (step (few_chain ..) (fun _ _ => step ((k _).2.2.2.1 ..) (fun _ _ => done trivial) le_rfl) le.2.2.2.2.2) (fun _ _ => ?_) le_rfl)⟩
        rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial }
    ⟨⟨good.table.1, good.table.2.1⟩, fun x _ c d => List.forall_mem_singleton.2 ⟨good.table.2.2.1, fun _ => good.table.2.2.2, copies.trans_lt good.table.1, (good.small (F.root x) d (c 0)).2.2.2.2⟩,
      fun m x _ t _ => ⟨Nat.le_of_succ_le good.table.1, (fine.form m x t).imp fun _ k => ⟨k.1, fun _ a _ => (k.2 a).1⟩⟩⟩
  have zk x := Twin2.atAll F.honest ⟨fun _ l => l = [], 1, q, 0⟩ ((hides_ofUnsalted_iff F.bare K.trees K.leaves _ _ _).2 ⟨hides⟩).some form (.inl rfl) x trivial
  intro W V
  refine under_of_near (q := q) (ε := 2 * hidingError ⟨room, 1, 0, abort, guess⟩ sizes 1 1 q) (s := F.honest.service x) (s' := F.honest.service x') (fun c y => ((c, y.1.weights, y.1.names), y.1.batch.drop 66)) fun run => (Extending.triangle _ _ _).trans
    ((add_le_add (zk x run).1 (le_of_eq_of_le (iSup_congr fun _ => max_comm ..) (zk x' run).1)).trans_eq ?_)
  rw [two_mul]; erw [copies]
theorem one_run (x m h) (body : K.Drawn × Salts → F.Tape × Salts → Bytes) (runs : ∀ d o, (∀ i, (d.2 i).length = 32) → (∀ i, (o.2 (2, i)).length = 32) → let a := ((K.release (F.root x) d).evaluate h).2
      ∀ t, (((F.attempt m x o.1 a.data).salted (o.2 ⟨2, ·⟩)).run t [(K.part.copy.1, a.tree)] []).evaluate h = (body d o, (), true)) :
    (F.one x m).run h = (lawOf (withSalts K.draw K.trees K.leaves 32)).bind fun d => (lawOf (withSalts F.tape K.trees K.leaves 40)).map fun o => (((K.release (F.root x) d).evaluate h).1, body d o) := by
  simp only [one, Honest.service, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  erw [run_quiet h (fun _ _ => false) _ (withSalts_noQuery good.draw ..), run_quiet h (fun _ _ => false) _ (withSalts_noQuery fine.tape ..)]
  refine bind_on fun d u => bind_on fun o v => congrArg PMF.pure ?_
  have := runs d o (fun _ => (length_tableOver (mem_withSalts.1 u).2).trans (ite_self _)) fun _ => length_tableOver (mem_withSalts.1 v).2
  obtain ⟨-, A, a⟩ := release_one h K.part.salted good.plain.2.2.2 [] ((K.committer (F.root x) d.1).salted d.2)
  simp only [Stock.release, sideOf, evaluate_bind, evaluate_pure, a, List.head?_cons, Option.map_some, Option.getD_some] at this ⊢
  have e : K.part.salted.release [] ((fixed K (F.root x) d.1).salted d.2) = K.part.salted.release [] ((K.committer (F.root x) d.1).salted d.2) := rfl
  simp only [e, Strategies.release, Strategies.prove, Protocol.prove, Protocol.writeBatch, Protocol.release, honest, Honest.ofUnsalted, bare, Protocol.Prover.salted, Protocol.Committers.salted, drawString, Attempts.write, Attempts.salted,
    List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, evaluate_bind, evaluate_pure, levels_one, Option.map_none, Option.pelim, a, List.append_nil, Bool.toNat_false, Nat.add_zero, this,
    not_true, and_false, if_false, top, List.getLastD, List.getLast_singleton, List.headD_cons]
  exact Prod.ext rfl (List.drop_left' (by simp [length_zeros]))
end Solo
end FlashProve.Compiler.Star
