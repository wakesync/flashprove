-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysSplit.lean: all copies made ahead, beside the hollow ones, and the names that they give. -/
import KL.KeysAhead
import KL.KeysPair
import KL.KeysToyLinked
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report : Type} {h : Hash}
section
variable {α β γ : Type}
theorem each_pair {φ : α → β → γ} : ∀ {n} (p : Fin n → RA α) (q : Fin n → RA β), (each fun i => (p i).bind fun a => (q i).bind fun b => .done (φ a b)).run h = ((each p).run h).bind fun a => ((each q).run h).map fun b i => φ (a i) (b i)
  | 0, _, _ => Eq.symm ((PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (funext finZeroElim))))
  | n + 1, p, q => by
    simp only [run_each, each_pair (fun i => p i.succ) fun i => q i.succ, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
    exact congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun u => congrArg _ (funext fun b => congrArg _ (funext fun v => congrArg PMF.pure (funext (Fin.cases rfl fun _ => rfl)))))))
theorem mem_ahead {first : RA α} {link n f} (m : f ∈ ((aheadOf first link n).run h).support) : f 0 ∈ (first.run h).support ∧ ∀ i, f i = f 0 ∨ f i ∈ ((link (f 0) i).run h).support := by
  obtain ⟨y, a, m⟩ := mem_bind m; obtain ⟨g, b, rfl⟩ := mem_map_run m
  refine ⟨by simpa using a, fun i => ?_⟩
  by_cases c : i - 1 < n ∧ i ≠ 0; swap; · exact .inl (by simp [c])
  have := mem_each b ⟨i - 1, c.1⟩; simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero c.2)] at this
  exact .inr (by simpa [c] using this)
theorem ahead_avoids {ok} {first : RA α} {link n} (a : Avoids h ok first) (b : ∀ y i, Avoids h ok (link y i)) : Avoids h ok (aheadOf first link n) := a.bind fun _ _ => (Avoids.each fun _ => b ..).map _
theorem ahead_asks {first : RA α} {link n c} (a : first.QueryBound c) (b : ∀ y i, (link y i).QueryBound c) : (aheadOf first link n).QueryBound ((n + 1) * c) :=
  qb_mono _ (ManyProofsKit.qb_bind a fun _ => qb_done (qb_each fun _ => b ..) _) (by rw [Nat.succ_mul]; omega)
end
variable {K : Keys V Report} (R : K.Links) (budget : LinkBudget)
abbrev Links.models (z : K.model.Root) (n : ℕ) := aheadOf (K.model.make K.trees K.leaves z) (fun a _ => R.model.relink K.trees K.leaves z a) n
abbrev Links.guards (z : ∀ k, (K.guard k).Root) (n : ℕ) := aheadOf (each fun k => (K.guard k).make K.trees K.leaves (z k)) (fun g _ => each fun k => (R.guard k).relink K.trees K.leaves (z k) (g k)) n
theorem Links.split (z : K.Secrets) (n) : (aheadOf (K.begin z) (fun y _ => R.relink z y) n).run h = ((R.models z.1 n).run h).bind fun a => ((R.guards z.2 n).run h).map fun g i => ((drawString K.pieces).evaluate h, a i, g i) := by
  simp only [aheadOf, begin, Links.relink, Ride.run_bind, run_step, each_pair, RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun u => congrArg _ (funext fun g => congrArg _ (funext fun v => congrArg PMF.pure (funext fun i => ?_))))))
  split <;> rfl
theorem Links.ahead_eq (z : K.Secrets) : (R.ahead budget z).run h = ((aheadOf (K.begin z) (fun y _ => R.relink z y) budget.links).run h).map fun f => ⟨f, fun i => if i < budget.links + 1 then fun s => ((f i).said s).evaluate h else fun _ => []⟩ := by
  simp only [Links.ahead, Ride.run_bind]
  refine congrArg _ (funext fun f => ?_)
  have one i : (((f i).said none).asExperimentStep.bind fun a => (each fun k => ((f i).said (some k)).asExperimentStep).bind fun g => .done fun s : Option (Fin K.n) => s.elim a g).run h = ((RandomizedOracleAlgorithm.done ()).run h).map fun _ s => ((f i).said s).evaluate h := by
    rw [Ride.run_bind, run_step, PMF.pure_bind, Ride.run_map, each_sure, PMF.pure_map]; exact Eq.trans (congrArg PMF.pure (funext fun | none => by rw [Option.elim] | some _ => by rw [Option.elim])) (PMF.pure_map ..).symm
  rw [each_map (f := fun _ : Fin (budget.links + 1) => .done ()) (fun i _ s => ((f i).said s).evaluate h) fun i => one i, PMF.bind_map]
  exact Eq.trans (congrArg _ (funext fun _ => congrArg (fun s => PMF.pure (Ahead.mk f s)) (funext fun i => by split <;> rfl))) (PMF.bind_const ..)
/-- What a party above the toy asks: at its start, and in each turn. -/
def firstCost (K : Keys V Report) (budget : LinkBudget) (once : ProverSizes) : ℕ := (budget.links + 1) * (K.n + 3) * (once.start + 4)
def turnCost (sizes : ProverSizes) (asks : ℕ) : ℕ := 4 * asks + 8 * sizes.slots + 16
/-- Hollow copies for each link, with their statements. -/
abbrev Hollows (name : ℕ) : Type := (ℕ → Fin 1 → (empty name).Made) × (ℕ → Bytes)
abbrev hollowAhead (name trees leaves n : ℕ) := aheadOf (each fun _ : Fin 1 => (empty name).make trees leaves ()) (fun e _ => each fun k => (hollowLink name).relink trees leaves () (e k)) n
def hollowAll (name trees leaves n : ℕ) : RA (Hollows name) := (hollowAhead name trees leaves n).bind fun e =>
  (each fun i : Fin (n + 1) => (said 0 (posted (e i 0).2)).asExperimentStep).bind fun D => .done (e, fun i => if lt : i < n + 1 then D ⟨i, lt⟩ else [])
theorem hollowAll_eq (name trees leaves n) : (hollowAll name trees leaves n).run h = ((hollowAhead name trees leaves n).run h).map fun e => (e, fun i => if i < n + 1 then (said 0 (posted (e i 0).2)).evaluate h else []) := by
  simp only [hollowAll, Ride.run_bind, each_sure, PMF.pure_bind]; exact congrArg _ (funext fun e => congrArg (fun s => PMF.pure (e, s)) (funext fun i => dite_eq_ite ..))
def Links.late (z : K.Secrets) (name : ℕ) : RA (Ahead K × Hollows name) := (R.ahead budget z).bind fun v => (hollowAll name K.trees K.leaves budget.links).bind fun w => .done (v, w)
variable {name : ℕ} (v : Ahead K × Hollows name) (side : Option (Fin K.n))
def listOf : List (Bytes × Bytes) := (List.range (budget.links + 1)).map fun j => (v.1.said j side, v.2.2 j)
def namesOf : BitString → BitString := if ∀ j ≤ budget.links, (v.2.2 j).length = 96 then namedBy side.isSome (listOf budget v side) (v.2.2 0) else id
theorem namesOf_renames : Renames First (namesOf budget v side) := by
  unfold namesOf; split; swap; · exact ⟨fun _ _ => id, fun _ _ => rfl, fun _ => id⟩
  rename_i k; exact namesBy _ (k 0 (Nat.zero_le _)) (List.forall_mem_map.2 fun j m => k j (Nat.lt_succ_iff.1 (List.mem_range.1 m)))
/-- What holds of all that is made ahead. -/
structure Made (h : Hash) (z : K.Secrets) : Prop where
  kept : ∀ i, (v.1.kept i).1 = (drawString K.pieces).evaluate h ∧ K.model.Holds h z.1 (v.1.kept i).2.1 ∧ ∀ k, (K.guard k).Holds h (z.2 k) ((v.1.kept i).2.2 k)
  said : ∀ i ≤ budget.links, (∀ s, v.1.said i s = ((v.1.kept i).said s).evaluate h) ∧ v.2.2 i = (said 0 (posted (v.2.1 i 0).2)).evaluate h
  junk : ∀ i, ∃ T, (v.2.1 i 0).2.trees 1 = [(name, T)]
variable {R budget v side} {x : K.Secrets} {bounds sizes once asks opens}
theorem Links.Good.late (g : R.Good budget x bounds sizes once asks opens) (z) : Avoids h (¬First ·) (R.late budget z name) ∧ ∀ v ∈ ((R.late budget z name).run h).support, Made budget v h z := by
  have told {n p} : Avoids h (¬First ·) (said n p).asExperimentStep := .step (lets.1.statement _ _ _ _)
  refine ⟨(Avoids.bind (ahead_avoids ((g.keys.model.avoids _).1.bind fun _ _ => (Avoids.each fun k => ((g.keys.guard k).avoids _).1).bind fun _ _ => (Avoids.step (lets.1.string _)).map _) fun _ _ =>
      (g.model.avoids ..).1.bind fun _ _ => (Avoids.each fun k => ((g.guard k).avoids ..).1).map _) fun _ _ => (Avoids.each fun _ => told.bind fun _ _ => (Avoids.each fun _ => told).map _).map _).bind fun _ _ =>
    ((ahead_avoids (.each fun _ => empty_avoids ..) fun _ _ => .each fun _ => hollow_avoids ..).bind fun _ _ => (Avoids.each fun _ => told).map _).map _, fun v m => ?_⟩
  obtain ⟨u, a, m⟩ := mem_bind m; obtain ⟨w, b, rfl⟩ := mem_map_run m
  rw [R.ahead_eq] at a; rw [hollowAll_eq] at b
  obtain ⟨f, a₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 a; rw [R.split] at a₁; obtain ⟨A, p, a₂⟩ := (PMF.mem_support_bind_iff ..).1 a₁; obtain ⟨G, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 a₂; obtain ⟨e, b₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 b
  obtain ⟨p₀, p'⟩ := mem_ahead p; obtain ⟨q₀, q'⟩ := mem_ahead q; obtain ⟨b₀, b'⟩ := mem_ahead b₁
  refine ⟨fun i => ⟨rfl, (p' i).elim (fun e => show K.model.Holds h z.1 (A i) from e ▸ (Store.at_make g.keys.model p₀).holds g.keys.model) (g.model.holds p₀), fun k => (q' i).elim (fun e => show (K.guard k).Holds h (z.2 k) (G i k) from e ▸ (Store.at_make (g.keys.guard k) (mem_each q₀ k)).holds (g.keys.guard k)) fun u =>
    (g.guard k).holds (mem_each q₀ k) (mem_each u k)⟩, fun i le => ⟨fun s => congrFun (if_pos (Nat.lt_succ_of_le le)) s, if_pos (Nat.lt_succ_of_le le)⟩, fun i => (b' i).elim (fun u => ?_) fun u => hollow_trees (mem_each u 0)⟩
  obtain ⟨d, -, r⟩ := mem_bind (mem_each b₀ 0); rw [step_map, PMF.mem_support_pure_iff] at r
  show ∃ T, (e i 0).2.trees 1 = _
  rw [u, r]; exact empty_trees ..
variable {z} (k : Made budget v h z)
include k
theorem Made.long {j} (le : j ≤ budget.links) : (v.2.2 j).length = 96 ∧ ∀ s, (v.1.said j s).length = 96 := ⟨(k.said j le).2 ▸ length_said .., fun s => by rw [(k.said j le).1]; cases s <;> exact length_said ..⟩
theorem Made.names : namesOf budget v side = namedBy side.isSome (listOf budget v side) (v.2.2 0) := if_pos fun _ le => (k.long le).1
/-- The names hit the copies of link n. -/
theorem Made.hits (new : ¬v.1.Meets budget side) {n} (le : n ≤ budget.links) {M G : Bytes} (l : M.length = 96 ∧ G.length = 96) (e : (bif side.isSome then G else M) = v.1.said n side) : Hits (namesOf budget v side) side.isSome M G (v.2.2 n) := fun cfg u lu => by
  have real : realIn side.isSome (cfg ++ M ++ u ++ G) = v.1.said n side := by
    rw [← e]; cases side.isSome <;> simp only [realIn, cond]
    · rw [show (cfg ++ M ++ u ++ G).length - 258 = cfg.length by simp [l, lu], List.append_assoc, List.append_assoc, List.drop_left, List.take_left' l.1]
    · exact List.drop_left' (by simp [l, lu])
  have look : (listOf budget v side).lookup (v.1.said n side) = some (v.2.2 n) := by
    rw [listOf, ← List.take_append_drop n (List.range _), List.map_append, List.lookup_append, List.drop_eq_getElem_cons (by simp; omega), List.getElem_range, List.map_cons, List.lookup_cons_self, List.lookup_eq_none_iff.2, Option.none_or]
    refine List.forall_mem_map.2 fun j m => bne_iff_ne.2 fun c => ?_
    have : j < n := by have := List.mem_range.1 (List.take_range ▸ m); omega
    exact new (Exists.intro n ⟨by omega, le, .inl ⟨j, this, c⟩⟩)
  have c : First (first (cfg ++ M ++ u ++ G)) := ⟨_, rfl⟩
  rw [k.names, namedBy, dif_pos c, ← first_inj c.choose_spec, real, look]; exact Keys.hits ⟨l.1, l.2, (k.long le).1⟩ _ _ lu
/-- With the copies up to link n, the names are those of all copies, but at first states of later ones. -/
theorem Made.early {turns y} (late : ¬Ahead.Early budget v.1 side turns y) : namedBy side.isSome ((listOf budget v side).take (turns.count .link + 1)) (v.2.2 0) y = namesOf budget v side y := by
  rw [k.names, namedBy, namedBy]; split; swap; · rfl
  rename_i c; generalize e : realIn _ _ = r
  conv_rhs => rw [← List.take_append_drop (turns.count .link + 1) (listOf ..), List.lookup_append, List.lookup_eq_none_iff (l := List.drop ..) |>.2 (by
    rw [listOf, ← List.map_drop]; refine List.forall_mem_map.2 fun j m => bne_iff_ne.2 fun u => ?_
    refine late ⟨_, c.choose_spec, j, ?_, ?_, e.trans u⟩
    exacts [by obtain ⟨i, -, rfl⟩ := List.getElem_of_mem m; simp; omega, Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_of_mem_drop m))]), Option.or_none]
omit k
theorem Links.drop {α : Type} (z name) (a : Ahead K → RA α) : VerifiableInference.Prob ((R.late budget z name).bind fun v => a v.1) = VerifiableInference.Prob ((R.ahead budget z).bind a) := funext fun E =>
  MeasureTheory.lintegral_congr fun h => by simp only [Links.late, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
theorem steps_start {I : Interface} (c : Star.Layer I) (a b sched) : ∀ (D : Adversary I) n v s, (c.world a).steps sched D n v s = (c.world b).steps sched D n v s
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query _ next, _, _, _ | .sample _ next, _, _, _ | .askPart _ _ next, _, _, _ => congrArg (RandomizedOracleAlgorithm.bind _) (funext fun _ => steps_start c a b sched (next _) ..)
  | .nextBatch next, _ + 1, v, _ => by
    simp only [World.steps]; cases sched v; · rfl
    exact congrArg (RandomizedOracleAlgorithm.bind _) (funext fun _ => steps_start c a b sched (next _) ..)
theorem Links.early {I : Interface} {F : Type} (c : Star.Layer I) (put) (shown : _ → F) (begin z) {limits} (run : Run (I.withLinks F) limits) : let W all := (early c put shown budget).world (earlyStart c put shown budget all begin)
    VerifiableInference.Prob ((R.ahead budget z).bind fun v => (W (.done v.kept)).experiment run.scheduler run.adversary run.batchCount) =
      VerifiableInference.Prob ((W (aheadOf (K.begin z) (fun y _ => R.relink z y) budget.links)).experiment run.scheduler run.adversary run.batchCount) := funext fun E => MeasureTheory.lintegral_congr fun h => by
  rw [Ride.run_bind, R.ahead_eq, PMF.bind_map]
  exact congrArg (eventProbability · E) (Eq.symm ((congrArg _ (Ride.assoc ..)).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun f => congrArg _ (steps_start ..))))))
end FlashProve.Compiler.Keys
