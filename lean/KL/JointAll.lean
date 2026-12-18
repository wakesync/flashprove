-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointAll.lean: services of several kinds side by side: kits with more files, others, and a board for public notes. -/
import KL.JointSites
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Prob Posting Extending Function Counted Star Kits
open Ride hiding run_map
open RandomizedOracleAlgorithm (each)
open HashCore (bitsOfBytes bitsOfBytes_injective)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
local notation "Seal" => HasUse [6, 23, 24, 26]
section
variable {A B : Type} {I : Interface} {n : ℕ} {M : Fin n → Type} {s : ∀ i, Service (I.moded (M i))} {P : ∀ i, Program (I.moded (M i)) A B} (told : ∀ i, Batch (M i) → A × B)
  {start turn rate b q p : ℕ} {N : Fin n → ℕ} (meet : ∀ i, Meet (s i) (P i) start rate (N i) b) {admits : ∀ i, M i → List ClientRequest → Prop}
  (turns : ∀ i, (∀ σ m r, ((s i).batch σ m r).QueryBound turn) ∧ ∀ σ m r a, ((P i).batch σ m r a).QueryBound turn)
include meet turns
/-- All members hide, with starts counted apart. -/
theorem all_below {ε : Fin n → ℝ≥0∞} (near : ∀ j, (s j).world.Near ((P j).world (told j)) ⟨admits j, b, q + (n * start + b * turn), p⟩ (ε j)) :
    Below (Service.all s).world ((Program.all P).world (leakOfAll told)) (Limits.all admits b q p) (∑ j, (ε j + b * ((rate * N j : ℕ) * (1 / 2 ^ 256)))) := by
  have change (j : Fin n) : Below (around _ j (starts s P told j)) (around _ j (starts s P told (j + 1))) (Limits.all admits b q p) (ε j) := fun run E => by
    have few i : (starts s P told j i).QueryBound start := by
      unfold Star.starts; split
      exacts [qb_done (qb_done (meet i).made.1 _) _, qb_done (meet i).real.1 _]
    rw [← root_out (c := two s P told) (d := plainly (s j)) (φ := Sum.inl) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ (s j).start _ (fun _ _ => rfl) (if_neg (lt_irrefl _)) fun _ _ _ => rfl,
      ← root_out (c := two s P told) (d := (P j).layer (told j)) (φ := Sum.inr) (g := starts s P told j) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ ((P j).begin (told j)) (starts s P told (j + 1))
        (fun i ne => if_congr (by have := mt Fin.ext ne; omega) rfl rfl) (if_pos (Nat.lt_succ_self _)) fun h y m => let ⟨z, u, e⟩ := mem_map_run m; e ▸ ((meet j).start h z u).1]
    refine tree_near (near j) _ run.few (fun id x => ?_) E
    have k v σ c' p' := build_ok (c := two s P told) (j := j) (turn := turn) (fun i σ => ⟨fun _ => by cases σ; exacts [qb_done (qb_done ((turns i).1 ..) _) _, qb_done (qb_done ((turns i).2 ..) _) _], (two_asks told meet i σ).2⟩)
      run.fits _ run.batchCount v σ [] _ _ _ (run.bounded c' p')
    refine ⟨lift_batches (fun _ => (k ..).1) _, (lift_bounded (fun _ => (k ..).2) _ _ (qb_each few)).mono ?_ le_rfl⟩
    have : run.batchCount * turn ≤ b * turn := Nat.mul_le_mul_right _ run.few
    show q + _ + _ ≤ q + _; omega
  let e (k : ℕ) : ℝ≥0∞ := if lt : k < n then ε ⟨k, lt⟩ + b * ((rate * N ⟨k, lt⟩ : ℕ) * (1 / 2 ^ 256)) else 0
  have hops : ∀ k ≤ n, Below (Service.all s).world (joint _ (starts s P told k)) (Limits.all admits b q p) (∑ i ∈ Finset.range k, e i) := fun k => by
    induction k with
    | zero => exact fun _ => atFirst told
    | succ k ih =>
      intro lt
      have := (((ih (Nat.le_of_lt lt)).trans (into told ⟨k, lt⟩)).trans (change _)).trans (outOf told meet _)
      rwa [Finset.sum_range_succ_comm, show e k = _ from dif_pos lt, add_comm (ε _), add_assoc, ← zero_add (∑ _ ∈ _, _)]
  have := (hops n le_rfl).trans (atLast told)
  rwa [zero_add, Finset.sum_range, Finset.sum_congr rfl fun (i : Fin n) _ => show e i = _ from dif_pos i.2] at this
end

/-! ## The published files in another form -/
section
variable {A B X : Type} {I : Interface} (f : I.Published → X)
def facing : Adversary { I with Published := X } → Adversary I
  | .stop => .stop
  | .query x next => .query x fun d => facing (next d)
  | .sample b next => .sample b fun d => facing (next d)
  | .nextBatch next => .nextBatch fun d => facing (next d)
  | .askPart i a next => .askPart i a fun d => facing (next d)
theorem facing_bounded : ∀ (D : Adversary { I with Published := X }) q p n, D.Bounded q p n → (facing D).Bounded q p n
  | .stop, _, _, _, _ => trivial
  | .query _ next, _, _, _, h => ⟨h.1, fun d => facing_bounded (next d) _ _ _ (h.2 d)⟩
  | .sample _ next, _, _, _, h | .nextBatch next, _, _, _, h => fun d => facing_bounded (next d) _ _ _ (h d)
  | .askPart _ _ next, _, _, _, h => ⟨h.1, h.2.1, fun d => facing_bounded (next d) _ _ _ (h.2.2 d)⟩
def posted (v : ServiceView I) : ServiceView { I with Published := X } := { v with published := f v.published }
abbrev posting (W : World RA I) : World RA { I with Published := X } := { W with start := W.start.bind fun a => .done (a.1, f a.2.1, a.2.2) }
variable {limits : Limits I.Mode} (run : Run { I with Published := X } limits)
def inner : Run I limits := ⟨run.scheduler ∘ posted f, fun c p => facing (run.adversary c (f p)), run.batchCount, fun _ => run.fits _, fun _ _ => facing_bounded _ _ _ _ (run.bounded ..), run.few⟩
theorem posting_eq (W : World RA I) : (posting f W).experiment run.scheduler run.adversary run.batchCount =
    (W.experiment (inner f run).scheduler (inner f run).adversary (inner f run).batchCount).bind fun v => .done (posted f v) := by
  have steps (D : Adversary { I with Published := X }) : ∀ n v σ, (posting f W).steps run.scheduler D n (posted f v) σ = (W.steps (run.scheduler ∘ posted f) (facing D) n v σ).bind fun v => .done (posted f v) := by
    induction D with
    | «stop» => exact fun _ _ _ => rfl
    | query _ _ ih | sample _ _ ih | askPart _ _ _ ih => exact fun _ _ _ => Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (ih ..).symm)))
    | nextBatch _ ih =>
      rintro (_ | n) v σ; · rfl
      rw [facing, World.steps, World.steps, comp_apply]
      cases run.scheduler (posted f v); · rfl
      exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (ih ..).symm)))
  exact (Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun a => (steps _ _ ⟨a.1, a.2.1, [], [], [], []⟩ _).symm))))
omit run
theorem holds_showing {s : Service I} {P} (k : HoldsInEveryRun s limits P) : HoldsInEveryRun (s.showing f) limits fun h v => ∃ u, v = posted f u ∧ P h u := fun run h v m =>
  let ⟨u, m, e⟩ := mem_map_run (posting_eq f run s.world ▸ m :); ⟨u, e, k (inner f run) h u m⟩
def showing (P : Program I A B) : Program { I with Published := X } A B := { P with start := P.start.bind fun a => .done (a.1, f a.2.1, a.2.2) }
theorem below_showing {s : Service I} {P : Program I A B} {told ε} (k : Below s.world (P.world told) limits ε) : Below (s.showing f).world ((showing f P).world told) limits ε := fun run E => by
  have e : (showing f P).world told = posting f (P.world told) := congrArg ((showing f P).layer told).world ((Ride.assoc ..).trans (Eq.symm (Ride.assoc ..)))
  have := k (inner f run) (posted f ⁻¹' E)
  rw [e, show (s.showing f).world = posting f s.world from rfl, posting_eq, posting_eq]
  simpa only [VerifiableInference.Prob, Ride.run_map, eventProbability, PMF.toOuterMeasure_map_apply] using this
def meetShowing {s : Service I} {P : Program I A B} {turn more rate N b} (k : Meet s P turn rate N b) (le : turn ≤ more) : Meet (s.showing f) (showing f P) more rate N b :=
  { k with
    real := ⟨qb_mono _ (qb_done k.real.1 _) le, fun σ => (k.real.2 σ).imp_left fun u _ _ => qb_mono _ (u _ _) le⟩
    made := ⟨qb_mono _ (qb_done k.made.1 _) le, fun σ => (k.made.2 σ).imp_left fun u _ _ _ => qb_mono _ (u _ _ _) le⟩
    start h y m := by obtain ⟨a, u, rfl⟩ := mem_map_run m; exact k.start h a u }
theorem Near.below {W W' : World RA I} {ε} (k : W.Near W' limits ε) : Below W W' limits ε := fun run E => tsub_le_iff_left.1 ((le_max_left _ _).trans ((le_iSup _ E).trans (k run)))
end

/-! ## A board -/
variable {Report Tail X : Type}
/-- It makes no file: the view shows what a turn names. -/
def board (Note Report : Type) : Service ((Ride.Linked Unit Report).moded Note) := ⟨Unit, .done (default, [], ()), fun _ _ _ => .done (none, fun _ => none, ()), fun _ _ _ => .done (none, ())⟩
def boardProgram (Note Report A B : Type) : Program ((Ride.Linked Unit Report).moded Note) A B := ⟨Unit, fun _ _ => none, .done (default, [], ()), fun _ _ _ _ => .done (none, fun _ => none, ()), fun _ _ _ _ => .done (none, ())⟩
def boardMeet {Note A B rate b} : Meet (board Note Report) (boardProgram Note Report A B) 0 rate 0 b :=
  ⟨fun _ _ => True, ⟨trivial, fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩, ⟨trivial, fun _ => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩, fun _ _ _ => ⟨rfl, fun _ _ => trivial⟩, fun _ _ _ => ⟨trivial, fun _ _ _ _ _ _ => trivial⟩,
    fun _ _ _ => ⟨⟨[], le_rfl, fun _ c => absurd rfl c⟩, fun _ _ _ _ _ _ => trivial⟩, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => le_self_add⟩
theorem board_below {Note A B told b q p} : Below (board Note Report).world ((boardProgram Note Report A B).world told) ⟨fun _ l => l = [], b, q, p⟩ 0 := .of_along fun h =>
  ⟨fun _ _ _ _ _ => True, ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => .pure ⟨rfl, trivial⟩, fun _ _ _ _ _ ⟨m, l⟩ e _ => by obtain rfl := List.map_eq_nil_iff.1 e; exact .pure ⟨rfl, trivial⟩,
    fun _ _ _ _ s t _ _ => by simp only [World.at, Layer.world, Program.layer]; cases s.2[t]? <;> exact .pure ⟨rfl, trivial⟩⟩, fun _ _ => .pure ⟨rfl, rfl, trivial⟩⟩

/-! ## Kits beside others -/
theorem bitCheck_few {A : Node Report} {w} (few : ∀ m, (A.protocol m).slots ≤ w) (σ t told h) : ∀ z ∈ ((A.bitCheck σ t told).run h).support, z.2.length + Node.shut z.1.2 * (2 * w) ≤ Node.shut σ * (2 * w) ∧ ∀ x ∈ z.2, Seal (bitsOfBytes x.1) := fun z v => by
  unfold Node.bitCheck at v
  split at v; swap; · cases (PMF.mem_support_pure_iff ..).1 v; exact ⟨(Nat.zero_add _).le, nofun⟩
  split at v; iterate 2 cases (PMF.mem_support_pure_iff ..).1 v; exact ⟨(Nat.zero_add _).le, nofun⟩
  rename_i draft e
  obtain ⟨_, u, rfl⟩ := mem_map_run v; obtain ⟨_, -, v⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_map_run v
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  refine ⟨?_, List.forall_mem_append.2 ⟨?_, ?_⟩⟩
  · have some : 0 < Node.shut σ := List.countP_pos_iff.2 ⟨_, List.getElem_mem lt, by rw [e]; rfl⟩
    have := few draft.outcome.1
    simp only [Node.shut, List.countP_set lt, e, List.length_append, List.length_map, List.length_range] at some ⊢
    obtain ⟨k, u⟩ := Nat.exists_eq_add_of_lt some
    change (A.protocol _).slots + _ + (_ - 1 + 0) * _ ≤ _
    rw [u, Nat.add_sub_cancel]; nlinarith
  · simp only [List.forall_mem_map]; exact fun _ _ => ⟨24, by decide, _, rfl⟩
  · simp only [List.forall_mem_map]; exact fun _ _ => ⟨26, by decide, _, rfl⟩
theorem fitted_few (A : Node Report) (mode draft requests told slot) : let l := (((A.fitted mode draft requests told).lookup slot).join.map (·.2)).getD []; l.length ≤ 2 ∧ ∀ x ∈ l, Seal (bitsOfBytes x.1) := by
  cases e : ((A.fitted mode draft requests told).lookup slot).join with
  | none => exact ⟨Nat.zero_le _, nofun⟩
  | some z =>
    obtain ⟨⟨⟨request, passes⟩, s⟩, -, u⟩ := List.mem_map.1 (show (slot, some z) ∈ A.fitted mode draft requests told from let ⟨_, _, u, _⟩ := List.lookup_eq_some_iff.1 (Option.join_eq_some_iff.1 e); by simp [u])
    obtain ⟨_, -, v⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 (Prod.mk.inj u).2).2
    cases v
    refine ⟨le_rfl, ?_⟩
    rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
    exacts [⟨23, by decide, _, rfl⟩, ⟨6, by decide, _, rfl⟩]
variable [Fintype Tail] [Nonempty Tail]
section
variable {A : Life Report Tail} {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks)
/-- Answers that are laid, and those that bit checks may add. -/
def Holds (w c : ℕ) (σ : (A.program A.any).State) : Prop := ∃ a, Covered σ.2.1 a ∧ a + Node.shut σ.2.2 * (2 * w) ≤ c
include good
theorem holds_on {c σ} (k : Holds sizes.slots c σ) (h) : (∀ m r a, ∀ y ∈ (((A.program A.any).batch σ m r a).run h).support, Holds sizes.slots (c + 4 * sizes.slots) y.2.2) ∧
    ∀ t a x, ∀ y ∈ (((A.program A.any).part σ t a x).run h).support, Holds sizes.slots c y.2 := by
  obtain ⟨n, u, v⟩ := k
  refine ⟨fun m r a y mem => ?_, fun t a x y mem => ?_⟩; swap
  · obtain ⟨_, w, rfl⟩ := mem_map_run mem; obtain ⟨z, w', rfl⟩ := mem_map_run w
    obtain ⟨p, q⟩ := bitCheck_few (A := A.node) (fun m => (good.small.slots m).2) _ _ _ h z w'
    exact ⟨_, u.program q, by dsimp only; omega⟩
  have same : Holds sizes.slots (c + 4 * sizes.slots) (σ.1, σ.2.1, σ.2.2.1 ++ [.refused], σ.2.2.2) := ⟨n, u, v.trans (Nat.le_add_right ..)⟩
  obtain _ | m := m; · cases (PMF.mem_support_pure_iff ..).1 mem; exact same
  obtain _ | a := a; · cases (PMF.mem_support_pure_iff ..).1 mem; exact same
  change _ ∈ (RandomizedOracleAlgorithm.run h (ite _ _ _)).support at mem; split at mem; swap; · cases (PMF.mem_support_pure_iff ..).1 mem; exact same
  obtain ⟨draft, -, rfl⟩ := mem_map_run mem
  refine ⟨_, u.program fun x m => let ⟨s, _, u⟩ := List.mem_flatMap.1 m; (fitted_few A.node ..).2 x u, ?_⟩
  have few : (A.Q m).slots ≤ _ := (good.small.slots m).2
  have := List.sum_le_card_nsmul _ 2 (List.forall_mem_map.2 fun s (_ : s ∈ List.range (A.Q m).slots) => (fitted_few A.node m draft r a s).1)
  rw [List.length_flatMap]
  refine (add_le_add_left (add_le_add_right this _) _).trans ?_
  simp only [Node.shut, List.countP_append, List.length_map, List.length_range, smul_eq_mul] at v ⊢
  change _ + (_ + 1) * _ ≤ _; nlinarith
theorem unsealed (h σ m r a) : Avoids h (¬ Seal ·) ((A.program A.any).batch σ m r a) := by
  obtain ⟨lets, first⟩ := Node.unsealed (A := A.node) (h := h)
  obtain _ | m := m; · trivial
  obtain _ | a := a; · trivial
  show Avoids _ _ (ite _ _ _); split; swap; · trivial
  refine ((Avoids.quiet ((Life.quiet good).2 _)).bind fun t _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step ?_).map _).map _
  exact (only_mapM fun _ _ => lets.tagged 22 _).bind ((lets.levelsAbove _ _ (by simp)).bind ((lets.statement _ _ _ _).bind ((lets.statement _ _ _ _).bind
    ((lets.write (fun _ => (Aside.salted (fun _ => []) (Aside.salted _ ((good.turn m _ _ t.1 []).2 ..).1).1).2) (fun _ => by simp only [List.append_assoc]; exact first _ ⟨m, .inl ⟨_, rfl⟩⟩) _ _).bind (only_pure _)))))
end
theorem covered_first {n} {v : Fin n → VerifiableInference.Table} {c : Fin n → ℕ} (k : ∀ i, Covered (v i) (c i)) : Covered (firstOf v) (∑ i, c i) := by
  choose Z few all using k
  refine ⟨(List.ofFn Z).flatten, by rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; exact Finset.sum_le_sum fun i _ => few i, fun y m => ?_⟩
  obtain ⟨i, m⟩ := not_forall.1 fun e => m (List.findSome?_eq_none_iff.2 fun i _ => e i)
  exact (all i y m).imp_left fun u => List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, u⟩
variable {S : Sites Report Tail} {x : ∀ i, (S.node i).Secrets} {more more' : (∀ i, (S.node i).T.Randomness) → RA X} {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks)
  {a f : ℕ} (nodes : ∀ i, ∃ V g b z o, z.slots ≤ sizes.slots ∧ Nonempty (((S.node i).narrow V g).Good b z o a)) (few : ∀ r, (more r).QueryBound f ∧ (more' r).QueryBound f)
include nodes in
theorem turn_asks (σ) : (∀ m r, ((service S more x).batch σ m r).QueryBound a) ∧ ∀ t y, ((service S more x).part σ t y).QueryBound 0 := by
  choose _ _ _ _ _ _ g using nodes
  refine ⟨fun _ _ => qb_done (((Node.service_asks (g _).some (x _)).2 _).1 ..) _, fun t _ => ?_⟩
  simp only [service, Service.also, Sites.service, Kits.together, Service.all]; cases σ.2[t]?; exacts [trivial, qb_done (Node.part_quiet ..) _]
def meet (first) {start rate} (le : (S.m * a + f ≤ start ∧ a ≤ start) ∧ (S.n * (9 * once + 14) + f ≤ start ∧ turn sizes once asks ≤ start) ∧ 4 * sizes.slots ≤ rate) (b) : Meet (service S more x) (program S first more') start rate (4 * sizes.slots * b) b where
  Room k σ := ∃ c : Fin S.n → ℕ, (∀ e, Holds sizes.slots (c e) (σ.2.1 e)) ∧ ∑ e, c e + 4 * sizes.slots * k ≤ 4 * sizes.slots * b
  real := ⟨qb_mono _ (service_asks (fun r => (few r).1) fun i => let ⟨_, _, _, _, _, _, g⟩ := nodes i; ⟨_, _, _, _, _, g⟩).choose_spec.1 le.1.1, fun σ => (turn_asks nodes σ).imp_left fun u _ _ => qb_mono _ (u _ _) le.1.2⟩
  made := (program_asks (fun r => (few r).2) good first).imp (qb_mono _ · le.2.1.1) fun k σ => (k σ).imp_left fun u _ _ _ => qb_mono _ (u _ _ _) le.2.1.2
  start h y m := by
    obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, v⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_map_run v
    exact ⟨funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl, fun k le => ⟨0, fun _ => ⟨0, ⟨[], le_rfl, fun _ c => absurd rfl c⟩, ((Nat.zero_add _).trans (Nat.zero_mul _)).le⟩, by simpa using Nat.mul_le_mul_left _ le⟩⟩
  less k σ := fun ⟨c, u, v⟩ => ⟨⟨c, u, by nlinarith⟩, fun h m r t y mem => by
    simp only [program, before] at mem
    revert mem; cases (turns S X).pass σ.1 m <;> intro mem; swap; · cases (PMF.mem_support_pure_iff ..).1 mem; exact ⟨c, u, by nlinarith⟩
    rename_i m; obtain ⟨e, m⟩ := m
    obtain ⟨_, w, rfl⟩ := mem_map_run mem; obtain ⟨z, w', rfl⟩ := mem_map_run w
    refine ⟨update c e (c e + 4 * sizes.slots), keep₂ (R := fun e c s => Holds (A := S.life e) sizes.slots c s) u ((holds_on (good.life e) (u e) h).1 _ _ _ z w'), ?_⟩
    rw [Finset.sum_update_of_mem (Finset.mem_univ _)]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Finset.erase_eq] at v; nlinarith⟩
  room k σ := fun ⟨c, u, v⟩ => ⟨let ⟨Z, p, q⟩ := covered_first (c := c) fun e => let ⟨_, ⟨Z, p, q⟩, r⟩ := u e; ⟨Z, by omega, q⟩; ⟨Z, by omega, q⟩, fun h t r y z mem => by
    simp only [program, before] at mem
    revert mem; cases (turns S X).place σ.1 t <;> intro mem; · cases (PMF.mem_support_pure_iff ..).1 mem; exact ⟨c, u, v⟩
    rename_i t; obtain ⟨_, w, rfl⟩ := mem_map_run mem; clear mem
    simp only [copies, Kits.program, Kits.programs, Program.all] at w
    revert w; cases σ.2.2[t]? <;> intro w; · cases (PMF.mem_support_pure_iff ..).1 w; exact ⟨c, u, v⟩
    obtain ⟨z, w', rfl⟩ := mem_map_run w
    exact ⟨c, fun e => keep (Q := fun e s => Holds (A := S.life e) sizes.slots (c e) s) (u e) fun k => (holds_on (good.life _) k h).2 _ _ _ z w', v⟩⟩
  blind v N h σ m r t := fun ⟨Z, _, u⟩ => Avoids.values (ok := (¬ Seal ·)) (fun y o => by_contra fun c => o (u y c).2) (by
    simp only [program, before]; cases (turns S X).pass σ.1 m; exacts [((unsealed (good.life _) ..).map _).map _, trivial])
  shy v N h σ m r cover F one := by
    obtain ⟨_, _, _, _, _, u, ⟨g⟩⟩ := nodes m.1
    simp only [service, Service.also, Sites.service, Kits.together, Service.all, Ride.run_map, expect_map]
    exact (Node.meet g (x _) ((Nat.mul_le_mul_left 4 u).trans le.2.2) 0).shy v N h _ _ _ cover _ fun _ => one _
end FlashProve.Compiler.Joint
