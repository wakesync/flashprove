-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarTop.lean: services tied to common roots have zero knowledge in one view. -/
import KL.StarEach
import KL.StarShow
import KL.Drawn
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
def labels {K : Type} (B : Finset K) : ℕ := (exists_labels (B → Digest)).choose
def labelAt {K : Type} (B : Finset K) (i : Fin (labels B + 1)) (a : K) : Digest := if m : a ∈ B then (exists_labels (B → Digest)).choose_spec.some i ⟨a, m⟩ else fun _ => false
theorem mean_labels {K : Type} (B : Finset K) (F : _ → ℝ≥0∞) : expect (unif _) (fun i => F (labelAt B i)) = expect (labLaw B) F := by
  rw [labLaw, expect_map, ← expect_equiv (exists_labels (B → Digest)).choose_spec.some]; rfl
variable {Report : Type} (S : Star Report) (M : ℕ)
abbrev Key : Type := Fin S.k × (ℕ ⊕ ℕ × ℕ)
/-- The keys of all states and coins of the bonds. -/
def box : Finset S.Key := Finset.univ ×ˢ (Finset.range (2 * M + 1)).disjSum (Finset.range M ×ˢ Finset.range (2 ^ 97))
abbrev Sides : Type := Fin S.n → List Compiler.Bytes × (Bool → Side)
variable (L : S.Key → Digest)
abbrev coins (e : Fin S.k) : Tosses := fun k i => L (e, .inr (k, i))
def sideAt (sides : S.Sides) (roots : Fin S.m → Side) (e : Fin S.k) : Bool → Side := (S.bond e).order (roots (S.stockOf e)) (sides (S.nodeOf e)).2
def laidAt (e side) (a : Inner) := ((S.bond e).laid (fun j => L (e, .inl j)) (S.coins L e) M side a).asExperimentStep
/-- A bond from what its sides show. -/
def picked (e : Fin S.k) (s : List Compiler.Bytes) (side : Bool → Side) : ROA (Option (List Compiler.Bytes × Entries)) := let B := S.bond e
  B.own.bind fun o => (B.inner (S.coins L e) s side (B.pick (S.coins L e) s side) o).asExperimentStep.bind (S.laidAt M L e side)
def after (sides : S.Sides) (roots : Fin S.m → Posted × Side) : ROA (S.Files × Entries) :=
  (each fun e => S.picked M L e (sides (S.nodeOf e)).1 (S.sideAt sides (fun j => (roots j).2) e)).bind fun y => .done ((fun j => (roots j).1, (pack y).1), (pack y).2)
/-- Blank roots, and bonds at the coins that were drawn ahead. -/
def more (sides : S.Sides) : ROA (S.Files × Entries) := (each fun j => (S.stock j).shown (S.stock j).blank (S.atStock (S.coins L) j)).bind (S.after M L sides)
theorem mem_box {e} : (∀ j ≤ 2 * M, (e, .inl j) ∈ S.box M) ∧ ∀ k < M, ∀ i < 2 ^ 97, (e, .inr (k, i)) ∈ S.box M := by
  simp only [box, Finset.mem_product, Finset.mem_univ, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_range, true_and]; exact ⟨fun _ => Nat.lt_succ_of_le, fun _ a _ b => ⟨a, b⟩⟩
attribute [local irreducible] box low Under
variable {S} (z : S.Secrets) {c : Layer (nodes S.node)} (φ : (together S.node z.x).State → c.State)
abbrev last := above S.node (S.atNode (S.coins L)) (S.more M L) z.x c φ
/-- The start of the service, then the given steps. -/
def served : World RandomizedOracleAlgorithm ((nodes S.node).also S.Files) := Layer.world ⟨c.State, c.laid, c.batch, c.part⟩ ((S.service z).start.bind fun a => .done (a.1, a.2.1, φ a.2.2))
/-- The steps ask few inputs, none of a bond, and lay seals only. -/
structure Tame (asks : ℕ) : Prop where
  few : ∀ σ, (∀ b, (c.batch σ b).QueryBound asks) ∧ ∀ i a, (c.part σ i a).QueryBound 0
  avoids : ∀ h ok, Lets' h ok → Seals ok → (∀ i y, (S.node i).Begins y → ok y) → ∀ σ b, Avoids h ok (c.batch σ b)
  seals : let Sealed σ := ∀ y, c.laid σ y ≠ none → HasUse [6, 23, 24, 26] y
    (∀ σ, Sealed (φ σ)) ∧ ∀ h σ, Sealed σ → (∀ b, ∀ y ∈ ((c.batch σ b).run h).support, y.1.1 = b.mode ∧ Sealed y.2) ∧ ∀ i a, ∀ y ∈ ((c.part σ i a).run h).support, Sealed y.2
abbrev Pre : Type := (Commitment × (nodes S.node).Published × (together S.node z.x).State) × S.Sides
def pre : ROA (Pre z) := (together S.node z.x).start.bind fun a => (each fun i => ((S.node i).sides (z.x i) (a.2.2.1 i).2.2.1).asExperimentStep).bind fun s => .done (a, s)
abbrev Roots (S : Star Report) : Type := ∀ j, (S.stock j).Drawn × Posted × Side
def pre' : ROA (Pre z × S.Roots) := (pre z).bind fun w => (each fun j => (S.stock j).make (z.y j)).bind fun r => .done (w, r)
def cut (s : S.Sides) : S.Sides := fun i => ((s i).1, fun c => ((s i).2 c).cut (S.atNode (S.coins L) i c))
def lists (e c) := (S.bond e).order (S.atStock (S.coins L) (S.stockOf e)) (S.atNode (S.coins L) (S.nodeOf e)) c
theorem lists_wide (e c) : (S.bond e).lists (S.coins L e) c ⊆ lists L e c := fun l m => by
  unfold lists Bond.order; split <;> rename_i u <;> refine List.mem_flatMap.2 ⟨e, List.mem_finRange e, ?_⟩
  · rwa [if_pos ⟨rfl, u.symm⟩]
  · rwa [if_pos rfl, ← Bool.eq_not.2 u]
section
variable (w : Pre z × S.Roots) (e : Fin S.k)
def whole : Bool → Side := S.sideAt w.1.2 (fun j => (w.2 j).2.2) e
def shown (c : Bool) : Side := (whole z w e c).cut (lists L e c)
theorem shown_eq : shown L z w e = S.sideAt (cut L w.1.2) (fun j => (w.2 j).2.2.cut (S.atStock (S.coins L) j)) e := funext fun c => by
  simp only [shown, whole, sideAt, lists, Bond.order]; split <;> rfl
def known : (S.bond e).Data := z.data e (w.1.1.2.2.1 _).2.2.1 (w.2 _).1
def matched : (S.bond e).Two := let B := S.bond e; let s := (w.1.2 (S.nodeOf e)).1; let D := known z w e; let D' := B.pick (S.coins L e) s (shown L z w e)
  (s, shown L z w e, D, D', Classical.epsilon fun π => eventProbability (unif _) {t | ¬ B.Agree (S.coins L e) (s, shown L z w e, D, D', π) t} ≤ 2 * eventProbability (unif _) {t | ¬ B.Kept (S.coins L e) s (whole z w e) D t})
def piece (other : Bool) := ((S.bond e).thin (S.coins L e) other (matched L z w e)).bind (·.elim (.done none) (S.laidAt M L e (shown L z w e)))
end
variable {limits : Limits (nodes S.node).Mode} (run : Run ((nodes S.node).also S.Files) limits)
def rest (w : Pre z) (y : S.Files × Entries) := (last M L z φ).steps run.scheduler (run.adversary w.1.1 (w.1.2.1, y.1)) run.batchCount { commitment := w.1.1, published := (w.1.2.1, y.1) } (y.2, φ w.1.2.2)
/-- No first input of a bond comes twice. -/
def Apart (es : Entries) : Prop := es.Pairwise fun a b => (∃ e, (S.bond e).Begins a.1) → a.1 ≠ b.1
def ending (w : Pre z × S.Roots) (y : Fin S.k → Option (List Compiler.Bytes × Entries)) :=
  if (∃ e, y e = none) ∨ ¬ Apart (S := S) (pack y).2 then .done none else (rest M L z φ run w.1 ((fun j => (w.2 j).2.1, (pack y).1), (pack y).2)).bind fun v => .done (some v)
/-- The run with bonds at drawn states and coins, from the provider's data or from picked ones. -/
def middle (other : Bool) := (pre' z).bind fun w => (each fun e => piece M L z w e other).bind (ending M L z φ run w)
def realRest (w : Pre z × S.Roots) (made : Fin S.k → List Compiler.Bytes) := let p := (w.1.1.2.1, fun j => (w.2 j).2.1, made)
  (served z φ).steps run.scheduler (run.adversary w.1.1.1 p) run.batchCount { commitment := w.1.1.1, published := p } (φ w.1.1.2.2)
def keyedRun : Keyed S.Key (ServiceView ((nodes S.node).also S.Files)) := .lift (pre' z) fun w => keach (fun e κ => .lift (S.bond e).own fun o => Bond.keyed (e, ·) (known z w e) o (w.1.2 (S.nodeOf e)).1 (whole z w e) κ)
  fun made => .lift (realRest z φ run w made) fun v => .done (some v)
theorem keyed_real (E) : VerifiableInference.Prob (keyedRun z φ run).plain (Keyed.Gives E) ≤ VerifiableInference.Prob ((served z φ).experiment run.scheduler run.adversary run.batchCount) E := prob_mono fun h => by
  have e : (served z φ).experiment run.scheduler run.adversary run.batchCount = (pre' z).bind fun w =>
      (each fun e => (S.bond e).own.bind fun o => ((S.bond e).make (known z w e) o (w.1.2 (S.nodeOf e)).1 (whole z w e)).asExperimentStep).bind (realRest z φ run w) := by
    refine (Ride.assoc ..).trans ((Ride.assoc ..).trans ?_)
    simp only [pre', pre, files, Ride.assoc]
    exact congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..)))))
  simp only [e, keyedRun, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
  refine expect_mono _ fun w => (keach_plain (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (fun e κ => ?_) _).trans (expect_mono _ fun y => ?_)
  · simp only [Keyed.plain_lift, Ride.run_bind, Ride.run_step, expect_bind, expect_pure]
    exact expect_mono _ fun o => Bond.plain_keyed ..
  · rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
variable {M L z φ} {bounds sizes opens room abort guess once asks} (good : S.Good bounds sizes opens room abort guess once M asks) (tame : Tame z φ asks)
theorem own_quiet (B : Bond) : B.own.QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
theorem own_law (B : Bond) (h G) : expect (B.own.run h) G = expect (unif _) fun t => expect (saltLaw B.trees B.leaves 40) fun σ => G (t, σ) := by
  rw [(run_quiet h _ _ (own_quiet _)).trans (drawn_withSalts ..), KL.law_uniform, expect_bind]; simp only [expect_map]
include good
theorem pre_bound : (pre z).QueryBound (2 * S.n * asks) ∧ ∀ j y, ((S.stock j).make y).QueryBound (once.start + 2) :=
  ⟨qb_mono _ (ManyProofsKit.qb_bind (qb_done (qb_each (c := asks) fun i => qb_done (qb_done (Nat.zero_add asks ▸ ManyProofsKit.qb_bind (good.node i).form.draws.1 fun r =>
    qb_done (FewAlg.queryBound (Q := Any) (step (m := DA) ((good.node i).turn.2 _ r).1.1 (fun _ _ => done trivial) le_rfl)) _) _) _) _) fun _ => qb_done (qb_each fun i => FewAlg.queryBound ((good.node i).turn.2 ..).1.2) _) (by rw [mul_assoc]; omega),
    fun j y => Nat.zero_add (once.start + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery (good.stock j).draw ..) fun d => qb_done (FewAlg.queryBound ((good.stock j).asks y d.1 d.2).2) _⟩
omit good in
include tame in
theorem rest_bound : (∀ w y, (rest M L z φ run w y).QueryBound (limits.queries + limits.batches * asks)) ∧ ∀ w y, (realRest z φ run w y).QueryBound (limits.queries + limits.batches * asks) :=
  have le := Nat.add_le_add_left (Nat.mul_le_mul_right asks run.few) limits.queries
  have one {σ : Type} (o x) (s : σ) : (ask o x s).QueryBound 1 := by cases o; exacts [fun _ => trivial, trivial]
  ⟨fun _ _ => qb_mono _ (steps_bound (W := last M L z φ) (fun _ _ => trivial) (fun _ _ => one ..) (fun _ _ => qb_done ((tame.few _).1 _) _) (fun _ _ _ => qb_done ((tame.few _).2 _ _) _)
    _ _ _ _ _ _ _ (run.bounded ..)) le, fun _ _ => qb_mono _ (steps_bound (W := served z φ) (fun _ _ => trivial) (fun _ _ => one ..) (tame.few · |>.1) (tame.few · |>.2) _ _ _ _ _ _ _ (run.bounded ..)) le⟩
omit good in
theorem laid_bound (e side) (o : Option Inner) : (o.elim (.done none) (S.laidAt M L e side)).QueryBound (M * 2 ^ 41 + 5) := by cases o; exacts [trivial, FewAlg.queryBound (Bond.few_laid ..)]
theorem piece_bound : (∀ w e other, (piece M L z w e other).QueryBound (asks + (M * 2 ^ 41 + 5))) ∧ ∀ e s side, (S.picked M L e s side).QueryBound (asks + (M * 2 ^ 41 + 5)) :=
  ⟨fun w e other => ManyProofsKit.qb_bind (Nat.zero_add asks ▸ ManyProofsKit.qb_bind (own_quiet _) fun o => by
    split; swap; · trivial
    cases other <;> exact qb_done (FewAlg.queryBound (few_inner (good.bond e) ..)) _) (laid_bound _ _),
   fun e _ _ => Nat.zero_add (asks + _) ▸ ManyProofsKit.qb_bind (own_quiet _) fun _ => ManyProofsKit.qb_bind (FewAlg.queryBound (few_inner (good.bond e) ..)) fun a => laid_bound _ _ (some a)⟩
omit good in
include tame in
theorem ending_bound (w y) : (ending M L z φ run w y).QueryBound (limits.queries + limits.batches * asks) := by unfold ending; split; exacts [trivial, qb_done ((rest_bound run tame).1 ..) _]
theorem pre_bound' : (pre' z).QueryBound (2 * S.n * asks + S.m * (once.start + 2)) := ManyProofsKit.qb_bind (pre_bound good).1 fun _ => qb_done (qb_each fun _ => (pre_bound (z := z) good).2 ..) _
omit good in
variable (S M) in
/-- A bound on the queries of all parties. -/
def total (start asks b q : ℕ) : ℕ := 2 * S.n * asks + S.m * (start + 2) + (S.k * (asks + (M * 2 ^ 41 + 6)) + (q + b * asks)) + (M * 2 ^ 41 + 5)
local notation "𝐐" => total S M (ProverSizes.start once) asks (VerifiableInference.Limits.batches limits) (VerifiableInference.Limits.queries limits)
omit good in
variable (S M) in
def states : List S.Key := List.finRange S.k ×ˢ (List.range (2 * M + 1)).map .inl
omit good in
theorem mem_states {a} : a ∈ S.states M ↔ ∃ e, ∃ j ≤ 2 * M, a = (e, .inl j) := by obtain ⟨e, a⟩ := a; simp [states, Nat.lt_succ_iff, eq_comm]
include tame in
theorem laid_under (apart : ∀ a ∈ S.states M, (L a ≠ fun _ => false) ∧ ∀ b ∈ S.states M, L a = L b → a = b) (h : Hash) (off : ∀ x, h x ∉ (S.states M).map L) (E) :
    eventProbability ((middle M L z φ run false).run h) (Keyed.Gives E) ≤ eventProbability (((keyedRun z φ run).run (S.box M) L [] [] []).run h) (Keyed.Gives E) := by
  let Own e y := (S.bond e).Begins y ∨ ∃ j ≤ 2 * M, At (L (e, .inl j)) y
  let ok y := ¬ ∃ e, Own e y
  have zero : digestBytes (fun _ => false) = zeros := congrArg (littleEndian 32) (Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_ofBits])
  have first {label d e j} (le : j ≤ 2 * M) : ¬ At (L (e, .inl j)) (chainInput zeros label d) := fun a => (apart _ (mem_states.2 ⟨e, j, le, rfl⟩)).1 (a.eq (zero ▸ at_chain ..))
  have form {y} (o : ¬ ok y) : ∃ u ∈ [2, 3, 8, 12], ∃ b, y = hashInput u b := by
    obtain ⟨e, ⟨d, rfl⟩ | ⟨j, -, u, m, _, rfl⟩⟩ := not_not.1 o
    exacts [⟨2, by simp, _, rfl⟩, ⟨u, m, _, rfl⟩]
  have use u (m : u < 128 ∧ u ∉ [2, 3, 8, 12]) x : ok (bitsOfBytes (tagged u x)) := by_contra fun o => by
    obtain ⟨v, m', b, e⟩ := form o; exact m.2 ((hashInput_inj m.1 (by simp at m'; omega) e).1 ▸ m')
  have new {y x e j} (le : j ≤ 2 * M) (a : At (h y) x) : ¬ At (L (e, .inl j)) x := fun b => off y (List.mem_map.2 ⟨_, mem_states.2 ⟨e, j, le, rfl⟩, b.eq a⟩)
  have lets : Lets' h ok := ⟨fun b even => by_contra fun o => let ⟨_, _, _, e⟩ := form o; HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m => use u (by simp at m ⊢; omega),
    fun y label m data ⟨e, o⟩ => o.elim (fun ⟨d, u⟩ => (good.bond e).label.2 ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels]; decide : ∀ a ∈ innerLabels, Ride.Fit a) _ m) (good.bond e).label.1 u).2.1 ▸ m))
      fun ⟨j, le, a⟩ => new le (at_chain ..) a,
    fun y u m x ⟨e, o⟩ => o.elim (fun ⟨d, v⟩ => by have := (hashInput_inj (by simp at m; omega) (by norm_num) v).1; simp [this] at m) fun ⟨j, le, a⟩ => new le ⟨u, .tail _ m, x, rfl⟩ a⟩
  have seals : Seals ok := fun u m => use u (by simp at m ⊢; omega)
  have part {N A} {p : Committed N A} {y} (b : Begins p y) : ∃ l d, y = chainInput zeros l d := let ⟨_, b⟩ := b; b.elim (⟨_, _, ·⟩) (⟨_, _, ·.2⟩)
  have node i y (b : (S.node i).Begins y) : ok y := fun ⟨e, o⟩ => o.elim (fun o => (good.apart e y o).1 i b) fun ⟨j, le, a⟩ => by
    obtain ⟨_, _, rfl⟩ : ∃ l d, y = chainInput zeros l d := let ⟨_, b⟩ := b; b.elim (fun ⟨_, e⟩ => ⟨_, _, e⟩) fun ⟨_, _, b⟩ => b.elim part fun ⟨_, _, b⟩ => part b
    exact first le a
  have start : Avoids h ok (pre' z) := (((Avoids.each fun i => Node.avoids_start (good.node i) lets (node i) _).map _).bind fun _ _ => (Avoids.each fun i => .step (Node.only_sides (good.node i) lets (node i) _ _)).map _).bind fun _ _ =>
    (Avoids.each fun j => Stock.avoids_make lets (good.stock j) (fun y b ⟨e, o⟩ => o.elim (fun o => (good.apart e y o).2 j b) fun ⟨_, le, a⟩ => by obtain ⟨_, _, rfl⟩ := part b; exact first le a) _).map _
  simp only [event_eq, Keyed.gives, middle, Ride.run_bind, expect_bind]
  refine le_trans (expect_mono _ fun w => ?_) ((low_lift (U := fun c => c.1.val < 0) nofun _ start).trans (low_le _ nofun nofun))
  refine keach_low (P := Apart (S := S)) (fun _ _ p => (List.pairwise_append.1 p).2.1) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ Own e z.1) (U := fun i (c : S.Key) => c.1.val < i) (fun e old before κ G no le => ?_) [] nofun _ _
    (fun y u => by rw [ending, if_pos (by rwa [List.append_nil] at u)]; exact expect_pure ..) fun y own => ?_
  · refine le_trans ?_ (low_lift (fun z m o => o ((before z m).imp fun _ => And.right)) _ (.quiet (own_quiet _)))
    simp only [piece, Bond.thin, Ride.run_bind, expect_bind]
    refine expect_mono _ fun o => ?_
    split; swap; · simp [RandomizedOracleAlgorithm.run, expect_pure]
    rename_i agree
    simp only [cond, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, expect_pure, Option.elim_some, laidAt]
    generalize made : DeterministicOracleAlgorithm.evaluate h (Bond.laid ..) = y
    obtain _ | y := y; · exact zero_le
    by_cases new : Apart (S := S) (y.2 ++ old); swap; · exact (no y new).trans_le zero_le
    obtain ⟨a, b⟩ := Bond.low_keyed (f := E.indicator 1) (old := old) (key := (e, ·)) (Old := fun c => c.1.val < e.val) (Q := fun y => ∃ e' : Fin S.k, e'.val < e.val + 1 ∧ Own e' y)
      ⟨lets, ⟨Prod.mk_right_injective e, fun _ => lt_irrefl _, S.mem_box M⟩, fun j u j' v c => by simpa using (apart _ (mem_states.2 ⟨e, j, u, rfl⟩)).2 _ (mem_states.2 ⟨e, j', v, rfl⟩) c,
        fun y ⟨e', _, o⟩ n => n ⟨e', o⟩, fun j u y a => ⟨e, Nat.lt_succ_self _, .inr ⟨j, u, a⟩⟩⟩ (good.bond e) (known z w e) o _ (whole z w e) κ seals
      (fun y b => ⟨⟨e, Nat.lt_succ_self _, .inl b⟩, fun j u => let ⟨_, c⟩ := b; c ▸ first u⟩) (fun x m => by
        obtain ⟨e', lt, o⟩ := before x m
        refine ⟨⟨e', lt.trans (Nat.lt_succ_self _), o⟩, fun j u a => ?_⟩
        obtain o | ⟨j', v, o⟩ := o
        · obtain ⟨_, c⟩ := o; exact first u (c ▸ a)
        · exact lt.ne (congrArg (·.1.val) ((apart _ (mem_states.2 ⟨e', j', v, rfl⟩)).2 _ (mem_states.2 ⟨e, j, u, rfl⟩) (o.eq a))))
      (fun c => List.Subset.trans (List.subset_append_left ..) (lists_wide L e c)) (fun a u b x v => (List.pairwise_append.1 new).2.2 a u x v ⟨e, b⟩) agree.1 made
    exact (le y a).trans ((low_mono fun c u => u.elim (·.trans (Nat.lt_succ_self _)) fun ⟨_, c⟩ => c ▸ Nat.lt_succ_self _).trans b)
  rw [List.append_nil] at own ⊢
  generalize es : (pack y).2 = es' at own
  unfold low; refine le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => ?_
  rw [Keyed.run_last, expect_map, ending, es]
  split; · exact (expect_pure ..).trans_le zero_le
  rw [Ride.run_map, expect_map]
  have none x (o : ok x) : es'.lookup x = none := lookup_none fun z m e => o ((e ▸ own z m :).imp fun _ => And.right)
  have sim : Sim h (hashWithValues (es'.lookup ·) h) ∅ (rest M L z φ run w.1 ((fun j => (w.2 j).2.1, (pack y).1), es')) (realRest z φ run w (pack y).1) Eq := by
    have both {α : Type} {a : ROA α} {β : Type} {k : α → _} {R : β × (last M L z φ).State → α → Prop} (v : Avoids h ok a) (r : ∀ y ∈ (a.run h).support, R (k y) y) : Sim h (hashWithValues (es'.lookup ·) h) ∅ (a.bind fun y => .done (k y)) a R :=
      ((sim_same (v.values none)).bind (k' := .done) fun y _ e => Sim.done (e.1 ▸ r y e.2)).right (by rw [Ride.run_bind]; exact (PMF.bind_pure _).symm)
    refine Sim.steps (W := last M L z φ) (W' := served z φ) (ok := fun _ => True) (R := fun s s' => s = (es', s') ∧ ∀ y, c.laid s' y ≠ .none → HasUse [6, 23, 24, 26] y) (fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ (fun _ _ _ => trivial) _ _ _ _ _ ⟨rfl, tame.seals.1 _⟩
    · rintro _ s ⟨rfl, k⟩ x
      show Sim _ _ _ (ask ((es'.lookup x).or (c.laid s x)) ..) (ask (c.laid s x) ..) _
      cases u : c.laid s x; swap
      · obtain ⟨v, m, _, rfl⟩ := k x (u ▸ nofun)
        erw [none _ (seals v m _)]; exact Sim.done ⟨rfl, rfl, k⟩
      cases c : es'.lookup x
      · exact Sim.query rfl fun _ => ⟨by simp [hashWithValues, c], rfl, k⟩
      · exact Sim.skip fun y m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨by simp [hashWithValues, c], rfl, k⟩
    · rintro _ s ⟨rfl, k⟩ b -; exact both (tame.avoids h ok lets seals node ..) fun y m => have u := (tame.seals.2 h s k).1 b y m; ⟨Prod.ext u.1.symm rfl, rfl, u.2⟩
    · rintro _ s ⟨rfl, k⟩ i a; exact both (.quiet ((tame.few _).2 ..)) fun y m => ⟨rfl, rfl, (tame.seals.2 h s k).2 i a y m⟩
  have := sim (E.indicator 1) (E.indicator 1) (fun _ => 0) (fun x => by by_cases m : x ∈ E <;> simp [m]) fun _ _ e => by simp [e]
  rwa [cost_none, expect_zero, add_zero, add_zero] at this
include tame in
theorem middle_real (E) : let N := S.k * (2 * M + 1); expect (labLaw (S.box M)) (fun L => VerifiableInference.Prob (middle M L z φ run false) (Keyed.Gives E)) ≤
    VerifiableInference.Prob ((served z φ).experiment run.scheduler run.adversary run.batchCount) E + (N * (2 * 𝐐 + N) : ℕ) * (1 / 2 ^ 256) := by
  intro N
  have len : (S.states M).length = N := by simp [states, List.length_product, N]
  have bad := labels_apart (S.states M) (fun a m => by obtain ⟨e, j, le, rfl⟩ := mem_states.1 m; exact (S.mem_box M).1 j le) fun _ => false
  rw [event_eq, len] at bad
  refine le_trans ?_ ((add_le_add (add_le_add ((Keyed.ahead_le (B := S.box M) _ E).trans (keyed_real z φ run E)) (le_refl (2 * (𝐐 * (N * (1 / 2 ^ 256))) : ℝ≥0∞))) bad).trans_eq (by push_cast; ring))
  rw [← expect_const (labLaw (S.box M)) (2 * _), ← expect_add, ← expect_add]
  refine expect_mono _ fun L => ?_
  by_cases apart : ∀ a ∈ S.states M, (L a ≠ fun _ => false) ∧ ∀ b ∈ S.states M, L a = L b → a = b
  swap; · exact (FlashProve.Proof.prob_le_one ..).trans (by rw [Set.indicator_of_mem (by exact apart)]; exact le_add_self)
  refine le_trans ((moved ((S.states M).map L) (q := 𝐐) (qb_mono _ ?_ (Nat.le_add_right ..)) (Keyed.run_bound _ _ _ _ _ (qb_mono _ ?_ (Nat.le_add_right ..))) (fun m => let ⟨a, m, e⟩ := List.mem_map.1 m; (apart a m).1 e) fun h off => laid_under run good tame apart h off E).trans_eq (by rw [List.length_map, len])) le_self_add
  · exact ManyProofsKit.qb_bind (pre_bound' good) fun _ => ManyProofsKit.qb_bind (qb_each fun _ => qb_mono _ ((piece_bound good).1 _ _ _) (by omega)) (ending_bound run tame _)
  rw [keyedRun, Keyed.plain_lift]
  refine ManyProofsKit.qb_bind (pre_bound' good) fun _ => keach_bound (fun e κ p u => ?_) _ fun _ => ?_ <;> rw [Keyed.plain_lift]
  · exact qb_mono _ (ManyProofsKit.qb_bind (own_quiet _) fun _ => Bond.keyed_bound (good.bond e) _ _ _ _ _ u) (by omega)
  · exact qb_done ((rest_bound (M := M) (L := L) run tame).2 ..) _
omit good in
theorem side_length (h) : (∀ (A : Node Report) x r c, (((A.sides x r).evaluate h).2 c).statement.length = 96) ∧ ∀ (K : Stock) y, ∀ a ∈ ((K.make y).run h).support, a.2.2.statement.length = 96 := by
  have one {N A} [DecidableEq N] (p : Committed N A) s q : ((sideOf ((p.release s q).evaluate h)).evaluate h).statement.length = 96 := by
    simp only [sideOf, Committed.release, evaluate_bind, evaluate_pure, Compiler.hash, List.length_append, length_digestBytes]
  refine ⟨fun A x r c => ?_, fun K y a m => ?_⟩
  · simp only [Node.sides, Protocol.release, evaluate_bind, evaluate_pure]
    cases c; · exact one ..
    generalize (A.honest.committers _ x r).safeguard = f; revert f
    cases (A.protocol A.honest.first).safeguard; exacts [fun _ => rfl, fun _ => one ..]
  obtain ⟨d, -, u⟩ := mem_bind m; obtain ⟨b, v, rfl⟩ := mem_map_run u
  rw [Ride.run_step, PMF.mem_support_pure_iff] at v
  simp only [v, Stock.release, evaluate_bind, evaluate_pure, one]
variable (z) in
omit good in
def sealed (w : Pre z × S.Roots) (o : ∀ e, (S.bond e).Tape × Salts) (e) := sealing (S.bond e).head (S.bond e).text ((S.bond e).seat (known z w e) (o e))
local notation "𝐂" => 2 * Star.n S * asks + Star.m S * (ProverSizes.start once + 2) + Star.k S * 5
/-- Two bonds seldom have one slot. -/
theorem slots_apart : ∃ g : Hash → ℝ≥0∞, Measurable g ∧ ∫⁻ h, g h ∂uniformRandomOracle ≤ (𝐂 : ℕ) * ((𝐂 : ℕ) * (1 / 2 ^ 256)) ∧ ∀ h, expect ((pre' z).run h) (fun w =>
    eventProbability ((each fun e => (S.bond e).own).run h) {o | ∃ e e', e ≠ e' ∧ ((sealed z w o e).evaluate h).1 = ((sealed z w o e').evaluate h).1}) ≤ g h + (S.k * S.k : ℕ) * (1 / 2 ^ 256) := by
  obtain ⟨g, a, b, c⟩ := clash_rare (a := (pre' z).bind fun w => (each fun e => (S.bond e).own).bind fun o => .done (w, o)) (d := fun x => (List.finRange S.k).mapM (sealed z x.1 x.2)) (q := 𝐂)
    (ManyProofsKit.qb_bind (qb_mono _ (ManyProofsKit.qb_bind (pre_bound' good) fun _ => qb_done (qb_each fun _ => own_quiet _) _) le_rfl) fun _ => qb_mono _ (FewAlg.queryBound (few_mapM (c := 5) fun _ _ => few_sealing ..)) (by simp))
  refine ⟨g, a, b, fun h => le_trans ?_ (add_le_add (c h) le_rfl)⟩
  rw [Ride.run_bind, event_bind, ← expect_const ((pre' z).run h) (_ * _), ← expect_add]
  refine expect_mono _ fun w => ?_
  have salts := union_le ((each fun e => (S.bond e).own).run h) (List.finRange S.k ×ˢ List.finRange S.k) (fun x => {o | x.1 ≠ x.2 ∧ (o x.1).2 (1, 0, 1) = (o x.2).2 (1, 0, 1)}) (ε := 1 / 2 ^ 256) fun ⟨e, e'⟩ _ => by
    rw [each_first e fun _ _ => rfl]
    simp only [event_eq, expect_bind, expect_map]
    rw [expect_comm]
    refine (expect_mono _ fun o => le_trans ?_ (heads_fresh (freshIn_withSalts (program := CodeToy.uniform (S.bond e).Tape) (first := 40) (value := (·.2 (1, 0, 1))) (replace := fun s _ => s) fun _ =>
      .inl ⟨1, by omega, 0, (good.bond e).copies.2.2.1.trans' one_le_two, 1, (good.bond e).copies.2.2.2, rfl, fun _ _ => by simp⟩) le_rfl id (fun _ _ => rfl) (bitsOfBytes (tagged 0 ((o e').2 (1, 0, 1) ++ []))))).trans_eq (expect_const ..)
    rw [run_quiet h (fun _ _ => false) _ (own_quiet _), event_eq]
    refine expect_mono _ fun t => ?_
    rw [Set.indicator_apply]; split; swap; · exact zero_le
    obtain ⟨n, u⟩ := ‹_ ∈ _›
    simp only [Function.update_self, Function.update_of_ne n.symm] at u
    rw [Set.indicator_of_mem (by exact ⟨0, [], u ▸ rfl⟩)]; rfl
  rw [List.length_product, List.length_finRange] at salts
  rw [Ride.run_map, event_map']
  refine le_trans ?_ (add_le_add le_rfl salts)
  simp only [event_eq, ← expect_add]
  refine expect_mono _ fun o => ?_
  rw [Set.indicator_apply]; split; swap; · exact zero_le
  obtain ⟨e, e', n, same⟩ := ‹_ ∈ _›
  by_cases s : (o e).2 (1, 0, 1) = (o e').2 (1, 0, 1); · exact (Set.indicator_of_mem (by exact ⟨(e, e'), by simp, n, s⟩) 1).ge.trans le_add_self
  refine (Set.indicator_of_mem (by_contra fun no => s ?_) 1).ge.trans le_self_add
  have all {ok} : ∀ l : List (Fin S.k), Only h ok (l.mapM (sealed z w o)) → ∀ e ∈ l, Only h ok (sealed z w o e) := fun l => by
    induction l with
    | nil => nofun
    | cons _ _ ih => rw [List.mapM_cons]; exact fun u => List.forall_mem_cons.2 ⟨(only_bind.1 u).1, ih (only_bind.1 (only_bind.1 u).2).1⟩
  have u e := all _ (fun _ => id) e (List.mem_finRange e)
  have one {a b} (x : Only h _ (hash a)) (y : Only h _ (hash b)) (e : (hash a).evaluate h = (hash b).evaluate h) : a = b :=
    bitsOfBytes_injective (by_contra fun n => no ⟨_, x _ (.head _), _, y _ (.head _), n, CodeToy.digestBytes_injective e⟩)
  simp only [sealed, sealing, only_bind, evaluate_bind, evaluate_pure] at u same
  have v := (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (one (u e).2.2.2.2.1 (u e').2.2.2.2.1 same)).2
  exact List.append_cancel_right (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (one (u e).2.2.1 (u e').2.2.1
    (List.append_inj' (List.append_inj' v ((length_digestBytes _).trans (length_digestBytes _).symm)).1 ((length_digestBytes _).trans (length_digestBytes _).symm)).2)).2
theorem pieces_apart (h) (w : Pre z × S.Roots) (long : ∀ e, (whole z w e true).statement.length = 96) : eventProbability ((each fun e => piece M L z w e false).run h) {y | ¬ Apart (S := S) (pack y).2} ≤
    eventProbability ((each fun e => (S.bond e).own).run h) {o | ∃ e e', e ≠ e' ∧ ((sealed z w o e).evaluate h).1 = ((sealed z w o e').evaluate h).1} := by
  let φ e (o : (S.bond e).Tape × Salts) := if (S.bond e).Agree (S.coins L e) (matched L z w e) o.1 then
    ((S.bond e).laid (fun j => L (e, .inl j)) (S.coins L e) M (shown L z w e) (((S.bond e).inner (S.coins L e) (w.1.2 (S.nodeOf e)).1 (shown L z w e) (known z w e) o).evaluate h)).evaluate h else none
  rw [each_map (h := h) (f := fun e => (S.bond e).own) φ fun e => ?_, event_map']
  swap
  · rw [piece, Bond.thin, Ride.assoc, Ride.run_bind]
    refine congrArg _ (funext fun o => ?_)
    simp only [φ, Function.comp]; split; swap; · rfl
    simp only [cond, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, Option.elim_some, laidAt]; rfl
  refine event_mono _ fun o _ => Not.imp_symm fun no => ?_
  have form e : ∃ more options, (φ e (o e)).elim [] (·.2) <+: more ++ [(chainInput zeros (S.bond e).label ((S.bond e).stated (shown L z w e) ((sealed z w o e).evaluate h).1 options), L (e, .inl 0))] ∧ ∀ a ∈ more, ¬ ∃ e, (S.bond e).Begins a.1 := by
    cases c : φ e (o e); · exact ⟨[], [], List.nil_prefix, nofun⟩
    obtain ⟨more, u, v⟩ := Bond.laid_later _ (Option.ite_none_right_eq_some.1 c).2
    simp only [Bond.inner, evaluate_bind, evaluate_pure] at u
    refine ⟨more, _, ⟨[], (List.append_nil _).trans u⟩, fun a m ⟨e', d, x⟩ => ?_⟩
    obtain ⟨_, ⟨label, m, _, y⟩ | ⟨cell, y⟩⟩ := v a m
    · exact (good.bond e').label.2 ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels]; decide : ∀ a ∈ innerLabels, Ride.Fit a) _ m) (good.bond e').label.1 (y.symm.trans x)).2.1 ▸ m)
    · exact chain_cell cell (x.symm.trans y)
  choose more options u v using form
  refine List.pairwise_flatten.2 ⟨fun l m => ?_, List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun e e' lt a m b m' f c => no ⟨e', e, lt.ne', ?_⟩)⟩
  · obtain ⟨e, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 m)
    exact (List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a m _ _ f => absurd f (v e a m), List.pairwise_singleton .., fun a m _ _ f => absurd f (v e a m)⟩).sublist (u e).sublist
  obtain rfl := List.mem_singleton.1 ((List.mem_append.1 ((u e').subset m)).resolve_left fun m => v _ _ m f)
  obtain rfl := List.mem_singleton.1 ((List.mem_append.1 ((u e).subset m')).resolve_left fun m => v _ _ m (c ▸ f))
  have := (chainInput_inj length_zeros length_zeros (good.bond _).label.1 (good.bond _).label.1 c).2.2
  simp only [Bond.stated, ← List.append_assoc] at this
  exact (List.append_inj' (List.append_cancel_right (List.append_inj' this ((long e').trans (long e).symm)).1) ((length_digestBytes _).trans (length_digestBytes _).symm)).2
theorem middle_none (ready' : S.Ready z abort) : expect (labLaw (S.box M)) (fun L => VerifiableInference.Prob (middle M L z φ run false) {none}) ≤
    S.k * (2 * abort) + (S.k * S.k : ℕ) * (1 / 2 ^ 256) + (𝐂 : ℕ) * ((𝐂 : ℕ) * (1 / 2 ^ 256)) + 1 / 2 ^ 250 := by
  obtain ⟨g, meas', small', slots⟩ := slots_apart (z := z) good
  obtain ⟨T, meas, small, same⟩ := endRule_rare
  rw [← mean_labels]
  have e := prob_quiet (a := .sample (labels (S.box M)) .done) (fun _ => trivial) (fun i => middle M (labelAt _ i) z φ run false) {none}
  rw [show lawOf (.sample _ .done) = unif _ from PMF.bind_pure _] at e
  have : MeasureTheory.IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  refine e.ge.trans ((MeasureTheory.lintegral_mono (g := fun h => S.k * (2 * abort) + (S.k * S.k : ℕ) * (1 / 2 ^ 256) + g h + T.indicator 1 h) fun h => ?_).trans (by
    rw [MeasureTheory.lintegral_add_left (meas'.const_add _), MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one, MeasureTheory.lintegral_indicator_one meas]; exact add_le_add (add_le_add le_rfl small') small))
  dsimp only
  by_cases m : h ∈ T; · exact (event_le_one ..).trans (by simp [m])
  have finds : SearchesFind h := same h m ▸ searchesFind_on h
  refine le_trans ?_ le_self_add
  erw [event_bind, mean_labels (S.box M) fun L => eventProbability ((middle M L z φ run false).run h) {none}]
  simp only [middle, Ride.run_bind, event_bind ((pre' z).run h)]
  rw [expect_comm]
  refine le_trans ?_ ((add_le_add (expect_const ((pre' z).run h) (S.k * (2 * abort))).le (slots h)).trans_eq (by rw [add_comm (g h), add_assoc]))
  rw [← expect_add]
  refine expect_mono_support _ fun w mem => ?_
  obtain ⟨a, u, v⟩ := mem_bind mem; obtain ⟨r, v', rfl⟩ := mem_map_run v
  obtain ⟨a, u', x⟩ := mem_bind u; obtain ⟨s, x', rfl⟩ := mem_map_run x
  obtain ⟨a, y, rfl⟩ := mem_map_run u'
  let w : Pre z × S.Roots := (((default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, []), s), r)
  have ready e : (∀ τ, (S.bond e).Fits τ (s (S.nodeOf e)).1 (whole z w e) (known z w e)) ∧ expect (unif _) (fun t => ((S.bond e).attempts (known z w e) t (s (S.nodeOf e)).1 (whole z w e false).data (whole z w e true).data false).2.dropped) ≤ abort := by
    have c := mem_each x' (S.nodeOf e); rw [Ride.run_step, PMF.mem_support_pure_iff] at c
    obtain ⟨_, d, d'⟩ := mem_map_run (mem_each y (S.nodeOf e)); obtain ⟨_, d₁, rfl⟩ := mem_map_run d; obtain ⟨ρ, drawn, d₂⟩ := mem_bind d₁; obtain ⟨_, -, rfl⟩ := mem_map_run d₂
    have := ready' e h (a _).2.2.2.2.1 (d' ▸ always_of_quiet h (good.node _).form.draws.1 drawn) _ (mem_each v' _)
    dsimp only at c; rw [← c] at this; exact this
  have one L e : eventProbability ((piece M L z w e false).run h) {none} ≤ 2 * eventProbability (unif _) {t | ¬ (S.bond e).Kept (S.coins L e) (s (S.nodeOf e)).1 (whole z w e) (known z w e) t} := by
    let B := S.bond e; let τ := S.coins L e; let side := shown L z w e; let s := (s (S.nodeOf e)).1; let D := known z w e
    have fits : B.Fits τ s side D := fun c p m => ((ready e).1 τ c p m).trans (congrArg (fun l : Compiler.Bytes => (l.drop 32).take _) (if_pos (lists_wide L e c (List.mem_append_right _ (List.mem_map_of_mem m)))).symm)
    obtain ⟨fits', least⟩ : B.Fits τ s side (B.pick τ s side) ∧ _ := Classical.epsilon_spec (p := fun D => B.Fits τ s side D ∧ ∀ D', B.Fits τ s side D' → B.lost τ s side D ≤ B.lost τ s side D')
      ⟨_, Function.argminOn_mem (B.lost τ s side) {D | B.Fits τ s side D} ⟨D, fits⟩, fun _ => Function.argminOn_le (B.lost τ s side) {D | B.Fits τ s side D}⟩
    have seen : B.seen τ s (B.pick τ s side) = B.seen τ s D := funext₂ fun c p => ite_congr rfl (fun m => (fits' c p m).trans (fits c p m).symm) fun _ => rfl
    have count D : eventProbability (unif _) {t | ¬ B.Kept τ s side D t} = B.lost τ s side D / Fintype.card B.Tape := by
      rw [eventProbability, PMF.toOuterMeasure_uniformOfFintype_apply, Bond.lost, ← Fintype.card_subtype]; congr
    have match' := Classical.epsilon_spec ((matching ((good.bond e).hides τ s side D).1 (seen ▸ ((good.bond e).hides τ s side _).1)).imp fun π k => k.trans
      ((add_le_add le_rfl (show _ ≤ eventProbability (unif _) {t | ¬ B.Kept τ s side D t} by rw [count, count]; exact ENNReal.div_le_div_right (Nat.cast_le.2 (least D fits)) _)).trans_eq (two_mul _).symm))
    refine le_trans ?_ match'
    rw [piece, Bond.thin, Ride.assoc, Ride.run_bind, event_bind, own_law, event_eq]
    refine expect_mono _ fun t => (expect_mono _ fun σ => ?_).trans_eq (expect_const ..)
    split <;> rename_i agree
    swap; · exact (event_le_one ..).trans_eq (Set.indicator_of_mem (by exact agree) 1).symm
    refine event_none fun o m e => ?_
    simp only [cond, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, Option.elim, laidAt, PMF.mem_support_pure_iff] at m
    exact Option.isSome_iff_ne_none.1 (Bond.laid_some (good.bond _) _ (t, σ) _ _ finds _ _ agree.1) (m.symm.trans e)
  have long e : (whole z w e true).statement.length = 96 := by
    have c := mem_each x' (S.nodeOf e); rw [Ride.run_step, PMF.mem_support_pure_iff] at c
    unfold whole sideAt Bond.order; split
    exacts [(congrArg (fun a : _ × (Bool → Side) => (a.2 true).statement.length) c).trans ((side_length h).1 ..), (side_length (Report := Report) h).2 _ _ _ (mem_each v' _)]
  refine (expect_mono _ fun L => le_trans ?_ (add_le_add ((each_none _).trans (Finset.sum_le_sum fun e _ => one L e)) (pieces_apart (L := L) good h w long))).trans ((expect_add ..).trans_le (add_le_add ?_ (expect_const ..).le))
  · rw [event_bind, event_eq, event_eq, ← expect_add]
    refine expect_mono _ fun y => ?_
    unfold ending; split <;> rename_i c
    exacts [(event_le_one ..).trans (c.elim (fun c => (Set.indicator_of_mem (by exact c) 1).ge.trans le_self_add) fun c => (Set.indicator_of_mem (by exact c) 1).ge.trans le_add_self), event_none fun o m e => by obtain ⟨_, -, rfl⟩ := mem_map_run m; cases e]
  rw [expect_finset_sum]
  refine (Finset.sum_le_card_nsmul _ _ (2 * abort) fun e _ => ?_).trans_eq (by simp)
  simp only [expect_const_mul, event_eq]
  rw [expect_comm]
  refine mul_le_mul_right (le_trans (expect_mono _ fun t => le_of_eq ?_) (ready e).2) _
  have neat := (good.bond e).neat.choose_spec.2 (known z w e) t (s (S.nodeOf e)).1 (whole z w e false).data (whole z w e true).data
  refine Eq.trans (expect_congr _ fun L => ?_) (((Twin.fair_labels (S.box M) (fun k i => (e, .inr (k, i))) (by simp) (S.mem_box M).2).dropped (given := [false, true].map fun c => (((S.bond e).copy c).1, ((S.bond e).copy c).2, fun place => ([], (S.bond e).word (known z w e) (s (S.nodeOf e)).1 c place))) _ [] [] _ 0 neat.regular fun τ => (neat.short τ _).1).trans (by rw [PMF.tsum_coe, one_mul]))
  unfold Twin.lostAt; split <;> rename_i c
  exacts [Set.indicator_of_notMem (not_not.2 c) _, Set.indicator_of_mem (by exact c) _]
include tame in
theorem middle_swap (E) : VerifiableInference.Prob (middle M L z φ run false) E ≤ VerifiableInference.Prob (middle M L z φ run true) E + S.k * swapError guess M asks 𝐐 := by
  refine (Under.each (c := asks + (M * 2 ^ 41 + 5)) (q := 2 * S.n * asks + S.m * (once.start + 2) + (limits.queries + limits.batches * asks)) (a := fun e w => piece M L z w e false) (b := fun e w => piece M L z w e true)
    (fun e => ?_)
    (fun _ _ => ⟨(piece_bound good).1 _ _ _, (piece_bound good).1 _ _ _⟩)).use (fun w => w) le_rfl (pre_bound' good) (ending_bound run tame) _
  unfold piece
  refine Under.then (c := M * 2 ^ 41 + 5) (Under.mono (swap (good.bond e) _ 𝐐) ?_) (fun w => matched L z w e) fun _ => laid_bound _ _
  have := Nat.mul_le_mul_left S.k (show asks + (M * 2 ^ 41 + 5) ≤ asks + (M * 2 ^ 41 + 6) by omega); unfold total; omega
omit good in
theorem piece_picked (h w e F) (none : F none = 0) : expect ((piece M L z w e true).run h) F ≤ expect ((S.picked M L e (w.1.2 (S.nodeOf e)).1 (shown L z w e)).run h) F := by
  simp only [piece, picked, Bond.thin, Ride.run_bind, expect_bind, own_law]
  refine le_of_le_of_eq ?_ (expect_equiv (matched L z w e).2.2.2.2 _)
  refine expect_mono _ fun t => expect_mono _ fun σ => ?_
  split
  · rw [Ride.run_map, expect_map]; rfl
  · simp [RandomizedOracleAlgorithm.run, expect_pure, none]
variable (M L z φ) in
omit good in
def rooted (y : ∀ j, (S.stock j).Root) := (pre z).bind fun w => (each fun j => (S.stock j).shown (y j) (S.atStock (S.coins L) j)).bind fun roots => (S.after M L (cut L w.2) roots).bind (rest M L z φ run w)
omit good in
theorem middle_rooted (E) : VerifiableInference.Prob (middle M L z φ run true) (Keyed.Gives E) ≤ VerifiableInference.Prob (rooted M L z φ run z.y) E := prob_mono fun h => by
  simp only [middle, rooted, pre', after, Ride.run_bind, event_eq, Keyed.gives, expect_bind, each_map (h := h) (h' := h) (g := fun j => (S.stock j).shown (z.y j) (S.atStock (S.coins L) j)) _ fun _ => Ride.run_map ..,
    expect_map, RandomizedOracleAlgorithm.run, expect_pure]
  refine expect_mono _ fun w => expect_mono _ fun r => (each_sub (fun e F none => shown_eq L z (w, r) e ▸ piece_picked h (w, r) e F none) _ fun y i u => by rw [ending, if_pos (.inl ⟨i, u⟩)]; exact expect_pure ..).trans (expect_mono _ fun y => ?_)
  unfold ending; split
  exacts [(expect_pure ..).trans_le zero_le, by rw [Ride.run_map, expect_map]; rfl]
theorem lists_inside (e τ c) : ∀ x ∈ ((S.bond e).lists τ c).flatten, x < ((S.bond e).order (S.stock (S.stockOf e)).part.copy.2 (S.node (S.nodeOf e)).shape c).leaves := fun x m => by
  obtain ⟨l, u, v⟩ := List.mem_flatten.1 m
  refine good.shapes e c ▸ (good.bond e).within τ c x ?_
  exact (List.mem_append.1 u).elim (fun u => List.mem_flatten.2 ⟨l, u, v⟩) fun u => by obtain ⟨y, u', rfl⟩ := List.mem_map.1 u; exact List.mem_singleton.1 v ▸ u'
include tame in
theorem rooted_last (E) : VerifiableInference.Prob (rooted M L z φ run z.y) E ≤ VerifiableInference.Prob ((last M L z φ).experiment run.scheduler run.adversary run.batchCount) E + S.m * rootError abort once 𝐐 := by
  have shown j y l : ((S.stock j).shown y l).QueryBound (once.start + 2) := qb_done ((pre_bound (z := z) good).2 _ _) _
  rw [show (last M L z φ).experiment run.scheduler run.adversary run.batchCount = rooted M L z φ run fun j => (S.stock j).blank by
    simp only [rooted, pre, Ride.assoc]
    exact (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (Ride.assoc ..)))))]
  refine (Under.each (c := once.start + 2) (fun j => Under.mono (root_hop (good.stock j) (z.y j) (fun x m => ?_) ((good.few (S.coins L)).2 j) 𝐐) ?_) (fun _ _ => ⟨shown _ _ _, shown _ _ _⟩)).use
    (fun _ => ()) le_rfl (pre_bound good).1 (fun _ _ => ManyProofsKit.qb_bind (qb_done (qb_each fun _ => (piece_bound (z := z) good).2 _ _ _) _) ((rest_bound run tame).1 _)) E
  swap; · have := Nat.mul_le_mul_left S.k (show asks + (M * 2 ^ 41 + 5) ≤ asks + (M * 2 ^ 41 + 6) by omega); unfold total; omega
  obtain ⟨l, u₀, v⟩ := List.mem_flatten.1 m
  obtain ⟨e, -, u⟩ := List.mem_flatMap.1 u₀
  clear u₀
  split at u; swap; · cases u
  subst j
  exact (lists_inside good e _ _ x (List.mem_flatten.2 ⟨l, u, v⟩)).trans_eq (congrArg TreeShape.leaves (if_neg (Bool.not_ne_self _)))
omit run good in
variable (S M abort guess once asks) in
/-- Roots and bonds at the compiler's error for one batch, twice; dropped attempts; a failed search; a query that meets a state of a bond; two bonds with one slot. -/
def bondError (b q : ℕ) : ℝ≥0∞ := let Q := total S M once.start asks b q; let N := S.k * (2 * M + 1); let C := 2 * S.n * asks + S.m * (once.start + 2) + S.k * 5
  S.m * rootError abort once Q + S.k * swapError guess M asks Q + (S.k * (2 * abort) + 1 / 2 ^ 250) + (N * (2 * Q + N) + S.k * S.k + C * C : ℕ) * (1 / 2 ^ 256)
include tame in
/-- **Roots and bonds may be made from what the copies show.** -/
theorem served_last (ready : S.Ready z abort) : let P := VerifiableInference.Prob ((served z φ).experiment run.scheduler run.adversary run.batchCount)
    let J E := expect (labLaw (S.box M)) fun L => VerifiableInference.Prob ((last M L z φ).experiment run.scheduler run.adversary run.batchCount) E
    ∀ E, P E ≤ J E + S.bondError M abort guess once asks limits.batches limits.queries ∧ J E ≤ P E + S.bondError M abort guess once asks limits.batches limits.queries := by
  intro P J
  have whole E : P E + P Eᶜ = 1 := prob_compl ..
  have whole' E : J E + J Eᶜ = 1 := by simp only [J, ← expect_add, prob_compl, expect_const]
  have cancel {a b c : ℝ≥0∞} (u : c ≤ 1) (v : a + c ≤ b + c) : a ≤ b := (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top u)).1 v
  suffices one : ∀ E, P E ≤ J E + _ from fun E => ⟨one E, cancel (le_add_self.trans_eq (whole' E)) (by rw [whole', ← whole E, add_assoc, add_comm _ (J Eᶜ)]; exact add_le_add le_rfl (one _))⟩
  intro E
  let V F := expect (labLaw (S.box M)) fun L => VerifiableInference.Prob (middle M L z φ run false) F
  have all : 1 ≤ V (Keyed.Gives E) + V {none} + V (Keyed.Gives Eᶜ) := by
    simp only [V, ← expect_add, prob_eq_lrun, pr_eq_expect]
    refine (expect_const _ 1).ge.trans (expect_mono _ fun L => (expect_const _ 1).ge.trans (expect_mono _ fun o => ?_))
    obtain _ | v := o <;> [skip; by_cases v ∈ E] <;> simp [Keyed.Gives, *]
  have up : V (Keyed.Gives E) ≤ J E + (S.m * rootError abort once 𝐐 + S.k * swapError guess M asks 𝐐) :=
    (expect_mono _ fun L => (middle_swap run good tame _).trans ((add_le_add ((middle_rooted run E).trans (rooted_last run good tame E)) le_rfl).trans_eq (add_assoc ..))).trans_eq ((expect_add ..).trans (congrArg _ (expect_const ..)))
  refine cancel (le_add_self.trans_eq (whole E)) ((whole E).trans_le (all.trans ((add_le_add (add_le_add up (middle_none run good ready)) (middle_real run good tame Eᶜ)).trans_eq ?_)))
  simp only [bondError]; push_cast; ring
omit run
theorem tame_real : Tame (c := plainly (together S.node z.x)) z id asks := by
  refine ⟨fun σ => ⟨fun _ => qb_done (qb_done (((Node.service_asks (good.node _) _).2 _).1 _ _) _) _, fun j a => ?_⟩, fun h ok lets seals node _ _ => ((Node.avoids_batch (good.node _) lets (node _) _ seals ..).map _).map _,
    fun _ _ u => absurd rfl u, fun h σ k => ⟨fun b y m => ⟨let ⟨_, _, e⟩ := mem_map_run m; e ▸ rfl, k⟩, fun _ _ _ _ => k⟩⟩
  simp only [plainly, together, Service.all]; cases σ.2[j]?; exacts [trivial, qb_done (Node.part_quiet ..) _]
theorem tame_feigned (x) : Tame z (feign S.node x) asks := by
  have keep {σ : ∀ i, (S.node i).program.State} {i w points} (k : ∀ y, firstOf (fun i => (σ i).1) y ≠ none → HasUse [6, 23, 24, 26] y) (u : ∀ a ∈ points, HasUse [6, 23, 24, 26] (bitsOfBytes a.1)) y
      (m : firstOf (fun j => (Function.update σ i (programAll (σ i).1 points, w) j).1) y ≠ none) : HasUse [6, 23, 24, 26] y := by
    have old j (m : (σ j).1 y ≠ none) := k y fun e => m (List.findSome?_eq_none_iff.1 e j (List.mem_finRange j))
    obtain ⟨j, m⟩ := not_forall.1 fun e => m (List.findSome?_eq_none_iff.2 fun j _ => e j)
    dsimp only at m
    by_cases e : j = i
    · subst e; erw [Function.update_self] at m
      exact (program_some _ _ _ m).elim (old j) fun m => let ⟨a, v, e⟩ := List.mem_map.1 m; e ▸ u a v
    · erw [Function.update_of_ne e] at m; exact old j m
  refine ⟨fun σ => ⟨fun _ => qb_done (qb_done (qb_done (Node.turn_lays (good.node _) ..).2 _) _) _, fun j a => ?_⟩, fun h ok lets _ node _ _ => (((Node.avoids_turn (good.node _) lets (node _) ..).map _).map _).map _,
    fun _ _ u => absurd (List.findSome?_eq_none_iff.2 fun _ _ => rfl) u, fun h σ k => ⟨fun b y m => ?_, fun j a y => ?_⟩⟩
  · simp only [Program.layer, programs, Program.all]
    cases σ.2[j]?; · trivial
    cases σ.1.2[j]?; exacts [trivial, qb_done (qb_done (qb_done (Node.bitCheck_lays (good.node _) ..).2 _) _) _]
  · obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, v, rfl⟩ := mem_map_run u; obtain ⟨w, v', rfl⟩ := mem_map_run v
    exact ⟨rfl, keep k ((Node.turn_lays (good.node _) ..).1.few h w v').2.2⟩
  simp only [Program.layer, programs, Program.all]
  cases σ.2[j]?; · exact fun m => (PMF.mem_support_pure_iff ..).1 m ▸ k
  cases σ.1.2[j]?; · exact fun m => (PMF.mem_support_pure_iff ..).1 m ▸ k
  intro m
  obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, v, rfl⟩ := mem_map_run u; obtain ⟨w, v', rfl⟩ := mem_map_run v
  exact keep k ((Node.bitCheck_lays (good.node _) ..).1.choose_spec.few h w v').2.2
omit good
variable (z) in
/-- The compiler's simulators, which at the start also make roots and bonds, as the provider does, from stand-in secrets. -/
def program := (programs S.node).also fun σ => S.files z fun i => (σ.1 i).2.2.1.2
variable (z) in
/-- **The simulator**; it gives an input that was asked its first answer again. -/
def simulator : ServiceSimulator ((nodes S.node).also S.Files) (Option (List Bool × List ℕ)) (Option (List Report)) := (program z).simulator.extend (same _).remembering
variable (S M bounds sizes abort guess once asks) in
def error (b q : ℕ) : ℝ≥0∞ := aboveError S.node bounds sizes asks (S.m * (once.start + 2) + S.k * (asks + (M * 2 ^ 41 + 5))) b q + 2 * S.bondError M abort guess once asks b q
include good
/-- **Zero knowledge of several services under common roots, in one view.** -/
theorem hides (honestly : S.Honestly z abort) {z' : S.Secrets} (ready : S.Ready z' abort) (blank : z'.x = fun i => (S.node i).honest.blank) (b q p : ℕ) :
    ZeroKnowledgeBy (simulator z') (S.service z) (leakOfAll fun i => (S.node i).leak (z.x i)) (Limits.all (fun i => (S.node i).takes) b q p) (S.error M bounds sizes abort guess once asks b q) := by
  have k L := above_near (more := S.more M L) (lists := S.atNode (S.coins L)) good.node honestly.valid (fun i c x m => by
    obtain ⟨l, u₀, v⟩ := List.mem_flatten.1 m
    obtain ⟨e, -, u⟩ := List.mem_flatMap.1 u₀
    clear u₀
    split at u; swap; · cases u
    obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    exact (lists_inside good e _ _ x (List.mem_flatten.2 ⟨l, u, v⟩)).trans_eq (congrArg TreeShape.leaves (if_pos rfl))) (good.few _).1
    (fun _ => ManyProofsKit.qb_bind (qb_each fun _ => qb_done ((pre_bound (z := z) good).2 _ _) _) fun _ => qb_done (qb_each fun _ => (piece_bound (z := z) good).2 _ _ _) _) b q p
  obtain ⟨_, y, data⟩ := z'; obtain rfl : _ = _ := blank
  rw [show (leakOfAll fun i => (S.node i).leak (z.x i)) = fun b => PMF.pure (leakOfAll (fun i => (S.node i).tells (z.x i)) b) from funext fun b => congrFun (Node.leak_eq ..) _]
  refine remembered fun run => (Program.lazy _ _ run) ▸ distance_le fun E => ?_
  have a := same_start (plainly (S.service z)) (fun h => ((Ride.run_bind h .done (S.service z).start).trans (PMF.bind_pure _)).symm) _ run E
  have d := same_start ((program ⟨_, y, data⟩).layer (leakOfAll fun i => (S.node i).tells (z.x i))) (a := (served ⟨_, y, data⟩ (feign S.node z.x)).start) (b := Program.begin ..) (fun h => by
    refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)).trans (Eq.symm ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans ((Ride.run_bind ..).trans
      ((congrArg (PMF.bind · _) (each_map (h := h) (f := fun i => ((S.node i).service (S.node i).honest.blank).start) _ fun i => Node.start_blank (good.node i))).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun a => ?_)))))))
    exact congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Eq.symm (Ride.assoc ..)))) _ run E
  rw [add_zero] at a d
  refine a.trans ((served_last run good (tame_real good) honestly.ready E).1.trans ((add_le_add ((expect_mono _ fun L => k L run E).trans (((expect_add ..).trans (congrArg _ (expect_const ..))).trans_le
    (add_le_add ((served_last run good (tame_feigned good z.x) ready E).2.trans (add_le_add d le_rfl)) le_rfl))) le_rfl).trans_eq ?_))
  simp only [error, Limits.all]; ring
end FlashProve.Compiler.Star
