-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueRing.lean: KL/JointRing where the simulator makes roots and bonds with tables of its own. -/
import KL.FinalJoint
import KL.JointAll
import KL.GlueLife
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin S.m}
abbrev Sides (S : Sites Report Tail) := ∀ i, (S.node i).T.Randomness → DeterministicOracleAlgorithm Seen
variable (side : Sides S) (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness) (y : S.Secrets) (z : (onSites S T nodeOf).Secrets)
/-- Star.files, Sided and Star.Ready, with other programs for the first copies. -/
def filesBy (r : Draws (onSites S T nodeOf)) := (each fun i => (side i (r i)).asExperimentStep).bind (filesFrom _ z r)
def SidedBy : Prop := ∀ h, ∀ w ∈ ((begun y).run h).support, ∀ i, draws S first w i ∈ (lawOf (S.node i).honest.sample).support ∧
  (side i (draws S first w i)).evaluate h = (sides (S.life (S.find i 0)).lengths (w.2 (S.find i 0)).2).evaluate h
def ReadyBy (abort : ℝ≥0∞) : Prop := ∀ e h, ∀ r ∈ (lawOf (S.node (nodeOf e)).honest.sample).support, ∀ b ∈ (((T.stock (T.stockOf e)).make (z.y _)).run h).support,
    let B := T.bond e; let a := (side _ r).evaluate h; let side := B.order b.2.2 a.2; let D := z.data e r b.1
    (∀ τ, B.Fits τ a.1 side D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t a.1 (side false).data (side true).data false).2.dropped ≤ abort
variable {side first y z} {c : Star.Layer S.face} {φ : (∀ e, (S.life e).Begun) → c.State}
theorem readyBy {abort} (k : SidedBy side first y) (r : ReadyBy side z abort) : Ready (pre T nodeOf first φ y) z abort := fun e h w m b u => by
  obtain ⟨w, v, m⟩ := mem_bind m; obtain ⟨s, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  have := r e h _ (k h w v _).1 b u
  dsimp only at this ⊢; rw [(k h w v _).2] at this; exact this
theorem servedBy (k : SidedBy side first y) (h) : (extended φ y (filesBy side z ∘ draws S first)).start.run h = (served (pre T nodeOf first φ y) z).start.run h := by
  refine (Ride.run_bind ..).trans (Eq.trans (bind_on fun w m => ?_) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).symm)
  simp only [Function.comp, filesBy, Ride.assoc, Ride.run_bind h _ (each _), each_sure, PMF.pure_bind, ← (k h w m _).2]
  exact (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans (PMF.pure_bind ..))
theorem ring_by {z' x side'} (L : S.Lives x y) {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) {room abort guess once' M asks'}
    (roots : Good (onSites S T nodeOf) (First S.toKits) room abort guess once' M asks') (k : SidedBy side L.first y) (k' : SidedBy side' L.first S.blank) (r : ReadyBy side z abort) (r' : ReadyBy side' z' abort)
    {shows : Fin S.m → ℕ} (some : ∀ e, shows (nodeOf e) ≠ 0) (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧ ∀ τ, ((onSites S T nodeOf).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens) {b q p ε}
    (near : let shows e := if S.number e = 0 then shows (S.site e) else 0; ∀ lists (more : _ → RandomizedOracleAlgorithm ((onSites S T nodeOf).Files × Entries)), (∀ e g, ∀ place ∈ (lists e g).flatten, place < ((S.life e).part g).copy.2.leaves) → (∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens) →
      (∀ s, (more s).QueryBound (T.m * (once'.start + 2) + T.k * (asks' + (M * 2 ^ 41 + 5)))) → Below (above (real y) y shows lists more) (above (feigned y) S.blank shows lists more) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S (filesBy side z) x).world ((program S L.first (filesBy side' z')).world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p)
      (ε + 2 * bondError (onSites S T nodeOf) M abort guess once' asks' (S.n * (9 * once + 18)) (turn sizes once asks) b q) := by
  have zero i := L.counts i 0 (Nat.zero_le _)
  have := ((same_start _ (servedBy (φ := real y) k) _).trans (bonds_below roots (tame_real good) (tame_feigned good y) (readyBy k r) (readyBy k' r') (limits := Limits.all (fun e => (S.life e).node.takes) b q p) fun L => by
    rw [last_eq zero some, last_eq zero some]
    refine near _ _ (fun e g => ?_) (fun e g => ?_) fun _ => more_bound roots .. <;> simp only [listsAt] <;> split
    exacts [(first e g ‹_›).1 ▸ lists_inside roots _ _ _, nofun, (first e g ‹_›).2 _, Nat.zero_le _])).trans (same_start _ (fun h => (servedBy (φ := feigned y) k' h).symm) _)
  rw [zero_add, add_zero] at this
  exact sites_below L this
theorem _root_.FlashProve.Compiler.Star.files_few {S : Star Report} {z : S.Secrets} {r : Draws S} {a once f} (nodes : ∀ i, ((S.node i).sides (z.x i) (r i)).asExperimentStep.QueryBound a) (stock : ∀ j, ∃ room abort, Nonempty ((S.stock j).Good room abort once))
    (few : ∀ e D o s side, Few ((S.bond e).make D o s side) f Any) : (S.files z r).QueryBound (S.n * a + (S.m * (once.start + 2) + S.k * f)) :=
  ManyProofsKit.qb_bind (qb_each nodes) fun _ => ManyProofsKit.qb_bind (qb_each fun j => let ⟨_, _, ⟨g⟩⟩ := stock j
    Nat.zero_add (once.start + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery g.draw ..) fun d => qb_done (FewAlg.queryBound (g.asks _ d.1 d.2).2) _) fun _ =>
    qb_done (qb_each fun _ => Nat.zero_add f ▸ ManyProofsKit.qb_bind (own_quiet _) fun _ => FewAlg.queryBound (few ..)) _
/-- A service meets any program that another meets. -/
def meetOther {X} {more : _ → RandomizedOracleAlgorithm X} {x : ∀ i, (S.node i).Secrets} {A B s} {P : Program _ A B} {start rate N b slots a f} (k : Meet s P start rate N b)
    (nodes : ∀ i, ∃ V g b z o, z.slots ≤ slots ∧ Nonempty (((S.node i).narrow V g).Good b z o a)) (few : ∀ r, (more r).QueryBound f) (le : (S.m * a + f ≤ start ∧ a ≤ start) ∧ 4 * slots ≤ rate) : Meet (service S more x) P start rate N b :=
  { k with
    real := ⟨qb_mono _ (service_asks few fun i => let ⟨_, _, _, _, _, _, g⟩ := nodes i; ⟨_, _, _, _, _, g⟩).choose_spec.1 le.1.1, fun σ => (turn_asks (sizes := ⟨0, 0, 0, slots, 0, 0⟩) nodes σ).imp_left fun u _ _ => qb_mono _ (u _ _) le.1.2⟩
    shy v N h σ m r cover F one := by
      obtain ⟨_, _, _, _, _, u, ⟨g⟩⟩ := nodes m.1
      simp only [service, Service.also, Sites.service, Kits.together, Service.all, Ride.run_map, Prob.expect_map]
      exact (Node.meet g (x _) ((Nat.mul_le_mul_left 4 u).trans le.2) 0).shy v N h _ _ _ cover _ fun _ => one _ }
theorem fixed_program {X} {Y : _ → Type} (D : ∀ e, (S.life e).Other (Y e)) (first) (more : _ → RandomizedOracleAlgorithm X) : program (S.over D) first more = program (S.over fun e => (D e).fixed) first more := by
  delta program copies Kits.program; delta Life.program; delta Node.program Life.draft; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3 Life.program.match_1; rfl
theorem over_program {X} {Y : _ → Type} (D : ∀ e, (S.life e).Other (Y e)) (same : ∀ e, (D e).fixed = (S.life e).own.fixed) (first) (more : _ → RandomizedOracleAlgorithm X) : program (S.over D) first more = program S first more := by
  have k {D D' : ∀ e, (S.life e).Other Unit} (e : D = D') : program (S.over D) first more = program (S.over D') first more := by subst e; rfl
  exact (fixed_program D first more).trans ((k (funext same)).trans (fixed_program (fun e => (S.life e).own) first more).symm)
end FlashProve.Compiler.Joint
namespace KL
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Compiler.Joint Ride
open RandomizedOracleAlgorithm (each)
/-- The same on other draws. -/
def Ridden.via {p X A B} [Big p] (D : Ridden p X A) (f : B → A) : Ridden p X B := { D with join r := D.join (f r) }
theorem Ridden.Fits.via {p X A B} [Big p] {D : Ridden p X A} {Shared V certs tails ε moves asks} (k : D.Fits Shared V certs tails ε moves asks) (f : B → A) {Shared'} (le : ∀ x s r w v, Shared' x s r w v → Shared x s (f r) w v) :
    (D.via f).Fits Shared' V certs tails ε moves asks := ⟨k.passes, k.meets, k.side, k.drops, k.sizes, fun x s r d w u v a => k.shares x s (f r) d w u v (le _ _ _ _ _ a)⟩
namespace Final
variable {n m k : ℕ} (memberOf : Fin k → Fin n) (rootOf : Fin k → Fin m) (maker : Fin m → Fin k) (cut : Fin k → List ℕ)
/-- Roots, twins and bonds at fixed secrets. -/
def strapFiles {R : Fin n → Type} (E : ∀ e, Ridden p128 Unit (R (memberOf e))) (side : ∀ i, R i → DeterministicOracleAlgorithm Star.Seen) (r : ∀ i, R i) : RandomizedOracleAlgorithm ((Fin m → Star.Posted) × (Fin k → List Bytes)) :=
  (each fun i => (side i (r i)).asExperimentStep).bind fun sides => (each fun j => ((E (maker j)).stock ()).make ()).bind fun roots =>
  (each fun e => let B := (E e).bond ((), r _); let a := sides (memberOf e); let b := roots (rootOf e)
    B.own.bind fun o => (B.make ((), r _, Tied.retape (cut e) b.1) o a.1 (B.order b.2.2 a.2)).asExperimentStep).bind fun made => .done (fun j => (roots j).2.1, made)
/-- What is asked of a twin or bond, beside the root that its maker E' commits. -/
structure Strap {R R'} (E : Ridden p128 Unit R) (E' : Ridden p128 Unit R') (cut : List ℕ) (Shared : List Bytes → R → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop) (certs tails) : Prop where
  fits : ∃ V, E.Fits (fun _ => Shared) V certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)
  carried : ∀ d side, let d' := Tied.retape cut d
    Shows side (E'.name, ⟨(E'.A.codeAt true).n, 16 * E'.A.rows⟩, E'.word () d) ∧ E'.A.CpIndex (E'.root ()) (E'.A.tailOf E'.plans d 1) side.data.1 →
    Shows side (E.name, ⟨(E.A.codeAt true).n, 16 * E.A.rows⟩, E.word () d') ∧ E.A.CpIndex (E.root ()) (E.A.tailOf E.plans d' 1) side.data.1
set_option maxHeartbeats 1600000 in
theorem straps_below [Lifetime] {N} {S : Kits.Sites ℕ (Slot p128 N)} {x y} (L : S.Lives x y) {bounds : _ → HidingBounds} (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    (memberOf : Fin k → Fin S.m) (most : S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y) {shows : Fin S.m → ℕ} (room : ∀ e, (S.life e).batches + shows (S.site e) ≤ (bounds e).serves)
    (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) (some : ∀ e, shows (memberOf e) ≠ 0) (shape : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2)
    {side : Bool → Sides S} (sided : SidedBy (side true) L.first y ∧ SidedBy (side false) L.first S.blank)
    {E : Bool → ∀ e, Ridden p128 Unit (S.node (memberOf e)).T.Randomness} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    {Shared : Bool → ∀ e, List Bytes → (S.node (memberOf e)).T.Randomness → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} (straps : ∀ e, ∃ certs tails, ∀ b, Strap (E b e) (E b (maker (rootOf e))) (cut e) (Shared b e) certs tails)
    (shown : ∀ b e h, ∀ r ∈ (lawOf (S.node (memberOf e)).honest.sample).support, let a := ((side b _ r).evaluate h); let g := (E false e).front; ∃ w, Shared b e a.1 r w (a.2 g).data.1 ∧ Shows (a.2 g) w)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let B := D.bond u; (∀ c, (B.copy c).2 = B.order (E false (maker (rootOf e))).rider.part.copy.2 (S.node (memberOf e)).shape c) ∧
      ∀ y, B.Begins y → ¬ First S.toKits y ∧ ∀ j, ¬ Star.Begins (E false (maker j)).rider.part y)
    (atRoots : ∀ j, let D := E false (maker j); ∑ e with rootOf e = j, (E false e).H.opens ≤ D.plans.opens * D.plans.serves)
    (atCopies : ∀ u g, S.number u = 0 → ∑ e with memberOf e = S.site u ∧ (E false e).front = g, (E false e).H.opens ≤ shows (S.site u) * (bounds u).opens) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) {bar : ℕ} (low : bar ≤ Lifetime.turns * 2 ^ 50 := by have := Lifetime.least; omega) :
    let files b := strapFiles memberOf rootOf maker cut (E b) (side b)
    Star.Below (service S (files true) x).world ((program S L.first (files false)).world (leakOfAll fun i => (S.node i).tells (x i))) (.all (fun i => (S.node i).takes) Lifetime.turns q (2 ^ 64))
      (S.n * Lifetime.turns / 2 ^ (if q ≤ bar then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  choose D same using pair
  obtain rfl : (fun b e => (D e).only b) = E := funext₂ fun b e => same e b
  choose certs tails straps using straps
  have each e : (D e).Each (Shared · e) (certs e) (tails e) _ _ _ := fun b => (straps e b).fits
  let any e : Bool × _ := (false, (lawOf (S.node (memberOf e)).honest.sample).support_nonempty.some)
  let T : Compiler.Star ℕ := ⟨S.m, m, k, S.node, fun j => (D (maker j)).stock false, fun e => (D e).bond (any e), memberOf, rootOf⟩
  let U := onSites S T memberOf; let at' b : U.Secrets := ⟨x, fun _ => b, fun e r d => (b, r, Tied.retape (cut e) d)⟩
  have few e τ c : ((U.bond e).lists τ c).flatten.toFinset.card ≤ (D e).H.opens := Ridden.few_lists (each e) (any e) τ c
  let roots : Compiler.Joint.Good U (First S.toKits) _ _ _ _ _ _ := ⟨fun j => Ridden.stockGood (each (maker j)) _, fun e => Ridden.bondGood (each e) (any e) (facts e).1.1 (facts e).1.2,
    fun e => ((facts e).2 ((), (any e).2)).1, fun τ j => (card_lists _ _ _ fun e => few e _ _).trans (atRoots j), fun e => ((facts e).2 ((), (any e).2)).2, First.form⟩
  have fits b : ReadyBy (side b) (at' b) (1 / 2 ^ 180) := fun e h r drawn a made => let ⟨w, u⟩ := shown b e h r drawn
    Ridden.ready (w := w) (each e) (any e) _ _ _ _ ((straps e b).carried _ _ (Ridden.made (each _) _ _ h a made)) u
  have := ring_by (z := at' true) (z' := at' false) L good roots sided.1 sided.2 (fits true) (fits false) some (fun e g zero => ⟨shape e g zero, fun τ => (card_lists _ _ _ fun e => few e _ g).trans (atCopies e g zero)⟩)
    (b := Lifetime.turns) (q := q) (p := 2 ^ 64) fun lists more inner few cheap => above_hides good most.1 small valid tied matched (fun e => le_trans (add_le_add le_rfl (by split; exacts [le_rfl, Nat.zero_le _])) (room e)) rare inner few cheap
      (c := if q ≤ bar then 71 else 252) (by change q + (m * (2 ^ 53 + 2 ^ 48 + 2) + k * _) ≤ _ ∧ _ ∨ q + (m * (2 ^ 53 + 2 ^ 48 + 2) + k * _) ≤ _ ∧ _; split <;> omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right (bondError_le (n := S.n) most.2.1 most.2.2 most.1 (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num [Kits.turn]) le) 2)).trans ?_))
  have sum {n a b : ℝ≥0∞} (u : a + 2 * (Lifetime.turns / 2 ^ 159) ≤ Lifetime.turns / b) (v : (1 / 2 ^ 249 + 2 * (Lifetime.turns / 2 ^ 160) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 157) : n * a + 1 / 2 ^ 249 + 2 * (n * Lifetime.turns / 2 ^ 159 + Lifetime.turns / 2 ^ 160) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 157 :=
    le_of_eq_of_le (by rw [mul_div_assoc n]; ring) (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v)
  refine sum ?_ ?_ <;> (try split_ifs) <;> over_turns
end Final
end KL
