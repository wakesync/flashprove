-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardSide.lean: a yard with all copies of the weights made at the start and opened at given lists; what it meets beside other yards. After KL/StarAll, StarHop and YardRootsTop. -/
import KL.YardRootsTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Prob Posting Extending Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
open HashCore (bitsOfBytes)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {V Report Tail X : Type} {h : Hash} {ok : BitString → Prop}
/-- As Star.all_hides, for starts that ask more than turns. -/
theorem Star.all_below {A B : Type} {I : Interface} {n} {M : Fin n → Type} {s : ∀ i, Service (I.moded (M i))} {P : ∀ i, Program (I.moded (M i)) A B} (told : ∀ i, Batch (M i) → A × B) {first turn rate b q p} {N : Fin n → ℕ}
    (meet : ∀ i, Meet (s i) (P i) first rate (N i) b) (few : ∀ i, (∀ σ m r, ((s i).batch σ m r).QueryBound turn) ∧ ∀ σ m r a, ((P i).batch σ m r a).QueryBound turn) {admits : ∀ i, M i → List ClientRequest → Prop} {ε : Fin n → ℝ≥0∞}
    (near : ∀ j, (s j).world.Near ((P j).world (told j)) ⟨admits j, b, q + (n * first + b * turn), p⟩ (ε j)) :
    Below (Service.all s).world ((Program.all P).world (leakOfAll told)) (Limits.all admits b q p) (∑ j, (ε j + b * ((rate * N j : ℕ) * (1 / 2 ^ 256)))) := by
  have change (j : Fin n) : Below (around _ j (starts s P told j)) (around _ j (starts s P told (j + 1))) (Limits.all admits b q p) (ε j) := fun run E => by
    have start i : (starts s P told j i).QueryBound first := by
      unfold starts; split
      exacts [qb_done (qb_done (meet i).made.1 _) _, qb_done (meet i).real.1 _]
    rw [← root_out (c := two s P told) (d := plainly (s j)) (φ := Sum.inl) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ (s j).start _ (fun _ _ => rfl) (if_neg (lt_irrefl _)) fun _ _ _ => rfl,
      ← root_out (c := two s P told) (d := (P j).layer (told j)) (φ := Sum.inr) (g := starts s P told j) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ ((P j).begin (told j)) (starts s P told (j + 1))
        (fun i ne => if_congr (by have := mt Fin.ext ne; omega) rfl rfl) (if_pos (Nat.lt_succ_self _)) fun h y m => let ⟨z, u, e⟩ := mem_map_run m; e ▸ ((meet j).start h z u).1]
    refine tree_near (near j) _ run.few (fun id x => ?_) E
    have k v σ c' p' := build_ok (j := j) (turn := turn) (fun i σ => ⟨fun _ => by cases σ; exacts [qb_done (qb_done ((few i).1 ..) _) _, qb_done (qb_done ((few i).2 ..) _) _], (two_asks told meet i σ).2⟩) run.fits _ run.batchCount v σ [] _ _ _ (run.bounded c' p')
    refine ⟨lift_batches (fun _ => (k ..).1) _, (lift_bounded (fun _ => (k ..).2) _ _ (qb_each start)).mono ?_ le_rfl⟩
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
  rwa [zero_add, Finset.sum_range, Finset.sum_congr rfl fun i _ => dif_pos i.2] at this
namespace Keys
variable {K : Keys V Report} {x : K.Secrets} {bounds sizes once asks} (good : K.Good x bounds sizes once asks)
include good
theorem lays (σ : K.Drafts) : let Lays T := ∃ l : Points, T = programAll σ.1 l ∧ l.length ≤ 2 * sizes.slots ∧ ∀ u ∈ l, Seal (bitsOfBytes u.1)
    (∀ m d r t, Lays (K.fitting σ m d r t).2.2.1) ∧ ∀ t r, ∀ u ∈ ((K.opening σ t r).run h).support, u.2 = σ ∨ Lays u.2.1 ∧ ∃ d f, σ.2[t]? = some (d, none) ∧ u.2.2 = σ.2.set t (d, some f) := by
  have few (m : K.Mode) : (K.protocol m).slots ≤ sizes.slots := ((good.desk m.1).plain m.2).2.2.1
  refine ⟨fun m d r t => ⟨_, rfl, ?_⟩, fun t r u m => ?_⟩
  · generalize e : List.map _ (List.zip ..) = fitted
    have each slot : let l := ((fitted.lookup slot).join.map (·.2)).getD []; l.length ≤ 2 ∧ ∀ u ∈ l, Seal (bitsOfBytes u.1) := by
      cases c : (fitted.lookup slot).join; · exact ⟨Nat.zero_le _, nofun⟩
      obtain ⟨_, _, u, _⟩ := List.lookup_eq_some_iff.1 (Option.join_eq_some_iff.1 c)
      obtain ⟨⟨⟨request, passes⟩, s⟩, -, u⟩ := List.mem_map.1 ((e.trans u) ▸ List.mem_append_right _ (.head _))
      obtain ⟨_, -, v⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 (Prod.mk.inj u).2).2
      cases v
      refine ⟨le_rfl, ?_⟩
      rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [⟨23, by decide, _, rfl⟩, ⟨6, by decide, _, rfl⟩]
    refine ⟨?_, fun x m => let ⟨s, _, u⟩ := List.mem_flatMap.1 m; (each s).2 x u⟩
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ 2 (List.forall_mem_map.2 fun s _ => (each s).1)).trans (by have := few m; simp at this ⊢; omega)
  unfold opening at m; split at m; iterate 2 cases (PMF.mem_support_pure_iff ..).1 m; exact .inl rfl
  rename_i d e
  obtain ⟨_, u', rfl⟩ := mem_map_run m; obtain ⟨_, -, w⟩ := mem_bind u'; obtain ⟨_, -, rfl⟩ := mem_map_run w
  refine .inr ⟨⟨_, rfl, by have := few d.outcome.1; simp only [List.length_append, List.length_map, List.length_range]; change (K.protocol _).slots + (K.protocol _).slots ≤ _; omega, List.forall_mem_append.2 ⟨?_, ?_⟩⟩, _, _, e, rfl⟩ <;> simp only [List.forall_mem_map]
  exacts [fun _ _ => ⟨24, by decide, _, rfl⟩, fun _ _ => ⟨26, by decide, _, rfl⟩]
variable (lets : Lets' h ok) {m : K.Mode} (own : ∀ d, ok (first ((K.protocol m).configuration ++ d)))
include lets own
theorem only_written (z y t l both s seals retry) : Only h ok (writeOn (K.protocol m) (K.lengths m.1) both s (K.prover z y m t l) seals retry) :=
  (only_mapM fun _ _ => lets.tagged 22 _).bind ((lets.levelsAbove _ _ (by simp)).bind ((lets.statement _ _ _ _).bind ((lets.statement _ _ _ _).bind ((lets.write (fun c => (Fixed.even ((good.desk m.1).turn _ _ _ _ _ _ _ _ c).1).salted _)
    (fun o => by rw [show (K.protocol m).label = "batch" from ((good.desk m.1).plain _).1]; simp only [List.append_assoc]; exact own _) _ _).bind (only_pure _)))))
theorem draft_avoids (z y) : Avoids h ok (K.draft z y m) :=
  (Avoids.quiet (withSalts_noQuery ((good.desk m.1).quiet _) ..)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step (only_written good lets own _ _ _ _ _ _ _ _)).map _
theorem only_proved (z y t l both s) (seats : ∀ slot < (K.protocol m).slots, SealsAt ok ((K.prover z y m t l).seat slot)) : Only h ok (proveOn (K.protocol m) (K.lengths m.1) both s (K.prover z y m t l)) := by
  refine (only_mapM fun slot u => ?_).bind (only_bind.2 ⟨only_written good lets own _ _ _ _ _ _ _ _, by exact only_pure _⟩)
  have k := seats slot (List.mem_range.1 u)
  exact (only_hash (k _ (.head _) _)).bind ((only_hash (by simp only [List.append_assoc]; exact k _ (.tail _ (.head _)) _)).bind ((only_hash (k _ (.tail _ (.tail _ (.head _))) _)).bind ((only_hash (k _ (.tail _ (.tail _ (.tail _ (.head _)))) _)).bind (only_pure _))))
omit lets own
theorem batch_shy {v N} (cover : Covered v N) (σ l) : Lift (((K.service x).batch σ m l).run (hashWithValues v h)) (((K.service x).batch σ m l).run h) (fun c a b => a = b ∧ c = 0) (0 + (4 * sizes.slots * N : ℕ) * (1 / 2 ^ 256)) := by
  obtain ⟨Z, few, cover⟩ := cover; have plain := (good.desk m.1).plain m.2; have quiet : (K.reel m).QueryBound 0 := withSalts_noQuery ((good.desk m.1).quiet _) ..
  have u := unsealing (h := h); have two : 2 ≤ K.leaves := good.model.stock.table.2.1
  have lets : Lets' h fun y => ¬(y ∈ Z ∧ Seal y) := ⟨fun b e c => u.1.even b e c.2, fun a e y c => u.1.use a e y c.2, fun y a e d c => u.1.inner y a e d c.2, fun y a e d c => u.1.cell y a e d c.2⟩
  have rare := union_le (lawOf (K.reel m)) (Z ×ˢ List.range 2 ×ˢ List.range (K.protocol m).slots ×ˢ List.range 2) (fun z => {t | Heads z.1 (t.2 z.2)}) (ε := 1 / 2 ^ 256) fun ⟨y, a, s, c⟩ e => by
    simp only [List.mem_product, List.mem_range] at e; let i := (a, s, c)
    rw [reel, drawn_withSalts]
    have := heads_fresh (law := saltLaw K.trees K.leaves 40) (value := fun σ => σ) (n := if i.1 = 0 then 40 else 32) (replace := fun s t => update t i s) ((PMF.map_id _).trans (tableOver_fresh (index := i) (mem_indices (by omega) (e.2.2.1.trans_le plain.2.2.2) (by omega)))) (by split <;> omega) (fun σ => σ i) (fun _ _ => update_self ..) y
    exact bind_le_on fun _ _ => by rw [event_map']; exact this
  simp only [service]
  rw [Ride.run_bind, Ride.run_bind h, run_quiet _ (fun _ _ => false) _ quiet, run_quiet h (fun _ _ => false) _ quiet]
  refine .miss (rare.trans (mul_le_mul_left (Nat.cast_le.2 (by have : (K.protocol m).slots ≤ sizes.slots := plain.2.2.1; simp only [List.length_product, List.length_range]; nlinarith)) _)) fun t _ off => ?_
  rw [((Avoids.step (only_proved good lets (fun _ c => u.2 _ _ _ c.2) _ _ _ _ _ _ fun slot lt z k y c => off ?_)).map _).values fun y o => by_contra fun c => o (cover y c), ← PMF.map_id (RandomizedOracleAlgorithm.run h _)]; · exact .maps fun _ _ => ⟨rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl | rfl
  exacts [⟨(_, 0, slot, 1), by simpa using ⟨c.1, lt⟩, _, _, rfl⟩, ⟨(_, 0, slot, 0), by simpa using ⟨c.1, lt⟩, _, _, rfl⟩, ⟨(_, 1, slot, 1), by simpa using ⟨c.1, lt⟩, _, _, rfl⟩, ⟨(_, 1, slot, 0), by simpa using ⟨c.1, lt⟩, _, _, rfl⟩]
theorem batch_asks (σ l) : ((K.service x).batch σ m l).QueryBound (6 * sizes.slots + 2 * asks + 6) := have small := ((good.desk m.1).plain m.2).2.2.1
  qb_mono _ (ManyProofsKit.qb_bind (withSalts_noQuery ((good.desk m.1).quiet _) ..) fun t => qb_done (FewAlg.queryBound (few_proveOn (n := asks) (fun _ _ _ c _ _ _ =>
    few_run (((good.desk m.1).turn _ _ _ _ _ _ _ _ c).2) ..) ..)) _) (by show 0 + (6 * ((K.desk m.1).Q m.2).slots + _ + _) ≤ _; omega)
end Keys
variable [Fintype Tail] [Nonempty Tail]
namespace Lode
variable (A : Lode Tail) in
/-- What bonds read of the copies, at these lists. -/
def opened {n} (lists : ℕ → List (List ℕ)) (U : Fin n → (A.store false).Made) : RA (ℕ → Side) := (each fun e => (A.side (U e)).asExperimentStep).bind fun u => .done fun e => if lt : e < n then (u ⟨e, lt⟩).cut (lists e) else default
variable {A : Lode Tail} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {trees leaves : ℕ} {x z : A.Root} {bounds sizes once asks}
  (g : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x z bounds sizes once asks) (f l most : ℕ) {moves : ℕ} (good : A.Good trees leaves (bounds.opens * bounds.serves) bounds.abort once moves)
include good in
attribute [local irreducible] World.Near DeterministicOracleAlgorithm.evaluate in
/-- **The row, opened at lists.** -/
theorem row_opened (blind : ∀ m y d t, B.attempts m y (A.put t d, ()) = B.attempts m y (d, ())) (some : 2 ≤ once.start) (covers : A.CoversBy x z (f + 1) l) {lists : ℕ → List (List ℕ)} {shows} (more : shows ≠ 0)
    (fit : ∀ e, (∀ place ∈ (lists e).flatten, place < (A.part false).copy.2.leaves) ∧ (lists e).flatten.toFinset.card ≤ shows * bounds.opens) (space : most + shows ≤ bounds.serves) (asked : 1 ≤ asks) {b} (long : most ≤ b) (q p) : let K := keys g
    Below ((K.rowService (rows g f l false) most (x, fun _ => ())).also fun σ => A.opened lists fun e => (σ.1 e).2.1).world (((K.rowProgram (rows g f l true) most (z, fun _ => ())).also fun σ => A.opened lists fun e => (σ.1 e).2.1).world (K.rowTells (x, fun _ => ()))) ⟨K.rowTakes, b, q, p⟩
      (Joint.aboveError (thin g f l most) (fun _ => shows) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b q) := by
  intro K
  let W := thin g f l most; let all (e : Fin W.n) (c : Bool) := bif c then [] else lists e; let limits := Limits.all (fun e => (W.life e).node.takes) b q p
  let seen (s : Fin W.n → Seen) : RA ((ℕ → Side) × Entries) := .done (fun e => if lt : e < f + 1 + l then (s ⟨e, lt⟩).2 false else default, [])
  have k := Joint.above_below ((toyGood g good blind some f l).fewer (most := most) fun _ => by show _ ≤ bounds.serves; omega) (x := fun _ => false) (fun _ => rfl) (toyTied g f l _) (toyMatched g f l covers) (shows := fun _ => shows) (lists := all) (fun _ => space)
    (fun e => fun | false => (good.copied _).1.2.1.symm ▸ (fit e).1 | true => nofun) (fun e => fun | false => (fit e).2 | true => Nat.zero_le _) (more := seen) (cost := 0) (fun _ => trivial) asked (b := b) (fun _ => long) q p
  have both {c : Star.Layer W.face} (φ : (∀ e, (W.life e).Begun) → c.State) y : let E := Joint.extended φ y fun w => A.opened lists fun e => ((w.2 e).1, (w.2 e).2.2.1); Below E (Joint.above φ y (fun _ => shows) all seen) limits 0 ∧ Below (Joint.above φ y (fun _ => shows) all seen) E limits 0 := by
    intro E
    refine mirrored (W := E) (W' := Joint.above φ y (fun _ => shows) all seen) (F := fun _ => False) (ι := fun (_ : Unit) => id) (fun _ => ⟨fun _ _ => id, fun _ _ => rfl, fun _ => id⟩) (d := .done ()) (fun _ => trivial) (·.2) (fun _ _ s => s.1 = []) (fun _ => ⟨rfl, rfl⟩) (fun h => ⟨fun _ => _, (PMF.bind_const ..).symm, fun _ _ => ?_⟩) ?_
    · have len e : (W.life e).lengths.1 = (A.part false).indexLength := (good.copied _).1.2.2.2
      simp only [E, Joint.above, Joint.extended, Star.Layer.world, opened, seen, Ride.run_bind, each_sure, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map, if_neg more, Joint.sides, side, evaluate_bind, evaluate_pure, len, id, Bool.cond_false]
      exact ⟨rfl, fun _ m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (PMF.mem_support_pure_iff ..).1 m ▸ rfl⟩
    rintro h _ ⟨_, s⟩ rfl
    have keep {A : Type} (p : RA (A × c.State)) : Mirrors (·.2) (·.1 = ([] : Entries)) ((p.bind fun r => .done (r.1, [], r.2)).run h) (p.run h) := ⟨(congrArg _ (Ride.run_map ..)).trans ((PMF.map_comp ..).trans (PMF.map_id _)), fun _ m => let ⟨_, _, c⟩ := mem_map_run m; c ▸ rfl⟩
    exact ⟨fun y => by simp only [E, Joint.above, Joint.extended, Star.Layer.world, run_ask]; exact .sure' rfl rfl, fun _ _ => keep _, fun _ _ => keep _⟩
  have ends := Joint.also_below (K := W) (fun _ => false) (fun w => A.opened lists fun e => ((w e).1, (w e).2.2.1)) limits
  have := ((open_serves g f l most good (A.opened lists)).below.trans ((openNames g f l most _).near ((((ends.1.trans (both ..).1).trans k).trans (both ..).2).trans ends.2).near (by rintro (_ | _) _ <;> exact id))).trans (open_drafts g f l most good (A.opened lists)).below
  simpa only [zero_add, add_zero] using this
end Lode
namespace Yard
variable {Y : Yard V Report Tail} (x z : Y.Secrets) (any : Y.Print)
variable (Y) in
def prints (w : Y.model.Root) : RA (Master Tail × (Fin Y.size → Y.Print)) := (master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => (each (gen w μ)).bind fun U => .done (μ, U)
/-- The service and the program with all copies of the weights made at the start. -/
def earlyService : Service Y.face where
  State := (Y.service x).State × (Fin Y.size → Y.Print)
  start := (Y.prints x.1).bind fun u => .done (default, (), bare u.1, u.2)
  batch σ move l := (σ.1.turnWith x.2 (fun _ e => .done (wide any σ.2 e)) (fun _ => []) (fun _ => List.length) () (fun i y own m => (((Y.keys i).service (Y.at' x i)).batch (y, own) ⟨0, m⟩ l).bind fun z => .done (z.1, z.2.1, z.2.2.2, ())) move).bind fun z => .done (z.1, z.2.1, z.2.2.1, σ.2)
  part σ t a := ((Y.service x).part σ.1 t a).bind fun z => .done (z.1, z.2, σ.2)
def earlyProgram : Program Y.face (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := (Y.program z).State × (Fin Y.size → Y.Print)
  laid σ := (Y.program z).laid σ.1
  start := (Y.prints z.1).bind fun u => .done (default, (), (bare u.1, fun _ _ => none), u.2)
  batch σ move l told := (σ.1.1.turnWith z.2 (fun _ e => .done (wide any σ.2 e)) (fun _ => []) (fun _ => List.length) σ.1.2 (fun i y own m => ((Y.keys i).draft (Y.at' z i) y ⟨0, m⟩).bind fun d =>
    let u := (Y.keys i).fitting (σ.1.2 (σ.1.1.copy i), own) ⟨0, m⟩ d l (told.getD default); .done (u.1, u.2.1, u.2.2.2, update σ.1.2 (σ.1.1.copy i) u.2.2.1)) move).bind fun z => .done (z.1, z.2.1, z.2.2, σ.2)
  part σ t a told := ((Y.program z).part σ.1 t a told).bind fun z => .done (z.1, z.2, σ.2)
theorem early_ends (more : (Fin Y.size → Y.Print) → RA X) (limits) : Below ((earlyService x any).also (more ·.2)).world ((served x).early x.2 any x.1 more) limits 0 ∧ Below ((drafting x z).early z.2 any z.1 more) (((earlyProgram z any).also (more ·.2)).world (Y.tells x)) limits 0 := by
  refine ⟨.of_along fun h => ⟨fun _ _ _ σ σ' => σ' = σ, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩, .of_along fun h => ⟨fun _ _ _ σ σ' => σ' = ((σ.1.1, σ.2), σ.1.2), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩⟩
  · rintro _ _ _ σ _ y rfl; exact .pure ⟨rfl, rfl⟩
  · rintro _ _ _ σ _ b - rfl; exact .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ t a rfl; exact .pure ⟨rfl, rfl⟩
  · simp only [Service.world, Service.also, earlyService, prints, Star.Layer.world, Deck.opening, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    exact .both fun _ _ => .both fun _ _ => .both fun _ _ => .pure ⟨rfl, rfl, rfl⟩
  · rintro _ _ _ σ _ y rfl; exact .of (run_ask ..) (run_ask ..) (.pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ b - rfl; exact .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ t a rfl
    simp only [World.at, Star.Layer.world, Deck.table, Program.layer, Program.also, earlyProgram, drafting]
    cases σ.1.2[t]? <;> simp only [Option.elim, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; exacts [.pure ⟨rfl, rfl⟩, .both fun _ _ => .pure ⟨rfl, rfl⟩]
  simp only [Program.begin, Program.also, earlyProgram, prints, Star.Layer.world, Deck.opening, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  exact .both fun _ _ => .both fun _ _ => .both fun _ _ => .pure ⟨rfl, rfl, rfl⟩
variable (Y) in
/-- Inputs that begin the yard's transcripts. -/
def Begins (y : BitString) : Prop := (∃ link, Star.Begins (Y.model.part link) y ∨ ∃ g, Star.Begins ((Y.guard g).part link) y) ∨ ∃ i m d, y = first (((Y.desk i).Q m).configuration ++ d)
variable {x} {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks)
variable (sizes once asks) in
def stepCost : ℕ := 5 * once.start + 2 * asks + 6 * sizes.slots + 7
theorem opened_asks (lists U) : (Y.model.opened (n := Y.size) lists U).QueryBound (Y.size * 2) := qb_done (qb_each fun _ => by exact fun _ _ => trivial) _
include good
theorem prints_asks (w) : (Y.prints w).QueryBound (Y.size * (4 * once.start + 7)) := Nat.zero_add (Y.size * _) ▸ ManyProofsKit.qb_bind (master_still _) fun _ => qb_done (qb_each fun _ => good.model.asks _ _ _) _
section
variable {Own : Y.Site → Type} {σ : Y.Ground Own} {w none' count} {v : ℕ → Y.Print} {u : X} {serve move}
theorem with_asks (k : ∀ i y o m, (serve i y o m).QueryBound (stepCost sizes once asks)) : (σ.turnWith w (fun _ e => .done (v e)) none' count u serve move).QueryBound (stepCost sizes once asks) := by
  have one i link ν a : (besides (Y := Y) w i link ν a).QueryBound (stepCost sizes once asks) := qb_mono _ (ManyProofsKit.qb_bind ((good.guard _).asks _ _ _) fun _ => qb_done (FewAlg.queryBound (few_strings _)) _) (by have := good.pieces i; unfold stepCost; omega)
  obtain ⟨i, move⟩ | i := move <;> simp only [Ground.turnWith] <;> split <;> try trivial
  · split; swap; · trivial
    cases move; exacts [qb_done (one _ _ _ _) _, qb_done (k _ _ _ _) _]
  exact Nat.zero_add (stepCost ..) ▸ ManyProofsKit.qb_bind (by cases σ.late _; exacts [master_still _, trivial]) fun _ => qb_done (one _ _ _ _) _
theorem with_avoids (lets : Lets' h ok) (all : ∀ y, Y.Begins y → ok y) : (∃ i y o m, ∃ f : _ → _, σ.turnWith w (fun _ e => .done (v e)) none' count u serve move = (serve i y o m).bind fun z => .done (f z)) ∨ Avoids h ok (σ.turnWith w (fun _ e => .done (v e)) none' count u serve move) := by
  have one i link ν a : Avoids h ok (besides (Y := Y) w i link ν a) := ((Avoids.quiet (withSalts_noQuery (good.guard _).quiet ..)).bind fun _ _ => (Avoids.step ((good.guard _).only lets link (fun y b => all y (.inl ⟨link, .inr ⟨_, b⟩⟩)) _ _ _ _ _)).map _).bind fun _ _ => (Avoids.step (lets.string _)).map _
  obtain ⟨i, move⟩ | i := move <;> simp only [Ground.turnWith] <;> split <;> try exact .inr trivial
  · split; swap; · exact .inr trivial
    cases move; exacts [.inr ((one _ _ _ _).map _), .inl ⟨_, _, _, _, _, rfl⟩]
  exact .inr ((Avoids.quiet (by cases σ.late _; exacts [master_still _, trivial])).bind fun _ _ => (one _ _ _ _).map _)
end
theorem early_asks : (∀ σ m l, ((earlyService x any).batch σ m l).QueryBound (stepCost sizes once asks)) ∧ ∀ σ m l a, ((earlyProgram z any).batch σ m l a).QueryBound (stepCost sizes once asks) :=
  ⟨fun _ _ _ => qb_done (with_asks good fun i _ _ _ => qb_done (qb_mono _ (batch_asks (good.keys i) _ _) (by unfold stepCost; omega)) _) _, fun _ _ _ _ => qb_done (with_asks good fun i _ _ _ => qb_done (qb_mono _ (Guard.few_draft (good.keys i) _ _ _) (by unfold stepCost; omega)) _) _⟩
omit good in
theorem opens_quiet (σ t a told) : ((earlyProgram z any).part σ t a told).QueryBound 0 := by
  refine qb_done ?_ _; simp only [program]; split; swap; · trivial
  cases σ.1.1.site _; exacts [trivial, qb_done (Guard.opening_quiet ..) _]
theorem early_avoids (lets : Lets' h ok) (all : ∀ y, Y.Begins y → ok y) : (∀ w, Avoids h ok (Y.prints w)) ∧ (Seals ok → ∀ σ m l, Avoids h ok ((earlyService x any).batch σ m l)) ∧ ∀ σ m l a, Avoids h ok ((earlyProgram z any).batch σ m l a) := by
  refine ⟨fun w => (Avoids.quiet (master_still _)).bind fun _ _ => (Avoids.each fun e => (Avoids.quiet (withSalts_noQuery good.model.quiet ..)).bind fun _ _ => (Avoids.step (good.model.only lets _ (fun y b => all y (.inl ⟨_, .inl b⟩)) _ _ _ _ _)).map _).map _,
    fun seals σ m l => .map ((with_avoids good lets all).elim (fun ⟨i, y, o, m, f, e⟩ => e ▸ .map (.map ?_ _) _) id) _, fun σ m l a => .map ((with_avoids good lets all).elim (fun ⟨i, y, o, m, f, e⟩ => e ▸ .map (.map (draft_avoids (m := ⟨0, m⟩) (good.keys i) lets (fun d => all _ (.inr ⟨i, m, d, rfl⟩)) _ _) _) _) id) _⟩
  exact (Avoids.quiet (withSalts_noQuery ((good.desk i).quiet _) ..)).bind fun _ _ => (Avoids.step (only_proved (m := ⟨0, m⟩) (good.keys i) lets (fun d => all _ (.inr ⟨i, m, d, rfl⟩)) _ _ _ _ _ _ fun _ _ z k _ => seals _ (by revert z; simp) _)).map _
omit good in
/-- The turn's batch has not been opened. -/
def Shut (σ : Y.Ground Y.Drafts) (w : Option (Y.Site × ℕ)) : Prop := ∃ u ∈ w, ¬∃ s ∈ σ.site u.1, ∃ d f, s.2.2[u.2]? = some (d, some f)
omit good in
def Spent (c : ℕ) (T : ℕ → VerifiableInference.Table) (new : ℕ → BitString → Prop := fun _ _ => True) : Prop := ∃ Z : List BitString, Z.length ≤ c ∧ ∀ e y, new e y → T e y ≠ none → y ∈ Z ∧ Seal y
omit good in
theorem Spent.more {c T e n new} (k : Spent c T new) {T'} (l : ∃ l : Points, T' = programAll (T e) l ∧ l.length ≤ n ∧ ∀ u ∈ l, Seal (bitsOfBytes u.1)) : Spent (c + n) (update T e T') new := by
  obtain ⟨Z, a, b⟩ := k; obtain ⟨l, rfl, few, v⟩ := l
  refine ⟨Z ++ l.map (bitsOfBytes ·.1), by simp; omega, fun j y o c => ?_⟩
  by_cases u : j = e; swap; · rw [update_of_ne u] at c; exact (b j y o c).imp_left (List.mem_append_left _)
  subst u; rw [update_self] at c
  exact (program_some _ _ y c).elim (fun u => (b j y o u).imp_left (List.mem_append_left _)) fun n => ⟨List.mem_append_right _ n, let ⟨x, n, e⟩ := List.mem_map.1 n; e ▸ v x n⟩
/-- A turn lays few seals, and so does the first bit check of a batch. -/
theorem early_lays {σ : (earlyProgram z any).State} {c new} (k : Spent c σ.1.2 new) : let shut (σ : (earlyProgram z any).State) := σ.1.1.who.countP (Shut σ.1.1)
    (∀ m l a, ∀ y ∈ (((earlyProgram z any).batch σ m l a).run h).support, Spent (c + 2 * sizes.slots) y.2.2.1.2 new ∧ (σ.1.1.Sane → y.2.2.1.1.Sane ∧ shut y.2.2 ≤ shut σ + 1)) ∧
      ∀ t a told, ∀ y ∈ (((earlyProgram z any).part σ t a told).run h).support, (σ.1.1.Sane → y.2.1.1.Sane) ∧ ∃ e, Spent (c + e * (2 * sizes.slots)) y.2.1.2 new ∧ shut y.2 + e ≤ shut σ := by
  intro shut
  have wide : Spent (c + 2 * sizes.slots) σ.1.2 new := let ⟨Z, a, b⟩ := k; ⟨Z, le_add_right a, b⟩
  have stay {σ' : Y.Ground Y.Drafts} {i s} (e : σ'.site = update σ.1.1.site i (some s)) (old : ∀ s' ∈ σ.1.1.site i, ∀ (n : ℕ) d f, s'.2.2[n]? = some (d, some f) → s.2.2[n]? = some (d, some f)) w : Shut σ' w → Shut σ.1.1 w := fun ⟨u, a, b⟩ => ⟨u, a, fun ⟨s', p, d, f, q⟩ => b (by
    rw [e]; by_cases c : u.1 = i; exacts [by subst c; exact ⟨s, update_self .., d, f, old s' p _ _ _ q⟩, ⟨s', (update_of_ne c ..).trans p, d, f, q⟩])⟩
  have more {σ' : Y.Ground Y.Drafts} {w} (e : σ'.who = σ.1.1.who ++ [w]) (u : ∀ w, Shut σ' w → Shut σ.1.1 w) : σ'.who.countP (Shut σ') ≤ shut σ + 1 := by
    rw [e, List.countP_append]; exact add_le_add (List.countP_mono_left fun w _ => by simpa using u w) List.countP_le_length
  refine ⟨fun move l a y m => ?_, fun t a told y m => ?_⟩ <;> obtain ⟨o, m', rfl⟩ := mem_map_run m <;> clear m
  · obtain ⟨i, move⟩ | i := move <;> simp only [Ground.turnWith] at m' <;> split at m'
    · rename_i t y own ν e _
      split at m'; swap; · cases (PMF.mem_support_pure_iff ..).1 m'; exact ⟨wide, fun s => ⟨s.same rfl rfl (s.kept (s := .refused) e nofun _ _), more rfl (stay rfl fun _ u => by cases e.symm.trans u; exact fun _ _ _ => id)⟩⟩
      cases move <;> obtain ⟨a, u, rfl⟩ := mem_map_run m'
      · exact ⟨wide, fun s => ⟨(s.links e ‹_› _).1, more rfl (stay rfl fun _ u => by cases e.symm.trans u; exact fun _ _ _ => id)⟩⟩
      obtain ⟨d, -, rfl⟩ := mem_map_run u
      exact ⟨k.more ((lays (h := h) (good.keys i) (_, own)).1 ..), fun s => ⟨s.same rfl rfl (s.kept (s := .batch) e nofun _ _), more rfl (stay rfl fun _ u => by
        cases e.symm.trans u; exact fun _ _ _ q => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1).trans q)⟩⟩
    · cases (PMF.mem_support_pure_iff ..).1 m'; exact ⟨wide, fun s => ⟨s, more rfl fun _ => id⟩⟩
    · obtain ⟨μ, -, m⟩ := mem_bind m'; obtain ⟨y, u, rfl⟩ := mem_map_run m
      exact ⟨wide, fun s => have j := s.joins ‹_› μ y []; ⟨j.1, more rfl (stay rfl fun _ u => absurd ((s.2.1 i).1.1 (u ▸ rfl)) j.2.2)⟩⟩
    · cases (PMF.mem_support_pure_iff ..).1 m'; exact ⟨wide, fun s => ⟨s, more rfl fun _ => id⟩⟩
  simp only [program] at m'; split at m'; swap; · cases (PMF.mem_support_pure_iff ..).1 m'; exact ⟨id, 0, by simpa using k, le_rfl⟩
  rename_i i n reports turn
  rcases e : σ.1.1.site i with _ | s <;> rw [e] at m'; · cases (PMF.mem_support_pure_iff ..).1 m'; exact ⟨id, 0, by simpa using k, le_rfl⟩
  obtain ⟨u, m, rfl⟩ := mem_map_run m'
  refine ⟨fun k => k.same rfl rfl fun j => by by_cases q : j = i; exacts [by subst q; simp [e], by simp [q]], ?_⟩
  obtain v | ⟨v, d, f, p, q⟩ := (lays (good.keys i) _).2 _ _ u m
  · exact ⟨0, by simpa [v] using k, List.countP_mono_left fun w _ => by simpa using stay rfl (fun _ r => by cases e.symm.trans r; simp [v]) w⟩
  refine ⟨1, (Nat.one_mul _).symm ▸ k.more v, ?_⟩
  obtain ⟨a, b, split⟩ := List.append_of_mem (List.mem_of_getElem? (Option.join_eq_some_iff.1 turn))
  have less l := List.countP_mono_left (l := l) fun w _ (c : decide _ = true) => decide_eq_true (stay (σ' := { σ.1.1 with site := update σ.1.1.site i (some (s.1, s.2.1, u.2.2)) }) rfl (fun _ r j _ _ v => by
    cases e.symm.trans r; rw [q, List.getElem?_set_ne (by rintro rfl; cases p.symm.trans v)]; exact v) w (of_decide_eq_true c))
  have := less a; have := less b
  simp only [shut, split, List.countP_append]
  rw [List.countP_cons_of_neg (fun c => by obtain ⟨_, ⟨⟩, c⟩ := of_decide_eq_true c; exact c ⟨(s.1, s.2.1, u.2.2), by simp, d, f, q ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 p).1⟩),
    List.countP_cons_of_pos (by exact decide_eq_true ⟨_, rfl, fun ⟨_, r, _, _, v⟩ => by cases e.symm.trans r; cases p.symm.trans v⟩)]
  simp only [split] at *; omega
omit good in
theorem Begins.unsealed {y} : Y.Begins y → ¬Seal y := by
  rintro (⟨_, ⟨_, rfl | ⟨-, rfl⟩⟩ | ⟨_, _, rfl | ⟨-, rfl⟩⟩⟩ | ⟨_, _, _, rfl⟩) <;> exact (unsealing (h := fun _ => default)).2 _ _ _
/-- **What a yard meets beside others.** -/
def meet {more : (Fin Y.size → Y.Print) → RA X} {c first} (few : ∀ U, (more U).QueryBound c) (le : Y.size * (4 * once.start + 7) + c ≤ first ∧ stepCost sizes once asks ≤ first) (b) :
    Meet ((earlyService x any).also (more ·.2)) ((earlyProgram z any).also (more ·.2)) first (4 * sizes.slots) (4 * sizes.slots * b) b where
  Room k σ := σ.1.1.Sane ∧ ∃ c, Spent c σ.1.2 ∧ c + (σ.1.1.who.countP (Shut σ.1.1) + 2 * k) * (2 * sizes.slots) ≤ 4 * sizes.slots * b
  real := ⟨qb_mono _ (ManyProofsKit.qb_bind (qb_done (prints_asks good _) _) fun _ => qb_done (few _) _) le.1, fun _ => ⟨fun _ _ => qb_mono _ ((early_asks z any good).1 _ _ _) le.2, fun _ _ => trivial⟩⟩
  made := ⟨qb_mono _ (ManyProofsKit.qb_bind (qb_done (prints_asks good _) _) fun _ => qb_done (few _) _) le.1, fun _ => ⟨fun _ _ _ => qb_mono _ ((early_asks z any good).2 _ _ _ _) le.2, opens_quiet z any _⟩⟩
  start h y m := by
    obtain ⟨_, u, m⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run u
    exact ⟨funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl, fun k le => ⟨(bare_sound _).1, 0, ⟨[], le_rfl, fun _ _ _ c => absurd rfl c⟩, by simp only [bare, List.countP_nil]; nlinarith⟩⟩
  less k σ := fun ⟨s, c, u, v⟩ => ⟨⟨s, c, u, by nlinarith⟩, fun h m r a y mem => let ⟨p, q⟩ := (early_lays z any good u).1 m r a y mem; ⟨(q s).1, _, p, by have := Nat.mul_le_mul_right (2 * sizes.slots) (q s).2; dsimp only at this; nlinarith⟩⟩
  room k σ := fun ⟨s, c, u, v⟩ => ⟨let ⟨Z, a, b⟩ := u; ⟨Z, by omega, fun y n => let ⟨_, e⟩ := Option.ne_none_iff_exists'.1 n; let ⟨_, _, e⟩ := List.exists_of_findSome?_eq_some e; b _ y trivial (Option.ne_none_iff_exists'.2 ⟨_, e⟩)⟩,
    fun h t a x y mem => let ⟨p, e, q, r⟩ := (early_lays z any good u).2 t a x y mem; ⟨p s, _, q, by have := Nat.mul_le_mul_right (2 * sizes.slots) r; dsimp only at this; nlinarith⟩⟩
  blind v N h σ m r a := fun ⟨Z, _, u⟩ => ((early_avoids z any good unsealing.1 fun _ => Begins.unsealed).2.2 σ m r a).values fun y o => by_contra fun c => o (u y c).2
  shy v N h σ m r cover F one := by
    simp only [Service.also, earlyService]
    obtain ⟨i, y, o, m, f, e⟩ | u := with_avoids (h := h) good unsealing.1 fun _ => Begins.unsealed
    · rw [e]; simp only [Ride.run_map, expect_map]
      exact (batch_shy (good.keys i) cover _ _ _ _ (fun _ => one _) (by rintro _ _ _ ⟨rfl, rfl⟩; exact le_self_add)).trans_eq (by rw [zero_add])
    rw [(u.map _).values fun y o => by_contra fun c => o (cover.choose_spec.2 y c).2]; exact le_self_add
variable (g : ∀ link, LoneGood (Y.model.store link) Y.second (modelDesk x) Y.verdictOf [] Y.trees Y.leaves x.1 Y.model.blank bounds sizes once asks)
omit good in
variable (moves) in
def openError (most shows b q : ℕ) : ℝ≥0∞ := Joint.aboveError (Lode.thin g (Y.firsts none - 1) (Y.links none) most) (fun _ => shows) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b (q + (4 * Y.size + b * turnCost once asks)) + 2 * Y.apartError once
attribute [local irreducible] World.Near in
/-- **A yard hides with its copies of the weights opened at lists.** The last premise is the step of Yard.guardsEarly. -/
theorem opened_below (some : 2 ≤ once.start) (asked : 1 ≤ asks) {most shows b q p ε} (cap : ∀ i, (Y.budget i).batches ≤ most) (more : shows ≠ 0) (space : most + shows ≤ bounds.serves) (long : most ≤ b) {lists : ℕ → List (List ℕ)}
    (fit : ∀ e, (∀ place ∈ (lists e).flatten, place < (Y.model.part false).copy.2.leaves) ∧ (lists e).flatten.toFinset.card ≤ shows * bounds.opens) (guards : Below (earlyAt x (Y.model.blank, x.2) any) (earlyAt x Y.blank any) ⟨Y.takes, b, q + Y.size * 2, p⟩ ε) :
    Below ((earlyService x any).also (Y.model.opened lists ·.2)).world (((earlyProgram Y.blank any).also (Y.model.opened lists ·.2)).world (Y.tells x)) ⟨Y.takes, b, q, p⟩ (openError moves g most shows b q + ε) := by
  have off h U : Avoids h (¬Y.Ours ·) (Y.model.opened (n := Y.size) lists U) := (Avoids.each fun _ => .step (ok := (¬Y.Ours ·)) fun y m c => only_side (ok := (¬First ·)) ((Keys.lets (h := h)).1.statement _ _ _ _) y m ⟨_, c.choose_spec.1⟩).map _
  have B := below_early good g any some cap (fun h U => ⟨off h U, off h U⟩) (b := b) (q := q) (p := p)
    (Lode.row_opened g _ _ most good.model good.modelBlind some (by rw [Nat.sub_add_cancel (good.room none)]; exact good.covers.1) more fit space asked long _ p)
  rw [← early_eq, ← early_eq] at guards
  have C := ((maker_both (drafting x (Y.model.blank, x.2)) x.2 any Y.model.blank (Y.model.opened lists) (fun _ => funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl) ⟨Y.takes, b, q, p⟩).1.trans
    (Veil.nearFrom (w := maker (Y.model.opened lists)) (asks := true) (cost := 0) ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ k => ⟨fun _ => rfl, fun _ e => Option.some.inj e ▸ k⟩, fun _ _ _ _ e => ⟨rfl, Option.some.inj e ▸ rfl⟩⟩
      (fun _ _ => qb_done (opened_asks _ _) _) guards.near)).trans (maker_both (drafting x Y.blank) Y.blank.2 any Y.model.blank (Y.model.opened lists) (fun _ => funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl) ⟨Y.takes, b, q, p⟩).2
  have ends := early_ends x Y.blank any (Y.model.opened lists) ⟨Y.takes, b, q, p⟩
  have := (ends.1.trans (B.trans C)).trans ends.2
  exact fun run E => (this run E).trans_eq (congrArg _ (by simp only [zero_add, add_zero, openError]; exact add_comm ..))
end Yard
end FlashProve.Compiler
