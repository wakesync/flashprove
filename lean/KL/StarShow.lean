-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarShow.lean: services whose first copies are opened to a program that makes more files. extendedOnce follows FaceProof/ExtendedHides. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.StarWide
import KL.StarAll
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
theorem Lift.skip {α β Ω : Type} {a : PMF α} {μ : PMF Ω} {k : Ω → PMF β} {R c} (t : ∀ ω ∈ μ.support, Lift a (k ω) R c) : Lift a (μ.bind k) R c := PMF.bind_const μ a ▸ Lift.both t
theorem Lift.drop {α β Ω : Type} {b : PMF β} {μ : PMF Ω} {k : Ω → PMF α} {R c} (t : ∀ ω ∈ μ.support, Lift (k ω) b R c) : Lift (μ.bind k) b R c := PMF.bind_const μ b ▸ Lift.both t
theorem Lift.of {α β : Type} {a a' : PMF α} {b b' : PMF β} {R c} (e : a = a') (e' : b = b') (k : Lift a' b' R c) : Lift a b R c := e ▸ e' ▸ k
open FlashProve.Posting Extending in
/-- Only the start of the extension asks. -/
theorem extendedOnce {I J : Interface} {A B} {service : Service I} {X : ServiceSimulator I A B} {leak error} (e : Extension I J) {bound : ℕ} (few : e.AsksAtMost bound) (batch : ∀ σ y, (e.batch σ y).QueryBound 0)
    (part : ∀ σ i a p, (e.part σ i a p).QueryBound 0) (limits : Limits I.Mode) (hides : service.world.SimulatedBy X leak { limits with queries := limits.queries + bound } error) :
    (service.world.extend e).SimulatedBy (X.extend e) (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) (limits.on e.mode) error := by
  intro run
  have bounded (A : Adversary J) : ∀ n v own q p s, A.Bounded q p s → (Extending.build e run.scheduler A n v own).erase.Bounded q p s := by
    induction A with
    | stop => exact fun _ _ _ _ _ _ _ => trivial
    | query x next ih => intro n v own q p s h; rw [Extending.build]; exact (lift_bounded (fun r : Digest × e.State => ih r.1 n _ r.2 _ _ _ (h.2 _)) _ 1 (few.query own x)).mono (q' := q) (by have := h.1; omega) le_rfl
    | sample b next ih => exact fun n v own q p s h d => ih d n _ own _ _ _ (h d)
    | nextBatch next ih =>
      rintro (_ | n) v own q p s h; · trivial
      rw [Extending.build]
      cases run.scheduler v; exacts [trivial, fun shown => lift_bounded (fun r => ih _ n _ r.2.2 _ _ _ (h _)) _ 0 (batch own shown)]
    | askPart i a next ih =>
      intro n v own q p s h
      have rest y := lift_bounded (fun r => ih r.1 n { v with parts := v.parts ++ [(i, a, r.1)] } r.2 _ _ _ (h.2.2 _)) _ 0 (part own i a y)
      rw [Extending.build]
      cases e.asks own i a; exacts [(rest none).mono le_rfl (Nat.sub_le _ _), ⟨h.1, h.2.1, rest⟩]
  have near := hides { below few part run with bounded c p := lift_bounded (fun r : J.Published × e.State => bounded _ run.batchCount { commitment := c, published := r.1 } r.2 _ _ _ (run.bounded c r.1)) _ bound (few.start c p) }
  rw [Run.ideal, ideal X leak run.batchCount run.adversary run.bounded, real]
  simp only [Run.ideal, statisticalDistance, VerifiableInference.Prob, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (back (root e run.scheduler run.adversary run.batchCount) ⁻¹' event) le_rfl).trans near
def same (I : Interface) [Inhabited I.Package] : Extension I I :=
  ⟨Unit, id, fun _ p => .done (p, ()), fun _ x => .query x fun d => .done (d, ()), fun _ y => .done (y.2.1, fun j => y.2.2[j]?.elim default (·.2), ()), fun _ _ => some, fun _ _ _ p => .done (p, ())⟩
theorem remembered {I : Interface} [Inhabited I.Package] {A B} {s : Service I} {X : ServiceSimulator I A B} {leak limits error} (k : s.world.SimulatedBy X leak limits error) : ZeroKnowledgeBy (X.extend (same I).remembering) s leak limits error := by
  have few : (same I).AsksAtMost 0 := ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  have ext := extendedOnce (same I).remembering (remembering_asks few) (fun _ _ => trivial) (fun _ _ _ _ => trivial) limits k
  refine add_zero error ▸ Extending.nearServiceHides (world := s.world.extend (same I).remembering) (Below.near (.of_along fun h => ⟨fun _ _ _ a b => ∃ log, b = ((log, ()), a) ∧ ∀ q ∈ log, q.2 = h q.1, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩))
    (fun run => ext run) (remembering_consistent _ _ _ _)
  · rintro _ _ _ a _ y ⟨log, rfl, logged⟩
    simp only [World.at, World.extend, Extension.remembering]
    cases u : List.lookup y log
    exacts [Lift.pure ⟨rfl, _, rfl, List.forall_mem_cons.2 ⟨rfl, logged⟩⟩, Lift.pure ⟨(logged _ (Twin2.mem_of_lookup _ _ _ u)).symm, _, rfl, logged⟩]
  · rintro _ _ _ a _ ⟨m, members⟩ - ⟨log, rfl, logged⟩
    refine .of (Ride.run_bind ..) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Lift.both fun y _ => Lift.pure ⟨Prod.ext rfl (Prod.ext rfl ?_), _, rfl, logged⟩)
    dsimp only; rw [corrupted_eq ⟨m, members⟩ y.2.1]
    refine List.ext_getElem (by simp) fun j u v => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem?_eq_getElem u]
    rfl
  · rintro _ _ _ a _ j y ⟨log, rfl, logged⟩
    exact .of (PMF.bind_pure _).symm (Ride.run_bind ..) (Lift.both fun y _ => Lift.pure ⟨rfl, _, rfl, logged⟩)
  exact .of (PMF.bind_pure _).symm (Ride.run_bind ..) (Lift.both fun y _ => Lift.pure ⟨rfl, rfl, _, rfl, nofun⟩)
section
open Posting Extending
variable {I : Interface} {M P : Type}
theorem same_start (c : Layer I) {a b : RA (Commitment × I.Published × c.State)} (e : ∀ h, a.run h = b.run h) (limits) : Below (c.world a) (c.world b) limits 0 := .of_along fun h =>
  have same {α : Type} {μ : PMF α} {R δ} (t : ∀ x, R δ x x) : Lift μ μ R δ := PMF.bind_pure μ ▸ Lift.both fun x _ => .pure (t x)
  ⟨fun _ _ _ => Eq, ⟨fun _ => rfl, by rintro _ _ _ _ _ _ rfl; exact same fun _ => ⟨rfl, rfl⟩, by rintro _ _ _ _ _ _ _ rfl; exact same fun _ => ⟨rfl, rfl⟩, by rintro _ _ _ _ _ _ _ rfl; exact same fun _ => ⟨rfl, rfl⟩⟩,
    fun _ _ => by simp only [Layer.world, e]; exact same fun _ => ⟨rfl, rfl, rfl⟩⟩
/-- A party between the adversary and a world: it may call a batch first, lays answers, and passes turns on or refuses them. -/
structure Wrap (I : Interface) (M P : Type) where
  State : Type
  first : Option I.Mode
  start : Commitment → I.Published → Option I.BatchFile → RA (P × State)
  fresh : State → State
  top : State → VerifiableInference.Table
  pass : State → M → I.Mode ⊕ I.BatchFile × I.Package
  next : State → M → State
  place : State → ℕ → Option ℕ
namespace Wrap
variable (w : Wrap I M P) (c : Layer I)
abbrev face (_ : Wrap I M P) : Interface := { I with Mode := M, Published := P }
def on : Layer w.face where
  State := w.State × c.State
  laid σ y := (w.top σ.1 y).or (c.laid σ.2 y)
  batch σ b := (w.pass σ.1 b.mode).elim (fun m => (c.batch σ.2 ⟨m, b.members⟩).bind fun y => .done ((b.mode, y.1.2), w.next σ.1 b.mode, y.2)) fun no => .done ((b.mode, no.1, b.corrupted.map (·, no.2)), w.next σ.1 b.mode, σ.2)
  part σ j a := (w.place σ.1 j).elim (.done (none, σ)) fun i => (c.part σ.2 i a).bind fun y => .done (y.1, σ.1, y.2)
def begin (a : RA (Commitment × I.Published × c.State)) : RA (Commitment × P × (w.on c).State) := a.bind fun s =>
  let rest file σ := ((w.start s.1 s.2.1 file).withValues (c.laid σ)).bind fun y => .done (s.1, y.1, w.fresh y.2, σ)
  w.first.elim (rest none s.2.2) fun m => (c.batch s.2.2 ⟨m, []⟩).bind fun y => rest (some y.1.2.1) y.2
variable (sched : ServiceView w.face → Option (Batch M))
def tree : Adversary w.face → ℕ → ServiceView w.face → w.State → Posting.Tree I (ServiceView w.face)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, k, v, σ => lift (ask (w.top σ x) x ()) fun d => tree (next d.1) k { v with queryLog := v.queryLog ++ [(x, d.1)] } σ
  | .sample b next, k, v, σ => .sample b fun d => tree (next d) k { v with randomSamples := v.randomSamples ++ [d.val] } σ
  | .nextBatch next, k + 1, v, σ => (sched v).elim (.stop v) fun b => let rest file := tree (next (b.mode, file)) k { v with batches := v.batches ++ [(b.mode, file)] } (w.next σ b.mode)
    (w.pass σ b.mode).elim (fun m => .nextBatch v ⟨m, b.members⟩ fun y => rest y.2) fun no => rest (no.1, b.corrupted.map (·, no.2))
  | .askPart t a next, k, v, σ => let rest p := tree (next p) k { v with parts := v.parts ++ [(t, a, p)] } σ
    (w.place σ t).elim (rest none) fun i => .askPart i a rest
theorem tree_out (a b) : ∀ (D : Adversary w.face) k m v σ s, k ≤ m → (w.tree sched D k v σ).out (c.world a) m s = ((w.on c).world b).steps sched D k v (σ, s)
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => by simp only [tree]; rfl
  | .sample n next, k, m, _, _, _, le => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => tree_out a b (next i) k m _ _ _ le)
  | .query x next, k, m, v, σ, s, le => by
    rw [tree, lift_out]
    simp only [fun z v => tree_out a b (next z) k m v σ s le]
    show _ = (ask ((w.top σ x).or (c.laid s x)) x _).bind _
    cases w.top σ x; swap; · rfl
    simp only [ask, Option.elim, RandomizedOracleAlgorithm.withValues, Option.none_or]
    cases c.laid s x <;> rfl
  | .nextBatch next, k + 1, 0, _, _, _, le => absurd le (by omega)
  | .nextBatch next, k + 1, m + 1, v, σ, s, le => by
    rw [tree, World.steps]
    obtain _ | x := sched v; · rfl
    show Tree.out _ (Sum.elim ..) .. = RandomizedOracleAlgorithm.bind (Sum.elim _ _ (w.pass σ x.mode)) _
    cases w.pass σ x.mode
    exacts [Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out a b (next _) k m _ _ _ (by omega)).symm))), tree_out a b (next _) k _ _ _ _ (by omega)]
  | .askPart t x next, k, m, v, σ, s, le => by
    rw [tree, World.steps]
    show _ = RandomizedOracleAlgorithm.bind ((w.place σ t).elim _ _) _
    cases w.place σ t
    exacts [tree_out a b (next _) k m _ _ _ le, Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out a b (next _) k m _ _ _ le).symm)))]
variable {w c sched} {seen : w.State → ℕ → ℕ} (more : ∀ σ m s, seen (w.next σ m) (s + 1) = seen σ s + (w.pass σ m).isLeft.toNat) (low : ∀ σ s, ∀ j < s, ∀ i ∈ w.place σ j, i < seen σ s)
include more low
theorem tree_ok {ok : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, ∀ σ m, w.pass σ b.mode = .inl m → ok ⟨m, b.members⟩) : ∀ (D : Adversary w.face) k v σ q p s, D.Bounded q p s →
    (w.tree sched D k v σ).Batches ok ∧ (w.tree sched D k v σ).erase.Bounded q p (seen σ s)
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => by simp only [tree]; exact ⟨trivial, trivial⟩
  | .sample _ next, k, _, _, _, _, _, b => have ih d v σ := tree_ok fits (next d) k v σ _ _ _ (b d); ⟨fun d => (ih ..).1, fun d => (ih ..).2⟩
  | .query x next, k, _, σ, q, _, _, b => have ih d v σ := tree_ok fits (next d) k v σ _ _ _ (b.2 d)
    ⟨lift_batches (fun _ => (ih ..).1) _, (lift_bounded (fun _ => (ih ..).2) _ 1 (by cases w.top σ x; exacts [fun _ => trivial, trivial])).mono (by have := b.1; omega) le_rfl⟩
  | .nextBatch next, k + 1, v, σ, _, _, s, b => by
    rw [tree]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    rename_i x
    have ih d v := more σ x.mode s ▸ tree_ok fits (next d) k v _ _ _ _ (b d)
    have := fits v x e σ
    simp only [Option.elim]
    revert ih this; cases w.pass σ x.mode
    exacts [fun ih u => ⟨⟨u _ rfl, fun _ => (ih ..).1⟩, fun _ => (ih ..).2⟩, fun ih _ => ih ..]
  | .askPart t a next, k, v, σ, _, _, s, b => by
    have ih d v := tree_ok fits (next d) k v σ _ _ _ (b.2.2 d)
    rw [tree]
    cases e : w.place σ t
    exacts [(ih ..).imp_right (·.mono le_rfl (Nat.sub_le ..)), ⟨fun _ => (ih ..).1, b.1, low σ s t b.2.1 _ e, fun _ => (ih ..).2⟩]
/-- **Near worlds stay near.** -/
theorem near {c' : Layer I} {a a' b q p cost ε} {admits : I.Mode → List ClientRequest → Prop} {admits'} (near : (c.world a).Near (c'.world a') ⟨admits, b + w.first.isSome.toNat, q + cost, p⟩ ε) (few : ∀ x y z, (w.start x y z).QueryBound cost)
    (zero : ∀ σ, seen (w.fresh σ) 0 = w.first.isSome.toNat) (fits : (∀ m ∈ w.first, admits m []) ∧ ∀ σ m m' r, w.pass σ m = .inl m' → admits' m r → admits m' r) :
    Below ((w.on c).world (w.begin c a)) ((w.on c').world (w.begin c' a')) ⟨admits', b, q, p⟩ ε := fun run E => by
  let rest x y z := lift (w.start x y z) fun r => w.tree run.scheduler (run.adversary x r.1) run.batchCount { commitment := x, published := r.1 } (w.fresh r.2)
  let root x y := w.first.elim (rest x y none) fun m => .nextBatch (rest x y none).first ⟨m, []⟩ fun z => rest x y (some z.2.1)
  have out (c : Layer I) a : (a.bind fun s => (root s.1 s.2.1).out (c.world a) (run.batchCount + w.first.isSome.toNat) s.2.2) = ((w.on c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount := by
    refine (congrArg _ (funext fun s => ?_)).trans (Ride.assoc ..).symm
    have k z σ : (rest s.1 s.2.1 z).out (c.world a) run.batchCount σ = _ := (lift_out ..).trans (congrArg _ (funext fun r => w.tree_out c _ a (w.begin c a) _ _ _ _ _ _ le_rfl))
    simp only [root]; generalize w.begin c a = d at k ⊢
    cases w.first
    exacts [Eq.symm ((Ride.assoc ..).trans (k ..).symm), Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (k ..).symm)))]
  rw [← out, ← out]
  refine tree_near near root (Nat.add_le_add_right run.few _) (fun x y => ?_) E
  have k z : (rest x y z).Batches (fun b => admits b.mode (b.members.map (·.1))) ∧ (rest x y z).erase.Bounded (q + cost) p w.first.isSome.toNat :=
    have u r v σ := zero σ ▸ tree_ok more low (ok := fun b : Batch I.Mode => admits b.mode (b.members.map Prod.fst)) (fun v b m σ _ e => fits.2 _ _ _ _ e (run.fits v b m)) _ run.batchCount v _ _ _ _ (run.bounded x r)
    ⟨lift_batches (fun _ => (u ..).1) _, lift_bounded (fun _ => (u ..).2) _ _ (few ..)⟩
  have := fits.1
  simp only [root]; revert k this; cases w.first
  exacts [fun k _ => k _, fun k u => ⟨⟨u _ rfl, fun _ => (k _).1⟩, fun _ => (k _).2⟩]
end Wrap
end
variable {Report : Type}
local notation "Seal" => HasUse [6, 23, 24, 26]
abbrev Seen : Type := List Bytes × (Bool → Side)
def Program.also {I : Interface} {X Y Z : Type} (P : Program I Y Z) (more : P.State → RA X) : Program (I.also X) Y Z := { P with start := P.start.bind fun a => (more a.2.2).bind fun x => .done (a.1, (a.2.1, x), a.2.2) }
def fileIn (f : (Ride.Linked Unit Unit).BatchFile) : ProofFiles := (f.bind (·.getLeft?)).elim CodeToy.Argument.noFiles (·.1)
/-- The turns below: a batch first, and none refused. -/
def under (t : List Served) : List Served := .batch :: t.filter (· ≠ .refused)
def placeOf (t : List Served) (j : ℕ) : ℕ := (under (t.take j)).length
theorem under_at {t : List Served} {j} (m : t[j]? = some .batch) : placeOf t j < (under t).length ∧ batchAt (under t) (placeOf t j) = some ((t.take j).count .batch + 1) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 m
  have : under t = under (t.take j) ++ .batch :: (t.drop (j + 1)).filter (· ≠ .refused) := by
    conv_lhs => rw [← List.take_append_drop j t, List.drop_eq_getElem_cons lt, e]
    simp [under]
  rw [this, placeOf, batchAt]
  simp [under, List.count_filter]
theorem under_allows {α β : Type} {budget : LinkBudget} {t} {m : Option α} (f : α → β) (yes : budget.Allows t m) : (widerBudget budget 1).Allows (under t) (m.map f) ∧ (under t).count .link = t.count .link := by
  have links : (under t).count .link = t.count .link := by simp [under, List.count_filter]
  refine ⟨?_, links⟩
  cases m; · exact links.trans_lt yes
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right yes 1)
  clear yes links
  induction t using List.reverseRecOn with
  | nil => simp [under]
  | append_singleton t s ih => cases s <;> simp [under] at ih ⊢ <;> omega
theorem avoids_unasked {α : Type} {h ok} : ∀ {a : RA α}, Avoids h ok a → Avoids h (¬ Seal ·) a → Avoids h ok (a.withValues unasked)
  | .done _, _, _ => trivial
  | .sample _ _, u, v => fun i => avoids_unasked (u i) (v i)
  | .query x _, u, v => by rw [RandomizedOracleAlgorithm.withValues, unasked, if_neg v.1]; exact ⟨u.1, avoids_unasked u.2 v.2⟩
theorem run_unasked {α : Type} {h} {a : RA α} (u : Avoids h (¬ Seal ·) a) : (a.withValues unasked).run h = a.run h := (run_withValues ..).trans (u.values fun _ n => if_neg n)
theorem step_map {α β : Type} (h) (d : DA α) (f : α → β) : (d.asExperimentStep.bind fun a => .done (f a)).run h = PMF.pure (f (d.evaluate h)) := by rw [Ride.run_map, run_step, PMF.pure_map]
namespace Node
variable (A : Node Report) (lists : Bool → List (List ℕ)) (x : A.Secrets)
def cuts (r : A.T.Randomness) : DA Seen := do let s ← A.sides x r; pure (s.1, fun c => (s.2 c).cut (lists c))
def display (r t y retry) := (family A.honest Unit (.inr ())).writeBatch ((A.wide lists).committers (.inr ()) x r) ((A.wide lists).strategy (.inr ()) x r t []) [y] retry
abbrev opened := (A.service x).also fun σ => (A.cuts lists x σ.2.2.1).asExperimentStep
abbrev feigned := A.program.also fun σ => (A.cuts lists A.honest.blank σ.2.2.1.2).asExperimentStep
def trim : Wrap (A.showing lists).face (Option A.T.Mode) (List ProofFiles × Seen) where
  State := List Served
  first := some (some (.inr ()))
  start c p f := (A.read lists c (fileIn f.join)).asExperimentStep.bind fun s => .done ((p, s), [])
  fresh _ := []
  top _ _ := none
  pass t m := if A.budget.Allows t m then .inl (m.map .inl) else .inr (none, none)
  next t m := t ++ [if A.budget.Allows t m then if m.isSome then .batch else .link else .refused]
  place t j := if t[j]? = some .batch then some (placeOf t j) else none
variable {A lists x} {h : Hash} {bounds sizes opens asks} (good : A.Good bounds sizes opens asks) (inner : ∀ c, ∀ place ∈ (lists c).flatten, place < (A.shape c).leaves)
theorem unsealed : Lets' h (¬ Seal ·) ∧ ∀ y, A.Begins y → ¬ Seal y :=
  have k y := lets_off (A := A) (h := h) (Z := [y])
  ⟨⟨fun b e s => (k _).1.even b e ⟨.head _, s⟩, fun u m x s => (k _).1.use u m x ⟨.head _, s⟩, fun y l m d s => (k _).1.inner y l m d ⟨.head _, s⟩, fun y u m d s => (k _).1.cell y u m d ⟨.head _, s⟩⟩, fun y b s => (k y).2 y b ⟨.head _, s⟩⟩
theorem part_eq (s : (A.service x).State) (j y) : (A.service x).part s j y = .done (look s.1 s.2.2.2 j, s) := by
  obtain ⟨t, c, r, a⟩ := s
  simp only [service, LinkingService.within, look]; cases batchAt t j <;> rfl
include good
theorem start_blank : A.program.start.run h = ((A.service A.honest.blank).start.run h).map fun y => (y.1, y.2.1, fun _ => none, [], (none, y.2.2.2.2.1), []) := by
  have : Avoids h (¬ Seal ·) (A.honest.sample.bind fun r => (A.honest.release A.honest.first A.honest.blank r).asExperimentStep.bind fun y => .done (y.1, y.2, r)) :=
    (Avoids.quiet good.form.draws.1).bind fun r _ => (Avoids.step (d := A.honest.release _ _ r) ((Node.before good (unsealed (A := A)).1 (unsealed (h := h)).2 _ _ r).1.1.bind (only_pure _))).map _
  erw [Ride.run_map, Ride.run_map, run_unasked this, Ride.run_map, Ride.run_map, PMF.map_comp, PMF.map_comp, PMF.map_comp, Ride.run_bind, Ride.run_bind]
  refine (PMF.map_bind ..).trans ((congrArg _ (funext fun r => ?_)).trans (PMF.map_bind ..).symm)
  erw [Ride.run_map, Ride.run_map, PMF.map_comp, PMF.map_comp]; rfl
theorem start_feigned : (A.feigned lists).start.run h = ((A.service A.honest.blank).start.run h).map fun y => (y.1, (y.2.1, (A.cuts lists A.honest.blank y.2.2.2.2.1).evaluate h), fun _ => none, [], (none, y.2.2.2.2.1), []) :=
  (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (start_blank good)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => step_map ..))))
theorem avoids_turn {ok} (lets : Lets' h ok) (first : ∀ y, A.Begins y → ok y) (σ m requests told) : Avoids h ok (A.turn σ m requests told) := by
  obtain ⟨t, ⟨c, r⟩, drafts⟩ := σ
  unfold turn
  split; swap; · trivial
  split; swap
  · refine ((avoids_unasked ?_ ?_).map _).map _ <;> refine (Avoids.quiet good.draw).bind fun f _ => (Avoids.step ?_).map _
    exacts [(Node.after good lets first ..).1, (Node.after good (unsealed (A := A)).1 (unsealed (h := h)).2 ..).1]
  obtain _ | ⟨j, f⟩ := c <;> refine (avoids_unasked ?_ ?_).map _ <;> refine (Avoids.quiet (good.form.draws.2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step ?_).map _
  exacts [(Node.before good lets first ..).2 _ _ _ _, (Node.before good (unsealed (A := A)).1 (unsealed (h := h)).2 ..).2 _ _ _ _, (Node.after good lets first ..).2 _ _ _ _, (Node.after good (unsealed (A := A)).1 (unsealed (h := h)).2 ..).2 _ _ _ _]
include inner
theorem read_opens (valid : A.honest.Valid x ∨ x = A.honest.blank) {r} (drawn : r ∈ (lawOf A.honest.sample).support) (t y retry client) :
    (A.read lists ((A.honest.release A.honest.first x r).evaluate h).1 { ((A.display lists x r t y retry).evaluate h).1 with client }).evaluate h = (A.cuts lists x r).evaluate h := by
  obtain ⟨p, G, has, p', ne⟩ := good.plain A.honest.first
  let s := (drawString A.first.randomString).evaluate h; let c := A.honest.committers A.honest.first x r
  let a := (A.first.model.release s c.model).evaluate h; let b := (G.release s (c.safeguard G has)).evaluate h
  have both : (released A.honest x r).evaluate h = (a, b) := by simp only [released, Protocol.release, Iop.Proof.pelim_of_some has, evaluate_bind, evaluate_pure]; rfl
  have ta := release_tree h _ p.2.2.2 s c.model; have tb := release_tree h _ p'.2.2.2 s (c.safeguard G has)
  have fit := fun held m => And.intro (good.long x s (fun _ => ⟨default, default, default⟩) r drawn held m) ((good.form.offline x s (fun _ => ⟨default, default, default⟩) ⟨valid, by simp [Coins, s, drawString]⟩ r drawn).2 held m).2.2.2
  rw [held_two G has] at fit
  let f (z : Bool × List ℕ) := (bif z.1 then (G.copy.2.build ((c.safeguard G has).copy s 1)).evaluate h else (A.first.model.copy.2.build (c.model.copy s 1)).evaluate h).opening z.2
  have runs t : ((A.shows lists (a.data 1) (b.data 1)).run t (a.trees 1 ++ b.trees 1) []).evaluate h = (code ((a.data 1, b.data 1), (asked lists).map fun z => .root (f z)), (), true) := by
    rw [code_shown _ _ _ (fun z => (A.shape z.1, z.2)) fun z m => ?_]
    · simp only [shows, telling, Strategy.run, evaluate_bind, showing_run, List.flatMap_map, a, b, ta, tb, List.singleton_append, look_two has ne, Option.elim]
      simp [head, f]
    obtain ⟨k, l⟩ := z
    have lt q (w : q ∈ l) := inner k q (List.mem_flatten.2 ⟨l, (mem_asked _).1 m, w⟩)
    simp only [Node.shape, show A.first.safeguard = _ from has] at lt ⊢
    cases k <;> refine opening_length h _ _ _ fun q w => ?_
    exacts [have k := fit _ (.head _); ⟨k.1 q, (k.2.2.2 1 le_rfl k.2.1).2.2.2.2.2 q (lt q w)⟩, have k := fit _ (.tail _ (.head _)); ⟨k.1 q, (k.2.2.2 1 le_rfl k.2.1).2.2.2.2.2 q (lt q w)⟩]
  have file : ∃ top, List.length top = 66 ∧ ((A.display lists x r t y retry).evaluate h).1 =
      ⟨a.weightsFile, a.namesFile 1, top ++ code ((a.data 1, b.data 1), (asked lists).map fun z => .root (f z)), [], b.commitment, b.weightsFile, b.namesFile 1⟩ := by
    simp only [display, Protocol.writeBatch, wide, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, evaluate_bind, evaluate_pure, levels_one, Attempts.write]
    erw [both]
    simp only [runs, not_true, and_false, if_false, evaluate_pure]
    exact ⟨_, by simp [top, length_zeros], rfl⟩
  obtain ⟨top, long, file⟩ := file
  rw [file]
  simp only [read, cuts, sides, sideOf, Strategies.release, evaluate_bind, evaluate_pure, List.drop_left' long, decode_code, Option.getD_some, lookup_zip, mem_asked, both, show A.first.safeguard = _ from has, Option.elim]
  refine Prod.ext rfl (funext fun k => ?_)
  cases k <;> simp only [cond, Side.cut, a, b, ta, tb, (release_one h _ p.2.2.2 ..).1, (release_one h _ p'.2.2.2 ..).1] <;> congr 2 <;> funext l <;> split_ifs <;> rfl
attribute [local irreducible] DeterministicOracleAlgorithm.evaluate read cuts
omit inner in
theorem started {a} (u : a ∈ ((A.service x).start.run h).support) : ∃ r ∈ (lawOf A.honest.sample).support, a.1 = ((A.honest.release A.honest.first x r).evaluate h).1 ∧ a.2.2 = ([], none, r, []) := by
  obtain ⟨_, u₁, rfl⟩ := mem_map_run u; obtain ⟨_, u₂, rfl⟩ := mem_map_run u₁; obtain ⟨r, drawn, u₃⟩ := mem_bind u₂; obtain ⟨_, u₄, rfl⟩ := mem_map_run u₃
  rw [run_step] at u₄; obtain rfl := (PMF.mem_support_pure_iff ..).1 u₄
  exact ⟨r, always_of_quiet h good.form.draws.1 drawn, rfl, rfl⟩
omit good inner in
theorem shown {r z} (v : z ∈ ((((A.showing lists).service x).world.batch ([], none, r, []) ⟨some (.inr ()), []⟩).run h).support) :
    ∃ t y client e, fileIn z.1.2.1 = { ((A.display lists x r t y true).evaluate h).1 with client } ∧ z.2 = ([.batch], none, r, [e]) := by
  obtain ⟨_, v₀, rfl⟩ := mem_map_run v
  simp only [service, LinkingService.within] at v₀
  rw [if_pos (show (widerBudget A.budget 1).Allows [] (some _) from Nat.succ_pos _)] at v₀
  obtain ⟨_, v₁, rfl⟩ := mem_map_run v₀; obtain ⟨_, v₂, rfl⟩ := mem_map_run v₁; obtain ⟨t, -, v₃⟩ := mem_bind v₂; obtain ⟨_, v₄, rfl⟩ := mem_map_run v₃
  rw [run_step] at v₄; obtain rfl := (PMF.mem_support_pure_iff ..).1 v₄
  obtain ⟨y, client, e⟩ : ∃ y client, (((A.wide lists).prove (.inr ()) x r t [] fun _ => zeros).evaluate h 0).1 = { ((A.display lists x r t y true).evaluate h).1 with client } := by
    simp only [Strategies.prove, Protocol.prove, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, evaluate_bind, evaluate_pure]
    exact ⟨_, _, rfl⟩
  exact ⟨t, y, [], _, congrArg (fun f : ProofFiles => { f with client := [] }) e, rfl⟩
omit good inner in
theorem trim_start {β : Type} (c p f) (k : _ → β) : ((((A.trim lists).start c p (some f)).withValues fun _ => none).bind fun y => .done (k y)).run h = PMF.pure (k ((p, (A.read lists c (fileIn f)).evaluate h), [])) := by
  rw [values_none, Ride.run_map]; erw [Ride.run_map, run_step, PMF.pure_map, PMF.pure_map]; rfl
theorem into_trim (valid : A.honest.Valid x) (limits) : let c := plainly ((A.showing lists).service x)
    Below (A.opened lists x).world (((A.trim lists).on c).world ((A.trim lists).begin c ((A.showing lists).service x).start)) limits 0 := .of_along fun h => by
  refine ⟨fun _ _ _ s s' => ∃ e, s' = (s.1, under s.1, s.2.1, s.2.2.1, e :: s.2.2.2), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ s _ y ⟨e, rfl⟩; exact Lift.pure ⟨rfl, e, rfl⟩
  · rintro _ _ _ ⟨t, c, r, a⟩ _ ⟨m, members⟩ - ⟨e, rfl⟩
    simp only [World.at, Layer.world, Wrap.on, trim, plainly, Service.world, Service.also, service, LinkingService.within]
    by_cases yes : A.budget.Allows t m
    swap; · simp only [if_neg yes]; exact Lift.pure ⟨Prod.ext rfl (Prod.ext rfl (by rw [corrupted_eq ⟨m, members⟩ fun _ => ()]; simp)), e, by simp [under]; rfl⟩
    obtain ⟨u, v⟩ := under_allows (Sum.inl (β := Unit)) yes
    simp only [if_pos yes, Sum.elim_inl, if_pos u]
    obtain _ | m := m
    · simp only [v, Option.map, Honest.linkingService, Service.linking, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
      exact Lift.both fun f _ => Lift.pure ⟨rfl, e, by simp [under]; rfl⟩
    obtain _ | ⟨j, f⟩ := c <;> simp only [Option.map, Option.elim, Honest.linkingService, Honest.service, Service.linking, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind] <;>
      exact Lift.both fun f _ => Lift.pure ⟨rfl, e, by simp only [under, List.filter_append]; rfl⟩
  · rintro _ _ _ ⟨t, c, r, a⟩ _ j y ⟨e, rfl⟩
    simp only [World.at, Layer.world, Wrap.on, trim, plainly, Service.world, Service.also, part_eq]
    split <;> rename_i m <;> refine Lift.pure ⟨?_, e, rfl⟩
    exacts [by simp only [look, (under_at m).2]; simp [batchAt, m], by simp only [look, batchAt, if_neg m, Option.bind_none]]
  refine .of (Ride.run_bind ..) (Ride.run_bind h _ (A.service x).start) (Lift.both (μ := (A.service x).start.run h) fun z u => ?_)
  obtain ⟨c, p, s⟩ := z
  obtain ⟨r, drawn, rfl, rfl⟩ := started good u
  refine .of (step_map ..) (Ride.run_bind h _ (((A.showing lists).service x).world.batch ([], none, r, []) ⟨some (.inr ()), []⟩)) (Lift.skip fun z v => ?_)
  obtain ⟨⟨_, f, _⟩, s⟩ := z
  obtain ⟨t, y, client, e, file, rfl⟩ := shown v
  exact .of rfl (trim_start ..) (Lift.pure ⟨rfl, Prod.ext rfl ((congrArg (fun f => (A.read lists _ f).evaluate h) file).trans (read_opens good inner (.inl valid) drawn ..)).symm, _, rfl⟩)
omit good inner in
def wider (d : Draft (Σ m, (A.protocol m).Outcome)) : Draft (Σ m, ((A.showing lists).protocol m).Outcome) := { d with outcome := ⟨.inl d.outcome.1, d.outcome.2⟩ }
variable (few : ∀ c, (lists c).flatten.toFinset.card ≤ bounds.opens)
include few
theorem drafted {r z} (v : z ∈ ((((A.showing lists).program.layer ((A.showing lists).tells x)).batch ((fun _ => none, [], (none, r), []), []) ⟨some (.inr ()), []⟩).run h).support) :
    ∃ t y e l, fileIn z.1.2.1 = ((A.display lists A.honest.blank r t y false).evaluate h).1 ∧ z.2 = ((fun _ => none, [.batch], (none, r), [e]), [l]) := by
  obtain ⟨_, v₀, rfl⟩ := mem_map_run v; obtain ⟨_, v₁, rfl⟩ := mem_map_run v₀
  unfold turn at v₁; rw [if_pos (show (widerBudget A.budget 1).Allows [] (some _) from Nat.succ_pos _)] at v₁
  obtain ⟨d, v₂, rfl⟩ := mem_map_run v₁
  replace v₂ := (congrArg (fun μ : PMF _ => d ∈ μ.support) (run_withValues ..)).mp v₂
  obtain ⟨t, -, v₃⟩ := mem_bind v₂; obtain ⟨_, -, v₄⟩ := mem_bind v₃; obtain ⟨w, v₅, rfl⟩ := mem_map_run v₄
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (fun μ : PMF _ => w ∈ μ.support) (((Avoids.step ((Node.before (wideGood good inner few) (unsealed (A := A)).1 (unsealed (h := h)).2 _ (.inr ()) r).2 t _ _ _)).values
    fun _ n => if_neg n).trans (run_step ..))).mp v₅)
  exact ⟨t, _, _, _, rfl, rfl⟩
theorem trim_out (limits) : let P := (A.showing lists).program; let told := (A.showing lists).tells x
    Below (((A.trim lists).on (P.layer told)).world ((A.trim lists).begin _ (P.begin told))) ((A.feigned lists).world (A.tells x)) limits 0 := .of_along fun h => by
  refine ⟨fun _ _ _ s' s => ∃ e l, s' = (s.1.2.1, (s.1.1, under s.1.2.1, s.1.2.2.1, e :: s.1.2.2.2.map (Prod.map wider id)), l) ∧ s.2.length = s.1.2.1.length ∧ l.length = (under s.1.2.1).length ∧
    ∀ j, s.1.2.1[j]? = some .batch → l[placeOf s.1.2.1 j]? = s.2[j]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ _ s y ⟨e, l, rfl, k⟩
    simp only [World.at, Layer.world, run_ask]; exact Lift.pure ⟨rfl, e, l, rfl, k⟩
  · rintro _ _ _ _ ⟨⟨T, t, ⟨c, r⟩, a⟩, l₀⟩ ⟨m, members⟩ - ⟨e, l, rfl, p, q, k⟩
    have keep s z (z' : List _) (w : s = .refused ∧ z' = [] ∨ s ≠ .refused ∧ z' = [z]) : (l₀ ++ [z]).length = (t ++ [s]).length ∧ (l ++ z').length = (under (t ++ [s])).length ∧
        ∀ j, (t ++ [s])[j]? = some .batch → (l ++ z')[placeOf (t ++ [s]) j]? = (l₀ ++ [z])[j]? := by
      dsimp only at p q k
      refine ⟨by simp [p], by obtain ⟨rfl, rfl⟩ | ⟨w, rfl⟩ := w <;> simp [under, *], fun j m => ?_⟩
      by_cases lt : j < t.length
      · rw [List.getElem?_append_left lt] at m
        rw [placeOf, List.take_append_of_le_length lt.le, ← placeOf, List.getElem?_append_left (q ▸ (under_at m).1), List.getElem?_append_left (p ▸ lt), k j m]
      obtain rfl : j = t.length := by have := (List.getElem?_eq_some_iff.1 m).1; simp at this; omega
      obtain rfl : s = .batch := by simpa using m
      obtain ⟨⟨⟩, -⟩ | ⟨-, rfl⟩ := w
      rw [placeOf, List.take_left, ← q, ← p]; simp
    simp only [World.at, Layer.world, Wrap.on, trim, Program.layer, Program.also, program, turn]
    by_cases yes : A.budget.Allows t m
    swap; · simp only [if_neg yes]; exact Lift.pure ⟨Prod.ext rfl (Prod.ext rfl (List.ext_getElem (by simp) (by simp))), e, l, by simp [under, programAll]; rfl, List.append_nil l ▸ keep _ _ [] (.inl ⟨rfl, rfl⟩)⟩
    obtain ⟨u, v⟩ := under_allows (Sum.inl (β := Unit)) yes
    simp only [if_pos yes, Sum.elim_inl, if_pos u]
    obtain _ | m := m
    · simp only [v, Option.map, tells, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
      exact Lift.both fun f _ => Lift.pure ⟨rfl, e, _, by simp only [under, List.filter_append]; rfl, keep _ _ _ (.inr ⟨nofun, rfl⟩)⟩
    have draft : ((A.showing lists).core.draft (c, r) (.inl m)).run h = ((A.core.draft (c, r) m).run h).map wider := by
      cases c <;> erw [run_withValues, run_withValues, ← Ride.run_map] <;> simp only [bind, Ride.assoc] <;> rfl
    simp only [Option.map, tells, Prod.map, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    erw [draft, PMF.bind_map]
    exact Lift.both fun f _ => Lift.pure ⟨rfl, e, _, by simp only [under, List.filter_append, List.map_append]; rfl, keep _ _ _ (.inr ⟨nofun, rfl⟩)⟩
  · rintro _ _ _ _ ⟨⟨T, t, c, a⟩, l₀⟩ j y ⟨e, l, rfl, k⟩
    simp only [World.at, Layer.world, Wrap.on, trim, Program.layer, Program.also, program, bitCheck]
    by_cases m : t[j]? = some .batch
    swap; · simp only [batchAt, if_neg m]; cases l₀[j]? <;> exact Lift.pure ⟨rfl, e, l, rfl, k⟩
    simp only [if_pos m, Option.elim_some, k.2.2 j m, (under_at m).2, show batchAt t j = _ from if_pos m]
    obtain _ | _ | reports := l₀[j]?
    iterate 2 exact Lift.pure ⟨rfl, e, l, rfl, k⟩
    simp only [Option.elim_some, List.getElem?_cons_succ, List.getElem?_map]
    generalize a[(_ : ℕ)]? = o
    obtain _ | ⟨d, _ | files⟩ := o
    · exact Lift.pure ⟨rfl, e, l, rfl, k⟩
    swap; · exact Lift.pure ⟨rfl, e, l, rfl, k⟩
    simp only [Option.map, Prod.map, id, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    exact Lift.both fun f _ => Lift.pure ⟨rfl, e, l, by simp only [List.map_set]; rfl, k⟩
  refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (start_blank (wideGood good inner few))).trans (PMF.bind_map ..))))
    ((Ride.run_map ..).trans ((congrArg (PMF.map _) (start_feigned good)).trans (PMF.map_comp ..))) (Lift.both (μ := (A.service A.honest.blank).start.run h) fun z u => ?_)
  obtain ⟨c, p, s⟩ := z
  obtain ⟨r, drawn, rfl, rfl⟩ := started good u
  refine .of (Ride.run_bind h _ (((A.showing lists).program.layer ((A.showing lists).tells x)).batch ((fun _ => none, [], (none, r), []), []) ⟨some (.inr ()), []⟩)) rfl (Lift.drop fun z v => ?_)
  obtain ⟨⟨_, f, _⟩, s⟩ := z
  obtain ⟨t, y, e, l, file, rfl⟩ := drafted good inner few v
  exact .of (trim_start ..) rfl (Lift.pure ⟨rfl, Prod.ext rfl ((congrArg (fun f => (A.read lists _ f).evaluate h) file).trans (read_opens good inner (.inr rfl) drawn ..)), _, _, rfl, rfl, rfl, nofun⟩)
theorem opened_near (valid : A.honest.Valid x) (b q p) : (A.opened lists x).world.Near ((A.feigned lists).world (A.tells x)) ⟨A.takes, b, q, p⟩
    (hidingErrorWithLinks bounds (more sizes 0) 1 (widerBudget A.budget 1) (b + 1) (q + (asks + 4)) + (4 * sizes.slots * (b + 1) * (q + (asks + 4)) : ℕ) * (1 / 2 ^ 256)) := by
  have := (((into_trim good inner valid _).trans (Wrap.near (w := A.trim lists) (seen := fun t _ => (under t).length) (admits' := A.takes) (fun t m _ => ?_) (fun t _ j _ i e => ?_) (Node.near (wideGood good inner few) valid (b + 1) (q + (asks + 4)) p)
    (fun _ _ _ => qb_done (FewAlg.queryBound (Q := Any) ?_) _) (fun _ => rfl) ⟨by rintro _ ⟨⟩; rfl, fun t m _ r e k => ?_⟩)).trans (trim_out good inner few _)).near
  · rwa [zero_add, add_zero] at this
  · simp only [trim]; split_ifs <;> simp [under]
  · obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact (under_at m).1
  · have := good.turn.1; unfold read
    exact step (m := DA) (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
  · simp only [trim] at e; split at e <;> cases e; cases m <;> exact k
omit inner few in
def meetOpened {rate} (le : 4 * sizes.slots ≤ rate) (b) : Meet (A.opened lists x) (A.feigned lists) (2 * asks) rate (4 * sizes.slots * b) b :=
  let k := meet good x le b
  have cut y r : (A.cuts lists y r).asExperimentStep.QueryBound asks := by unfold cuts; exact FewAlg.queryBound (Q := Any) (step (m := DA) (good.turn.2 ..).1.2 (fun _ _ => done trivial) le_rfl)
  { k with
    real := ⟨two_mul asks ▸ ManyProofsKit.qb_bind k.real.1 fun _ => qb_done (cut ..) _, fun σ => (k.real.2 σ).imp_left fun u _ _ => qb_mono _ (u _ _) (two_mul asks ▸ Nat.le_add_right asks asks)⟩
    made := ⟨two_mul asks ▸ ManyProofsKit.qb_bind k.made.1 fun _ => qb_done (cut ..) _, fun σ => (k.made.2 σ).imp_left fun u _ _ _ => qb_mono _ (u _ _ _) (two_mul asks ▸ Nat.le_add_right asks asks)⟩
    start h y m := by obtain ⟨a, u, v⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run v; exact k.start h a u }
end Node
variable {n : ℕ} {X : Type} (node : Fin n → Node Report) (lists : Fin n → Bool → List (List ℕ)) (more : (Fin n → Seen) → RA (X × List (BitString × Digest)))
def laying {I : Interface} {P : Type} (start : I.Published → RA (P × List (BitString × Digest))) : Wrap I I.Mode P := ⟨_, none, fun _ p _ => start p, id, fun σ y => σ.lookup y, fun _ => .inl, fun σ _ => σ, fun _ => some⟩
/-- The starts of the services, of whose first copies a program sees openings at given lists. It makes more files, and answers that are laid over the hash function for the adversary alone. Then any steps. -/
def above (x : ∀ i, (node i).Secrets) (c : Layer (nodes node)) (φ : (together node x).State → c.State) : World RA ((nodes node).also X) :=
  ((laying fun p => (more default).bind fun y => .done ((p, y.1), y.2)).on c).world <| (together node x).start.bind fun a => (each fun i => ((node i).sides (x i) (a.2.2.1 i).2.2.1).asExperimentStep).bind fun sides =>
    (more fun i => ((sides i).1, fun c => ((sides i).2 c).cut (lists i c))).bind fun y => .done (a.1, (a.2.1, y.1), y.2, φ a.2.2)
/-- The compiler's simulators, side by side. -/
def programs := Program.all (I := Ride.Linked Unit Report) fun i => (node i).program
abbrev feigning (x : ∀ i, (node i).Secrets) : Layer (nodes node) := (programs node).layer (leakOfAll fun i => (node i).tells (x i))
def feign (x) {y} (σ : (together node y).State) : (feigning node x).State := ((fun i => (fun _ => none, [], (none, (σ.1 i).2.2.1), []), []), [])
/-- For each service the compiler's error at one more batch and the queries of all others, and a seal's salt that meets an input known or laid before; c bounds the queries of the program. -/
def aboveError (bounds : Fin n → HidingBounds) (sizes : Fin n → ProverSizes) (asks c b q : ℕ) : ℝ≥0∞ := let Q := q + c + (n + b) * (2 * asks) + (asks + 4)
  ∑ i, (hidingErrorWithLinks (bounds i) (Node.more (sizes i) 0) 1 (widerBudget (node i).budget 1) (b + 1) Q + (4 * (sizes i).slots * (b + 1) * Q : ℕ) * (1 / 2 ^ 256) +
    b * ((4 * (Finset.univ.sup fun j => (sizes j).slots) * (4 * (sizes i).slots * b) : ℕ) * (1 / 2 ^ 256)))
variable {node lists more} {x : ∀ i, (node i).Secrets} {bounds : Fin n → HidingBounds} {sizes : Fin n → ProverSizes} {opens : Fin n → ℕ} {asks : ℕ} (good : ∀ i, (node i).Good (bounds i) (sizes i) (opens i) asks)
theorem each_sure {α : Fin n → Type} (h) (d : ∀ i, DA (α i)) : (each fun i => (d i).asExperimentStep).run h = PMF.pure fun i => (d i).evaluate h :=
  (PMF.bind_pure _).symm.trans ((bind_on fun a m => congrArg PMF.pure (funext fun i => (PMF.mem_support_pure_iff ..).1 (run_step h (d i) ▸ mem_each m i))).trans (PMF.bind_const ..))
include good
/-- **Under the program, the services are near their simulators.** -/
theorem above_near (valid : ∀ i, (node i).honest.Valid (x i)) (inner : ∀ i c, ∀ place ∈ (lists i c).flatten, place < ((node i).shape c).leaves) (few : ∀ i c, (lists i c).flatten.toFinset.card ≤ (bounds i).opens)
    {c} (cost : ∀ s, (more s).QueryBound c) (b q p : ℕ) : Below (above node lists more x (plainly (together node x)) id) (above node lists more (fun i => (node i).honest.blank) (feigning node x) (feign node x))
      (Limits.all (fun i => (node i).takes) b q p) (aboveError node bounds sizes asks c b q) := by
  let I := (Ride.Linked Unit Report).also Seen
  have all := all_hides (I := I) (q := q + c) (fun i => (node i).tells (x i)) (fun i => Node.meetOpened (lists := lists i) (x := x i) (good i) (Nat.mul_le_mul_left 4 (Finset.le_sup (f := fun j => (sizes j).slots) (Finset.mem_univ i))) b)
    fun i => Node.opened_near (good i) (inner i) (few i) (valid i) b _ p
  let w : Wrap (I.all fun i => Option (node i).T.Mode) _ ((nodes node).Published × X) := laying fun p => (more fun i => (p i).2.2).bind fun y => .done ((fun i => ((p i).1, (p i).2.1), y.1), y.2)
  have := Wrap.near (w := w) (c := plainly (Service.all (I := I) fun i => (node i).opened (lists i) (x i))) (seen := fun _ s => s) (fun _ _ _ => rfl) (fun _ _ _ lt _ e => Option.some.inj e ▸ lt)
    (fun run => (Program.lazy _ _ run).symm ▸ all run) (fun _ _ _ => qb_done (cost _) _) (fun _ => rfl) ⟨nofun, fun _ _ _ _ e k => Sum.inl.inj e ▸ k⟩
  have cut i y h r : ((node i).cuts (lists i) y r).evaluate h = ((((node i).sides y r).evaluate h).1, fun c => ((((node i).sides y r).evaluate h).2 c).cut (lists i c)) := by simp only [Node.cuts, evaluate_bind, evaluate_pure]
  refine Eq.mp (congrArg _ ((zero_add _).trans (add_zero _))) (((same_start _ (fun h => ?_) _).trans this).trans (same_start _ (fun h => ?_) _))
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans (Eq.symm ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans
      ((congrArg (PMF.bind · _) (each_map (h := h) (f := fun i => ((node i).service (x i)).start) _ fun i => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..)))).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun a => ?_)))))))
    refine Eq.trans ?_ ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans (PMF.pure_bind ..))).symm
    simp only [← cut]
    exact congrArg (RandomizedOracleAlgorithm.run h) ((congrArg (RandomizedOracleAlgorithm.bind · _) (values_none _)).trans (Ride.assoc ..))
  refine Eq.symm (((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans (Eq.symm ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans ((Ride.run_bind ..).trans
    ((congrArg (PMF.bind · _) (each_map (h := h) (f := fun i => ((node i).service (node i).honest.blank).start) _ fun i => Node.start_feigned (good i))).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun a => ?_))))))))
  refine Eq.trans ?_ ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans (PMF.pure_bind ..))).symm
  simp only [← cut]
  exact congrArg (RandomizedOracleAlgorithm.run h) ((congrArg (RandomizedOracleAlgorithm.bind · _) ((congrArg (RandomizedOracleAlgorithm.withValues · _) (funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl)).trans (values_none _))).trans (Ride.assoc ..))
end FlashProve.Compiler.Star
