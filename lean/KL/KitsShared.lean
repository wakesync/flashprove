-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsShared.lean: services that start after a common draw change one by one; a party that rewrites files. After KL/StarHop and KL/StarShow. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KitsAsks
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Prob Posting Extending Function
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} {Out : Type}
theorem steps_start (W : World RA I) (a sched) : ∀ (D : Adversary I) k v s, ({ W with start := a } : World RA I).steps sched D k v s = W.steps sched D k v s
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query _ next, _, _, _ | .sample _ next, _, _, _ | .askPart _ _ next, _, _, _ => congrArg _ (funext fun _ => steps_start W a sched (next _) ..)
  | .nextBatch next, k + 1, v, _ => by simp only [World.steps]; cases sched v; exacts [rfl, congrArg _ (funext fun _ => steps_start W a sched (next _) ..)]
theorem out_start (W : World RA I) (a) : ∀ (D : Posting.Tree I Out) k s, D.out ({ W with start := a } : World RA I) k s = D.out W k s
  | .stop _, _, _ | .nextBatch .., 0, _ => rfl
  | .query _ next, _, _ | .sample _ next, _, _ | .askPart _ _ next, _, _ | .nextBatch _ _ next, _ + 1, _ => congrArg _ (funext fun _ => out_start W a (next _) ..)
abbrev from' (s : Service I) (a : RA (Commitment × I.Published × s.State)) : Service I := { s with start := a }
abbrev from'' {A B} (s : Program I A B) (a : RA (Commitment × I.Published × s.State)) : Program I A B := { s with start := a }
section
variable {n : ℕ} {M : Fin n → Type} {N A B : Type} {draw : RA N} {s : ∀ i, Service ((I.also N).moded (M i))} {P : ∀ i, Program ((I.also N).moded (M i)) A B} (told : ∀ i, Batch (M i) → A × B)
def shows {σ : Type} (u : N → RA (Commitment × I.Published × σ)) (ν : N) : RA (Commitment × (I.also N).Published × σ) := (u ν).bind fun y => .done (y.1, (y.2.1, ν), y.2.2)
variable {u : ∀ i, N → RA (Commitment × I.Published × (s i).State)} {u' : ∀ i, N → RA (Commitment × I.Published × (P i).State)} {turn rate b q p : ℕ} {L : Fin n → ℕ}
  (meet : ∀ ν i, Meet (from' (s i) (shows (u i) ν)) (from'' (P i) (shows (u' i) ν)) turn rate (L i) b) {admits : ∀ i, M i → List ClientRequest → Prop} (quiet : draw.QueryBound 0)
include meet quiet
/-- **Side by side after a common draw**, if each start reads a part that can be drawn anew, and each service hides when it shows the draw. -/
theorem shared {set : Fin n → N → N → N} (law : ∀ j, ((lawOf draw).bind fun κ => (lawOf draw).map (set j · κ)) = lawOf draw) (own : ∀ j ν κ, u j (set j ν κ) = u j κ ∧ u' j (set j ν κ) = u' j κ) {ε : Fin n → ℝ≥0∞}
    (near : ∀ j, ((plainly (s j)).world (draw.bind (shows (u j)))).Near (Program.world (from'' (P j) (draw.bind (shows (u' j)))) (told j)) ⟨admits j, b, q + (n + b) * turn, p⟩ (ε j)) :
    Below (together draw s fun i => shows (u i)).world ((programs draw P fun i => shows (u' i)).world (leakOfAll told)) (Limits.all admits b q p) (∑ j, (ε j + b * ((rate * L j : ℕ) * (1 / 2 ^ 256)))) := fun run E => by
  let S ν i := from' (s i) (shows (u i) ν); let Q ν i := from'' (P i) (shows (u' i) ν)
  let V (W : N → World RA ((I.also N).all M)) := expect (lawOf draw) fun ν => VerifiableInference.Prob ((W ν).experiment run.scheduler run.adversary run.batchCount) E
  have up {W W' c} (k : ∀ ν, Below (W ν) (W' ν) (Limits.all admits b q p) c) : V W ≤ V W' + c := by
    simp only [V]; rw [← expect_const (lawOf draw) c, ← expect_add]; exact expect_mono _ fun ν => k ν run E
  have change (j : Fin n) : V (fun ν => around _ j (starts (S ν) (Q ν) told j)) ≤ V (fun ν => around _ j (starts (S ν) (Q ν) told (j + 1))) + ε j := by
    let root ν := rootOf (c := two s P told) (j := j) (sched := run.scheduler) (starts (S ν) (Q ν) told j) run.adversary run.batchCount
    have mean {d : Star.Layer ((I.also N).moded (M j))} {σ} (v : N → RA (Commitment × I.Published × σ)) (f : σ → d.State) (own : ∀ ν κ, v (set j ν κ) = v κ) (a : N → _) (a') :
        let lift' (x : RA (Commitment × (I.also N).Published × σ)) := x.bind fun y => RandomizedOracleAlgorithm.done (y.1, y.2.1, f y.2.2)
        expect (lawOf draw) (fun ν => VerifiableInference.Prob ((lift' (shows v ν)).bind fun y => (root ν y.1 y.2.1).out (d.world (a ν)) run.batchCount y.2.2) E) =
        VerifiableInference.Prob ((lift' (draw.bind (shows v))).bind fun y => (lift draw fun ν => root (set j ν y.2.1.2) y.1 (y.2.1.1, set j ν y.2.1.2)).out (d.world a') run.batchCount y.2.2) E := by
      refine (prob_quiet quiet _ E).symm.trans (MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) ?_)
      have e ν (D : Posting.Tree _ (ServiceView ((I.also N).all M))) k s : D.out (d.world (a ν)) k s = D.out (d.world a') k s := out_start (d.world a') (a ν) D k s
      simp only [e, lift_out, Twin2.withValues_of_quiet _ _ quiet, shows, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, run_quiet h (fun _ _ => false) _ quiet]
      refine (congrArg (PMF.bind · _) (law j).symm).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun κ => (PMF.bind_map ..).trans ?_)))
      simp only [comp_def, own]
      exact PMF.bind_comm ..
    have few ν i : (starts (S ν) (Q ν) told j i).QueryBound turn := by
      unfold starts; split
      exacts [qb_done (qb_done (meet ν i).made.1 _) _, qb_done (meet ν i).real.1 _]
    have one := mean (d := plainly (s j)) (u j) id (own j · · |>.1) (shows (u j)) (draw.bind (shows (u j)))
    have two' := mean (d := (P j).layer (told j)) (u' j) (·, []) (own j · · |>.2) (fun ν => (Q ν j).begin (told j)) (Program.begin (from'' (P j) (draw.bind (shows (u' j)))) (told j))
    have unit {α : Type} (x : RA α) : (x.bind fun y => .done y) = x := HashCore.Hide.Twin2.roa_done x
    simp only [id, Prod.mk.eta] at one; erw [unit] at one
    refine le_of_eq_of_le ((congrArg (expect _) (funext fun ν => ?_)).trans one) (le_of_le_of_eq (tree_near (near j) (fun c y => lift draw fun ν => root (set j ν y.2) c (y.1, set j ν y.2)) run.few (fun id x => ?_) E)
      (congrArg (· + _) (two'.symm.trans (congrArg (expect _) (funext fun ν => ?_)))))
    · erw [unit]
      exact (congrFun (root_out (c := two s P told) (d := plainly (s j)) (φ := Sum.inl) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ _ (starts (S ν) (Q ν) told j) (fun _ _ => rfl) (if_neg (lt_irrefl _)) (fun _ _ _ => rfl) ..) E).symm
    · have k ν v σ c' p' := build_ok (j := j) (two_asks told (meet ν)) run.fits _ run.batchCount v σ [] _ _ _ (run.bounded c' p')
      refine ⟨lift_batches (fun ν => lift_batches (fun _ => (k ν ..).1) _) _, (lift_bounded (fun ν => lift_bounded (fun _ => (k ν ..).2) _ _ (qb_each (few _))) _ _ quiet).mono ?_ le_rfl⟩
      have : run.batchCount * turn ≤ b * turn := Nat.mul_le_mul_right _ run.few
      show q + _ + _ ≤ q + _; rw [Nat.add_mul]; omega
    exact congrFun (root_out (c := two s P told) (d := (P j).layer (told j)) (φ := Sum.inr) (g := starts (S ν) (Q ν) told j) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ ((Q ν j).begin (told j)) (starts (S ν) (Q ν) told (j + 1))
      (fun i ne => if_congr (by have := mt Fin.ext ne; omega) rfl rfl) (if_pos (Nat.lt_succ_self _)) (fun h y m => let ⟨z, v, e⟩ := mem_map_run m; e ▸ ((meet ν j).start h z v).1) ..) E
  let e (k : ℕ) : ℝ≥0∞ := if lt : k < n then ε ⟨k, lt⟩ + b * ((rate * L ⟨k, lt⟩ : ℕ) * (1 / 2 ^ 256)) else 0
  have hops : ∀ k ≤ n, V (fun ν => (Service.all (S ν)).world) ≤ V (fun ν => joint _ (starts (S ν) (Q ν) told k)) + ∑ i ∈ Finset.range k, e i := fun k => by
    induction k with
    | zero => exact fun _ => up fun ν => atFirst told
    | succ k ih =>
      intro lt
      refine (ih (Nat.le_of_lt lt)).trans ((add_le_add ((up fun ν => into told ⟨k, lt⟩).trans ((add_zero _).trans_le ((change ⟨k, lt⟩).trans (add_le_add (up fun ν => outOf told (meet ν) ⟨k, lt⟩) le_rfl)))) le_rfl).trans_eq ?_)
      rw [Finset.sum_range_succ_comm, show e k = _ from dif_pos lt]; ring
  have all {W : N → World RA ((I.also N).all M)} (W₀ : World RA ((I.also N).all M)) (a : N → _) (same : ∀ ν, W ν = { W₀ with start := a ν }) (first : W₀.start = draw.bind a) :
      VerifiableInference.Prob (W₀.experiment run.scheduler run.adversary run.batchCount) E = V W := by
    obtain rfl := funext same
    refine Eq.trans (congrArg (VerifiableInference.Prob · E) ?_) (prob_quiet quiet _ E)
    simp only [World.experiment, first, steps_start]; exact Ride.assoc ..
  rw [all (W := fun ν => (Service.all (S ν)).world) _ _ (fun _ => rfl) rfl, all (W := fun ν => (Program.all (Q ν)).world (leakOfAll told)) _ _ (fun _ => rfl) (Ride.assoc ..)]
  refine (hops n le_rfl).trans (add_le_add ((up fun ν => atLast told).trans_eq (add_zero _)) ?_)
  rw [Finset.sum_range]; exact (Finset.sum_congr rfl fun i _ => dif_pos i.2).le
end
/-- A party between the adversary and a world: it lays answers and rewrites files. -/
structure Cover (I : Interface) (P : Type) where
  State : Type
  start : I.Published → RA (P × State)
  top : State → VerifiableInference.Table
  next : State → I.Mode → State
  file : State → I.Mode → I.BatchFile → I.BatchFile
  part : State → ℕ → I.Part → I.Part
namespace Cover
variable {P : Type} (w : Cover I P) (c : Star.Layer I)
abbrev face (_ : Cover I P) : Interface := { I with Published := P }
def upon : Star.Layer w.face where
  State := w.State × c.State
  laid σ y := (w.top σ.1 y).or (c.laid σ.2 y)
  batch σ b := (c.batch σ.2 b).bind fun y => .done ((y.1.1, w.file σ.1 b.mode y.1.2.1, y.1.2.2), w.next σ.1 b.mode, y.2)
  part σ j a := (c.part σ.2 j a).bind fun y => .done (y.1.map (w.part σ.1 j), σ.1, y.2)
def begin (a : RA (Commitment × I.Published × c.State)) : RA (Commitment × P × (w.upon c).State) := a.bind fun s => ((w.start s.2.1).withValues (c.laid s.2.2)).bind fun y => .done (s.1, y.1, y.2, s.2.2)
variable (sched : ServiceView w.face → Option (Batch I.Mode))
def tree : Adversary w.face → ℕ → ServiceView w.face → w.State → Posting.Tree I (ServiceView w.face)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, k, v, σ => lift (ask (w.top σ x) x ()) fun d => tree (next d.1) k { v with queryLog := v.queryLog ++ [(x, d.1)] } σ
  | .sample b next, k, v, σ => .sample b fun d => tree (next d) k { v with randomSamples := v.randomSamples ++ [d.val] } σ
  | .nextBatch next, k + 1, v, σ => (sched v).elim (.stop v) fun b => .nextBatch v b fun y => let z := (y.1, w.file σ b.mode y.2.1, y.2.2); tree (next z) k { v with batches := v.batches ++ [z] } (w.next σ b.mode)
  | .askPart t a next, k, v, σ => .askPart t a fun p => let p := p.map (w.part σ t); tree (next p) k { v with parts := v.parts ++ [(t, a, p)] } σ
theorem tree_out (a b) : ∀ (D : Adversary w.face) k v σ s, (w.tree sched D k v σ).out (c.world a) k s = ((w.upon c).world b).steps sched D k v (σ, s)
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => by simp only [tree]; rfl
  | .sample n next, k, _, _, _ => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => tree_out a b (next i) k ..)
  | .query x next, k, v, σ, s => by
    rw [tree, lift_out]
    simp only [fun z v => tree_out a b (next z) k v σ s]
    show _ = (ask ((w.top σ x).or (c.laid s x)) x _).bind _
    cases w.top σ x; swap; · rfl
    simp only [ask, Option.elim, RandomizedOracleAlgorithm.withValues, Option.none_or]
    cases c.laid s x <;> rfl
  | .nextBatch next, k + 1, v, σ, s => by
    rw [tree, World.steps]
    obtain _ | x := sched v; · rfl
    exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out a b (next _) k ..).symm)))
  | .askPart t x next, k, v, σ, s => by
    rw [tree, World.steps]
    exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out a b (next _) k ..).symm)))
variable {w c sched}
theorem tree_ok {ok : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, ok b) : ∀ (D : Adversary w.face) k v σ q p s, D.Bounded q p s → (w.tree sched D k v σ).Batches ok ∧ (w.tree sched D k v σ).erase.Bounded q p s
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => by simp only [tree]; exact ⟨trivial, trivial⟩
  | .sample _ next, k, _, _, _, _, _, b => have ih d v σ := tree_ok fits (next d) k v σ _ _ _ (b d); ⟨fun d => (ih ..).1, fun d => (ih ..).2⟩
  | .query x next, k, _, σ, q, _, _, b => have ih d v σ := tree_ok fits (next d) k v σ _ _ _ (b.2 d)
    ⟨lift_batches (fun _ => (ih ..).1) _, (lift_bounded (fun _ => (ih ..).2) _ 1 (by cases w.top σ x; exacts [fun _ => trivial, trivial])).mono (by have := b.1; omega) le_rfl⟩
  | .nextBatch next, k + 1, v, σ, _, _, s, b => by
    rw [tree]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    have ih d v σ := tree_ok fits (next d) k v σ _ _ _ (b d)
    exact ⟨⟨fits v _ e, fun _ => (ih ..).1⟩, fun _ => (ih ..).2⟩
  | .askPart t a next, k, v, σ, _, _, s, b => have ih d v := tree_ok fits (next d) k v σ _ _ _ (b.2.2 d); ⟨fun _ => (ih ..).1, b.1, b.2.1, fun _ => (ih ..).2⟩
/-- **Near worlds stay near.** -/
theorem near {c' : Star.Layer I} {a a' b q p cost ε admits} (near : (c.world a).Near (c'.world a') ⟨admits, b, q + cost, p⟩ ε) (few : ∀ y, (w.start y).QueryBound cost) :
    Below ((w.upon c).world (w.begin c a)) ((w.upon c').world (w.begin c' a')) ⟨admits, b, q, p⟩ ε := fun run E => by
  let root x y := lift (w.start y) fun r => w.tree run.scheduler (run.adversary x r.1) run.batchCount { commitment := x, published := r.1 } r.2
  have out (c : Star.Layer I) a : (a.bind fun s => (root s.1 s.2.1).out (c.world a) run.batchCount s.2.2) = ((w.upon c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount :=
    Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun s => (Ride.assoc ..).trans ((lift_out ..).trans (congrArg _ (funext fun r => w.tree_out c _ a (w.begin c a) ..))).symm)))
  rw [← out, ← out]
  refine tree_near near root run.few (fun x y => ?_) E
  have u r v σ := tree_ok (w := w) (ok := fun b : Batch I.Mode => admits b.mode (b.members.map Prod.fst)) run.fits _ run.batchCount v σ _ _ _ (run.bounded x r)
  exact ⟨lift_batches (fun _ => (u ..).1) _, lift_bounded (fun _ => (u ..).2) _ _ (few _)⟩
end Cover
/-- More is published. -/
theorem near_also {N : Type} {c c' : Star.Layer I} {a a' limits ε} (near : (c.world a).Near (c'.world a') limits ε) {more : I.Published → RA N} (quiet : ∀ y, (more y).QueryBound 0) :
    let W (c : Star.Layer I) (a : RA (Commitment × I.Published × c.State)) := Layer.world (I := I.also N) ⟨c.State, c.laid, c.batch, c.part⟩ (a.bind fun y => (more y.2.1).bind fun ν => .done (y.1, (y.2.1, ν), y.2.2))
    Below (W c a) (W c' a') limits ε := fun run E => by
  let w : Cover I (I.Published × N) := ⟨Unit, fun y => (more y).bind fun ν => .done ((y, ν), ()), fun _ _ => none, fun _ _ => (), fun _ _ => id, fun _ _ => id⟩
  have steps (c : Star.Layer I) u v : ∀ (D : Adversary (I.also N)) k view s, ((w.upon c).world u).steps run.scheduler D k view ((), s) = (Layer.world (I := I.also N) ⟨c.State, c.laid, c.batch, c.part⟩ v).steps run.scheduler D k view s := fun D => by
    induction D with
    | «stop» => exact fun _ _ _ => rfl
    | sample _ _ ih => exact fun _ _ _ => congrArg _ (funext fun _ => ih ..)
    | query x _ ih =>
      intro _ _ s
      show (ask (c.laid s x) x _).bind _ = (ask (c.laid s x) x _).bind _
      cases c.laid s x; exacts [congrArg (RandomizedOracleAlgorithm.query x) (funext fun _ => ih ..), ih ..]
    | askPart _ _ _ ih => exact fun _ _ _ => (Ride.assoc ..).trans (congrArg _ (funext fun ⟨y, _⟩ => by cases y <;> exact ih ..))
    | nextBatch _ ih =>
      rintro (_ | _) view _; · rfl
      simp only [World.steps]; cases run.scheduler view; exacts [rfl, (Ride.assoc ..).trans (congrArg _ (funext fun _ => ih ..))]
  have := Cover.near (w := w) (cost := 0) near (fun y => qb_done (quiet y) _) run E
  have e (c : Star.Layer I) a v : ((w.upon c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount = (a.bind fun y => (more y.2.1).bind fun ν => .done (y.1, (y.2.1, ν), y.2.2)).bind fun y =>
      (Layer.world (I := I.also N) ⟨c.State, c.laid, c.batch, c.part⟩ v).steps run.scheduler (run.adversary y.1 y.2.1) run.batchCount { commitment := y.1, published := y.2.1 } y.2.2 := by
    refine (Ride.assoc ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (Ride.assoc ..).symm)
    rw [Twin2.withValues_of_quiet _ _ (qb_done (quiet _) _)]
    exact (Ride.assoc ..).trans ((Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (steps ..).symm)))))
  rw [e, e] at this; exact this
section
variable {n : ℕ} {M : Fin n → Type} {N X A B D D' : Type} (start : ((I.also N).all M).Published → RA ((I.all M).Published × Entries × X)) (g : X → Fin n → I.BatchFile → I.BatchFile) (g' : X → Fin n → I.Part → I.Part)
/-- The files of each service are rewritten in its own way. -/
def rewriting : Cover ((I.also N).all M) (I.all M).Published := ⟨(Entries × X) × List (Fin n), fun y => (start y).bind fun z => .done (z.1, z.2, []), fun σ y => σ.1.1.lookup y,
  fun σ m => (σ.1, σ.2 ++ [m.1]), fun σ m => g σ.1.2 m.1, fun σ t y => σ.2[t]?.elim y (g' σ.1.2 · y)⟩
theorem keep₂ {γ δ : Fin n → Type} {R : ∀ i, γ i → δ i → Prop} {σ σ' i z z'} (old : ∀ j, R j (σ j) (σ' j)) (new : R i z z') (j) : R j (update σ i z j) (update σ' i z' j) := by
  by_cases e : j = i
  · subst e; rwa [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]; exact old j
variable {h : Hash} {x : X} {ok} (es : Entries) {d : RA D} {d' : RA D'}
theorem paired {s : ∀ i, Service (I.moded (M i))} {s' : ∀ i, Service ((I.also N).moded (M i))} {R : ∀ i, (s i).State → (s' i).State → Prop}
    (batch : ∀ i σ σ' m r, R i σ σ' → Lift (((s i).batch σ m r).run h) (((s' i).batch σ' m r).run h) (fun c y y' => y.1 = g x i y'.1 ∧ y.2.1 = y'.2.1 ∧ R i y.2.2 y'.2.2 ∧ c = 0) 0)
    (part : ∀ i σ σ' t a, R i σ σ' → Lift (((s i).part σ t a).run h) (((s' i).part σ' t a).run h) (fun c y y' => y.1 = y'.1.map (g' x i) ∧ R i y.2 y'.2 ∧ c = 0) 0) {a a' u u'} :
    Along (((topped (plainly (together d s a))).world u).at h) ((((rewriting start g g').upon (plainly (together d' s' a'))).world u').at h) ok
      fun _ _ c v v' => ∃ σ σ' who, v = (es, σ, who) ∧ v' = (((es, x), who), σ', who) ∧ (∀ i, R i (σ i) (σ' i)) ∧ c = 0 := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · rintro _ _ _ _ _ y ⟨σ, σ', who, rfl, rfl, r, rfl⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨rfl, _, _, _, rfl, rfl, r, rfl⟩
  · rintro _ _ _ _ _ y - ⟨σ, σ', who, rfl, rfl, r, rfl⟩
    simp only [World.at, Layer.world, topped, Cover.upon, plainly, together, Service.world, Service.all, bind, pure, Ride.run_map, PMF.map_comp]
    refine (batch _ _ _ _ _ (r _)).bind ?_
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨p, q, k, rfl⟩; cases q; cases p
    exact .pure ⟨rfl, _, _, _, rfl, rfl, keep₂ r k, rfl⟩
  rintro _ _ _ _ _ t y ⟨σ, σ', who, rfl, rfl, r, rfl⟩
  simp only [World.at, Layer.world, topped, Cover.upon, plainly, together, Service.all, rewriting]
  generalize who[t]? = o
  obtain _ | i := o; · exact .pure ⟨rfl, _, _, _, rfl, rfl, r, rfl⟩
  simp only [Option.elim, Ride.run_map, PMF.map_comp]
  refine (part _ _ _ _ _ (r _)).bind ?_
  rintro _ ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, k, rfl⟩
  exact .pure ⟨rfl, _, _, _, rfl, rfl, keep₂ r k, rfl⟩
theorem paired' {s : ∀ i, Program (I.moded (M i)) A B} {s' : ∀ i, Program ((I.also N).moded (M i)) A B} {R : ∀ i, (s i).State → (s' i).State → Prop} (told : ∀ i, Batch (M i) → A × B) (laid : ∀ i σ σ', R i σ σ' → (s i).laid σ = (s' i).laid σ')
    (batch : ∀ i σ σ' m l r, R i σ σ' → Lift (((s i).batch σ m r (told i ⟨m, l⟩).1).run h) (((s' i).batch σ' m r (told i ⟨m, l⟩).1).run h) (fun c y y' => y.1 = g x i y'.1 ∧ y.2.1 = y'.2.1 ∧ R i y.2.2 y'.2.2 ∧ c = 0) 0)
    (part : ∀ i σ σ' t a b, R i σ σ' → Lift (((s i).part σ t a b).run h) (((s' i).part σ' t a b).run h) (fun c y y' => y.1 = y'.1.map (g' x i) ∧ R i y.2 y'.2 ∧ c = 0) 0) {a a' u u'} :
    Along (((topped ((programs d s a).layer (leakOfAll told))).world u).at h) ((((rewriting start g g').upon ((programs d' s' a').layer (leakOfAll told))).world u').at h) ok
      fun _ _ c v v' => ∃ σ σ' who l, v = (es, (σ, who), l) ∧ v' = (((es, x), who), (σ', who), l) ∧ (∀ i, R i (σ i) (σ' i)) ∧ c = 0 := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · rintro _ _ _ _ _ y ⟨σ, σ', who, l, rfl, rfl, r, rfl⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨congrArg (fun v => (Option.or _ (firstOf v y)).getD _) (funext fun i => laid i _ _ (r i)), _, _, _, _, rfl, rfl, r, rfl⟩
  · rintro _ _ _ _ _ y - ⟨σ, σ', who, l, rfl, rfl, r, rfl⟩
    simp only [World.at, Layer.world, topped, Cover.upon, programs, Program.layer, Program.all, Ride.run_map, PMF.map_comp]
    refine (batch _ _ _ _ _ _ (r _)).bind ?_
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨p, q, k, rfl⟩; cases q; cases p
    exact .pure ⟨rfl, _, _, _, _, rfl, rfl, keep₂ r k, rfl⟩
  rintro _ _ _ _ _ t y ⟨σ, σ', who, l, rfl, rfl, r, rfl⟩
  simp only [World.at, Layer.world, topped, Cover.upon, programs, Program.layer, Program.all, rewriting]
  generalize who[t]? = o, l[t]? = o'
  obtain _ | b := o'; · exact .pure ⟨rfl, _, _, _, _, rfl, rfl, r, rfl⟩
  obtain _ | i := o; · exact .pure ⟨rfl, _, _, _, _, rfl, rfl, r, rfl⟩
  simp only [Option.elim, Ride.run_map, PMF.map_comp]
  refine (part _ _ _ _ _ _ (r _)).bind ?_
  rintro _ ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, k, rfl⟩
  exact .pure ⟨rfl, _, _, _, _, rfl, rfl, keep₂ r k, rfl⟩
end
end FlashProve.Compiler.Kits
