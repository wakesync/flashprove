-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.Adversaries
import Statements.Surface.Adversaries
import Proofs.Extra.LiftDrawn
import Proofs.Family.OneBack
import Proofs.Core.Alike
/-! Adaptive adversaries as trees, and sessions as plays. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
open Proofs.Family Proofs.Core.At Proofs.Extra.Lift MeasureTheory
section
variable {Keys K X Pf C V : Type} {index : DeterministicAlgorithm (Option Keys)} {Z : StatefulProver Keys K X Pf} {S : StatefulSimulator Keys K X Pf} {N : ℕ} {ζ : ℕ → ℕ → ℕ → ℝ≥0∞}
abbrev picked {t} (index : DeterministicAlgorithm (Option Keys)) (a : Keys → Bounded t C) (view : C → Keys → RandomizedAlgorithm V) : RandomizedAlgorithm (Option (Keys × C × V)) :=
  afterIndexer index a >>= fun y => y.elim (pure none) fun x => view x.2 x.1 >>= fun v => pure (some (x.1, x.2, v))
theorem simulated_eq {t k} (s : Z.Session t k) (keys) : s.simulated S keys = ideal S s keys := by
  unfold StatefulProver.Session.simulated ideal
  refine bind_congr fun x => congrArg (InstanceVerifier.steps _ · _ _ _ _ _ _) (funext₂ fun s q => ?_)
  cases S.programmed s q <;> rfl
theorem zk_eq : Z.IsZeroKnowledge index S N ζ ↔ ∀ t t' k (a : Keys → Bounded t (Z.Session t' (min k N))),
    statisticalDistance (Prob (picked index a (·.real))) (Prob (picked index a (ideal S))) ≤ ζ t t' k := by
  refine forall₄_congr fun n n' k a => iff_of_eq (congrArg₂ (fun a b => statisticalDistance (Prob a) (Prob b) ≤ _) ?_ ?_) <;>
    refine bind_congr fun | none => rfl | some (keys, session) => ?_
  · rfl
  · exact congrArg (· >>= _) (simulated_eq ..)
theorem event {α : Type} (p : PMF α) (E : Set α) : p.toOuterMeasure E = (p.map (· ∈ E)).toOuterMeasure {won | won} := by rw [PMF.toOuterMeasure_map_apply]; rfl
theorem plays (zk : Z.IsZeroKnowledge index S N ζ) {t t' k} (a : Keys → Bounded t C) {real sim : C → Keys → RandomizedAlgorithm V}
    (each : ∀ c keys, ∃ play : Play Z V t' (min k N), ∀ h, index.evaluate h = some keys →
      (real c keys).run h = (play.real keys h).map (·.1) ∧ (sim c keys).run h = (play.ideal S keys h).map (·.1)) :
    statisticalDistance (Prob (picked index a real)) (Prob (picked index a sim)) ≤ ζ t t' k := by
  choose play each using each
  refine iSup_le fun E => ?_
  let below (keys : Keys) : Bounded t (Z.Session t' (min k N)) := ⟨(a keys).1 >>= fun c =>
    pure ((play c keys).pad {v | some (keys, c, v) ∈ E}).session, bound_bind (n := 0) (a keys).2 fun _ => trivial⟩
  have z := (le_iSup _ {y | y.elim (none ∈ E) (Odd ·.2.2.randomDraws.length)}).trans (zk_eq.1 zk t t' k below)
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) z <;>
    refine lintegral_congr fun h => (event ..).trans (.trans (congrArg (PMF.toOuterMeasure · _) ?_) (event ..).symm) <;>
    rw [run_after, run_after] <;> rcases e : index.evaluate h with _ | keys <;>
    simp only [below, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.map_bind, Option.elim_none, Option.elim_some, PMF.pure_bind, PMF.pure_map, Set.mem_setOf_eq] <;>
    refine congrArg _ (funext fun c => ?_)
  · exact Eq.symm ((Play.real_pad ..).trans (by rw [(each c keys h e).1, PMF.bind_map]; rfl))
  · exact Eq.symm ((Play.ideal_pad ..).trans (by rw [(each c keys h e).2, PMF.bind_map]; rfl))
end

variable {K P X W Y O O' State : Type} {Ok : List X → X → W → Prop}
open Surface.AdaptiveAdversary
def toTree (Ok : List X → X → W → Prop) : Surface.AdaptiveAdversary (X × W) Y O → List X → Proofs.Extra.Lift.Tree X W Y (Option O)
  | .done o, _ => .stop (some o)
  | .query i n, l => .query i fun a => toTree Ok (n a) l
  | .sample b n, l => .sample b fun a => toTree Ok (n a) l
  | .send x n, l => if Ok l x.1 x.2 then .prove x.1 x.2 fun π => toTree Ok (n π) (l ++ [x.1]) else .stop none
def ofTree (φ : O → O') : Proofs.Extra.Lift.Tree X W Y O → Surface.AdaptiveAdversary (X × W) Y O'
  | .stop o => .done (φ o)
  | .query i n => .query i fun a => ofTree φ (n a)
  | .sample b n => .sample b fun a => ofTree φ (n a)
  | .prove x u n => .send (x, u) fun a => ofTree φ (n a)
theorem toTree_fine {A : Surface.AdaptiveAdversary (X × W) Y O} : ∀ {t k} l, A.Bound t k → (toTree Ok A l).Fine Ok t k l := by
  induction A with
  | done => exact fun _ _ => trivial
  | query _ _ ih => exact fun l b => ⟨b.1, fun a => ih a l (b.2 a)⟩
  | sample _ _ ih => exact fun l b a => ih a l (b a)
  | send x _ ih => intro t k l b; rw [toTree]; split; exacts [⟨b.1, ‹_›, fun a => ih a _ (b.2 a)⟩, trivial]
theorem ofTree_bound (φ : O → O') {T : Proofs.Extra.Lift.Tree X W Y O} : ∀ {t k l}, T.Fine Ok t k l → (ofTree φ T).Bound t k := by
  induction T with
  | stop => exact fun _ => trivial
  | query _ _ ih => exact fun b => ⟨b.1, fun a => ih a (b.2 a)⟩
  | sample _ _ ih => exact fun b a => ih a (b a)
  | prove _ _ _ ih => exact fun b => ⟨b.1, fun a => ih a (b.2.2 a)⟩
variable (h : Hash) (pr : State → BitString → Option Digest) (mk : State → X → W → RandomizedAlgorithm (Y × State))
theorem run_query (i) (n : Digest → Surface.AdaptiveAdversary (X × W) Y O) (l s) : ((query i n).interact Ok pr mk l s).run h = ((n ((pr s i).getD (h i))).interact Ok pr mk l s).run h := by
  rw [interact]; cases pr s i <;> rfl
theorem run_sample (b) (n : _ → Surface.AdaptiveAdversary (X × W) Y O) (l s) : ((sample b n).interact Ok pr mk l s).run h = (uniform b).bind fun a => ((n a).interact Ok pr mk l s).run h := by
  rw [interact]; rfl
theorem run_send (x u) (n : _ → Surface.AdaptiveAdversary (X × W) Y O) (l s) : ((send (x, u) n).interact Ok pr mk l s).run h =
    if Ok l x u then ((mk s x u).run h).bind fun a => ((n a.1).interact Ok pr mk (l ++ [x]) a.2).run h else .pure none := by
  rw [interact]; split; exacts [RandomizedAlgorithm.run_bind .., rfl]
theorem run_toTree (A : Surface.AdaptiveAdversary (X × W) Y O) : ∀ l s (v : InstanceView P X Y), (A.interact Ok pr mk l s).run h =
    ((toTree Ok A l).seen (fun s q => .pure ((pr s q).getD (h q), s)) (fun s x u => (mk s x u).run h) v s).map (·.1) := by
  induction A with
  | done => intro l s v; exact Eq.symm (PMF.pure_map ..)
  | query _ _ ih => intro l s v; rw [run_query, toTree, Proofs.Extra.Lift.Tree.seen, PMF.pure_bind]; exact ih ..
  | sample _ _ ih => intro l s v; rw [run_sample, toTree, Proofs.Extra.Lift.Tree.seen, PMF.map_bind]; exact congrArg _ (funext fun a => ih ..)
  | send x _ ih =>
    intro l s v; rw [run_send, toTree]; split
    · rw [Proofs.Extra.Lift.Tree.seen, PMF.map_bind]; exact congrArg _ (funext fun a => ih ..)
    · exact Eq.symm (PMF.pure_map ..)
theorem run_ofTree (φ : O → O') (T : Proofs.Extra.Lift.Tree X W Y O) : ∀ {t k l} s (v : InstanceView P X Y), T.Fine Ok t k l → ((ofTree φ T).interact Ok pr mk l s).run h =
    (T.seen (fun s q => .pure ((pr s q).getD (h q), s)) (fun s x u => (mk s x u).run h) v s).map fun y => some (φ y.1) := by
  induction T with
  | stop => intro t k l s v _; exact Eq.symm (PMF.pure_map ..)
  | query _ _ ih => intro t k l s v b; rw [ofTree, run_query, Proofs.Extra.Lift.Tree.seen, PMF.pure_bind]; exact ih _ _ _ (b.2 _)
  | sample _ _ ih => intro t k l s v b; rw [ofTree, run_sample, Proofs.Extra.Lift.Tree.seen, PMF.map_bind]; exact congrArg _ (funext fun a => ih _ _ _ (b _))
  | prove _ _ _ ih => intro t k l s v b; rw [ofTree, run_send, if_pos b.2.1, Proofs.Extra.Lift.Tree.seen, PMF.map_bind]; exact congrArg _ (funext fun a => ih _ _ _ (b.2.2 _))

/-- Other messages, replies and outputs. -/
def remap {M M' R R' : Type} (m : M → M') (r : M → R' → R) (φ : O → O') : Surface.AdaptiveAdversary M R O → Surface.AdaptiveAdversary M' R' O'
  | .done o => .done (φ o)
  | .query i n => .query i fun a => remap m r φ (n a)
  | .sample b n => .sample b fun a => remap m r φ (n a)
  | .send x n => .send (m x) fun a => remap m r φ (n (r x a))
theorem remap_bound {M M' R R' : Type} (m : M → M') (r : M → R' → R) (φ : O → O') {A : Surface.AdaptiveAdversary M R O} : ∀ {t k}, A.Bound t k → (remap m r φ A).Bound t k := by
  induction A with
  | done => exact fun _ => trivial
  | query _ _ ih => exact fun b => ⟨b.1, fun a => ih a (b.2 a)⟩
  | sample _ _ ih => exact fun b a => ih a (b a)
  | send _ _ ih => exact fun b => ⟨b.1, fun a => ih _ (b.2 _)⟩
theorem run_output (φ : O → O') (A : Surface.AdaptiveAdversary (X × W) Y O) : ∀ l s,
    ((remap id (fun _ => id) φ A).interact Ok pr mk l s).run h = ((A.interact Ok pr mk l s).run h).map (Option.map φ) := by
  induction A with
  | done => intro l s; exact Eq.symm (PMF.pure_map ..)
  | query _ _ ih => intro l s; rw [remap, run_query, run_query]; exact ih ..
  | sample _ _ ih => intro l s; rw [remap, run_sample, run_sample, PMF.map_bind]; exact congrArg _ (funext fun a => ih ..)
  | send x _ ih =>
    intro l s; obtain ⟨x, u⟩ := x; rw [remap, id, run_send, run_send]; split
    · rw [PMF.map_bind]; exact congrArg _ (funext fun a => ih ..)
    · exact Eq.symm (PMF.pure_map ..)

omit h pr mk
variable {Z : Surface.StatefulProver K P X Y} {index : DeterministicAlgorithm K} {S : StatefulSimulator K P X Y} {t t' k : ℕ}
def idealGame (Z : Surface.StatefulProver K P X Y) (index : DeterministicAlgorithm K) (S : StatefulSimulator K P X Y)
    (A : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y O t t' k) : RandomizedAlgorithm (Option O) :=
  Surface.afterIndexer index A.firstStage >>= fun x => S.start x.1 >>= fun y =>
    (A.secondStage x.2.2 y.1).val.interact (Z.Admits x.2.1) S.programmed (fun own x _ => S.simulateProof own x) [] y.2
theorem zk_new {ζ} : Z.IsZeroKnowledge index S ζ ↔ ∀ t t' k (A : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y Bool t t' k),
    statisticalDistance (Prob (Z.realGame index A)) (Prob (idealGame Z index S A)) ≤ ζ t t' k := Iff.rfl
theorem run_first {α β : Type} (a : K → Bounded t α) (f : K × α → RandomizedAlgorithm β) (h) :
    (Surface.afterIndexer index a >>= f).run h = ((a (index.evaluate h)).1.run h).bind fun c => (f (index.evaluate h, c)).run h := by
  have e : (liftM index : RandomizedAlgorithm K) = index.toRandomized := rfl
  simp only [Surface.afterIndexer, e, RandomizedAlgorithm.run_bind, PMF.bind_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
theorem run_realGame (A : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y O t t' k) (h) : (Z.realGame index A).run h =
    ((A.firstStage (index.evaluate h)).1.run h).bind fun c => ((Z.start (index.evaluate h) c.1).run h).bind fun y =>
      ((A.secondStage c.2 y.1).val.interact (Z.Admits c.1) (fun _ _ => none) (Z.prove (index.evaluate h)) [] y.2).run h :=
  (run_first ..).trans (congrArg _ (funext fun _ => RandomizedAlgorithm.run_bind ..))
theorem run_idealGame (A : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y O t t' k) (h) : (idealGame Z index S A).run h =
    ((A.firstStage (index.evaluate h)).1.run h).bind fun c => ((S.start (index.evaluate h)).run h).bind fun y =>
      ((A.secondStage c.2 y.1).val.interact (Z.Admits c.1) S.programmed (fun own x _ => S.simulateProof own x) [] y.2).run h :=
  (run_first ..).trans (congrArg _ (funext fun _ => RandomizedAlgorithm.run_bind ..))
/-- A bit is as good as any output. -/
theorem zk_any {ζ} (zk : Z.IsZeroKnowledge index S ζ) (A : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y O t t' k) :
    statisticalDistance (Prob (Z.realGame index A)) (Prob (idealGame Z index S A)) ≤ ζ t t' k := by
  refine iSup_le fun E => ?_
  let φ (o : O) : Bool := some o ∈ E
  let A' : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y Bool t t' k :=
    ⟨A.State, A.firstStage, fun s p => ⟨remap id (fun _ => id) φ (A.secondStage s p).1, remap_bound _ _ _ (A.secondStage s p).2⟩⟩
  have z := (le_iSup _ {y | y.elim (none ∈ E) (· = true)}).trans (zk_new.1 zk t t' k A')
  have same : Option.map φ ⁻¹' {y | y.elim (none ∈ E) (· = true)} = E := Set.ext fun | none => Iff.rfl | some o => by simp [φ]
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) z <;> refine lintegral_congr fun h => ?_ <;>
    rw [← same, ← PMF.toOuterMeasure_map_apply, same] <;> congr 2 <;>
    simp only [run_realGame, run_idealGame, PMF.map_bind, A', run_output]
end Statements.Bridge
