-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HidesPick

/-! From a service whose simulator is a program that opens slot by slot to a prover with a state that hands out the openings of some slots. -/

set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.At
open VerifiableInference FlashProve FlashProve.Compiler FlashProve.Compiler.Bits Posting ServiceSimulator.Opens
open Statements (InstanceVerifier InstanceView StatefulProver StatefulSimulator)
open Proofs.Wrapper (Lift bind_is pure_is srcAtHash)

/-- How turns are played against a service, and what is public of them. -/
structure Plan (I : Interface) (K X W Pf A Y C : Type) where
  M : Type
  begin : Commitment → I.Published → K × M
  batch : X → W → Batch I.Mode
  mode : X → I.Mode
  corrupted : X → List ClientRequest
  told : X → A
  slots : X → Set ℕ
  bits : X → ℕ → C
  input : Shown I → BitString
  answer : M → X → Shown I → Digest → (ℕ → Option Y) → Pf

variable {I : Interface} {Keys K X W Pf A B Y C : Type} (L : Plan I K X W Pf A Y C) (ask : I.Ask) (piece : I.Part → ℕ → Option Y) (E : InstanceView K X Pf → Option (X × W)) (m : L.M)

def only (Q : Set ℕ) (o : ℕ → Option Y) (slot : ℕ) : Option Y := if slot ∈ Q then o slot else none
abbrev more (v : InstanceView K X Pf) (x : X) (π : Pf) : InstanceView K X Pf := { v with proofs := v.proofs ++ [(x, π)] }

namespace Plan
def whole : InstanceVerifier X Pf → ℕ → InstanceView K X Pf → Posting.Tree I (InstanceView K X Pf)
  | .stop, _, v | .requestProof _, 0, v => .stop v
  | .query q next, n, v => .query q fun d => whole (next d) n { v with trace := v.trace ++ [(q, d)] }
  | .sample b next, n, v => .sample b fun d => whole (next d) n { v with randomDraws := v.randomDraws ++ [d.val] }
  | .requestProof next, n + 1, v => (E v).elim (.stop v) fun x => .nextBatch v (L.batch x.1 x.2) fun s => .askPart v.proofs.length ask fun p => .query (L.input s) fun d =>
    let π := L.answer m x.1 s d (only (L.slots x.1) fun slot => p.bind (piece · slot)); whole (next x.1 π) n (more v x.1 π)
def sets : InstanceVerifier X Pf → ℕ → InstanceView K X Pf → Posting.Tree (inner I Y) (InstanceView K X Pf)
  | .stop, _, v | .requestProof _, 0, v => .stop v
  | .query q next, n, v => .query q fun d => sets (next d) n { v with trace := v.trace ++ [(q, d)] }
  | .sample b next, n, v => .sample b fun d => sets (next d) n { v with randomDraws := v.randomDraws ++ [d.val] }
  | .requestProof next, n + 1, v => (E v).elim (.stop v) fun x => .nextBatch v (L.batch x.1 x.2) fun s => .askPart v.proofs.length (L.slots x.1) fun p => .query (L.input s) fun d =>
    let π := L.answer m x.1 s d (p.getD fun _ => none); sets (next x.1 π) n (more v x.1 π)

variable {E}
theorem whole_ok {Q : Batch I.Mode → Prop} (fits : ∀ v, ∀ x ∈ E v, Q (L.batch x.1 x.2)) : ∀ (V : InstanceVerifier X Pf) n v q, V.QueryBound q →
    (L.whole ask piece E m V n v).Batches Q ∧ (L.whole ask piece E m V n v).erase.Bounded (q + n) n v.proofs.length
  | .stop, _, _, _, _ | .requestProof _, 0, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, _, _, _, b => ⟨fun d => (whole_ok fits (next d) _ _ _ (b.2 d)).1, b.1.trans_le le_self_add, fun d => (whole_ok fits (next d) _ _ _ (b.2 d)).2.mono (by have := b.1; omega) le_rfl⟩
  | .sample _ next, _, _, _, b => ⟨fun d => (whole_ok fits (next d) _ _ _ (b d)).1, fun d => (whole_ok fits (next d) _ _ _ (b d)).2⟩
  | .requestProof next, n + 1, v, _, b => by
    rw [whole]
    cases e : E v; · exact ⟨trivial, trivial⟩
    exact ⟨⟨fits _ _ e, fun _ _ _ => (whole_ok fits (next ..) _ _ _ (b ..)).1⟩, fun _ => ⟨Nat.succ_pos _, Nat.lt_succ_self _, fun _ => ⟨Nat.succ_pos _, fun _ =>
      List.length_append («as» := v.proofs) (bs := [_]) ▸ (whole_ok fits (next ..) n (more v _ _) _ (b ..)).2⟩⟩⟩
theorem sets_ok : ∀ (V : InstanceVerifier X Pf) n v q, V.QueryBound q → (L.sets E m V n v).erase.Bounded (q + n) n v.proofs.length
  | .stop, _, _, _, _ | .requestProof _, 0, _, _, _ => trivial
  | .query _ next, _, _, _, b => ⟨b.1.trans_le le_self_add, fun d => (sets_ok (next d) _ _ _ (b.2 d)).mono (by have := b.1; omega) le_rfl⟩
  | .sample _ next, _, _, _, b => fun d => sets_ok (next d) _ _ _ (b d)
  | .requestProof next, n + 1, v, _, b => by
    rw [sets]
    cases E v; · trivial
    exact fun _ => ⟨Nat.succ_pos _, Nat.lt_succ_self _, fun _ => ⟨Nat.succ_pos _, fun _ => List.length_append («as» := v.proofs) (bs := [_]) ▸ sets_ok (next ..) n (more v _ _) _ (b ..)⟩⟩

theorem whole_ideal (U : World PMF I) : ∀ (V : InstanceVerifier X Pf) n v σ (h : List _), h.length = v.proofs.length →
    (L.whole ask piece E m V n v).out U n σ = (L.sets E m V n v).out (Bits.keeping ask piece U) n (σ, h)
  | .stop, _, _, _, _, _ | .requestProof _, 0, _, _, _, _ => rfl
  | .query x next, _, _, _, _, l => Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun d => (whole_ideal U (next _) _ _ _ _ (by exact l)).symm)))
  | .sample _ next, _, _, _, _, l => congrArg (PMF.bind _) (funext fun d => whole_ideal U (next _) _ _ _ _ (by exact l))
  | .requestProof next, n + 1, v, σ, h, l => by
    rw [whole, sets]
    obtain _ | b := E v; · rfl
    simp only [Option.elim, Tree.out, Bits.keeping, bind_is, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.pure_bind, ← l, List.getElem?_concat_length, Option.map_some, Option.getD_some]
    exact congrArg _ (funext fun y => congrArg _ (funext fun p => congrArg _ (funext fun d => whole_ideal U (next ..) _ _ _ _ (by simp [l]))))

/-- A turn at one hash function. -/
def turn (s : Service I) (h : Hash) (σ : s.State) (x : X) (u : W) (j : ℕ) : PMF (Pf × s.State) :=
  ((srcAtHash s h).batch σ (L.batch x u)).bind fun a => ((s.part a.2 j ask).run h).map fun p => (L.answer m x a.1 (h (L.input a.1)) (only (L.slots x) fun slot => p.1.bind (piece · slot)), p.2)

theorem whole_real {s : Service I} {h} {St : Type} {prove : St → X → W → PMF (Pf × St)} (R : List X → s.State → St → Prop) {k}
    (step : ∀ v x u σ y, v.proofs.length < k → E v = some (x, u) → R (v.proofs.map (·.1)) σ y → Lift (fun a b => a.1 = b.1 ∧ R (v.proofs.map (·.1) ++ [x]) a.2 b.2) (L.turn ask piece m s h σ x u v.proofs.length) (prove y x u)) :
    ∀ (V : InstanceVerifier X Pf) n v σ y, v.proofs.length + n ≤ k ∧ R (v.proofs.map (·.1)) σ y → ((L.whole ask piece E m V n v).out s.world n σ).run h =
      V.steps (fun _ => PMF.uniformOfFintype _) (fun s q => PMF.pure (h q, s)) prove E n v y
  | .stop, _, _, _, _, _ | .requestProof _, 0, _, _, _, _ => by simp only [InstanceVerifier.steps]; rfl
  | .query x next, _, _, _, _, r => by
    simp only [InstanceVerifier.steps, bind_is, PMF.pure_bind]; exact whole_real R step (next _) _ _ _ _ (by exact r)
  | .sample _ next, _, _, _, _, r => by
    simp only [InstanceVerifier.steps]; exact congrArg (PMF.bind _) (funext fun d => whole_real R step (next _) _ _ _ _ (by exact r))
  | .requestProof next, n + 1, v, σ, y, r => by
    rw [whole, InstanceVerifier.steps]
    rcases e : E v with _ | ⟨x, u⟩; · rfl
    refine .trans ?_ (step v x u σ y (by omega) e r.2 _ (fun a => ((L.whole ask piece E m (next x a.1) n (more v x a.1)).out s.world n a.2).run h) _ ?_)
    · simp only [Option.elim, Tree.out, turn, bind, Ride.run_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, Service.world, pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    · rintro ⟨π, σ⟩ ⟨_, y⟩ ⟨⟨⟩, r'⟩
      exact whole_real R step (next ..) _ _ _ _ ⟨by simp; omega, by simpa using r'⟩

variable {S : ServiceSimulator I A B} {ask piece} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ}

variable (most) in
def proving (opens : S.Opens Y C) (σ : L.M × Openings S Y C) (x : X) : PMF (Pf × L.M × Openings S Y C) := (S.batch σ.2.1 (L.mode x) (L.corrupted x) (L.told x)).bind fun y =>
  let k := σ.2.2.1.length; let s : Shown I := (L.mode x, y.1, (L.corrupted x).zipIdx.map fun member => (member.1, y.2.1 member.2))
  (lawOf (drawList most 32)).bind fun z => let τ := uncovered most (y.2.2, σ.2.2.1 ++ [opens y.2.2 k], σ.2.2.2) k (fun slot => if slot ∈ L.slots x then some (L.bits x slot) else none) z
    (S.query τ.1 (L.input s)).map fun d => (L.answer σ.1 x s d.1 (only (L.slots x) (τ.2.2 k)), σ.1, d.2, τ.2)

/-- What the simulator is told is public. -/
def Open (leak : Batch I.Mode → PMF (A × B)) (bit : B → ℕ → C) (x : X) (u : W) : Prop :=
  (L.batch x u).mode = L.mode x ∧ (L.batch x u).corrupted = L.corrupted x ∧ ∃ b, leak (L.batch x u) = PMF.pure (L.told x, b) ∧ ∀ s ∈ L.slots x, bit b s = L.bits x s

theorem sets_ideal (g : Sealed S ask piece seat ok served bit most) {leak count} (shown : ∀ v, ∀ x ∈ E v, L.Open leak bit x.1 x.2) : ∀ (V : InstanceVerifier X Pf) n v (σ : Openings S Y C) (kept : List B),
    σ.2.1.length = kept.length → kept.length = v.proofs.length → (L.sets E m V n v).out (revealing g leak count) n (σ, kept) =
      V.steps (fun _ => PMF.uniformOfFintype _) (fun σ q => (S.query σ.2.1 q).map fun x => (x.1, σ.1, x.2, σ.2.2)) (fun σ x _ => L.proving most g.opens σ x) E n v (m, σ)
  | .stop, _, _, _, _, _, _ | .requestProof _, 0, _, _, _, _, _ => by simp only [InstanceVerifier.steps]; rfl
  | .query x next, _, _, _, _, l, l' => by
    simp only [InstanceVerifier.steps]
    exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun d => (sets_ideal g shown (next _) _ _ (d.2, _) _ l (by exact l')).symm))))
  | .sample _ next, _, _, _, _, l, l' => by
    simp only [InstanceVerifier.steps]; exact congrArg (PMF.bind _) (funext fun d => sets_ideal g shown (next _) _ _ _ _ l (by exact l'))
  | .requestProof next, n + 1, v, σ, kept, l, l' => by
    rw [sets, InstanceVerifier.steps]
    rcases e : E v with _ | ⟨x, u⟩; · rfl
    obtain ⟨a, b, later, c, d⟩ := shown v _ e
    have same : (fun s => if s ∈ L.slots x then some (bit later s) else none) = fun s => if s ∈ L.slots x then some (L.bits x s) else none :=
      funext fun s => by split; exacts [congrArg some (d s ‹_›), rfl]
    dsimp only at a b c
    simp only [Option.elim_some, Tree.out, revealing, proving, reveal, bind_is, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def, a, b, c, ← l', l, List.getElem?_concat_length, Option.getD_some, same]
    refine congrArg _ (funext fun y => congrArg _ (funext fun z => congrArg _ (funext fun w => ?_)))
    generalize e : uncovered most _ _ _ z = τ
    refine sets_ideal g shown (next ..) n _ (w.2, τ.2) (kept ++ [later]) ?_ ?_
    exacts [by subst e; simp [uncovered, l], by simp [l']]

variable {G : Star.Program I A B} (o : Opener ask piece bit most G)

variable (Keys) in
def simulator : StatefulSimulator Keys K X Pf where
  State := L.M × Openings (G.at default) Y C
  start _ := .ofSrc (G.start.bind fun x => .done ((L.begin x.1 x.2.1).1, (L.begin x.1 x.2.1).2, x.2.2, [], fun _ _ => none))
  programmed σ := G.laid σ.2.1
  simulateProof σ x := .ofSrc <| (G.batch σ.2.1 (L.mode x) (L.corrupted x) (L.told x)).bind fun y =>
    let k := σ.2.2.1.length; let s : Shown I := (L.mode x, y.1, (L.corrupted x).zipIdx.map fun member => (member.1, y.2.1 member.2))
    (drawList most 32).bind fun z => let τ := uncovered (S := G.at default) most (y.2.2, List.append σ.2.2.1 [o.opens y.2.2 k], σ.2.2.2) k (fun slot => if slot ∈ L.slots x then some (L.bits x slot) else none) z
      (Star.ask (G.laid τ.1 (L.input s)) (L.input s) τ.1).bind fun d => .done (L.answer σ.1 x s d.1 (only (L.slots x) (τ.2.2 k)), σ.1, d.2, τ.2)

theorem run_ofSrc {α : Type} (a : RandomizedOracleAlgorithm α) (h) : (Statements.RandomizedAlgorithm.ofSrc a).run h = a.run h := by
  rw [← Statements.RandomizedAlgorithm.run_toSrc, Statements.RandomizedAlgorithm.toSrc_ofSrc]

theorem run_simulate (h σ x) : ((L.simulator Keys o).simulateProof σ x).run h = L.proving (S := G.at h) most o.opens σ x := by
  refine (run_ofSrc ..).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun y => (Ride.run_bind ..).trans ?_)))
  rw [Ride.run_quiet h (fun _ _ => false) _ (Twin2.drawList_quiet ..)]
  exact congrArg _ (funext fun z => (Ride.run_map ..).trans (congrArg _ (Star.run_ask ..)))

variable {Z : StatefulProver Keys K X Pf} (L : Plan I K X Z.Witness Pf A Y C)

/-- At this hash function, and for k turns, the prover plays the plan against the service. -/
def Plays (ask : I.Ask) (piece : I.Part → ℕ → Option Y) (s : Service I) (x : Z.Secrets) (keys : Keys) (k : ℕ) (h : Hash) : Prop := ∃ R : L.M → List X → s.State → Z.State → Prop,
  Lift (fun a b => (L.begin a.1 a.2.1).1 = b.1 ∧ R (L.begin a.1 a.2.1).2 [] a.2.2 b.2) (s.start.run h) ((Z.start keys x).run h) ∧
  ∀ m earlier y u σ τ, earlier.length < k → Z.Admits x earlier y u → R m earlier σ τ →
    Lift (fun a b => a.1 = b.1 ∧ R m (earlier ++ [y]) a.2 b.2) (L.turn ask piece m s h σ y u earlier.length) ((Z.prove keys τ y u).run h)

theorem hides {n k} (session : Z.Session n k) (keys : Keys) {T} {s : Service I} {leak} {limits : Limits I.Mode} {ε} (zk : Near T s.world G.at leak limits ε)
    (turns : k ≤ limits.batches) (parts : k ≤ limits.parts) (queries : n + k ≤ limits.queries)
    (fits : ∀ earlier y u, Z.Admits session.secrets earlier y u → limits.admits (L.batch y u).mode ((L.batch y u).members.map (·.1)) ∧ L.Open leak bit y u)
    (plays : ∀ f, L.Plays ask piece s session.secrets keys k (HashCore.ZK.ovr T f)) :
    Under T (session.real keys).run (ideal (L.simulator Keys o) session keys).run
      (ε + (n + k + k * (most + most) : ℕ) * ((k * (most + most) : ℕ) * (1 / 256 ^ 32))) := by
  obtain ⟨x, j, few, verifier, bound, E, fair⟩ := session
  let v₀ (c p) : InstanceView K X Pf := { key := (L.begin c p).1 }
  have a := zk.viaTree (fun c p => L.whole ask piece E (L.begin c p).2 (verifier (L.begin c p).1) j (v₀ c p)) (few.trans turns) fun c p =>
    (L.whole_ok ask piece _ (fun v y e => (fits _ _ _ (fair v y.1 y.2 e)).1) _ j (v₀ c p) _ (bound _)).imp_right (·.mono (by omega) (few.trans parts))
  let root c p := L.sets E (L.begin c p).2 (verifier (L.begin c p).1) j (v₀ c p)
  intro U
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (PMF.toOuterMeasure · U) ?_)) (a.near (fun h => ?_) U)
  · obtain ⟨R, start, step⟩ := plays f
    generalize HashCore.ZK.ovr _ f = h at start step ⊢
    refine (Statements.RandomizedAlgorithm.run_bind ..).trans (Eq.symm ((Ride.run_bind ..).trans (start _ _ _ ?_)))
    rintro a ⟨_, τ⟩ ⟨rfl, r⟩
    refine (L.whole_real ask piece _ (R _) (fun v y u σ τ lt e r => ?_) _ _ _ _ _ ⟨(Nat.zero_add _).trans_le few, r⟩).trans (Eq.symm (run_steps ..))
    simpa only [List.length_map] using step _ _ y u σ τ (by simpa using lt) (fair v y u e) r
  obtain ⟨g, same⟩ := o.sealed h
  have b := (ajar g leak j).near hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) (scheduler root) (D := fun c u => (root c u).erase) fun c u => L.sets_ok _ _ j (v₀ c u) _ (bound _)
  have c : statisticalDistance (eventProbability ((Bits.keeping ask piece ((G.at h).world leak j)).start >>= fun y => (root y.1 y.2.1).out _ j y.2.2))
      (eventProbability ((revealing g leak j).start >>= fun y => (root y.1 y.2.1).out _ j y.2.2)) ≤ (n + j + j * (most + most) : ℕ) * ((j * (most + most) : ℕ) * (1 / 256 ^ 32)) := nearViaTree b
  have e₂ : (((G.at h).world leak j).start >>= fun y => (L.whole ask piece E (L.begin y.1 y.2.1).2 (verifier (L.begin y.1 y.2.1).1) j (v₀ y.1 y.2.1)).out ((G.at h).world leak j) j y.2.2) =
      ((Bits.keeping ask piece ((G.at h).world leak j)).start >>= fun y => (root y.1 y.2.1).out _ j y.2.2) :=
    Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun y => (L.whole_ideal ask piece _ _ _ _ _ _ [] rfl).symm)))
  have e₃ : ((revealing g leak j).start >>= fun y => (root y.1 y.2.1).out _ j y.2.2) = (ideal (L.simulator Keys o) ⟨x, j, few, verifier, bound, E, fair⟩ keys).run h := by
    rw [run_ideal]
    refine (PMF.bind_map ..).trans (Eq.symm ((congrArg (PMF.bind · _) ((run_ofSrc ..).trans (Ride.run_map ..))).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => Eq.symm ?_)))))
    refine (L.sets_ideal _ g (fun v y e => (fits _ _ _ (fair v y.1 y.2 e)).2) _ _ _ (_, [], _) [] rfl rfl).trans ?_
    simp only [Function.comp, run_simulate, same]
    exact congrArg (InstanceVerifier.steps _ · _ _ _ _ _ _) (funext₂ fun _ _ => PMF.pure_map ..)
  rw [e₂, ← e₃]
  exact c.trans (by gcongr)
end Plan

end Proofs.Core.At
