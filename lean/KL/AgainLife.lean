-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainLife.lean: further tries on the copies of a band. After GlueLife. -/
import KL.AgainView
import KL.GlueLife
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace KL.Troupe.Band
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits
open RandomizedOracleAlgorithm (each)
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p] {I X : Type} {C : Troupe p I} {B : C.Band X} {N : ℕ} {first : C.Mode} {admits : C.Mode → List ClientRequest → Prop} {trees batches : ℕ} {link : Bool} {w b n : ℕ} {g ε : ℝ≥0∞}
theorem graft_back {slots size} (x y : Tape p slots size) : graft (graft x y) (graft y x) = x ∧ graft x x = x := ⟨funext fun s => by simp only [graft]; split <;> rfl, funext fun _ => ite_self _⟩
theorem tail_graft (S : System p) (H : Plans) (x y : S.Drawn H) : S.tailOf H (graft x y) 1 = S.tailOf H x 1 := congrFun (tapeLeaf_congr fun _ => if_pos Nat.one_lt_two) _
theorem dominated_one {Ω V : Type} {law : PMF Ω} {law' : PMF (Fin 1 → Ω)} (e : law'.map (· 0) = law) {kept : Ω → Prop} {view : Ω → V} {sim : PMF V} (h : Dominated law kept view sim) :
    Dominated law' (fun o => kept (o 0)) (fun o (_ : Fin 1) => view (o 0)) (sim.map fun v _ => v) := fun seen => by
  have u : sim.map (fun v (_ : Fin 1) => v) seen = sim (seen 0) := (PMF.map_apply ..).trans
    ((tsum_eq_single (seen 0) fun v ne => if_neg fun x => ne (congrFun x 0).symm).trans (if_pos (funext fun i => congrArg seen (Subsingleton.elim i 0))))
  refine le_trans ?_ ((h (seen 0)).trans_eq u.symm)
  rw [← e, eventProbability, eventProbability, PMF.toOuterMeasure_map_apply]
  exact (PMF.toOuterMeasure _).mono fun o m => ⟨m.1, congrFun m.2 0⟩
theorem uniform_one (A : Type) [Fintype A] [Nonempty A] : (PMF.uniformOfFintype (Fin 1 → A)).map (· 0) = PMF.uniformOfFintype A := uniform_equiv (Equiv.funUnique (Fin 1) A)
theorem pi_pair {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {n} (f : (Fin n → A) → (Fin n → B) → V) : (PMF.uniformOfFintype (Fin n → A × B)).map (fun o => f (fun i => (o i).1) fun i => (o i).2) =
    (PMF.uniformOfFintype (Fin n → A)).bind fun a => (PMF.uniformOfFintype (Fin n → B)).map (f a) := by
  rw [← uniform_equiv (Equiv.arrowProdEquivProdArrow ..).symm]; simp only [uniform_pair, PMF.map_bind, PMF.map_comp]; rfl
set_option maxHeartbeats 800000 in
/-- **Further tries**, where the programs have room for them. -/
theorem Steady.retry (k : B.Steady w b n g ε) {once asks moves m : ℕ} (met : B.Met admits) (room : w + n + 2 ≤ trees) (long : 2 * w + 1 ≤ moves)
    (few : ∀ i second, effort ((C.room i).online second) ≤ asks) (le : C.S.toPair.sizes.start ≤ once) (serves : batches ≤ C.H.serves) (size : ∀ c, (C.S.plansOf C.H c).size ≤ N)
    (only : ∀ c, ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = KL.given → q.1 = givenAns) (tries : m = 0 ∨ ∀ c, (C.S.toPair.side c).Tries (C.S.plansOf C.H c).viewOnce m) :
    Nonempty (Again.Retry (B.life N first admits trees batches link) (fun x y => (graft x.1 y.1, graft x.2 y.2)) ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ m) := by
  have yes : C.S.passes := (k B.blank).one.base.1.passes; have one := sides yes; have plans := (k B.blank).one.sides
  have law : lawOf (B.life N first admits trees batches link).bare.sample = PMF.uniformOfFintype (C.S.Both C.H) := law_uniform (C.S.Both C.H)
  have keeps : ∀ x : C.S.Both C.H, (graft x.1 x.1, graft x.2 x.2) = x ∧ ∀ (y : C.S.Both C.H) c z, (B.life N first admits trees batches link).copy c z (graft x.1 y.1, graft x.2 y.2) = (B.life N first admits trees batches link).copy c z x :=
    fun x => ⟨Prod.ext (graft_back x.1 x.1).2 (graft_back x.2 x.2).2, fun
      | y, false, z => funext fun _ => congrArg (fun τ => column C.S.model.rows (C.S.model.wordOf τ (B.secret z).1.1)) (tail_graft C.S.model (C.S.plansOf C.H false) x.1 y.1)
      | y, true, z => funext fun s => congrArg (fun τ => column C.S.safe.rows (C.S.safe.wordOf τ ((B.W z).load s (B.secret z)).2.1)) (tail_graft C.S.safe (C.S.plansOf C.H true) x.2 y.2)⟩
  have even : ((lawOf (B.life N first admits trees batches link).bare.sample).bind fun x => (lawOf (B.life N first admits trees batches link).bare.sample).map fun y : C.S.Both C.H => ((graft (x : C.S.Both C.H).1 y.1, graft x.2 y.2) : C.S.Both C.H)) = lawOf (B.life N first admits trees batches link).bare.sample := by
    rw [law]; exact (redrawn (A := C.S.Both C.H) (B := C.S.Both C.H) (fun x => ((graft x.2.1 x.1.1, graft x.2.2 x.1.2), (graft x.1.1 x.2.1, graft x.1.2 x.2.2))) fun x => by simp only [(graft_back _ _).1]).symm
  have all : lawOf (each fun _ : Fin (m + 1) => (B.life N first admits trees batches link).bare.sample) = PMF.uniformOfFintype (Fin (m + 1) → C.S.Both C.H) := each_uniform (A := C.S.Both C.H) _ fun _ => law
  rcases tries with rfl | tries
  · obtain ⟨G⟩ := k.lifeGood (first := first) (link := link) met room long few le serves size only
    refine ⟨⟨inferInstanceAs (Countable (C.S.Both C.H)), keeps, even, (absurd rfl ·), fun s z seen answer => (G.law s (z 0) (seen 0) (answer 0)).map fun f _ => f, fun x t s z places starts small => ?_⟩⟩
    have := dominated_one (law' := lawOf (each fun _ : Fin 1 => (B.life N first admits trees batches link).bare.sample)) (((congrArg (PMF.map _) all).trans (uniform_one (C.S.Both C.H))).trans law.symm) (G.beside x t s (z 0) places starts small)
    intro cut held
    have same (o : Fin 1 → C.S.Both C.H) (i : Fin 1) c : held o i c = (B.life N first admits trees batches link).held c x (t c) (o 0) s (z 0 c) := by rw [Subsingleton.elim i 0]; exact congrArg ((B.life N first admits trees batches link).held c x (t c) · s (z 0 c)) (keeps (o 0)).1
    rw [PMF.map_comp]; rw [PMF.map_comp] at this
    refine fun seen => le_trans (PMF.toOuterMeasure _ |>.mono fun o m => ?_) (this seen)
    exact ⟨fun c => same o 0 c ▸ m.1 0 c, (funext₂ fun i c => by rw [Subsingleton.elim i 0]; exact congrArg (fun y : Held ℕ => (y.offline (z 0 c).tosses).at (Rider.only (places c))) (same o 0 c).symm).trans m.2⟩
  refine ⟨⟨inferInstanceAs (Countable (C.S.Both C.H)), keeps, even, fun _ c => ⟨[link.toUInt8, 0], fun x t o s z => ⟨by cases c <;> rfl, ?_⟩⟩,
    fun s z seen answer => (C.S.model.lawAgain (C.S.plansOf C.H false) link.toUInt8 (z · false) (seen · false) (answer · false)).bind fun u =>
      ((C.S.at s).safe.lawAgain (C.S.plansOf C.H true) link.toUInt8 (z · true) (seen · true) (answer · true)).map fun v i c => bif c then v i else u i, fun x t s z places _ small => ?_⟩⟩
  · cases c
    · exact System.firstAgain (B.W x).model one.1 KL.given "" "" "" (B.secret x).1 (renew t.tape o.1) s plans.1 (tries false) ((k x).one.once.1 _).1 z
    · exact System.firstAgain (S := (C.S.at s).safe) ((B.W x).safe s) one.2 guardWord "" "" "" ((B.W x).load s (B.secret x)).2 (renew t.tape o.2) s plans.2 (tries true) (((k x).1 s (B.secret x)).once.2 _).1 z
  obtain ⟨u, eu, hu⟩ := System.besideAgain (B.W x).model one.1 plans.1 KL.given "" "" "" link.toUInt8 (B.secret x).1 (t false).tape s (tries false) ((k x).one.once.1 _).1 (only false) (z · false) (small false)
  obtain ⟨v, ev, hv⟩ := System.besideAgain (S := (C.S.at s).safe) ((B.W x).safe s) one.2 plans.2 guardWord "" "" "" link.toUInt8 ((B.W x).load s (B.secret x)).2 (t true).tape s (tries true) (((k x).1 s (B.secret x)).once.2 _).1 (only true) (z · true) (small true)
  refine dominated_seeds (seeds := fun (o : Fin (m + 1) → C.S.Both C.H) i c => bif c then v (fun i => (o i).2) i else u (fun i => (o i).1) i) ?_ fun o kept => funext₂ fun | i, false => hu (fun i => (o i).1) i (kept i false) | i, true => hv (fun i => (o i).2) i (kept i true)
  refine Eq.trans ?_ (congrArg₂ (fun a b : PMF (Fin (m + 1) → Offline ℕ) => a.bind fun u => b.map fun v i c => bif c then v i else u i) eu ev).symm
  rw [all, PMF.bind_map]; simp only [PMF.map_comp, comp_def]
  exact pi_pair (A := C.S.model.Drawn (C.S.plansOf C.H false)) (B := C.S.safe.Drawn (C.S.plansOf C.H true)) fun a b i c => bif c then v b i else u a i
end KL.Troupe.Band
