-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardToy.lean: all copies of one word with a tail, beside one master that holds nothing, are kits. After KL/KeysToy. -/
import KL.YardGood
import KL.AfterTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys
open Function (comp_def)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {V Report Tail : Type}
namespace Keys.LoneGood
variable {A : Store} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {pieces trees leaves x z bounds sizes once asks} (g : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks)
theorem smallBare : g.bare.Small B.admits (larger sizes once) := by
  have good := g.store.stock; have few := g.plain.2.1
  refine ⟨⟨good.draw, g.desk.quiet⟩, fun _ _ _ => rfl, fun m => ⟨(g.desk.plain m).2.1, (g.desk.plain m).2.2.1⟩, fun b s c _ d _ => ⟨FewAlg.queryBound (Q := Any) (step (m := DA)
    (few_two (p := g.protocol g.bare.first) (c := g.bare.committers g.bare.first b d) rfl (fun s => few_stated (few_same (.release (A.committer (g.secret b) d) default []) (good.asks _ d _).1)) fun s => few_hollow ⟨rfl, rfl, rfl, rfl⟩ s fun _ _ _ => ⟨_, rfl⟩)
    (fun _ _ => done trivial) (by (try dsimp only); omega)), List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ⟨⟨rfl, trivial, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => show (digestBytes (c 1).root ++ digestBytes (c 1).point ++ []).length = 64 by simp [length_digestBytes]⟩, Nat.one_pos, g.one.symm,
      fun _ _ _ => ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩⟩⟩⟩, fun v run t _ => ?_⟩
  · obtain ⟨a, b', e, f, -⟩ := good.small (g.secret b) d (c 0)
    refine ⟨⟨a.1, a.2.1, fun τ => ⟨(a.2.2 τ).1.trans (Nat.le_add_left ..), (a.2.2 τ).2.1.trans (Nat.le_add_left ..), (a.2.2 τ).2.2.trans (Nat.le_add_left ..)⟩⟩, b', e, Nat.one_pos.trans_eq g.one.symm, rfl, fun i u v => ?_⟩
    obtain rfl : i = 1 := le_antisymm (v.trans g.one.le) u
    exact f
  have a := (g.desk.small (g.back v) t).1
  rw [attempts_eq, copies_eq]
  refine ⟨⟨a.1, a.2.1, fun τ => ⟨(a.2.2 τ).1.trans (Nat.le_add_right ..), (a.2.2 τ).2.1.trans (Nat.le_add_right ..), (a.2.2 τ).2.2.trans (Nat.le_add_right ..)⟩⟩,
    fun _ _ => FewAlg.queryBound (Q := Any) (step (m := DA) (a := asks + 1) (P := Any) (step (few_chain ..) (fun _ _ => step ((g.desk.turn ..).2 ..) (fun _ _ => done trivial) le_rfl) (by omega)) (fun _ _ => ?_) g.desk.quick)⟩
  rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial
theorem withinBare : g.bare.Within trees leaves := have good := g.store.stock
  ⟨⟨good.table.1, good.table.2.1⟩, fun b _ c d => List.forall_mem_cons.2 ⟨⟨good.table.2.2.1, fun _ => good.table.2.2.2, g.one.trans_lt good.table.1, (good.small (g.secret b) d (c 0)).2.2.2.2⟩,
      List.forall_mem_singleton.2 ⟨Nat.le_of_succ_le good.table.2.1, fun _ => Nat.le_of_succ_le good.table.2.1, good.table.1, [], ⟨Nat.zero_le _, nofun⟩, trivial⟩⟩,
    fun m _ _ _ _ => ⟨(g.desk.plain m).2.2.2, (g.desk.sends m).imp fun _ y => ⟨y.1, fun _ _ _ => y.2 ..⟩⟩⟩
end Keys.LoneGood
namespace Lode
/-- The word that holds nothing, under labels of its own. -/
abbrev void (name : ℕ) : Committed ℕ Unit := { hollow name with label := "void", sampleLabel := "void2" }
variable {A : Lode Tail} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {trees leaves : ℕ} {x z : A.Root} {bounds sizes once asks}
  (g : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x z bounds sizes once asks)
/-- One copy of the word, after a first proof or a link, and its batches. -/
def life (link : Bool) : Life Report Tail where
  T := (g link).types
  Safeguard := Unit
  Verdict := V
  Secrets := Bool
  Tape := B.Tape
  Q := (g link).protocol
  rounds := B.rounds
  pieces := []
  model := deaf (A.whole link)
  guard := hollow name
  bare := (g link).bare
  told b := B.told ((g link).secret b, ())
  admits := B.admits
  trees := trees
  leaves := leaves
  batches := bounds.serves
  part c := bif c then void name else A.part link
  put t := A.put (t false)
  word c b t _ := bif c then fun _ => [] else A.word ((g link).secret b) t
  answer c b t _ := bif c then fun _ => [] else A.answer ((g link).secret b) t
  copy c b d _ := bif c then fun _ => [] else A.copy ((g link).secret b) d
  tries c b t d _ := bif c then fun _ _ => ([0, 0], .done (([], fun _ => []), true)) else A.tries link ((g link).secret b) t d
  asked c := bif c then fun _ => [] else A.asked link
variable [Fintype Tail] [Nonempty Tail] {moves : ℕ} (good : A.Good trees leaves (bounds.opens * bounds.serves) bounds.abort once moves) (blind : ∀ m y d t, B.attempts m y (A.put t d, ()) = B.attempts m y (d, ())) (some : 2 ≤ once.start)
def lifeGood (link) : (life g link).Good { bounds with spare := 0 } (larger sizes once) moves once.start asks where
  hides := (g link).hides
  rare _ := le_rfl
  small := (g link).smallBare
  within := (g link).withinBare
  same m b s c t d := congrArg₂ (fun u v => [u, v]) (good.same ..) rfl
  blind t d := ⟨fun m b => funext₂ fun u l => congrArg (fun a : B.Tape m → Texts → _ => (⟨1, zeros, B.seat m ((g link).secret b, ()) u l, a u l⟩ : ((g link).protocol m).Prover)) (blind m _ d (t false)), good.kept _ _⟩
  plain := ⟨by show name ≠ (A.part link).copy.1; rw [(good.copied link).1.2.1, ← (good.copied link).1.1]; exact (g link).plain.1, Nat.zero_le _, le_rfl, fun
    | false => good.plain link
    | true => ⟨⟨nofun, nofun, rfl, rfl⟩, rfl, (Nat.succ_ne_self _).symm, fun y m => by
      rw [show y = hollowShape by simpa [life] using m]
      exact ⟨by rintro _ _ ⟨⟩; decide, by simp [TreeShape.InFours], fun _ => by rw [Fixed.build_one]; exact few_le (show Few _ 1 Any from ⟨one_pos, fun _ => trivial⟩) (by omega)⟩⟩⟩
  neat := fun | false, b, t, d, _ => good.neat link _ t d | true, _, _, _, _ => ⟨[], ⟨Nat.zero_le _, nofun⟩, fun _ => ⟨⟨trivial, trivial, trivial, trivial, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => done trivial⟩, fun _ => ⟨rfl, trivial, fun _ _ _ => done trivial⟩⟩⟩
  turn m b d t l := ⟨rfl, fun _ _ _ _ => (g link).desk.turn ..⟩
  long := fun
    | false, b, t, d, _, c => good.long link _ t d c
    | true, _, _, _, _, c => ⟨⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => show (digestBytes c.root ++ digestBytes c.point ++ []).length = 64 by simp [length_digestBytes]⟩,
      nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩
  inner := fun | false => good.inner link | true => fun _ => nofun
  opened := fun | false, b, t, d, _, c => good.opened link _ t d c | true, _, _, _, _, _ => ⟨fun _ => rfl, fun _ => ⟨rfl, Nat.zero_le _, nofun⟩⟩
  law _ c w a := (good.law link (c false) (w false) (a false)).map fun o k => bif k then LoneGood.empty else o
  beside b t s c places _ few := by
    have none p : LoneGood.empty.at p = LoneGood.empty := congrArg (Offline.mk _ _ _ _) (funext₂ fun _ _ => ite_self _)
    have void d : ((life g link).held true b (t true) d s (c true)).offline (c true).tosses = LoneGood.empty := congrArg (Offline.mk _ _ _ _) (funext₂ fun n _ => by cases n <;> exact ite_self _)
    have := dominated_on (kept' := fun d => ∀ k, (((life g link).held k b (t k) d s (c k)).play (c k).tosses).result.2)
      (v' := fun d k => (((life g link).held k b (t k) d s (c k)).offline (c k).tosses).at (Rider.only (places k))) (fun o k => bif k then LoneGood.empty else o)
      (good.beside link ((g link).secret b) (t false) (c false) (places false) (few false)) fun d _ y => ⟨y false, funext fun | false => rfl | true => by rw [void, none]; rfl⟩
    refine cast (congrArg _ ?_) this
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun o => funext fun | false => rfl | true => (none _).symm)
  drops := fun | false, b, _, u, _ => good.drops link _ u | true, _, _, _, _ => le_of_eq_of_le (by simp [life, Strategy.dropped]) zero_le
variable (f l : ℕ)
/-- **The kits**: f + 1 first copies, then l links, all on the word's master (0) and the empty one (1). -/
abbrev toy : Kits Report Tail := ⟨f + 1 + l, 2, fun e => life g (f < e.1), fun _ c => bif c then 1 else 0, fun j => (⟨0, by omega⟩, j = 1)⟩
def toyGood : (toy g f l).Good (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks where
  life e := lifeGood g good blind some _
  makes j := by fin_cases j <;> rfl
  two _ := by show (0 : Fin 2) ≠ 1; decide
  same e := fun | true => ⟨rfl, rfl, rfl, rfl⟩ | false => (show ∀ k, let P := A.part k; let P' := A.part false; P.anchor.2 = P'.anchor.2 ∧ P.sampleLabel = P'.sampleLabel ∧ P.sampleFrame = P'.sampleFrame ∧ P.answerLength = P'.answerLength from fun | false => ⟨rfl, rfl, rfl, rfl⟩ | true => good.anchor) _
  labels e c e' c' m := by
    have b : (((toy g f l).life e').Q m).label = "batch" := ((g false).desk.plain m).1
    have s k : (A.part k).sampleLabel = (A.part false).sampleLabel := by cases k; exacts [rfl, good.anchor.2.1]
    have u k := good.labels k; simp only [taken, List.mem_cons, not_or] at u
    have fit : Ride.Fit "batch" ∧ Ride.Fit "void" ∧ Ride.Fit "void2" := by simp [Ride.Fit]; decide
    rw [b]; cases c
    · refine ⟨⟨(u _).1.1, (u _).1.2, fit.1⟩, ⟨(u _).2.1.1.2.2.2, (u _).2.1.2.2.2.2⟩, ?_, (u _).2.1.1.1, (u _).2.1.2.1⟩
      cases c'; exacts [fun e => (u _).2.2 (e.trans ((s _).trans (s _).symm)), (u _).2.1.1.2.2.1]
    · refine ⟨⟨fit.2.1, fit.2.2, fit.1⟩, by show "void" ∉ _ ∧ "void2" ∉ _; decide, ?_, by show "void" ≠ _; decide, by show "void2" ≠ _; decide⟩
      cases c'; exacts [fun e => (u _).2.1.2.2.1 e.symm, by show "void" ≠ "void2"; decide]
  tied e := fun | false, _, _ => ⟨rfl, rfl⟩ | true, _, _ => ⟨rfl, rfl⟩
theorem toyTied (b) : (toy g f l).Tied fun _ => b := fun _ => fun | false, _, _ => ⟨rfl, rfl⟩ | true, _, _ => ⟨rfl, rfl⟩
theorem toyMatched (covers : A.CoversBy x z (f + 1) l) : (toy g f l).Matched fun _ => false := fun τ y => by
  obtain ⟨π, k⟩ := covers (fun i => τ (i.castAdd l) false) (fun i => τ (i.natAdd (f + 1)) false) (y (0 : Fin 2))
  refine ⟨fun _ _ => π, fun e => fun | true => ⟨fun _ => rfl, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩ | false => ⟨fun _ => rfl, fun _ t => ⟨fun place m => (k t).1 place ?_, (k t).2⟩⟩⟩
  obtain ⟨a, u, v⟩ := List.mem_flatten.1 m; obtain ⟨⟨i, c⟩, -, u⟩ := List.mem_flatMap.1 u
  split at u; swap; · cases u
  cases c; swap; · cases u
  replace u : a ∈ A.asked (f < i.1) (τ i false) := u
  induction i using Fin.addCases with
  | left i => rw [decide_eq_false (by have := i.2; simp; omega)] at u; exact .inl ⟨i, List.mem_flatten.2 ⟨a, u, v⟩⟩
  | right i => rw [decide_eq_true (by simp; omega)] at u; exact .inr ⟨i, List.mem_flatten.2 ⟨a, u, v⟩⟩
theorem coversBy_self (y : A.Root) (a b) : A.CoversBy y y a b := fun _ _ _ => ⟨.refl _, fun _ => ⟨fun _ _ => rfl, rfl⟩⟩
include good blind some
/-- **Alone**: the kits' service at x is below their simulator at z, plain and under a table of given values. -/
theorem toy_below (covers : A.CoversBy x z (f + 1) l) {b} (most : bounds.serves ≤ b) (q p) : let K := toy g f l
    let Near ε := Below (K.service fun _ => false).world (K.program.world (leakOfAll fun e => (K.life e).node.tells false)) (Limits.all (fun e => (K.life e).node.takes) b q p) ε
    Near (K.error (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b q) :=
  Kits.below (toyGood g good blind some f l) (fun _ => rfl) (toyTied g f l _) (toyMatched g f l covers) (fun _ => most) q p
theorem toy_belowAt [Star.At.Given] (covers : A.CoversBy x z (f + 1) l) {b} (most : bounds.serves ≤ b) (q p) : let K := toy g f l
    Star.At.Below (K.service fun _ => false).world (K.program.world (leakOfAll fun e => (K.life e).node.tells false)) (Limits.all (fun e => (K.life e).node.takes) b q p) (Kits.At.error K (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b q) :=
  Kits.At.below (toyGood g good blind some f l) (fun _ => rfl) (toyTied g f l _) (toyMatched g f l covers) (fun _ => most) q p
end Lode
end FlashProve.Compiler
