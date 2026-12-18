-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointFleet.lean: services of several programs on common masters meet the premises. -/
import KL.JointTame
import KL.JointSites
import KL.JointWide
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
set_option linter.auxLemma false
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin S.m}
theorem narrow_program {X} (S : Sites Report Tail) (V a V' a' first) (more : _ → RandomizedOracleAlgorithm X) : program (S.narrow V a V' a') first more = program S first more := by
  delta program copies Kits.program; delta Life.program; delta Node.program Life.draft; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3 Life.program.match_1; rfl
theorem remembers {n X} {node : Fin n → Node Report} {x : ∀ i, (node i).Secrets} {s : Service ((nodes node).also X)} {P : Program _ _ _} {limits ε} (near : Below s.world (P.world (leakOfAll fun i => (node i).tells (x i))) limits ε) :
    ZeroKnowledgeBy (P.simulator.extend (same _).remembering) s (leakOfAll fun i => (node i).leak (x i)) limits ε := by
  rw [show (leakOfAll fun i => (node i).leak (x i)) = fun b => PMF.pure (leakOfAll (fun i => (node i).tells (x i)) b) from funext fun b => congrFun (Node.leak_eq ..) _]
  exact remembered fun run => Program.lazy _ _ run ▸ near.near run
theorem narrow_service {X} (S : Sites Report Tail) (V a V' a' x) (more : _ → RandomizedOracleAlgorithm X) : service (S.narrow V a V' a') more x = service S more x := rfl
end FlashProve.Compiler.Joint
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Joint
variable {p : ℕ} [Big p]
namespace Troupe
variable {I : Type} {C : Troupe p I} (N : ℕ) {L : PairLinks} {K : I → PairLinks} (first : C.Mode) (blank : C.Secrets) (trees : ℕ)
theorem lives_sides (yes : C.S.passes) (budget : LinkBudget) (link) (no : link = false) : let A := C.node L first blank trees budget; let B := C.lives N L K first blank trees budget.batches link
    let f := C.carried N L K first blank trees budget.batches link; (∀ g, A.shape g = (B.part g).copy.2) ∧ ∀ x h μ r,
    (A.sides x (C.written N μ (f.2.2 r))).evaluate h = (Joint.sides B.lengths ((B.made (f.2.1 x) μ r).evaluate h)).evaluate h := by
  subst no; intro A B f
  refine ⟨fun g => by cases g <;> rfl, fun x h μ r => ?_⟩
  have made : ((drawString C.S.index.pieces).evaluate h, ((C.firstAt first).release (A.honest.committers first x (C.written N μ r))).evaluate h) = (B.made x μ r).evaluate h := by
    refine Eq.trans ?_ (padded (link := false) h x μ r yes r).symm
    simp only [Life.made, evaluate_bind, evaluate_pure, release_at (P := C.firstAt first) rfl]
    exact congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (_, u.evaluate h, v.evaluate h)) (release_same rfl rfl rfl rfl fun _ _ w => by cases w <;> rfl) (release_same rfl rfl rfl rfl fun _ _ w => by cases w <;> rfl)
  erw [← made]
  have one {X} (P : Committed ℕ X) (one : P.copies = 1) s q : let a := (P.release s q).evaluate h; Star.sideOf a = Star.sideOf { a with statement k := statementOf P.indexLength a.commitment a.weightsFile (a.namesFile k) } := by
    simp only [Star.sideOf, (release_one h _ one ..).1]
  simp only [Star.Node.sides, Joint.sides, evaluate_bind, evaluate_pure]
  erw [release_at (P := C.firstAt first) rfl]
  exact congrArg₂ (fun u v : DeterministicOracleAlgorithm Star.Side => (_, fun c => bif c then v.evaluate h else u.evaluate h)) (one _ rfl ..) (one _ rfl ..)
theorem lives_first (batches link m) : ∃ u : C.Mode, ((C.lives N L K first blank trees batches link).Q m).configuration = (C.room u.1).describe u.2 := by cases link <;> exact ⟨m, rfl⟩
end Troupe
namespace Fleet
variable {F : Fleet p} (ready : F.Ready) (blank : F.Secrets)
abbrev firsts (F : Fleet p) (blank : F.Secrets) (e) : ((F.sites blank).life e).types.Randomness → ((F.sites blank).node ((F.sites blank).site e)).T.Randomness := (F.carry blank e).2.2
include ready
theorem sided (x : F.Secrets) : Sided (S := F.sites blank) (F.firsts blank) (fun e => (F.carry blank e).2.1 (x _)) x := fun h w m i => by
  let L := lived blank ready x (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) (fun _ _ _ => True) fun _ _ _ => id
  have zero := L.counts i 0 (Nat.zero_le _); obtain ⟨d, m⟩ := mem_begun m
  let S := F.sites blank
  suffices k : ∀ e : {e // S.site e = i}, S.number e = 0 → let r := S.write i w.1 (e.2 ▸ F.firsts blank e (w.2 e).1); r ∈ (lawOf (S.node i).honest.sample).support ∧ ((S.node i).sides (x i) r).evaluate h = (Joint.sides (S.life e).lengths (w.2 e).2).evaluate h from k _ zero
  clear zero; rintro ⟨e, rfl⟩ zero
  have yes : (F.C (F.split e).1).S.passes := (ready.steady (F.split e).1).1.1.one.base.1.passes
  have own : F.firsts blank e (w.2 e).1 ∈ ((S.node (S.site e)).honest.sample.run h).support := (congrArg (fun μ : PMF _ => _ ∈ μ.support) ((L.each e).2.2 h).1.1).mpr ((PMF.mem_support_map_iff ..).2 ⟨_, (m e).1, rfl⟩)
  have free {α} [Fintype α] [Nonempty α] a b c := run_quiet h (fun _ _ => false) _ (withSalts_noQuery (program := CodeToy.uniform α) (fun _ => trivial) a b c)
  have quiet : (S.node (S.site e)).honest.sample.run h = lawOf (S.node (S.site e)).honest.sample := free (α := (F.C (F.split e).1).S.Both (F.C _).H) (2 ^ 26) (2 ^ 35) 32
  have drawn := Troupe.written_drawn (N := F.size) (first := F.first _) (blank := blank _) (V := fun _ => True) (trees := 2 ^ 26) h (w.1 ∘ F.base (F.split e).1) (F.firsts blank e (w.2 e).1) yes (by norm_num) (fun c => by
    have := Star.mem_each (masters_eq blank ready ▸ d) (F.base (F.split e).1 c)
    simp only [(ready.alike _ c).1, ← (ready.alike _ c).2.1] at this; cases c <;> exact this) own
  refine ⟨(congrArg (fun μ : PMF _ => _ ∈ μ.support) quiet).mp (show S.write _ w.1 (F.firsts blank e (w.2 e).1) ∈ ((S.node (S.site e)).honest.sample.run h).support from drawn), ?_⟩
  exact ((Troupe.lives_sides (L := F.L _) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) yes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero)).2 (x _) h (w.1 ∘ F.base _) (w.2 e).1).trans
    (congrArg (fun k => (Joint.sides (S.life e).lengths k).evaluate h) (m e).2.symm)
omit ready in
theorem first_form {y} (f : First (F.sites blank).toKits y) : (∃ i, ∃ m : (F.C i).Mode, ∃ d, y = chainInput zeros "batch" (((F.C i).room m.1).describe m.2 ++ d)) ∨ ∃ l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"], ∃ d, y = chainInput zeros l d := by
  have form e c := Troupe.lives_form (F.C (F.split e).1) F.size (F.L (F.split e).1) (F.K _) (F.first _) (blank _) (2 ^ 26) (F.budget (F.split e).1).batches ((F.split e).2.1 != 0) c
  obtain ⟨e, ⟨m, d, rfl⟩ | ⟨c, d, rfl | ⟨-, rfl⟩⟩⟩ := f
  · obtain ⟨u, v⟩ := Troupe.lives_first (L := F.L _) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) _ _ m
    exact .inl ⟨_, u, d, congrArg₂ (chainInput zeros · <| · ++ d) ((form e false).2.2.1.2 m) v⟩
  · exact .inr ⟨_, (show List.Subset _ _ by intro _; simp; tauto) (form e c).2.2.1.1, _, rfl⟩
  · exact .inr ⟨_, by cases c <;> simp, _, congrArg (chainInput zeros · _) (show _ = bif c then "sample2" else "sample" from congrArg (·.2.1) (form e c).1.1)⟩
variable {blank} {x : F.Secrets} (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size) (admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop)
variable (F blank x) in
/-- At these secrets and batches alone. -/
abbrev narrowed := (F.sites blank).narrow (fun i => (· = x i)) admits (fun e => (· = (F.carry blank e).2.1 (x _))) fun e m => admits _ ((F.carry blank e).1.symm m)
include k' size
variable {admits}
/-- As in Fleet.hides, with more batches a copy. -/
theorem good (met : ∀ i m l, (admits i m l → (F.C i).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53) (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves)
    (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves) :
    ∃ spare : _ → ℕ, Nonempty ((F.narrowed blank x admits).Good (fun e => ⟨places (F.split e).1, (F.budget (F.split e).1).batches + shows (F.split e).1, spare e, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
  let S := F.sites blank; let T := F.narrowed blank x admits
  have life e : ∃ r, Nonempty ((T.life e).Good ⟨places (F.split e).1, (F.budget (F.split e).1).batches + shows (F.split e).1, r, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
    obtain ⟨⟨u, v⟩, q, w⟩ := ready.steady (F.split e).1
    have met z m l : z = x _ ∧ admits (F.split e).1 m l ∨ z = blank _ ∧ l = [] → (F.C _).Met z m l := by rintro (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(met ..).1 a, (met _ _ []).2]
    simp only [T, sites, carry]; generalize ((F.split e).2.1 != 0) = link; cases link
    · exact ⟨_, (u.lifeGood (link := false) (trees := 2 ^ 26) met (by norm_num) (by norm_num) (work _) w.1 (serves _) (size _) (only _)).map (·.eased (wide _).1 (wide _).2 (Nat.le_add_right ..))⟩
    · exact ⟨_, (v.lifeGood (link := true) (trees := 2 ^ 26) met (by norm_num) (by norm_num) (work _) w.2 (serves _) (fun | false => size _ false | true => size _ true) fun | false => ((of_decide_eq_true q).2 false).2 | true => ((of_decide_eq_true q).2 true).2).map
        (·.eased (wide _).1 (wide _).2 (Nat.le_add_right ..))⟩
  choose r life using life
  have form e c := Troupe.lives_form (F.C (F.split e).1) F.size (F.L (F.split e).1) (F.K _) (F.first _) (blank _) (2 ^ 26) (F.budget (F.split e).1).batches ((F.split e).2.1 != 0) c
  exact ⟨r, ⟨⟨fun e => (life e).some, fun j => (congrArg (F.base · _) (F.find _ 0).2).trans (ready.owns j), fun e u => Bool.noConfusion ((ready.alike _ false).1.symm.trans ((congrArg (F.owner · |>.2) u).trans (ready.alike _ true).1)),
    fun e c => by have := same blank ready e c; simp only [Prod.mk.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩, fun e c e' c' m => by
      have u e c : (((S.life e).part c).sampleLabel) = bif c then "sample2" else "sample" := congrArg (·.2.1) (form e c).1.1
      have v : ((T.life e).part c).label ∈ _ := (form e c).2.2.1.1
      dsimp only; erw [(form e' c).2.2.1.2 m, u, u]; generalize ((T.life e).part c).label = l at v ⊢; revert l
      cases c <;> cases c' <;> simp [Ride.Fit, innerLabels] <;> decide,
    Eq.mp (congrArg S.Tied (funext fun e => (form e false).2.1.2.symm)) (tied blank ready k')⟩⟩⟩
end Fleet
end KL
