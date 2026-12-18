-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysStack.lean: one commitment of a system as a store of KL/Keys, and what a batch shows at any index. After KL/StarSpun and KL/RideSpun. -/
import KL.Keys
import KL.KitsOnce
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
/-- A system's one-time side with its honest tables, as the first or the second stack. -/
structure Stack (p : ℕ) [Big p] where
  Root : Type
  A : System p
  H : Plans
  W : Witness A
  root : Root → A.Weights
  blank : Root
  guard : Bool
namespace Stack
variable (D : Stack p)
abbrev name : ℕ := bif D.guard then guardWord else given
abbrev layout := D.A.labelled (bif D.guard then "safeguard" else "weights") (bif D.guard then "link2" else "link") (bif D.guard then "sample2" else "sample")
abbrev Drawn : Type := D.A.Drawn D.H
abbrev word (x : D.Root) (d : D.Drawn) := column D.A.rows (D.A.wordOf (D.A.tailOf D.H d 1) (D.root x).1)
abbrev bare (x : D.Root) (d : D.Drawn) : (D.A.renamed D.name).Prover := ⟨D.root x, D.A.tailOf D.H d 0, fun _ _ => D.word x d, fun _ => D.A.attemptOnce D.H D.W false (D.root x) d⟩
def store : Keys.Store := ⟨D.A.Weights, D.Root, D.Drawn, (D.A.renamed D.name).dress D.layout, CodeToy.uniform D.Drawn, fun x d => (D.bare x d).dress D.layout, D.blank,
  fun x d a => D.A.CpIndex (D.root x) (D.A.tailOf D.H d 1) a.1⟩
/-- What the kernel's checks give. -/
structure Firm (moves once : ℕ) (ε : ℝ≥0∞) : Prop where
  yes : D.A.accepts
  plans : D.H.accepts D.A.toPrograms
  one : D.A.OneSetting
  total : D.A.Total D.H D.W
  long : spokenIn (D.A.offline false).moves ≤ moves
  cheap : D.A.proverSizes.start ≤ once
  drops : ∀ x (point : Digest), ∑' d, PMF.uniformOfFintype _ d * (D.A.attemptOnce D.H D.W false (D.root x) d false (digestBytes point)).dropped ≤ ε
variable {D} {moves once trees room : ℕ} {ε : ℝ≥0∞}
def Firm.good (f : D.Firm moves once ε) (wide : moves + 2 ≤ trees) (few : room ≤ D.H.opens * D.H.serves) : D.store.Good trees (2 ^ 35) room ε ⟨2 * moves + 1, 4 * moves + 2, moves, 1, once, 0⟩ :=
  have yes := f.yes
  have dressed x d c := System.dressedOnce (H := D.H) D.W yes D.name _ _ _ (D.root x) d [] c
  have neat x d := System.neatOnce (H := D.H) D.W yes D.name _ _ _ (D.root x) d [] f.long (show moves ≤ trees by omega) f.cheap
  { stock :=
    { draw _ := trivial
      plain := ⟨nofun, nofun, rfl, rfl⟩
      table := ⟨show 2 ≤ trees by omega, show 2 ≤ 2 ^ 35 by norm_num, (D.A.sizes yes).1, (D.A.sizes yes true).1⟩
      small x d c := have k := D.A.named_small D.H D.W D.name _ _ _ yes (D.root x) d [] c f.long
        ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl, _, shapes_fit (f.long.trans (show moves ≤ trees by omega)) (Programs.runs yes false).1, (D.A.once_follows _ _ yes _ d false _).sends⟩
      even x d _ _ _ := (D.A.once_follows _ _ yes _ d ..).even (cards := fun _ => 0)
      asks x d σ := have k := Counted.mono (Spun.few_release D.store.part.salted (small_salted (D.A.sizes yes).1) (small_salted (D.A.sizes yes true).1) ⟨rfl, rfl, rfl, rfl⟩ [] ((D.store.committer x d).salted σ)
          fun _ point => ⟨Spun.runs_once _ _ _ yes _ _ point false _, Spun.runs_once _ _ _ yes _ _ point true _⟩) (fun _ => id) f.cheap
        ⟨Counted.mono k (fun _ _ => trivial) le_rfl, Counted.step k (fun _ u => Counted.step (a := 2) (P := Any) (Counted.step (u 1) (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) (by simp)) (Nat.le_add_right ..)⟩
      offline c := (D.A.simulateOnce D.H.viewOnce D.H.size (c.point, c.tosses)).map fun l => Iop.Proof.dressOffline D.layout c (l.headD ⟨[], [], [], [], fun _ _ => []⟩)
      hides x c places small := by
        obtain ⟨sim, e, k⟩ := System.once_view D.W yes f.plans (D.root x) (f.total _).1 D.name [] (c.point, c.tosses) (Rider.only places) fun n => by
          unfold Rider.only; split; exacts [by simp, small.trans few]
        erw [e, PMF.map_comp, PMF.map_comp]
        refine dominated_seeds ((PMF.map_id _).trans (law_uniform D.Drawn)) fun t kept => ?_
        erw [(dressed x t c).offline]
        exact congrArg (Iop.Proof.dressOffline _ c) (k t ((congrArg (·.2) ((dressed x t c).play _).2.1).symm.trans kept))
      salted x d c _ := (congrFun (Iop.Proof.leaves_alike ((dressed x d c).play _)).1 _).trans (Option.bind_eq_none_iff.2 fun _ _ => rfl)
      drops x c := Iop.Proof.tsum_at (law_uniform D.Drawn) (fun d => (dressed x d c).dropped) (f.drops x c.point) }
    labels := by
      show ∀ l ∈ [bif D.guard then "safeguard" else "weights", bif D.guard then "sample2" else "sample"], _
      cases D.guard <;> simp [Ride.Fit] <;> decide
    off := ⟨by rintro _ _ ⟨⟩; decide, by rintro _ _ ⟨⟩; decide, rfl, fun x d _ _ b second => let ⟨_, _, k⟩ := (neat x d).2; ((k b).2 second).1⟩
    fits x d _ b second := And.intro rfl <| Iop.Proof.always_mono (fun r ⟨_, _, _, k, e⟩ => by
      obtain ⟨y, u⟩ := k.2
      have er := (System.cp_sizes yes).2.2.2.2
      rw [e]; refine ⟨⟨y, u⟩, ?_, rfl⟩
      show (D.A.index ..).length = 32 + 32 * D.A.rows
      rw [u, List.length_append, writeLeaf_length, writeLeaf_length]; simp [er]; omega) _ ((System.cp_ends_once (w := D.root x) yes f.plans f.one f.total d b second).always ..) }
end Stack
namespace Guarded
variable {S : Guarded p} {H : PairPlans} {mode : S.Mode} {W : S.Witnesses} (yes : S.passes) (plans : H.passes S.toPair) {x : S.Secrets} (hd : W.model.branch x.1 < S.batch.rules.length) (τ : Tosses) (drawn : S.Both H) (u v : Bytes × Bytes)
include yes plans hd
/-- Any batch, beside any two indices. -/
theorem beside (texts : Texts) (a b : ℕ → Bytes)
    (shown : ∀ q ∈ S.copies H x drawn, ∀ place ∈ S.openedOf τ q.1, place < q.2.1.symbols → [a, b].getD (if q.1 = given then 0 else 1) (fun _ => []) place = q.2.2 place) :
    let play t := (S.attemptBoth H W false mode x drawn t texts u.1 v.1 false).play τ (S.copies H x drawn) [] []
    let view t := ((play t).moves, (play t).result)
    Dominated (PMF.uniformOfFintype (S.Reel H)) (fun t => (play t).kept) view ((S.simulateBoth H.view H.size mode τ [u, v] [a, b]).map (·.2)) ∧
    Unguessable (PMF.uniformOfFintype (S.Reel H)) (fun t => (play t).kept) view (fun t => (play t).part (S.batchLayout false)) (fun t => (play t).Opens) (S.guess H) ∧
    ∀ t, (play t).kept → S.Served H W mode x t texts (play t).result ∧ (play t).result.1 = false := by
  intro play view
  have fixed := (of_decide_eq_true plans).2.2.2.2.2.1
  let table (f : ℕ) := [a, b].getD (if f = given then 0 else 1) fun _ => []
  let V (s : Tape p H.view.items.length H.size) := let σ := S.fitted H.view τ (S.seenBoth mode u.1 v.1) table s; (movesOf σ (S.online false), false, σ, (S.toss true τ).coins)
  have seen {t σ s} (c : S.Fitting H.view τ (S.seenBoth mode u.1 v.1) table s σ) (moves : (play t).moves = movesOf (visible (S.final false) σ) (S.online false))
      (result : (play t).result = (false, visible (S.final false) σ, (S.toss true τ).coins)) : view t = V s := by simp only [V, view, fitted_eq fixed c, moves, result]
  have few (f lo cnt T) (hi : Item.rows f lo cnt T ∈ H.view.items) := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fixed).2.2 _ hi)
  obtain ⟨seeds, even, core⟩ := both_view yes plans hd τ mode drawn texts u.1 v.1 table (fun _ _ => ∅) few shown
  refine ⟨?_, ?_, fun t kept => let ⟨_, _, _, result, served, _⟩ := core t kept; ⟨served, congrArg (·.1) result⟩⟩
  · rw [simulateBoth, PMF.map_comp]
    exact dominated_seeds even fun t kept => let ⟨_, c, moves, result, _⟩ := core t kept; (seen c moves result).symm
  have one (E) : eventProbability (PMF.uniformOfFintype (S.Reel H)) E ≤ 1 := event_le_one ..
  unfold guess
  split_ifs with salted away
  · exact unguessable_none fun t x => Option.eq_none_iff_forall_ne_some.2 fun _ h => by
      obtain ⟨-, -, -, low, -⟩ := S.toSystem.part_eq h
      simp [Programs.parts, salted] at low
  · by_cases e : H.hidden S.toPair = 0
    · rw [e, pow_zero, div_one]; exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
    have shut : H.shut S.toPair (H.hidden S.toPair) := Nat.findGreatest_of_ne_zero rfl e
    refine System.veiled_shut (S := S.toSystem) shut fun c c' => ?_
    obtain ⟨seeds, even, core⟩ := both_view yes plans hd τ mode drawn texts u.1 v.1 table (fun item _ => if H.roomy S.toPrograms item then {c, c'} else ∅) (fun f lo cnt T hi => by
      split
      next h => exact (Nat.add_le_add_left card_le_two _).trans (of_decide_eq_true h).1
      exact few _ _ _ _ hi) shown
    refine ⟨seeds, even, S.pub true τ (S.seenBoth mode u.1 v.1), V, fun s s' fits => ?_, fun t kept => ?_⟩
    · simp only [V]
      rw [fitted, fitted, show S.Fitting H.view τ _ table s = S.Fitting H.view τ _ table s' from funext fun σ => propext
        ⟨fun c => { c with items := fun j item e => (fits j item σ e).1 (c.items j item e) }, fun c => { c with items := fun j item e => (fits j item σ e).2 (c.items j item e) }⟩]
    obtain ⟨σ, c, moves, result, -, pub, sent, spare⟩ := core t kept
    exact ⟨seen c moves result, System.veiled (S := S.toSystem) shut away _ (play_sent _ _ _ _ _ rfl) moves pub sent spare⟩
  · exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
end Guarded
end KL
