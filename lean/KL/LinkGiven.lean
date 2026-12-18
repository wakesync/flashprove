-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkGiven.lean: a one-time proof hides beside the given word, whatever that word's tail is. -/
import KL.Hides
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p]
/-- The given word's slot from the first tape, all others from the second. -/
def renew {slots size : ℕ} (drawn fresh : Tape p slots size) : Tape p slots size := fun s => if s.1 = 0 then drawn s else fresh s
theorem renew_eq {slots size : ℕ} (drawn fresh : Tape p slots size) {s : Fin slots} (h : s.1 = 0) : renew drawn fresh = update fresh s (drawn s) := funext fun u => by
  by_cases e : u = s
  · rw [e, update_self, renew, if_pos h]
  · rw [update_of_ne e, renew, if_neg fun x => e (Fin.ext (x.trans h.symm))]
theorem tapeLeaf_congr {n size : ℕ} {a b : Tape p n size} {j : ℕ} (h : ∀ lt, a ⟨j, lt⟩ = b ⟨j, lt⟩) : tapeLeaf a j = tapeLeaf b j := by
  funext shape; unfold tapeLeaf; simp only [h]

namespace System
variable (S : System p) (H : Plans) (W : Witness S) (T : ServiceTypes) (proof : T.Package → ProofFiles) (first : S.Mode)
/-- The places at which the one-time program reads the given word. -/
def openedOnce (tosses : Tosses) : Finset ℕ := ((S.firstMoves false).flatMap fun
  | .query _ f M s i _ => if f = given then (List.range (s.top + 1)).map (placeOf ((S.toss false tosses).leaves M) (i.top + 1)) else [] | _ => []).toFinset
/-- Leaves that fit the given answer and columns, and the seeds of all other items. -/
def Beside (view : View) {size : ℕ} (coins : Iop.SetupCoins) (answer : Bytes) (table : ℕ → Bytes) (seeds : Tape p view.items.length size) (σ : Leaves (ZMod p)) : Prop :=
  σ givenAns = readLeaf [1, S.rows - 1] answer ∧ S.Columns false coins.2 table σ ∧ ∃ own : Tape p view.items.length size,
    (∀ j, view.items[j] ≠ .rows given 0 S.rows S.tail → own j = seeds j) ∧ S.Consistent false view coins.2 (S.seenOnce (digestBytes coins.1)) (fun _ => []) own σ
/-- **The simulator of a link.** It is given the answer at the point and columns of the word. -/
def simulateLink (view : View) (size : ℕ) (coins : Iop.SetupCoins) (answer : Bytes) (table : ℕ → Bytes) : PMF (List (Iop.Offline ℕ)) :=
  (PMF.uniformOfFintype (Tape p view.items.length size)).map fun seeds =>
    let σ := visible (S.lastState false) (Classical.epsilon (S.Beside view coins answer table seeds))
    [⟨answer, movesOf σ (S.firstMoves false), S.index (S.offline false) σ, [[]],
      fun number place => if number ≤ 1 ∧ place < (S.codeAt true).n then S.seedColumn view seeds 1 place else []⟩]

theorem openedOnce_le (tosses : Tosses) : #(S.openedOnce tosses) ≤ asked (S.offline false).moves given := by
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  generalize (S.toss false tosses).leaves = π
  change _ = asked (S.firstMoves false) given
  generalize S.firstMoves false = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    cases m <;> simp [asked, queried, List.filter_cons]
    split <;> simp
theorem Columns.congr {S : System p} {tosses table table' σ} (c : S.Columns false tosses table σ) (same : ∀ place ∈ S.openedOnce tosses, table' place = table place) :
    S.Columns false tosses table' σ := fun id M s i r hm => (c id M s i r hm).trans (clip_congr fun l hl => by
  obtain ⟨x, hx, y, hy, rfl⟩ := hl.two
  rw [same _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, hm, by simpa using ⟨x, hx, rfl⟩⟩))])
theorem Beside.unique {S : System p} {H : Plans} (fixed : H.determined S.toPrograms false) (only : ∀ q ∈ H.viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    {coins answer table} {seeds : Tape p H.viewOnce.items.length H.size} {σ σ'} (a : S.Beside H.viewOnce coins answer table seeds σ) (b : S.Beside H.viewOnce coins answer table seeds σ') :
    visible (S.lastState false) σ = visible (S.lastState false) σ' := by
  obtain ⟨a1, a2, own, a3, a4⟩ := a
  obtain ⟨b1, b2, own', b3, b4⟩ := b
  refine funext fun i => ite_congr rfl (Consistent.unique (batch := false) fixed a4 { b4 with items := fun j item e => ?_ } i) fun _ => rfl
  by_cases x : item = .rows given 0 S.rows S.tail
  · subst x
    intro q hq hf
    refine (show σ q.id = σ' q.id from ?_) ▸ a4.items j _ e q hq hf
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      exact only u hu hf ▸ a1.trans b1.symm
    · obtain ⟨m, hm, g⟩ := List.mem_filterMap.1 hq
      cases m <;> cases g
      obtain rfl : _ = given := hf
      exact (a2 _ _ _ _ _ hm).trans (b2 _ _ _ _ _ hm).symm
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact (congrArg (Item.Fits _ _ _ · _) (tapeLeaf_congr (a := own) (b := own') fun _ => (a3 _ x).trans (b3 _ x).symm)).mpr (b4.items j _ e)

/-- Whatever the given word's tail is, a kept first attempt with the copy at few places shows what the simulator does. -/
theorem link_view (yes : S.accepts) (plans : H.accepts S.toPrograms) (only : ∀ q ∈ H.viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    (w : S.Weights) (branch : W.branch w < S.batch.rules.length) (name string) (coins : Iop.SetupCoins) (drawn : S.Drawn H) (table : ℕ → Bytes)
    (places : ℕ → Finset ℕ) (few : ∀ number, #(places number) ≤ if number = 0 then 0 else H.opens * H.serves)
    (shown : ∀ place ∈ S.openedOnce coins.2, table place = if place < (S.codeAt false).n then column S.rows (S.wordOf (S.tailOf H drawn 0) w.1 false) place else []) :
    ∃ sim : S.Drawn H → Iop.Offline ℕ, S.simulateLink H.viewOnce H.size coins (S.scheme.answer string w (S.tailOf H drawn 0) (digestBytes coins.1)) table =
      (PMF.uniformOfFintype _).map ([sim ·]) ∧ ∀ fresh, let t := renew drawn fresh
      let held := Iop.Scheme.Prover.held (scheme := { S.scheme with copy := (name, S.scheme.copy.2) })
        ⟨w, S.tailOf H t 0, fun _ _ => column S.rows (S.wordOf (S.tailOf H t 1) w.1), fun _ => S.attemptOnce H W false w t⟩ string coins.1
      (held.play coins.2).kept → (sim fresh).at places = (held.offline coins.2).at places := by
  obtain ⟨seeds, ⟨-, even⟩, core⟩ := S.once_core' H W yes plans w branch coins.2 (digestBytes coins.1) places fun n => (few n).trans (by split <;> simp)
  have fixed : H.determined S.toPrograms false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := of_decide_eq_true plans; exact (h false).1
  obtain ⟨-, two, -, -, -, items, -⟩ := of_decide_eq_true plans
  obtain ⟨j, lt, hj⟩ := List.getElem_of_mem (items List.mem_cons_self)
  have zero : 0 < H.slots := by omega
  have none : places 0 = ∅ := card_eq_zero.1 (Nat.le_zero.1 (few 0))
  refine ⟨_, (congrArg (PMF.map _) (even ⟨j, lt⟩ ⟨0, zero⟩ hj rfl (drawn ⟨0, zero⟩)).symm).trans (PMF.map_comp ..), fun t => ?_⟩
  intro _ held kept
  beta_reduce
  rw [← renew_eq drawn t rfl]
  obtain ⟨σ, ⟨columns, seen⟩, c, moves, result, answer, cols⟩ := core _ kept
  have b : S.Beside H.viewOnce coins (S.scheme.answer string w (S.tailOf H drawn 0) (digestBytes coins.1)) table
      (update (seeds (renew drawn t)) ⟨j, lt⟩ (t ⟨0, zero⟩)) σ :=
    ⟨((if_pos seen).symm.trans answer).trans ((readLeaf_writeLeaf _ _).trans (clip_clip _ _)).symm, columns.congr shown, _,
      fun i x => (update_of_ne (fun e => x (by subst e; exact hj)) _ _).symm, c⟩
  simp only [(Classical.epsilon_spec ⟨σ, b⟩).unique fixed only b]
  refine Iop.Offline.mk.injEq .. ▸ ⟨rfl, moves.symm, (congrArg Prod.fst result).symm, (congrArg (fun r => [r.2 1]) result).symm, ?_⟩
  funext number place
  dsimp only
  split
  swap; · rfl
  rename_i mem
  rcases number with _ | _ | number
  · exact absurd (none ▸ mem) (notMem_empty _)
  · refine ite_congr rfl (fun g => .trans ?_ (cols 1 g.1 place mem g.2).symm) fun _ => rfl
    unfold seedColumn
    rw [tapeLeaf_congr fun lt' => update_of_ne (fun e => ?_) _ _]
    have := List.getElem_idxOf lt'
    simp only [Fin.mk.inj_iff.1 e, hj] at this
    cases this
  · rfl
end System
end KL
