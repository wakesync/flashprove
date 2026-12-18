-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Plans.Once
import Proofs.Setup.Defs
import Proofs.Writer.Kernel

/-! The four one-time proofs of a kernel `T.guarded M`: for weights and safeguard, first and at a link. -/

noncomputable section
open Statements HashCore.F128
namespace Proofs.Plans
open Top (tapeOf)
open Proofs.Writer (Commits commits)
open KL.Klv (Papers Scrolls)

theorem Ready.commits {C : CommitmentFormat} {linking plan string} {S : KL.System p128} {H}
    (k : Ready C linking plan string S H) (t : S.Drawn H) (W : KL.Witness S) (w : S.Weights) {secret : C.Secret} {M tables trees}
    (own : ∀ r c, w.1 [c.1, r.1] = secret.1 r c) (matrix : M string = w.1) (branch : W.branch w = 0)
    (once : W.once w = tables string) (few : (∀ second, commits (S.offline second).moves ≤ trees) ∨ trees = 2 ^ 26)
    {x} (pointed : Pointed C S.bound x)
    {Secret : Type} {scheme : FlashProve.Iop.Scheme ℕ Secret} {prover : scheme.Prover}
    (encode : scheme.encode string prover.secret prover.randomness = S.scheme.encode string w (S.tailOf H t 0) := by rfl)
    (answer : scheme.answer string prover.secret prover.randomness = S.scheme.answer string w (S.tailOf H t 0) := by rfl)
    (copy : prover.copy string 1 = KL.column S.rows (S.wordOf (S.tailOf H t 1) w.1) := by rfl)
    (attempt : prover.attempt string = S.attemptOnce H W false w t := by rfl) :
    Commits trees C.encoding secret ((C.committer linking plan M tables (tapeOf t)).at x) prover string where
  word place lt := by rw [k.word_eq t tables (matrix ▸ own) lt, encode, matrix]; rfl
  answer point length := by rw [k.answer_eq t tables (matrix ▸ own) length.le, answer, matrix]; rfl
  copy place _ := by rw [k.copy_eq t tables, copy, matrix]
  plays second point length := by
    rw [attempt]
    exact Writer.plays_kernel (k.prover_eq t W matrix branch once second length.le pointed) (few.imp_left (· second))

theorem start_once (S : KL.Programs) : (⟨[0, 2, 3] ++ (if (S.once.near.filter (·.2.exact)).isSome then [2 ^ 24, 2 ^ 24 + 5, 2 ^ 24 + 6] else []) ++ S.once.data.map (·.1),
    (S.start false).known.claims, S.once.rules.map fun _ => []⟩ : Script.State) = ScriptsEq.of (S.start false) := by
  rw [ReadingEq.once_start S [], Option.isSome_map]

/-- What the one-time proofs need of the files and the plans. -/
structure Usable (T : Papers) (X : Scrolls) : Prop where
  prepared : ∃ round total R, KL.Klv.prepared T true round total = some R
  passes : (X.plans T.pair).passes T.pair
  ruled : ∀ g, 0 < (T.pair.side g).once.rules.length

theorem ruled_of_meets {S : KL.Spun p128} {H W} (meets : S.Meets H W) : ∀ g, 0 < (S.toPair.side g).once.rules.length
  | false => (Nat.zero_le _).trans_lt ((meets.1 W.model.blank).1.trans_eq (List.length_map _))
  | true => (Nat.zero_le _).trans_lt ((meets.2.1 [] (W.safe []).blank).1.trans_eq (List.length_map _))

section
variable {F : KL.Final.PublicFiles} {X : Scrolls} (u : Usable F.schedules X) (M : KL.Klv.Meaning) (c) (string : List Bytes)
local notation "T" => F.schedules
local notation "K" => KL.Klv.Papers.guarded F.schedules M
local notation "H" => X.plans F.schedules.pair
local notation "L" => X.links F.schedules.pair
include u

include M in
theorem Usable.yes : (T).pair.passes := let ⟨_, _, _, h⟩ := u.prepared; (KL.Klv.prepared_safe (M := M) h).1

include M in
theorem Usable.side (g) : ((T).pair.side g).accepts := (of_decide_eq_true (u.yes M)).1 g

theorem Usable.shape_model : Shape (formatOf T false c) (K).model :=
  { rows := rfl, len := Nat.add_sub_cancel' (of_decide_eq_true (u.side M false)).2.1.le }

theorem Usable.shape_safe : Shape (formatOf T true c) ((K).at string).safe :=
  { rows := Nat.sub_add_cancel (Setup.sizes_of_passes (u.yes M)).spare.le
    len := Nat.add_sub_cancel' (of_decide_eq_true (u.side M true)).2.1.le }

theorem Usable.condition : (fun x => if true = true then M.Shaped x ∧ ∀ e ∈ (T).index.carried,
    Vanishes (Function.update (publicArraysOf T true (T).guard.part.data (T).guard.data string) 5 x) e else M.Format x) = ((K).at string).Shaped := by
  have reads : (K).index.reads ⊆ (K).guard.once.book.base := (of_decide_eq_true (of_decide_eq_true (u.yes M)).2.2.2.1.2).2.2.2.2.2.1.2
  refine funext fun x => propext (and_congr_right' (forall₂_congr fun c m => (Check.vanishes_iff ..).trans (KL.Claim.holds_congr _ fun i k => ?_)))
  by_cases h : i = 5
  · subst h; exact (Function.update_self ..).trans (Function.update_self 5 x ((K).feed string (K).guardData)).symm
  · refine (Function.update_of_ne h ..).trans (.trans ?_ (Function.update_of_ne h x ((K).feed string (K).guardData)).symm)
    exact (congrFun₂ (ReadingEq.public_eq T M true (T).guard.part (T).guard.data) string i).trans
      (if_pos (reads (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, m, k⟩, decide_eq_true h⟩)))

theorem Usable.model : Ready (formatOf T false c) false (oneTimeProgramOf F X false false (M.Format, M.Shaped)) string (K).model ((K).plansOf H false) := by
  obtain ⟨_, _, _, h⟩ := u.prepared
  have e := ReadingEq.weights_eq M c h
  have plans := (of_decide_eq_true u.passes).1 false
  exact ⟨u.shape_model M c, u.side M false, plans, by rw [e]; rfl, by rw [e]; exact Option.isSome_map .., fun _ => ⟨_, _, by rw [e]; rfl⟩, fun second =>
    instructs_once (S := (K).model) plans (u.ruled false) (MatricesEq.matrices_eq _) rfl second (Top.moves_eq _ second) (start_once ((T).pair.side false))⟩

theorem Usable.safe : Ready (formatOf T true c) false (oneTimeProgramOf F X true false (M.Format, M.Shaped)) string ((K).at string).safe ((K).plansOf H true) := by
  obtain ⟨_, _, _, h⟩ := u.prepared
  have e := ReadingEq.safeguard_eq M c h
  have plans := (of_decide_eq_true u.passes).1 true
  exact ⟨u.shape_safe M c string, u.side M true, plans, by rw [e]; rfl, by rw [e]; exact Option.isSome_map .., fun _ => ⟨_, _, by rw [e]; rfl⟩, fun second =>
    instructs_once (S := ((K).at string).safe) plans (u.ruled true) (MatricesEq.matrices_eq _) rfl second (Top.moves_eq _ second) (start_once ((T).pair.side true)) (u.condition M string)⟩

theorem Usable.modelLink (links : (L).passes (T).pair H) :
    Ready (formatOf T false c) true (oneTimeProgramOf F X false true (M.Format, M.Shaped)) string (K).atLink.model ((K).atLink.plansOf ((K).after H L) false) := by
  obtain ⟨_, _, _, h⟩ := u.prepared
  have e := ReadingEq.weights_eq M c h
  have plans := (of_decide_eq_true (of_decide_eq_true links).1).1 false
  have start : (K).model.start false = (K).atLink.model.start false := Top.start_link ((T).pair.side false)
  have shape := u.shape_model M c
  exact ⟨{ rows := shape.rows, len := shape.len }, (of_decide_eq_true (KL.Pair.atLink_passes (u.yes M) u.ruled)).1 false, plans,
    by rw [e]; rfl, by rw [e]; exact Option.isSome_map .., fun _ => ⟨_, _, by rw [e, ← start]; rfl⟩, fun second =>
    instructs_once (S := (K).atLink.model) plans ((u.ruled false).trans_eq (List.length_map _).symm) (MatricesEq.matrices_eq _) rfl
      second (Top.moves_eq _ second) ((start_once ((T).pair.side false)).trans (congrArg _ start))⟩

theorem Usable.safeLink (links : (L).passes (T).pair H) :
    Ready (formatOf T true c) true (oneTimeProgramOf F X true true (M.Format, M.Shaped)) string ((K).atLink.at string).safe
      ((K).atLink.plansOf ((K).after H L) true) := by
  obtain ⟨_, _, _, h⟩ := u.prepared
  have e := ReadingEq.safeguard_eq M c h
  have plans := (of_decide_eq_true (of_decide_eq_true links).1).1 true
  have start : (K).safe.start false = ((K).atLink.at string).safe.start false := Top.start_link ((T).pair.side true)
  have shape := u.shape_safe M c string
  exact ⟨{ rows := shape.rows, len := shape.len }, (of_decide_eq_true (KL.Pair.atLink_passes (u.yes M) u.ruled)).1 true, plans,
    by rw [e]; rfl, by rw [e]; exact Option.isSome_map .., fun _ => ⟨_, _, by rw [e, ← start]; rfl⟩, fun second =>
    instructs_once (S := ((K).atLink.at string).safe) plans ((u.ruled true).trans_eq (List.length_map _).symm)
      (MatricesEq.matrices_eq _) rfl second (Top.moves_eq _ second) ((start_once ((T).pair.side true)).trans (congrArg _ start)) (u.condition M string)⟩
end

section
variable {S : KL.Spun p128} {H : KL.PairPlans} {W : S.Witnesses}

variable (S H W) in
/-- The implementation's committer for the weights, as in `Spun.workers` and `Troupe.workers`. -/
abbrev modelProver (x : S.Secrets) (drawn : S.Both H) : S.model.scheme.Prover :=
  ⟨x.1, S.model.tailOf _ drawn.1 0, fun _ _ => KL.column S.model.rows (S.model.wordOf (S.model.tailOf _ drawn.1 1) x.1.1),
    fun _ => S.model.attemptOnce _ W.model false x.1 drawn.1⟩

theorem work_le {R : KL.System p128} {batch ms} (light : KL.Klv.light ms) (j) : (R.layoutOf batch ms).work j ≤ 32 := by
  show ((R.tossesOf batch ms).map (·.1)).getD j 0 ≤ 32
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e : (R.tossesOf batch ms)[j]? with
  | none => exact Nat.zero_le _
  | some q => exact KL.Klv.light_ok light q (List.mem_of_getElem? e)
end

section
variable {T : Papers} {X : Scrolls} {proofs most} (M : KL.Klv.Meaning)

theorem work_first (honest : KL.Klv.honest T X proofs most) (second j) :
    ((T.guarded M).model.schemeLayout.proof false second).work j ≤ 32 ∧ ((T.guarded M).guardLayout.proof false second).work j ≤ 32 :=
  have light := ((of_decide_eq_true (Bool.and_eq_true_iff.1 honest).2).1.2 second).2
  ⟨work_le (light false) j, work_le (light true) j⟩

include M in
theorem links_pass (honest : KL.Klv.honest T X proofs most) (more : KL.Klv.honestLinks T X) :
    (X.links T.pair).passes T.pair (X.plans T.pair) :=
  (KL.Klv.links_plain (S := T.guarded M) (budget := ⟨0, 0⟩) honest more rfl rfl rfl (Nat.zero_le _) 0 0).1.2.1
end

/-- The tape of a first committer, as `Tables.provers` writes it. -/
theorem tape_first (ρ : Bool → RandomTape) (g) : (fun line => (if line = 0 then ρ else Option.getD none ρ) g line) = ρ g := by
  funext line; split <;> rfl

theorem tape_link {n m n' m' : ℕ} (drawn fresh : KL.Tape p128 n m × KL.Tape p128 n' m') (g) :
    (fun line => (if line = 0 then tapesOf drawn else Option.getD (some (tapesOf fresh)) (tapesOf drawn)) g line) =
      tapesOf (KL.renew drawn.1 fresh.1, KL.renew drawn.2 fresh.2) g := by
  funext line j; by_cases z : line = 0 <;> cases g <;> simp [tapesOf, tapeOf, KL.renew, z]

end Proofs.Plans
