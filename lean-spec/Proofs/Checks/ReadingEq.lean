-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.Before
import Proofs.Checks.MatricesEq
import Proofs.Checks.ScriptsEq
import Proofs.Checks.TermsEq
import Proofs.Standard.Oracle
open Statements
namespace ReadingEq
open KL.Klv HashCore.F128
open HashCore (ofLE)
scoped instance big : KL.Big modulus := (inferInstance : KL.Big p128)
scoped[Proofs] attribute [instance] ReadingEq.big
theorem number_take : ∀ (n) (l : Bytes), number (l.take n) = ofLE l % 256 ^ n
  | 0, _ => by simp [number, Nat.mod_one]
  | n + 1, [] => by simp [number, ofLE]
  | n + 1, a :: l => by
    have := number_take n l; have := a.toNat_lt
    show a.toNat + 256 * number (l.take n) = (a.toNat + 256 * ofLE l) % 256 ^ (n + 1)
    rw [pow_succ', Nat.mod_mul, show (a.toNat + 256 * ofLE l) / 256 = ofLE l by omega]; omega
theorem listed_eq (D : Data) (part : KL.Part) {i shape} (h : part.data.lookup i = some shape) : (D.lookup i).elim 0 (listedArray shape) = D.leaves part i := by
  funext l; simp only [Data.leaves, Data.rep, KL.Act.seen, h, Option.getD_some]
  rcases D.lookup i with _ | a | a | ⟨a, low, width⟩ <;> (try simp only [KL.Word.digits_val]) <;> simp only [KL.Run.Rep.val, KL.Run.inB_iff, Option.elim, listedArray, within, Check.flat_eq, KL.In]
  · split_ifs <;> simp [KL.Act.toZ0] <;> rfl
  · split_ifs; swap; exact KL.Act.toZ0.symm
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases a[KL.flat shape l]? <;> simp [KL.Act.toZ0, KL.Word.toZ_int] <;> rfl
  · split_ifs; exacts [KL.Act.toZ1.symm, KL.Act.toZ0.symm, KL.Act.toZ0.symm]
  · have e (j) : number ((a.data.toList.drop (4 * j)).take 4) / 2 ^ low % 2 ^ width = KL.Word.digitOf a low width j := by
      rw [number_take, KL.Word.digitOf, KL.Sorting.nat, UInt64.toNat_toUInt32, Quick.Run.rd8_toNat, Nat.mod_mod_of_dvd _ (by norm_num)]; rfl
    simp only [e]; split_ifs; exacts [KL.Act.toZ1.symm, KL.Act.toZ0.symm, KL.Act.toZ0.symm]
theorem public_eq (T : Papers) (M) (u : Bool) (part : KL.Part) (D : Data) : publicArraysOf T u part.data D = fun string i =>
    if i ∈ part.book.base then (bif u then (T.guarded M).feed string (D.leaves part) else D.leaves part) i else (0 : List ℕ → Scalar) := by
  funext string i; unfold publicArraysOf
  have base : i ∈ part.book.base ↔ (part.data.lookup i).isSome := by simp [KL.Part.book]
  cases h : part.data.lookup i with
  | none => rw [if_neg (by simp [base, h])]; rfl
  | some shape =>
    rw [if_pos (by simp [base, h])]; cases u; · exact listed_eq D part h
    show _ = (T.index.made.lookup i).elim _ _
    cases T.index.made.lookup i with
    | none => exact listed_eq D part h
    | some q => exact (Check.drawn_eq ..).trans (by rw [MatricesEq.matrices_eq]; unfold numbersOf; rw [number_eq_old]; rfl)
theorem schedule_eq {A : KL.Ahead} {cfg ms z last dues} (h : A.Of cfg ms z last dues) (gen) (rules : List ℕ) :
    scheduleOf gen cfg.own ms (ScriptsEq.of z) rules = Before.scheduleOf cfg gen (fun i => leafRuleOf (rules.getD i 0)) ms z := by
  have key (ms : List KL.Move) : ∀ z i, KL.run cfg ms z = some last → scheduleOf gen cfg.own ms (ScriptsEq.of z) (rules.drop i) =
      ⟨Before.stepsOf cfg gen (fun i => leafRuleOf (rules.getD i 0)) ms z i, (last.checks.partition (·.shared cfg)).1.map (·.terms), (last.checks.partition (·.shared cfg)).2.map (·.terms)⟩ := by
    induction ms with
    | nil => rintro z i ⟨⟩; simp only [scheduleOf, Before.stepsOf, ScriptsEq.of, KL.State.checks, List.flatMap_def, KL.Claim.shared, ScriptsEq.ids_eq]; try congr!
    | cons m ms ih =>
      intro z i r; obtain ⟨z', s, r⟩ := Option.bind_eq_some_iff.1 (show (KL.step cfg z m).bind (KL.run cfg ms) = _ from r)
      have ih := fun i => ih z' i r
      simp only [scheduleOf, Before.stepsOf, s, ScriptsEq.after_eq s, show (ScriptsEq.of z).shown = z.shown from rfl, ScriptsEq.ids_eq]
      cases m
      case define => dsimp only; split <;> simp [ih]
      case ghost f =>
        cases f
        case is j g => dsimp only; rw [ScriptsEq.told_eq]; by_cases c : Script.Computable z.shown g <;> simp [ih, c]
        all_goals simp [ih, KL.Fact.told]
      all_goals simp [ih]
  unfold Before.scheduleOf; rw [h.run]; refine (key ms z 0 h.run).trans ?_
  simp only [h.final, if_true]
theorem start_eq (S : KL.Programs) (b) : ScriptsEq.of (S.start b) = ⟨(S.start b).shown, (S.start b).known.claims, (S.part b).rules.map fun _ => []⟩ := congrArg (Script.State.mk _ _) (List.map_map ..)
theorem lent_eq (S : KL.Programs) (f : Bytes) : (S.lent false).map (·.1) = if ((S.once.near.filter (·.2.exact)).map fun _ => f).isSome then [2 ^ 24, 2 ^ 24 + 5, 2 ^ 24 + 6] else [] := by
  unfold KL.Programs.lent KL.Programs.near; cases S.once.near.filter (·.2.exact) <;> rfl
theorem once_start (S : KL.Programs) (f : Bytes) : ScriptsEq.of (S.start false) = ⟨[0, 2, 3] ++ (if ((S.once.near.filter (·.2.exact)).map fun _ => f).isSome then [2 ^ 24, 2 ^ 24 + 5, 2 ^ 24 + 6] else []) ++ S.once.data.map (·.1),
    (S.start false).known.claims, S.once.rules.map fun _ => []⟩ := by rw [start_eq, ← lent_eq]; rfl
theorem begin_eq (T : Papers) : Script.batchStart T = ScriptsEq.of T.pair.begin := congrArg (Script.State.mk _ _) (List.map_map (g := fun s : KL.Side => s.todo.claims) (f := fun _ => ⟨{}, [{}]⟩) (l := T.part.rules)).symm
theorem format_ext {a b : CommitmentFormat} (p : a.proof = b.proof) (q : a.arrays = b.arrays) (r : { a with proof := b.proof, arrays := b.arrays } = b) : a = b := by rw [← p, ← q] at r; exact r
variable {T : Papers} {R : Ready} {round total : ℚ≥0} (M : Meaning) (c)
theorem proof_eq {S : KL.Programs} {l b} {L : KL.Ahead × KL.Ahead} (h : S.aheadTie l b = .ok (pick L b)) (kinds) :
    scheduleOf (matricesOf kinds) [] (S.tie l b).moves (ScriptsEq.of (S.start false)) [] = Before.scheduleOf (S.cfg false) (KL.Run.Kinds.gen kinds modulus) (fun _ => .salted 3) (S.tie l b).moves (S.start false) := by
  rw [MatricesEq.matrices_eq]; exact schedule_eq (KL.Programs.aheadTie_ok h).2 _ []
theorem weights_eq (h : prepared T true round total = some R) : formatOf T false c = Before.formatOf (T.guarded M).model 0 c (fun _ => (T.guarded M).onceData) T.model.indexFrame :=
  format_ext (funext₂ fun l b => by
    have e := proof_eq ((prepared_safe (M := M) h).2.2.1 false l b) T.kinds; rw [once_start _ T.model.indexFrame] at e; cases l <;> exact congrArg (OneTimeProof.mk · _ _) e) (public_eq T M false T.model.part T.model.data) rfl
theorem safeguard_eq (h : prepared T true round total = some R) : formatOf T true c = Before.formatOf (T.guarded M).safe T.index.spare c ((T.guarded M).feed · (T.guarded M).guardData) T.guard.indexFrame :=
  format_ext (funext₂ fun l b => by
    have e := proof_eq ((prepared_safe (M := M) h).2.2.1 true l b) T.kinds; rw [once_start _ T.guard.indexFrame] at e; cases l <;> exact congrArg (OneTimeProof.mk · _ _) e) (public_eq T M true T.guard.part T.guard.data) rfl
/-- Files without a safeguard, as a search has. -/
theorem plain_eq (h : ready T false round total = some R) : formatOf T false c = Before.formatOf (T.system M) 0 c (fun _ => (T.system M).onceData) T.model.indexFrame :=
  format_ext (funext₂ fun l b => by
    have e := proof_eq ((ready_plain (M := M) h).2.2.1 l b) T.kinds; rw [once_start _ T.model.indexFrame] at e; cases l <;> exact congrArg (OneTimeProof.mk · _ _) e) (public_eq T M false T.model.part T.model.data) rfl
/-- **The page's parameters are those read through the implementation's functions**, for files that pass a test. -/
theorem parameters_eq (F : KL.Final.PublicFiles) (h : prepared F.schedules true round total = some R) (model) : parametersOf F model = Before.parametersOf F model.model model.IsWeights model.IsSafeguard := by
  let P := parametersOf F model; let Q := Before.parametersOf F model.model model.IsWeights model.IsSafeguard
  have w : P.weights = Q.weights := weights_eq F.meaning _ h
  have g : P.safeguard = Q.safeguard := safeguard_eq F.meaning _ h
  have b : P.batch = Q.batch := funext fun b => by
    show scheduleOf _ _ _ (Script.batchStart F.schedules) _ = _; rw [begin_eq]
    refine (schedule_eq (KL.Pair.ahead_ok ((prepared_safe (M := F.meaning) h).2.2.2 b)).1 _ _).trans ?_
    rw [MatricesEq.matrices_eq, show (if b = true ∧ 99 ∈ F.schedules.cards then F.schedules.cards.drop (F.schedules.cards.idxOf 99 + 1) else F.schedules.cards) = KL.cardsAt F.schedules.cards b by cases b <;> simp [KL.cardsAt]]; rfl
  have a : P.arrays = Q.arrays := funext fun p => public_eq F.schedules F.meaning true F.schedules.part _
  have : P = { P with weights.proof := P.weights.proof, weights.arrays := P.weights.arrays, safeguard.proof := P.safeguard.proof, safeguard.arrays := P.safeguard.arrays, batch := P.batch, arrays := P.arrays } := rfl
  let f (x y z u v s t) : Parameters := { P with weights.proof := x, weights.arrays := y, safeguard.proof := z, safeguard.arrays := u, batch := v, arrays := s, index := t }
  show f P.weights.proof P.weights.arrays P.safeguard.proof P.safeguard.arrays P.batch P.arrays P.index = f Q.weights.proof Q.weights.arrays Q.safeguard.proof Q.safeguard.arrays Q.batch Q.arrays Q.index
  rw [congrArg (·.proof) w, congrArg (·.arrays) w, congrArg (·.proof) g, congrArg (·.arrays) g, b, a,
    show P.index = Q.index from congrArg (fun x => some (F.schedules.indexFrame, x)) (public_eq F.schedules F.meaning true F.schedules.part _)]
theorem checked_eq {scope} (files : ParsedVerifierDescription scope) (i) : files.parameters i = Before.parametersOf (files.rooms.setup i).toPublicFiles files.model files.IsWeights files.IsSafeguard :=
  parameters_eq _ (before_ok ((congrFun (KL.Final.Proof.ahead_eq (files.rooms.setup i).toPublicFiles) ()).symm.trans (Option.some_get (files.rooms.setup i).accepted).symm)).1 _
end ReadingEq
