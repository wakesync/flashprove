-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Packed.lean: the exact function pays its debts under any layout. -/
import KL.Bf16Top
import KL.ModelPacked
namespace KL.Ends.Model
open Finset Function Spec
/-- The clients' rules, where all lines are words. -/
def tells (S : Model) (j : ℕ) : List Ex := (S.telling j).take 6 ++ S.told j "D" [.on [S.row], .on [S.word]] (S.noiseValue j - S.freed j) :: (S.telling j).drop 7
theorem tells_eq (S : Model) (j n) : S.tells j = (S.scoring j (S.noiseValue j - S.freed j)).drop 3 ++ if S.question = 0 then [] else (S.turnGuard j n).zero.drop 2 := rfl
namespace Run
variable {S : Model} {L : Starts} {W V : World} {c s f k j i n : ℕ} (A : Run S L W V c s f k j)
local notation "T" => alone S k
include A
theorem here {t e} (h : Here T c 0 t e) : Here S c s (32 * f + t) (lift S c s f k j e) := ⟨A.lift_ok h.ok, by simp [lift], by simp [lift], by simp [lift, ← h.row]⟩
theorem hots : Twins S W V c s f k j True True S.slot ((T).hotRules (T).byCard "token0" "token1" "token2" "token3") (S.hotRules S.byCard "token0" "token1" "token2" "token3") ∧
    Twins S W V c s f k j True True S.slot ((T).hotRules (T).cut "next0" "next1" "next2" "next3") (S.hotRules S.cut "next0" "next1" "next2" "next3") :=
  ⟨all_of (.cons A.digit (.cons A.digit (.cons A.digit (.cons A.digit .nil)))), all_of (.cons A.digit (.cons A.digit (.cons A.digit (.cons A.digit .nil))))⟩
theorem named : Twins S W V c s f k j True True S.slot (lay ((T).rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - (T).next)) (lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)) := A.lays (by same)
theorem ranks : Twins S W V c s f k j True True S.slot (T).ordering S.ordering ∧ Twins S W V c s f k j True True S.slot (T).forcing S.forcing := by
  unfold ordering forcing; rw [show (T).ranked = S.ranked from rfl]; split; exacts [⟨A.lays (by same), A.keeps (.cons (A.zero (by same)) .nil) .nil⟩, ⟨A.keeps .nil .nil, A.keeps .nil .nil⟩]
theorem tight {t e e' y} {a b x : ℤ} (p : (((T).noise i).number 0 15).val V e' = x ∧ (((T).sign i 0).val V e' = 0 ∧ (T).closing.val V e' = 0 ∨ a = b + ((T).ownNoise i + (T).near i).val V e')) (h' : Here T c y t e')
    (h : Here S c s (32 * f + t) e) (g : S.first j + e (S.its j) = s) (w : e' S.word = e S.word) : ((S.noise j).number 0 15).val W e = x ∧ ((S.sign j 0).val W e = 0 ∧ S.closing.val W e = 0 ∨ a = b + (S.ownNoise j + S.near j).val W e) := by
  have l : t < 32 * k := h'.row ▸ A.near h'.ok 40
  simpa [closing, val_ite, h.card, h.slot, h.row, h'.row, show e (S.its j) = s - S.first j by omega, A.tables, A.scores, rowTables, l, alone_eq, w, show (T).high = S.high from rfl] using p
theorem spelt : Same S W V c s f k j (T).token S.token ∧ Same S W V c s f k j (T).next S.next := ⟨by same, by same⟩
theorem scores' : Same S W V c s f k j ((T).sign i 0) (S.sign j 0) ∧ Same S W V c s f k j ((T).closing * (1 - (T).beaten 40 n)) (S.closing * (1 - S.beaten 40 n)) ∧
    Same S W V c s f k j (((T).noise i).number 0 15) ((S.noise j).number 0 15) ∧ Same S W V c s f k j ((T).ownNoise i + (T).near i + (T).rest i) (S.ownNoise j + S.near j + S.rest j) := ⟨by same, by same, by same, by same⟩
theorem tells (N : Asked S W V c s f j) (hi : i < (T).turns) : List.Forall₂ (Told S W V f k) ((T).tells i) (S.tells j) := have t := A.telling N hi
  List.rel_append (List.forall₂_take 6 t) (.cons (((A.told N hi (.sub (by same) (by
    unfold freed; rw [show (T).ranked = S.ranked from rfl]; split; exacts [.add (by same) (.mul (A.picked hi (by same)) Model.same_under), by same])) (by unfold freed; split <;> live)).1 [S.word] (.inr rfl)).imp_right fun g out => g (out _ (by unfold Terms.keys; split <;> simp) (by simp))) (List.forall₂_drop 7 t))
theorem scoring (hi : i < (T).turns) : let Both := Twins S W V c s f k j (∀ a ∈ S.tells j, ∀ e, Ok e → prime ∣ a.val W e) (Asked S W V c s f j) (S.its j)
    Both ⟨(T).scoring i ((T).noiseValue i - (T).freed i), [((T).score i, 55), ((T).noise i, 15)], []⟩ ⟨S.scoring j (S.noiseValue j - S.freed j), [(S.score j, 55), (S.noise j, 15)], []⟩ ∧
      (S.question ≠ 0 → Both ((T).turnGuard i n) (S.turnGuard j n)) := by
  have t : List.Forall₂ (Pairs S W V c s f k j (∀ a ∈ S.tells j, ∀ e, Ok e → prime ∣ a.val W e) (Asked S W V c s f j) (S.its j)) ((T).tells i) (S.tells j) :=
    List.forall₂_of_length_eq_of_get (by unfold Model.tells Model.telling; split_ifs <;> rfl) fun n p q => ⟨fun N => ((A.tells N hi).get p q).1, fun x _ e _ o _ _ => x _ (List.get_mem ..) e o⟩
  refine ⟨A.keeps (.cons (A.zero (by same)) (.cons (A.zero (by same)) (.cons (A.zero (by same)) (List.forall₂_take 7 t)))) (.cons (by same) (.cons (by same) .nil)), fun q => ?_⟩
  simp only [Model.tells, Model.telling, if_neg q] at t ⊢
  exact A.keeps (.cons (A.zero (.mul (A.picked hi (by same)) (by same))) (.cons (A.zero (.sub (A.picked hi (by same)) (by same))) (List.forall₂_drop 7 t))) .nil
end Run
end KL.Ends.Model
namespace KL.Bf16
open Finset Function Spec Ends
open Model hiding planes
theorem Whole.packs_of {X : Whole} (ok : X.ok) (p : X.B.packed) : let Z := X.ends.toTerms
    (∀ P W n prompt reply, X.B.admits P → n < X.B.cards * X.B.slots * X.B.spans → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).ownAt Z X.B.spans n) → Based (X.late.data ++ X.B.layout P) W → X.Format W.weights → X.rules.Hold W → X.Met W → X.claim W.weights prompt reply) ∧
    ∀ P W W' n prompt reply verdict, X.B.admits P → n < X.B.cards * X.B.slots * X.B.spans → verdict < 2 ^ X.ends.flags → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).ownAt Z X.B.spans n) → Spec.Owns Z W' (unveilOwn n verdict) →
      (∀ n, n.kind ≠ .own → W' n = W n) → Based (X.late.data ++ X.B.layout P) W → Based (X.late.data ++ X.B.layout P) W' → X.Format W.weights → X.rules.Hold W → X.rules.Hold W' → X.Met W → X.IsRight W.weights W.guard prompt reply verdict := by
  refine ⟨fun P W n prompt reply a hn v O D F H ⟨L, b, E⟩ => ?_,
    fun P W W' n prompt reply verdict a hn hv v O O' eq D D' F H H' ⟨L, b, E⟩ q => ?_⟩
  all_goals
    obtain ⟨c, hc, s, hs, f, hf, rfl⟩ := placed (S := X.ends) ok.2.2.1 hn
    have A : Seated X P W L c s := .of ok a D F H b E hc hs
    obtain ⟨k, j, k0, ⟨U, N⟩, v', O⟩ := (A.shared p).fits (by simp [apart, Whole.ends, rowTables]) (fun j m e o => have T := (A.turn m).1 e o
      ⟨fun k l => T.bitsOf (.head _) k (l.trans (by decide : 36 < 55)), T.zero _ (List.mem_of_getElem? (i := 3) rfl), T.zero _ (List.mem_of_getElem? (i := 7) rfl), fun q => ((A.turn m).2 q e o).zero _ (.tail _ (.tail _ (.head _)))⟩) hc hs hf O
    obtain ⟨x, y, R⟩ := A.read
    generalize X.ends.moved W c s f j = V at U N O
    have M : Marked (X.ends.alone k) V c 0 := ⟨⟨U.fine, U.based, hc, one_pos⟩, fun q => ⟨(U.markRules (X := True)).1 trivial (A.guard q).1, (U.patternRules (X := True)).1 trivial (A.guard q).2.1⟩⟩
    obtain ⟨x', y', R', -⟩ := spelt U.fine.cuts U.based (U.hots.1.1 trivial (H.of_all (.head _))) (U.hots.2.1 trivial (H.of_all (.tail _ (.head _)))) hc one_pos M.rows.1
    have xy (t) (ht : t < 32 * k) : x (32 * f + t) = x' t ∧ y (32 * f + t) = y' t := let ⟨e, h, _⟩ := M.here ht
      ⟨Int.ofNat.inj ((R.token (U.here h)).1.symm.trans ((U.spelt.1 e h.ok).symm.trans (R'.token h).1)), Int.ofNat.inj ((R.token (U.here h)).2.1.symm.trans ((U.spelt.2 e h.ok).symm.trans (R'.token h).2.1))⟩
    have room : f + k ≤ X.B.spans := U.room.2
    have tx (t) (ht : t < 32 * k) : fed (fun r => x (X.B.start P c s (32 * f + t) + r)) (32 * f + t - X.B.start P c s (32 * f + t)) = fed x' t ∧ 32 * f + t < X.ends.rows := by
      rw [Batch.start, show X.B.first P c s ((32 * f + t) / 32) = f from (U.run _ (show _ < X.B.spans by omega)).2 (by omega), Nat.add_sub_cancel_left]
      exact ⟨List.map_congr_left fun r m => (xy r (by have := List.mem_range.1 m; omega)).1, show _ < 32 * X.B.spans by omega⟩
    obtain ⟨i, i0, i1, i2⟩ := turn_of M.ok.2.2.2.1.2.2 M.slot
    have C := M.ranks R' v' O (Λ := X.logits W.weights) i1 i2 (fun q => ((U.scoring i0).2 q).1 N ((A.turn U.turn.1).2 q)) (freed M i1 fun q t h => ⟨_, _, (congrFun (U.tables _ (by simp [rowTables]) _ _ _ _ _ h) _).trans (A.answer E (A.guard q).2.2 R q (tx t h).2).2⟩) (rested rfl ((U.scoring (n := 0) i0).1.1 N (A.turn U.turn.1).1))
      fun t e _ h _ _ g => by
        obtain ⟨u1, u2, u3, u4⟩ := U.scores' (i := i) (n := 100)
        have := A.margin R U.turn.1 (U.here h) (by have := U.turn.2.1; simp [lift]; omega) (by rwa [← u1 e h.ok, ← u2 e h.ok])
        rwa [(tx t (M.lt h)).1, (xy t (M.lt h)).2, ← u3 e h.ok, ← u4 e h.ok] at this
  · exact ⟨v'.more k0.2, C.1⟩
  have z := (H'.of_all (R := X.ends.unveilRule) (by simp [q]) _ ok_zero).zero _ (.head _)
  have A' : Shared X.ends P W' := ⟨ok.1, ok.2.2.1, a, rfl, p, (based_append (based_append D').1).2, (based_append D').2, rfl, ok.2.2.2 p⟩
  rw [A'.unveil ok_zero hc hf hs (fun i => eq_of_small (by simpa [unveilOwn] using O' "reveal" (by simp [Terms.keys, show X.ends.question ≠ 0 from q]) [i]) (D'.1 ..) (by split_ifs <;> simp)) _ (.head _)] at z
  refine verdict_eq (S := X.ends.alone 1) ok.1 q hv (z.add (O' "verdict" (by simp [Terms.keys, show X.ends.question ≠ 0 from q]) [])) fun b hb => (congrFun (eq (cell "safeguard/verdict") nofun) _).trans ?_
  refine (congrFun (U.tables _ (by simp [rowTables]) _ _ _ 0 _ (by omega)) _).symm.trans ((M.verdict R' q v' (C.2 q) (hit := 100) (caps := 0) (Hit := X.ends.Passes W.guard 0 (X.ends.hitting 0).2 (X.ends.hitting 0).1 (2 ^ 32 * X.level W.weights W.guard ·)) (Cap := fun _ => False)
    ((U.verdict (X := True)).1 trivial ((A.guard q).2.2.of_all (by simp))) (fun {t} h => ⟨?_, by simp [alarmAt]⟩) (fun {t} h => ?_) hb).trans (by rw [U.secrets.2]; exact X.flag_eq ..))
  all_goals rw [U.tables _ (by simp [rowTables]) _ _ _ _ _ h]
  · simpa only [(tx t h).1] using A.hit E (A.guard q).2.2 R q (tx t h).2 (A.guard q).1
  · simpa only [(tx t h).1, (xy t h).2, show (X.ends.alone k).rank = X.ends.rank from rfl] using A.answer E (A.guard q).2.2 R q (tx t h).2
/-- The frame of 51 layers on eight cards. -/
def Whole.wide (B : Batch) (question : Manner) (layers : ℕ := 51) : Whole := ⟨⟨layers, 6144, 48, 16, 9216, 152, 32 * B.longest, false, [], [], [], [], [], [], false, false, false⟩, B, 64, 16, (8 * B.longest + B.spans / 2) / B.spans, question, false⟩
end KL.Bf16
