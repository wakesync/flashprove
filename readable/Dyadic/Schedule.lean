-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch in bf16 declare the rules of the function with its ends. -/
import Dyadic.Timetable
import Dyadic.Ends
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Readable.Bfloat Bfloat KL.Bf16
open Readable.Model (channels ownedLines position clientSlots)
variable [Setting] [Booked] [M : Bfloat] [S : Suits] (H : Known) (N : Nm → Prop) (time : Nm → ℕ) (L : Starts) (Q : Seating.V)
local notation "Z" => M.frame
local notation "Λ" => Frame.layers Z
/-- What is known ahead, the names' order, and what a layer declares behind its first norm. -/
structure Trunk (names : ℕ → List Nm) (R noted : ℕ → Known) (f : String → Normed.V → Closing.V → XV (Tensor.V × Grid.V)) : Prop where
  ahead : ∀ x, H x → (Rowed ends L x.W ∧ Prompted ends x) ∧ Based whole.late.longData x.W ∧ Lacks x.W
  ends : Timed N time (markKeys.map (Ends.Model.cell ·)) 0 ∧ Timed N time [⟨.long, 0, "embedded"⟩] 1 ∧
    Timed N time (wordNames (normWords batch 0 "last/norm")) (3 * Λ + 2) ∧ Timed N time answerNames (3 * Λ + 3) ∧
    ∀ j, Timed N time (turnNames j) (3 * Λ + 4 + j)
  layers : ∀ i, Timed N time (wordNames (normWords batch i "norm1")) (3 * i + 2) ∧ Timed N time [Ends.Model.cell "safeguard/sums" i] (3 * i + 3) ∧
    Timed N time (names i) (3 * i + 4)
  booked : Booked.float "embedding/lines" ⟨.long, 0, "embedding/lines"⟩ [ownedLines, channels] ∧
    Booked.float "last/numbers" ⟨.long, 0, "last/numbers"⟩ [[quantity], [Bfloat.piece]] ∧ Booked.float "last/gain" ⟨.long, 0, "last/gain"⟩ [channels] ∧
    ∀ i < Λ, Booked.float s!"layer{i}/{"numbers1"}" ⟨.long, i, "numbers1"⟩ [[quantity], [Bfloat.piece]] ∧
      Booked.float s!"layer{i}/{"gain1"}" ⟨.long, i, "gain1"⟩ [channels]
  layer : ∀ i < Λ, ∀ n before, Yields (fun x => H x ∧ n.Is i "norm1" "gain1" (streamEx Z batch i) x) (f s!"layer{i}" n before)
    (fun _ => True) (names i) (R i) fun y x => Equals x streamDict y.1 ((streamEx Z batch (i + 1)).val x.W) ∧ noted i x
def Opened (x : Both) : Prop := ((ends.markRules.Hold x.W ∧ ends.patternRules.Hold x.W ∧
  (ends.hotRules ends.byCard "token0" "token1" "token2" "token3").Hold x.W) ∧ TextsCopied ends x ∧ Stepped ends x) ∧
  x.Nil ⟨ends.stored ⟨.long, 0, "embedded"⟩ [.on [Frame.d Z]] - ends.atToken (whole.lineOf "embedding/lines"), 133⟩
def Part (R : ℕ → Known) (i : ℕ) (x : Both) : Prop :=
  ((normRules Z batch i "norm1" "numbers1" (streamEx Z batch i)).Hold x.W ∧ (whole.probeExact i).Hold x.W) ∧ R i x
/-- All that is declared. -/
def Stated (R : ℕ → Known) (x : Both) : Prop := (((Opened x ∧ ∀ i < Λ, Part R i x) ∧
  (normRules Z batch 0 "last/norm" "last/numbers" (streamEx Z batch Λ)).Hold x.W) ∧ Answered x) ∧ ∀ j < ends.turns, Judged j x
/-- The bits, and one output for each turn of the head on clients' slots. -/
def Sent (os : List Model.Output.V) (x : Both) : Prop := ∃ number scored, Scores ends Q.rows scored x ∧
  os = ⟨"reveal", 0, Model.slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩ :: scored ∧
  Is x (rowDict ends) number (toldAt ends x.W)
variable {H N time L Q} [Guarded] [Ended]
theorem After.pure_bind {α β l y S} {k : α → XV β} (h : After l (k y) S) : After l (Pure.pure y >>= k) S := h
omit [Setting] [Booked] in
theorem long_sub : longData Z batch ⊆ whole.late.longData := subset_append_left ..
set_option maxHeartbeats 800000 in
/-- **The schedule** declares all this, and leaves nothing open. -/
theorem After.schedule {names R noted m} (P : Seated ends Q L) (c : Classed ends) (layer : Declares m fun f l => l = [] ∧ Trunk H N time L names R noted f) :
    After [] (schedule.V Q m) fun y l s r => ((Mannered ∧ 0 < ends.patterns) ∧
      ∃ ρ, Sofar N time H l ρ (Stated R) (fun x => Sent Q (outputs y.2) x ∧ ∀ i < Λ, noted i x) y.2) ∧
      s.exact = #[] ∧ s.unchecked = [] ∧ r.tables = [] ∧ r.rules = #[] ∧ r.unhashed = [] := by
  unfold schedule.V; refine .quiet layer fun f T => ?_
  obtain ⟨bE, bN, bG, bL⟩ := T.booked; obtain ⟨t₀, t₁, t₂, t₃, t₄⟩ := T.ends
  refine (Sofar.nil (H := H)).tell (.lift (Does.markRows' P c)) (fun x a _ => (T.ahead x a).1) t₀ le_rfl fun Y l ⟨_, hY⟩ h =>
    h.hash fun marks l h => h.weight bE fun w l G ax h => .assoc <| h.tell (.lines "token0" "token1" "token2" "token3" (D := [(Frame.d Z, channels)])
      .embedding ⟨.long, 0, "embedded"⟩ _ G ax (Dict.valid _) (.one (.head _) .nil)) (fun x _ k => ⟨k.1.2.hot, k.2⟩) t₁ le_rfl fun a l _ h => .pure_bind ?_
  have probes {n i key gain j z x} (a : H x) (y : Y.Is ends x) (k : Normed.V.Is n j key gain z x)
      (e : whole.probedEx i = normedEx Z batch j key gain z) : Probes L Y n i x := ⟨(T.ahead x a).2.1, (T.ahead x a).1.1, y, e ▸ k.tensor⟩
  refine .bind (.forIn (fun i (y : Tensor.V × Closing.V × Option Grid.V × List Plan.V) l => (Summing i y.2.2.1 ∧ outputs y.2.2.2 = []) ∧
    Sofar N time H l (3 * i + 2) (fun x => Opened x ∧ ∀ j < i, Part R j x)
    (fun x => (Y.Is ends x ∧ ∀ j < i, noted j x) ∧ Equals x streamDict y.1 ((streamEx Z batch i).val x.W) ∧ ∀ t ∈ y.2.2.1, x.RowWords (whole.sums (i - 1)) t) y.2.2.2) ?_ ?_) ?_
  · exact ⟨⟨⟨by simp, nofun⟩, rfl⟩, h.congr le_rfl (fun x _ => by simp only [true_and, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]; rfl)
      fun x _ k => ⟨⟨k.1.1.2, nofun⟩, k.2.equals (spells_tok (by amid) (.one (.head _) .nil)), nofun⟩⟩
  · rintro i _ hi ⟨a, made, sums, plans⟩ l ⟨⟨sm, o⟩, h⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi; simp only [length_range, getElem_range] at lt ⊢
    obtain ⟨u₀, u₁, u₂⟩ := T.layers i
    refine h.tell (.norm i "norm1" "numbers1" "gain1" _ (bL i lt).1 (bL i lt).2) (fun x a k => ⟨(T.ahead x a).2.1.mono long_sub, k.2.1⟩) u₀ le_rfl
      fun n l _ h => .quiet (Declares.closeAfter.mono fun _ _ e => ⟨e, trivial⟩) fun _ _ => .assoc <| h.tell (.probed lt.le sm)
      (fun x a k => ⟨probes a k.1.1.1 k.2 (if_pos lt), k.1.2.2⟩) u₁ le_rfl fun t l ht h => .pure_bind <| h.tell (T.layer i lt n made) (fun x a k => ⟨a, k.1.2⟩) u₂ le_rfl
      fun y l _ h => h.plan fun p l e h => .pure fun _ _ => ⟨_, rfl, ⟨⟨by simp, by simpa using ht⟩, by simpa [e] using o⟩,
        h.congr le_rfl (fun x _ => by simp only [Nat.forall_lt_succ_right, Part, and_assoc]) fun x _ k => ⟨⟨k.1.1.1.1.1,
          Nat.forall_lt_succ_right.2 ⟨k.1.1.1.1.2, k.2.2⟩⟩, k.2.1, by simpa using k.1.2⟩⟩
  rintro ⟨a, made, sums, plans⟩ l ⟨⟨sm, o⟩, h⟩; simp only [length_range] at sm o h
  refine h.tell (.norm 0 "last/norm" "last/numbers" "last/gain" _ bN bG) (fun x a k => ⟨(T.ahead x a).2.1.mono long_sub, k.2.1⟩) t₂ le_rfl
    fun n l _ h => (h.congr le_rfl (fun _ _ => .rfl) fun x a k => And.intro (And.intro (probes a k.1.1.1 k.2 (if_neg (lt_irrefl _))) k.1.2.2) k.1.1.2).tell
      (.answers P c hY sm) (fun x a k => ⟨k.1, (T.ahead x a).2.2⟩) t₃ le_rfl fun (next, chosen, clear, bits) l hc h => ?_
  have even (p : M.terms.prompted.isSome) : M.slots % 2 = 0 := let ⟨f, e⟩ := Option.isSome_iff_exists.1 (hY.2.2.1.trans p); (hY.2.2.2 f e).1
  dsimp only; erw [turns_eq (E := ends) even]
  obtain ⟨R₁, eR, K, eK, h⟩ : ∃ R₁, R₁ = _ ∧ ∃ K, K = _ ∧ Sofar N time H l _ R₁ K plans := ⟨_, rfl, _, rfl, h⟩
  refine .bind (.forIn (fun j (y : List Plan.V × List Grid.V) l => ∃ scored, (outputs y.1 = (if j = 0 then [] else [⟨"reveal", 0, Model.slot, [], [("verdict", 0, bits)]⟩]) ++ scored ∧
    (j = 0 → scored = [])) ∧
    Sofar N time H l (3 * Λ + 4 + j) (fun x => R₁ x ∧ ∀ i < j, Judged i x)
      (fun x => K x ∧ Forall₂ (Scored ends · Q.rows · x) ((range j).filter (ends.first · < clientSlots)) scored) y.1) ?_ ?_) ?_
  · exact ⟨[], ⟨o, fun _ => rfl⟩, h.congr le_rfl (by simp) fun _ _ k => ⟨k, .nil⟩⟩
  · rintro j _ hj ⟨plans, earlier⟩ l ⟨scored, ⟨o, none⟩, h⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hj; simp only [length_map, length_range, getElem_map, getElem_range] at lt ⊢
    refine h.tell (.judge lt hc) (fun x _ k => have k := eK ▸ k.1; ⟨k.1.1.1, k.2.1⟩) (t₄ j) le_rfl fun y l one h => h.plan fun p l e h =>
      .pure fun _ _ => ⟨_, rfl, scored ++ y.2.2, ⟨?_, nofun⟩, h.congr le_rfl (fun x _ => by simp only [Nat.forall_lt_succ_right, and_assoc]) fun x _ k => ⟨k.1.1, ?_⟩⟩
    · have z : ends.first j = 0 ↔ j = 0 := ⟨fun e => by
        cases j; · rfl
        have := Ends.Model.first_lt (S := ends) S.slots (Fit.head (E := ends)).2.2 (Nat.lt_of_succ_lt lt); omega, fun e => by rw [e, Ends.Model.first_zero]⟩
      simp only [outputs, flatMap_append, flatMap_singleton, e, z] at o ⊢; rw [o]; split <;> simp_all
    · rw [range_succ, filter_append]; refine rel_append k.1.2 ?_; split at one
      · rw [length_eq_zero_iff.1 one, filter_cons_of_neg (by simpa)]; exact .nil
      · obtain ⟨_, u⟩ := length_eq_one_iff.1 one; rw [u, filter_cons_of_pos (by simp; omega)]; exact .cons (k.2 _ (u ▸ .head _)) .nil
  rintro ⟨plans, earlier⟩ l ⟨scored, ⟨o, -⟩, h⟩; simp only [length_map, length_range] at o h
  obtain ⟨_, some, -⟩ := Ends.Model.turn_of (S := ends) (Fit.head (E := ends)).2.2 S.slots
  refine .quiet (P := fun _ => True) (fun _ _ _ c _ => .pure ⟨[], ⟨.nil le_rfl, .nil ⟨rfl, rfl, rfl, rfl⟩, c⟩, rfl, trivial⟩) fun _ _ =>
    .quiet (P := fun _ => True) (fun _ _ _ c _ => .pure ⟨[], ⟨.nil le_rfl, .same nofun, c⟩, rfl, trivial⟩) fun _ _ =>
    h.plan fun p l e h s r n a b => Gives.require.bind (f := fun _ => Pure.pure ((_, s), r)) fun _ _ le z => .pure ⟨[], ⟨.nil le, .same nofun, a⟩,
      ⟨⟨‹_›, hY.1⟩, _, (append_nil l).symm ▸ h.congr le_rfl (fun _ _ => by rw [eR]; rfl) fun x _ k => ?_⟩, by simpa [and_comm, and_assoc, and_left_comm] using z⟩
  obtain ⟨number, u, v⟩ := (eK ▸ k.1).2.2
  exact ⟨⟨number, scored, k.2, by simpa [e, if_neg (Nat.zero_lt_of_lt some).ne', ← u] using o, v⟩, (eK ▸ k.1).1.2⟩
end Readable.Direct.Dy
