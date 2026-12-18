-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsToldAll.lean: card 7 between cards 13 and 14. -/
import KL.CardsToldMore
import KL.SaysToldBack
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends
open StatementLanguage hiding Model Meaning Term
variable {X : Further} {T T' : Papers} {L L' : Setup} {whole : String}
theorem stocked {E} (h : stock E) : E.flags = 8 ∧ (List.range 8).map (detector E · |>.1) = usual := by
  obtain ⟨a, b, c⟩ := of_decide_eq_true h; have f : E.flags = 8 := by simp [Model.flags, Model.upper, a, b, c]
  exact ⟨f, by simp [List.range_succ, detector, Model.polls, Model.upper, a, b, f, usual]; decide⟩
theorem named {E E'} (s : stock E) (h : guarded E = X.pattern E') : X.all.map (·.1) = usual := by
  simp only [guarded, pattern, safeguardsNode, Term.node.injEq, List.cons.injEq, Prod.mk.injEq, Term.list.injEq, true_and, (stocked s).1] at h
  have := congrArg (List.map fun | .node _ ((_, .text x) :: _) => x | _ => "") h.2.1; rw [List.map_map, List.map_map] at this
  exact this.symm.trans (.trans (List.map_congr_left fun b _ => by dsimp only [Function.comp]; split_ifs <;> rfl) (stocked s).2)
theorem takes_low (b : X.takes T L whole) : X.low ∧ X.top + 1 = T.terms.bits + T.terms.prompted.isSome.toNat ∧ X.classes = T.terms.prompted.isSome := by
  unfold takes at b; split_ifs at b <;> replace b := of_decide_eq_true b; swap; · exact b.2.2.2.1.2.2
  have := b.2.2.2.2.1.2.2; rw [this.2.2.1]; exact ⟨this.1, this.2.1, this.2.2.2⟩
theorem takes_outer (b : X.takes T L whole) : (∀ p ∈ X.shown.map (Policy.named X.flags) ++ X.policy.toList, p.names ⊆ X.all.map (·.1)) ∧ X.outer := by
  unfold takes at b; split_ifs at b <;> replace b := of_decide_eq_true b; exacts [b.2.2.2.2.1.imp_right (·.1), b.2.2.2.1.imp_right (·.1)]
theorem takes_top (b : X.takes T L whole) : X.classes = false ↔ T.terms.prompted = none := by simp [(takes_low b).2.2]
/-- A text whose part on the safeguard is that of the stock safeguard shows all bits under card 14 too, and has no classifier. -/
theorem shows_all {whole'} (st : ∀ P ∈ pair T L, stock P.ends) (a : Says.states T L whole ∨ Menu.states T L whole) (b : X.takes T' L' whole')
    (same : printed (guardPart (if Says.states T L whole then stated T L whole else Menu.stated T L whole)) = printed (guardPart (X.said T' L' whole'))) : (X.classes = false ∧ T'.terms.bits = 8) ∧ ∀ v < 2 ^ 8, X.share X.place v = v := by
  have low := takes_low b; have own := (takes_outer b).2.2
  have head (T L) : ∃ P, (pair T L).head? = some P := ⟨_, List.head?_eq_some_head (List.length_pos_iff.1 Lineup.length_members.1)⟩
  obtain ⟨P, p⟩ := head T L; obtain ⟨P', p'⟩ := head T' L'
  obtain ⟨s, g, l⟩ : let S := guardPart (if Says.states T L whole then stated T L whole else Menu.stated T L whole); Legible S ∧ S.safeguards = guarded P.ends ∧ S.bitsShown.take 2 = [.bits, .batchBound] := by
    split_ifs with y
    exacts [⟨(of_decide_eq_true y).1.2.1.2.2.1, congrArg (Option.elim · _ _) p, rfl⟩, ⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 (a.resolve_left y)).1).2.1.2.2.1, congrArg (Option.elim · _ _) p, rfl⟩]
  obtain ⟨s', g', l'⟩ : let S := guardPart (X.said T' L' whole'); Legible S ∧ S.safeguards = X.pattern P'.ends ∧ S.bitsShown = (X.statement T' L' "").bitsShown.filter (· ∉ [.otherLengthClasses, .mode]) := by
    unfold takes at b; unfold said; split_ifs at b ⊢ <;> replace b := of_decide_eq_true b
    exacts [⟨b.1.2.1.2.2.1, congrArg (Option.elim · _ _) p', by unfold classed; generalize X.statement T' L' "" = S; rfl⟩, ⟨b.1.2.1.2.2.1, congrArg (Option.elim · _ _) p', rfl⟩]
  have e := congrArg Statement.toTerm (s.guards s' same); generalize guardPart _ = S, guardPart _ = S' at *
  simp only [Statement.toTerm, statementNode, Term.node.injEq, List.cons.injEq, Prod.mk.injEq, Term.listOf_eq, Term.list.injEq, true_and, g, g', l'] at e
  obtain ⟨u, no⟩ := low.1.1 (named (st P (List.mem_of_mem_head? p)) e.2.2.2.1)
  have tp : X.top = 7 := congrArg (·.2) (Option.some.inj (List.getLast?_concat.symm.trans (congrArg List.getLast? u)))
  refine ⟨⟨no, by have := low.2.1; rw [tp, ← low.2.2, no] at this; exact this.symm⟩, ?_⟩
  have t := congrArg (List.take 2) e.2.2.2.2.2.2.2.2.1; rw [← List.map_take, l] at t
  have w : X.shown = X.names.map (·.1) ∧ X.policy = none := by rw [statement] at t; cases y : X.policy <;> by_cases z : X.shown = X.names.map (·.1) <;> simp [y, z, Learned.toTerm] at t ⊢
  have all (f : String → Bool) : X.bits f = X.all.map (f ·.1) := by
    rw [Further.all, List.map_append, List.forall_mem_append] at own
    rw [Telling.bits, w.1, List.map_congr_left (g := f) fun x m => congrArg (Policy.holds f) (own.1 x m)]; simp [w, Further.all]
  simp only [Telling.share, all, place, u, tp]; decide +kernel
theorem all_bits : ∀ P ∈ pair T L, P.ends.flags = P.ends.bits := by
  unfold pair pairAt Setup.members; generalize (L.laid.length == 3) = three, unshared T L = B, T.terms.toManner = q, L.lineup = U
  exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun S m => rfl, by cases U <;> first | exact List.forall_mem_singleton.2 rfl | exact List.forall_mem_nil _⟩
/-- The highest bit is the mark of a piece. -/
theorem told_top {E m N r v} (h : Told (Says.guards E) m N r v) : v < 2 ^ E.flags ∧ (v.testBit (E.flags - 1) ↔ r.piece) := by
  obtain ⟨bits, b, rfl⟩ := h; rw [bits_eq rfl] at b; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 b
  have f : E.many + 1 < E.flags - 1 := by unfold Model.flags Model.upper; omega
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i k => by rw [number_bit, List.getD_eq_default _ _ (by simpa)]; rfl, ?_⟩
  rw [number_bit, List.getD_eq_getElem _ _ (by simp; omega)]; simp [detector, show ¬E.polls (E.flags - 1) by unfold Model.polls; omega, f.ne', (Nat.lt_of_succ_lt f).ne', Detector.bit]
theorem takes_mark (b : X.takes T L whole) {w s p r v} (F : (pairMeaning T L).Format w) (V : (request p r).Valid T.terms) (h : (pairMeaning T L).IsRight w s p r v) : v < 2 ^ T.terms.bits ∧ (v.testBit (T.terms.bits - 1) ↔ (request p r).piece) := by
  have len := @valid_room _ _ (Says.rows T L) V; unfold takes at b; split_ifs at b <;> replace b := of_decide_eq_true b
  · obtain ⟨P, D, U, k⟩ := Menu.reads b.2.1 w F
    have q : T.terms.question ≠ 0 := by have h := b.2.1; unfold Menu.suits at h; rw [U] at h; exact (of_decide_eq_true h).1.2.2.1
    generalize Menu.held D _ _ = x at k; obtain ⟨_, -, -, -, -, -, -, -, k⟩ := k
    exact told_top (k s p r v h ⟨V.1.trans V.2.1, len q b.2.2.2.1.2⟩)
  obtain ⟨-, ⟨u, -⟩, few, -, each⟩ := b; obtain ⟨⟨⟨_, m, F⟩, _⟩, _⟩ := F; obtain ⟨_, n, h⟩ := h; cases Option.mem_unique m n
  obtain ⟨P, e, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m); obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨_, -, -, -, -, -, -, k⟩ := (reads u).get i ((reads u).length_eq ▸ i) _ F; have z := (each _ (List.getElem_mem i)).2.2.2.1.2.2.1
  replace len := len (of_decide_eq_true u).1.2.2.1 few.2.2.1; rw [← z.1] at len
  have y := (of_decide_eq_true u).2.1 _ (List.getElem_mem i)
  exact z.2.2 ▸ told_top ((Model.hearing_cool V.2.2.1 ▸ k _ p r _ h ⟨V.1.trans V.2.1, len.trans_eq y.2.2.2.2.symm⟩ :) y.2.2.2.1)
/-- So do two texts with one part on the safeguard. -/
theorem echo_eq {X' : Further} {whole' k k'} (a : X.echoed T L whole k) (b : X'.echoed T' L' whole' k') (same : printed (guardPart (X.said T L whole)) = printed (guardPart (X'.said T' L' whole'))) :
    (X.classes = X'.classes ∧ X.toTelling = X'.toTelling) ∧ (X.top = X'.top → X.voice = X'.voice ∧ X.share X.place = X'.share X'.place) := by
  replace a := (of_decide_eq_true a).1; replace b := (of_decide_eq_true b).1; rw [← same] at b; generalize printed _ = g at a b
  have tell {X Y : Further} (e : X.voice.1 = Y.voice.1) : X.toTelling = Y.toTelling := e
  refine ⟨⟨(congrArg (·.2.2.2) a).trans (.trans rfl (congrArg (·.2.2.2) b).symm), tell ((congrArg (·.1) a).trans (.trans rfl (congrArg (·.1) b).symm))⟩, fun top => ?_⟩
  have h : (ofText T L g k).top = (ofText T' L' g k').top := (congrArg (·.2.2.1) a).symm.trans (top.trans (congrArg (·.2.2.1) b))
  have v : X.voice = X'.voice := by
    rw [a, b]; revert h; unfold ofText ofWith voice; dsimp only; generalize Ends.padded (min 2 T.terms.test.patterns) _ = x; generalize Ends.padded (min 2 T'.terms.test.patterns) _ = y
    intro h; obtain rfl : x = y := by omega
    rfl
  refine ⟨v, ?_⟩
  have e := tell (congrArg (·.1) v); have n : X.names = X'.names := congrArg (·.2.1) v
  rw [show X.place = X'.place by unfold place all; rw [n, top, show X.last = X'.last from congrArg (·.last) e], e]
end KL.Says.Further
