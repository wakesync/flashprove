-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Tie.Base
import Proofs.Tie.Record

/-! The safeguard bits of a slot are as many as the text reveals. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Tie
open Statements Proofs.Front

theorem number_lt : ∀ l : List Bool, KL.Says.number l < 2 ^ l.length
  | [] => Nat.one_pos
  | a :: l => by have := number_lt l; have := a.toNat_le; simp only [KL.Says.number, List.foldr, List.length_cons, pow_succ] at *; omega

theorem apart_le {α} (p q : α → Bool) (no : ∀ x, p x → ¬ q x) : ∀ l : List α, (l.filter p).length + (l.filter q).length ≤ l.length
  | [] => le_rfl
  | a :: l => by
    have := apart_le p q no l; have := no a
    cases e : p a <;> cases f : q a <;> simp_all <;> omega

theorem flat_le {α β} (f : α → List β) (n : α → ℕ) : ∀ l : List α, (∀ a ∈ l, (f a).length ≤ n a) → (l.flatMap f).length ≤ (l.map n).sum
  | [], _ => le_rfl
  | a :: l, k => by
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (k a (.head _)) (flat_le f n l fun b m => k b (.tail _ m))

theorem fewBits (s : Statements.Spec) (W G r) : (s.record tensorReaders).bits W G r < 2 ^ (s.record tensorReaders).bitCount := by
  refine (Nat.ofDigits_lt_base_pow_length Nat.one_lt_two fun d m => ?_).trans_le (Nat.pow_le_pow_right Nat.two_pos ?_)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 m; exact b.toNat_lt
  rw [List.length_map, List.length_append]
  refine Nat.add_le_add_right ((flat_le _ (·.reveal.length) _ fun B _ => ?_).trans_eq ?_) 1
  · rw [List.length_map, List.length_append]
    refine (apart_le _ _ (fun y a b => ?_) _).trans ?_
    · exact (of_decide_eq_true a).1 (of_decide_eq_true b)
    · rw [KL.Eval.ConstraintSet.revealed, List.length_map]; exact List.length_filter_le ..
  · exact congrArg List.sum (List.map_map ..)

theorem committable (V : ParsedVerifierDescription) : V.FixNothing ∨ Nonempty V.iop.Weights := .inl fun _ _ => rfl

section
open KL KL.Final KL.Klv KL.Bridge KL.Ends
variable (setup : Final.Setup)

/-- With the stock safeguard a verdict has eight bits. -/
theorem stock_lt (bare : setup.further = none) (usual : ∀ P ∈ pair setup.schedules setup.layout, Says.stock P.ends) (m w g texts slot) : setup.wholeVerdict m w g texts slot < 256 := by
  have eight P k := (Says.Further.stocked (usual P k)).1
  have road := Proofs.Verdicts.route setup
  obtain ⟨_, n, -⟩ := w.plain.2.2.1.1
  obtain ⟨P, n, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n)
  obtain ⟨h, at', all⟩ := Final.Proof.honest_of setup n
  have p := eight P (List.mem_of_getElem? n)
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, X, _ | _⟩, yes, listed⟩ := setup
  · refine Eq.trans_lt (congrArg (Option.elim · 0 _) at') ?_
    exact (all ..).1.trans_eq (congrArg (2 ^ ·) p)
  cases bare
  have wide : T.spans ≠ 0 := by
    cases road with
    | whole no => cases no
    | behind _ _ _ no => cases no
    | packed _ a => have : 32 ≤ T.spans := a; omega
  show ((Says.Further.wholes T L m)[L.branch w.1]?).elim 0 (· w.tensors (g.tensors w) texts slot) < 256
  rw [Says.Further.wholes_eq _ wide]
  cases e₀ : (Bridge.verdicts T L m)[L.branch w.1]?; · exact Nat.zero_lt_succ _
  obtain ⟨_, e, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e₀)
  generalize w.tensors = w', g.tensors w = g'
  clear at' n all p e₀
  rw [Option.elim_some]
  obtain e | e := List.mem_append.1 e
  · obtain ⟨q, k, rfl⟩ := List.mem_map.1 e
    obtain ⟨S, j, e⟩ := honesty_mem _ _ k
    refine (Model.verdict_lt ..).trans_eq ?_
    rw [e]
    exact congrArg (2 ^ ·) (eight (S.at (unshared T L) T.terms.toManner).player (List.mem_append_left _ (List.mem_map_of_mem j)))
  obtain e | e := List.mem_append.1 e <;> obtain ⟨W, k, rfl⟩ := List.mem_map.1 e <;> replace k := Option.mem_toList.1 k
  · refine (W.verdict_lt ..).trans_eq (congrArg (2 ^ ·) (?_ : W.ends.flags = 8))
    revert eight k; dsimp only [Bridge.pair, Bridge.pairAt, Bridge.Setup.members]
    cases L.lineup <;> intro eight k <;> cases k
    exact eight _ (List.mem_append_right _ (.head _))
  · refine (W.verdict_lt ..).trans_eq (congrArg (2 ^ ·) (?_ : W.ends.flags = 8))
    revert eight k; dsimp only [Bridge.pair, Bridge.pairAt, Bridge.Setup.members]
    cases L.lineup <;> intro eight k <;> cases k
    exact eight _ (List.mem_append_right _ (.head _))

variable [KL.Final.Intake] {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Dsl.Inputs} (tie : inputs.Ties setup.schedules setup.layout text)

include tie in
theorem revealed_le : inputs.guards.revealed.length ≤ (inputs.read.blocks.map (·.reveal.length)).sum + 1 := by
  obtain ⟨_, _, _, sits⟩ := tie.sits
  obtain ⟨-, -, each, told, -⟩ := of_decide_eq_true sits
  rw [← tie.seated.1.2.1]
  refine (congrArg List.length told).trans_le ?_
  rw [List.length_append]
  refine Nat.add_le_add_right (flat_le _ _ _ fun t u => ?_) 1
  have free : "flag" ∉ t.items.map (·.1) := (of_decide_eq_true (each t u)).2.1.2.1
  rw [Eval.told, List.length_append, List.length_map, List.length_map]
  refine le_trans (Nat.add_le_add_left ?_ _) (apart_le _ (· = "flag") (fun x a b => ?_) t.reveal)
  · unfold Dsl.Constraints.toldFlag
    by_cases c : "flag" ∈ t.reveal
    · exact (Option.length_toList_le ..).trans (List.length_pos_of_mem (List.mem_filter.2 ⟨c, decide_eq_true rfl⟩))
    · simp [c]
  · obtain rfl := of_decide_eq_true b
    obtain ⟨y, e, -⟩ := (Option.any_eq_true ..).1 a
    obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e
    exact free (List.mem_map.2 ⟨("flag", y), (List.mem_filter.1 (show _ ∈ t.bits from e ▸ List.mem_append_right _ (.head _))).1, rfl⟩)

include read tie in
theorem shown_lt (m w g texts slot) : setup.shown (setup.wholeVerdict m w g texts slot) < 2 ^ inputs.guards.revealed.length := by
  obtain ⟨⟨told, -⟩, stock⟩ := tie.reveals
  have st := read.stated; unfold PublicFiles.shown; split_ifs at st with plain
  · obtain ⟨⟨-, usual⟩, states⟩ := of_decide_eq_true plain
    have few := stock_lt setup st usual m w g texts slot
    have := stock usual (states.imp (fun k => (overTheStatement setup st text k).1.2.1.1) fun k => (overTheStatementOfAClass setup st text k).1.2.1.1) _ few
    rw [st]
    exact this.symm.trans_lt ((number_lt _).trans_eq (by rw [List.length_map]))
  obtain ⟨⟨X, a⟩, f⟩ := Option.ne_none_iff_exists'.1 st.1
  obtain ⟨u, v, -⟩ := Entry.further_some (st.2.symm.trans f); cases u; dsimp only at v; subst v; rw [f]
  refine (number_lt _).trans_eq (congrArg (2 ^ ·) ?_)
  have := congrArg List.length told
  simp only [List.length_append, List.length_map] at this
  refine Eq.trans ?_ this
  exact (List.length_append ..).trans (congrArg₂ _ ((List.length_append ..).trans (congrArg₂ _ (List.length_map _) (List.length_map _))) rfl)
end

theorem few [KL.Final.Intake] {s par files V} (passes : checkVerifierDescription s par files) (is : Is files V) (p w g texts slot) :
    V.iop.bitsAt p w g texts slot < 2 ^ (s.record tensorReaders).bitCount := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is p.1
  have pos := Nat.two_pow_pos (s.record tensorReaders).bitCount
  dsimp only [ParsedVerifierDescription.iop]
  unfold withSecrets
  split; swap; · exact pos
  cases KL.Final.PublicFiles.readPlaces _ _; · exact pos
  dsimp only [Option.elim_some, KL.Final.PublicFiles.shownAt]
  split; · exact pos
  exact (shown_lt _ read tie ..).trans_le (Nat.pow_le_pow_right Nat.two_pos ((revealed_le _ tie).trans_eq (by rw [e]; rfl)))

end Proofs.Tie
