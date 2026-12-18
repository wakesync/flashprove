-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover of a commit proof with vacancies, up to the delegation. -/
import Mixed.CommitVacant
import Direct.HonestFormatText
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open Finset Model Format
variable [Setting] [M : Mixed] {A : Aim} {f : Frame} {oracles : List (List Shape × Readable.Kept)} {format : (String → Atom.V) → StateT Format.V V Unit}
  {C E : Values → Prop} {weight : String → Atom.V}
local notation "c" => cardCount
theorem hooks_honest {a light y d₀ oracle} (h : Tenanted weight) (cards : c = M.cards) (takes : @Taking _ A.walk (Firm a light y) d₀)
    (zero : ∀ x, a.L.good x → Vacates (vacancies.V weight) (weight "all/tenants") (a.L.tables x)) :
    @Hooks _ A.walk d₀ (Firm a light y) (Firm a light y) (joinVacancies.V weight oracle) := letI := A.judge; letI := A.walk; fun d _ r n =>
  goes_joinVacancies Firm.floor h cards (takes.near n) (fun _ _ _ _ => id) fun _ _ _ g =>
    Walk.mono (g.idle fun _ u => hp_wp (wp_mono wp_drawFolds_all fun _ _ ⟨⟨_, _, e⟩, k⟩ => ⟨rfl, e ▸ (Gains.refl u).to_at .., k⟩)) fun _ _ k =>
      ⟨k.1, k.2.congr fun x p => by rw [k.1.zero ((h.naught cards).2 fun q m => zero x p q (List.mem_of_mem_filter m)), add_zero]⟩
theorem delivers_vacant {limbs} (st : StatesVacating f oracles format C E) (cards : c = M.cards ∧ f.cards = M.cards) (some : 0 < limbs) :
    Delivers f limbs (fun w => C w ∧ E w) (proveFormat.V f (plainly oracles) format joinVacancies.V) :=
    fun A i o s L sure holds right ⟨id, length, rand, many⟩ known copy only => by
  let _ := A.judge; let _ := A.walk; let r : Meanings → F := 0
  have limbs := some.trans_eq many.symm
  refine hp_toDelegation ?_
  rw [Goes, proveFormat_with]
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_of (st.sure (Led.start sure).state) fun x s₁ ⟨g, q, lodged⟩ => ?_))))))
  have k := (Led.start sure).gains g
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (hp_frontFrom (P := (· = x.1)) (.pure ⟨q, rfl⟩) cards.1 k.sure (fun h h' e => by
    unfold Ledger.matrix; rw [← id, known.2.2 h h' e]) (right · · |>.1) copy only)
    fun y ⟨o', s'⟩ L' ⟨F, own⟩ => ?_)))))
  rw [← own] at lodged; generalize x.2.1 = weight at lodged
  have q := F.stated; obtain ⟨given, good⟩ := q.fine
  have same := stack_same F.stacks 0
  let a : Spot' := ⟨.start 0 i o' s', L', 0⟩; let I := Firm a False fun _ _ => r
  have stands := Front.stands (I := I) (w := (a.w, a.L)) (oracles := plainly oracles) (y := y) (least := 0)
    (r := fun θ => 0 + ((treesOf y.1.2 y.2.2.1.1 y.2.2.1.2).map fun q => allWorth c (q.2.map (·.1)) (gapLeaves y.2.2.1.1 (entriesOf y.1.2 θ))).sum)
    (by
      rw [List.zip_map_left]
      refine List.forall_mem_map.2 fun p m => have k := q.kept _ (List.of_mem_zip m).1
        (supplies_kept k.1 (by rw [k.2]; exact limbs.trans_eq same.2.symm) fun x D μ u => ?_).takes
      have u := (F.allows x D μ u).1
      suffices e : L'.tables x p.2 = held _ _ from ⟨fun _ => e ▸ held_first, fun _ => e ▸ held_units⟩
      rw [(F.right x u.path).2 p m, k.2, cards.2, ← cards.1, ← length]; unfold Ledger.matrix stackLimbs stackRows
      rw [← rand, ← id, ← known.2.1.value u, ← same.1]; rfl)
    (supplies_words F.words).takes
  have numbers : (y.1.1.zip ((plainly oracles).map (·.2))).map (·.1) = y.1.1 := List.map_fst_zip (by simp [q.length])
  have trees := claims_treesOf (I := I) Firm.floor good F.pointed F.topped
  refine hp_mono (goes_hooked (J := fun _ _ => I) (r := 0) (idle := fun m => ∀ o s L, ∃ facts, Serves A m o s L 0 0 facts)
    (fun _ _ => ⟨fun ts w _ _ b g => ?_, trees.1, fun _ b _ _ _ g => Walk.mono (g.pass (b ..).choose_spec nofun) fun _ _ => And.right,
      fun _ _ _ g => Walk.mono (g.pass serves_flush nofun) fun _ _ => And.right⟩)
    (fun l _ due later sub _ d _ _ _ k => (goes_descend (I := I) (wholes := []) Firm.floor (fun a m => have h := good.rules a (Array.mem_toList_iff.1 (sub m))
      ⟨h.axes.1, fun v m => ⟨h.axes.2.2 v m, (h.axes.2.1 v m).2⟩, h.terms⟩) nofun (fun _ _ k => (k.ne rfl).elim)
      (fun b m R z => Firm.joins fun x g => z _ ((F.right x (F.le.path g.1)).1.rules b (Array.mem_toList_iff.1 (sub m)))) k).mono fun _ _ _ q => ⟨q.1, q.2.1⟩)
    (fun _ _ _ => hooks_honest lodged.toTenanted cards.1 stands.1 fun x g => (lodged.means _ _ (F.right x (F.le.path g.1)).2).2 (right x (F.le.path g.1)).2)
    (fun p m _ _ _ => ⟨_, Exact.serves (exact_close ?_) fun _ _ _ q => ⟨by rw [q.2], by rw [q.1]⟩⟩) (fun _ _ _ _ => ⟨_, Exact.serves exact_closeWords fun _ _ _ q => ⟨by rw [show _ = _ from q.2], q.1 ▸ rfl⟩⟩)
    (numbers.symm ▸ q.apart) (List.forall_mem_map.2 fun p m => numbers.symm ▸ F.all _ (List.of_mem_zip m).1)
    (stands.2 (.start (base_start F.sure F.tables) ((Spot'.claim_empty All.empty_start).2 fun x D μ u v => ?_)))) ?_
  · obtain ⟨_, p, -⟩ := _root_.id g; have e := leaves_after p.after
    refine g.serves (serves_descendTrees (fun t m => (b t m).1) (e ▸ F.leaves.mono p.after.le)) fun _ _ _ ts' _ _ _ k =>
      ⟨nofun, _, fun x _ _ _ _ _ => ?_, fun u => ⟨k, u⟩⟩
    rw [e, allWorth_congr (fun t m => (b t m).2) (F.gaps x), allWorth_congr (fun t m => ?_) (F.gaps x), add_right_comm]
    obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m
    exact ((List.forall₂_iff_get.1 k.1).2 n (k.1.length_eq ▸ lt) lt).2.2.2.2.1 ▸ (b _ (List.get_mem ..)).2
  · simp only [List.map_map] at m; obtain ⟨_, -, e⟩ := List.mem_map.1 (List.of_mem_zip m).2; exact e ▸ rfl
  · rw [trees.2, zero_add]; exact F.holds x D μ u.1 v _ ((holds_gains (sure.fine x D μ (F.allows x D μ u.1).1).1 g).2
      ((add_zero (_ : Direct.F)).symm ▸ holds x D μ (F.allows x D μ u.1).1))
  rintro ⟨_, d⟩ v _ ⟨-, k⟩ e e'
  obtain ⟨ν, p, b, k⟩ := Firm.exit k e
  have far := F.toBeyond.after b.sure p.after
  exact ⟨p.i, { far with allows h D μ u := have q := far.allows h D μ u; ⟨q.1, later_trans (fine_gains (sure.fine h D μ q.1).1 g).2 q.2⟩ }, fun x g => ⟨ν x, fun D μ u z => (Spot'.claim_empty e').1 k x D μ ⟨u, fun n m _ => z n m⟩ g.2⟩⟩
end Readable.Direct
