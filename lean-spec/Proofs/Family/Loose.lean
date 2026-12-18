-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.Multiples

/-! Lines through two secrets, for formats that leave one tensor free. -/

noncomputable section
open scoped Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Multiples
section
open KL KL.Spec KL.Klv KL.Bridge KL.Ends KL.Final
/-- The entry may be 0 or 1, and is small. -/
def Loose (F : Tensors → Prop) (key : String) (l : List ℕ) : Prop := ∀ T, F T → T 0 key l ≠ 2 ^ 100 ∧
  ((∀ i k l, 2 * |T i k l| < prime) → ∀ b : Bool, ∃ T', (∀ i k l, 2 * |T' i k l| < prime) ∧ F T' ∧ T' 0 key l = b.toNat)
/-- No rule reads these numbers in bf16. -/
def unread (sets : List Among) (R : Rules) (D : Spec.Data) (key : String) : Bool := let n : Nm := ⟨.weight, 0, key⟩; let own := sets.filter fun q => q.layer = 0 ∧ q.key = key
  R.only (· ≠ n) ∧ (∀ q ∈ D, q.1 ≠ n) ∧ (∀ q ∈ own, q.has 0 ∧ q.has 1) ∧ ∃ q ∈ own, vals (fun _ => 0) q.ixs = [0]
theorem loose {sets R D key} (h : unread sets R D key) : Loose (fun w => (∀ q ∈ sets, q.Holds w) ∧ R.Passes D w) key [0, 0] := by
  obtain ⟨only, data, has, q, m, zero⟩ := of_decide_eq_true h
  rintro _ ⟨s, W, B, rfl, H⟩
  refine ⟨fun e => ?_, fun small b => ?_⟩
  · obtain ⟨m, k⟩ := List.mem_filter.1 m; obtain ⟨x, y⟩ := of_decide_eq_true k
    have := (s q m).limbs ok_zero 0 (by decide); rw [x, y, zero] at this; exact absurd (e ▸ this :) (by decide)
  let V : World := fun n => if n = ⟨.weight, 0, key⟩ then fun l => limbOf b.toNat (l.getLastD 0) else W n
  have few n l : 2 * |V n l| < prime := by
    unfold V; split; swap; · exact B.small ..
    exact (mul_lt_mul_of_pos_left (abs_limbOf (b.toNat_le.trans_lt (by decide)) _) two_pos).trans (by decide)
  refine ⟨V.weights, fun _ _ => few _, ⟨fun q m e o => ?_, V, ⟨few, fun q m l u => (congrFun (if_neg (data q m)) l).trans (B.data q m l u)⟩, rfl,
    H.alike (fun n k => if_neg (of_decide_eq_true k)) only⟩, (congrFun (if_pos rfl) _).trans (by cases b <;> rfl)⟩
  by_cases k : q.layer = 0 ∧ q.key = key
  · have := has q (List.mem_filter.2 ⟨m, decide_eq_true k⟩)
    exact ⟨b.toNat, b.toNat_le.trans_lt (by decide), by cases b; exacts [this.1, this.2], fun h _ => by simp [World.weights, V, k]⟩
  · simpa only [World.weights, V, Nm.mk.injEq, true_and, if_neg k] using s q m e o
theorem either [Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (onto : pairOnto setup.schedules setup.layout = [])
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {key l u} (free : ∀ P ∈ (pair setup.schedules setup.layout)[0]?, Loose P.branch.Format key l)
    (f : u ∈ freed (setup.layout.laid.getD 0 []) ∧ u.n = ⟨.weight, 0, key⟩ ∧ List.Forall₂ (· ≤ ·) l (tops u.axes)) (b : Bool) :
    ∃ w : setup.Weights, tensors .weight (setup.layout.laid.getD 0 []) w.1 0 key l = b.toNat := by
  obtain ⟨z, e⟩ := pair_blank _ _ made.2 0 Lineup.length_members.1
  obtain ⟨P, first⟩ : ∃ P, P ∈ (pair setup.schedules setup.layout)[0]? := ⟨_, List.getElem?_eq_getElem Lineup.length_members.1⟩
  obtain ⟨_, mb, old⟩ := z.1.2.2.1.1
  rw [e, List.getElem?_map, show (pair setup.schedules setup.layout)[0]? = _ from first] at mb; cases mb
  obtain ⟨T, small, new, is⟩ := (free P first _ old).2 (fun _ _ _ => least_small prime_eq _) b
  obtain ⟨y, e, -, agree⟩ := pair_onto _ _ made.1 onto z first small new
  have := agree u f.1 _ f.2.2
  rw [f.2.1, Layout.at, e] at this
  exact ⟨Proof.loose setup y.1 (unfixed_ofRead read _), this.trans is⟩
end

open Statements Proofs.Front Proofs.Closed Proofs.Extra.Commits
theorem leaves (c : Closed) {key l u} : let T := (c.V.contents 0).schedules; let L := (c.V.contents 0).layout; let laid := L.laid.getD 0 []
    KL.Bridge.Formed T L ∧ KL.Bridge.pairBlank T L = [] → ¬L.lineup matches .menu .. ∧ L.word = [] → (∀ x ∈ laid, linear x) → (∀ P ∈ (KL.Bridge.pair T L)[0]?, Loose P.branch.Format key l) →
    u ∈ KL.Bridge.freed laid ∧ u.n = ⟨.weight, 0, key⟩ ∧ List.Forall₂ (· ≤ ·) l (KL.tops u.axes) → Leaves (c.V.format false) := by
  intro T L laid made ⟨plain, nil⟩ straight free f
  letI := intake fun _ => c
  obtain ⟨x, pin, texts, own, e, r, tie⟩ := Tie.tie_at (passes (fun _ => c) 0) (is (fun _ => c) 0) 0
  have some := either _ r ((if_neg plain).symm.trans (List.isEmpty_iff.1 tie.holds)) made free f
  obtain ⟨w, one⟩ := some true; obtain ⟨w', zero⟩ := some false
  have small w (k : (c.V.rooms.setup 0).meaning.Format w) : KL.Bridge.tensors .weight laid w 0 key l ≠ 2 ^ 100 := by
    obtain ⟨⟨⟨_, m, k⟩, -⟩, -⟩ : KL.Bridge.Whole L.toLayout ((KL.Bridge.pair T L).map (·.branch)) w := by
      unfold KL.Final.PublicFiles.meaning at k; split at k; exacts [k, k.1]
    have z : L.branch w = 0 := by simp [KL.Bridge.Layout.branch, nil, KL.sumT]
    rw [KL.Bridge.Layout.at, z] at k; rw [z, List.getElem?_map] at m; obtain ⟨P, p, rfl⟩ := Option.map_eq_some_iff.1 m
    exact (free P p _ k).1
  refine ⟨c.V.weightsOf w, c.V.weightsOf w', 2 ^ 100, fun s e => small (arrayOf s.1) ((congrFun (congrArg (·.1) (c.V.conditions_at 0)) _).mp s.2) ?_⟩
  have := (congrArg arrayOf e).symm.trans (line ..)
  erw [c.V.arrayOf_weightsOf w, c.V.arrayOf_weightsOf w'] at this
  let a : ZMod HashCore.F128.p128 := 2 ^ 100
  refine (congrArg (KL.Bridge.tensors .weight laid · 0 key l) this).trans (?_ : KL.Bridge.tensors .weight laid (a • w.1 + (1 - a) • w'.1) 0 key l = _)
  rw [KL.Bridge.tensors, read_line straight, ← ZMod.coe_valMinAbs (KL.Bridge.read _ (fun _ => w.1) ..), ← ZMod.coe_valMinAbs (KL.Bridge.read _ (fun _ => w'.1) ..)]
  exact (congrArg₂ (fun n n' : ℤ => (a * n + (1 - a) * n').valMinAbs) one zero).trans (by decide +kernel)
end Proofs.Multiples
