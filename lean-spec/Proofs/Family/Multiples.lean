-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.NonSecrets
import Proofs.Closed.Scores
import Proofs.Extra.Bite

/-! Lines through the matrices of two secrets have points that encode no secret. -/

noncomputable section
open scoped Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Multiples
section
open KL KL.Klv KL.Bridge KL.Ends KL.Final
/-- Each term reads the matrix once. -/
def linear (x : Entry) : Bool := x.body.all fun t => t.fs.countP (·.1 matches .leaf _) = 1 ∧ t.fs.all (·.1 matches .leaf _ | .tie _)
theorem prod_line {F} [CommRing F] (a : F) (w w' : List ℕ → F) (e) : ∀ {fs : List Factor}, fs.all (·.1 matches .leaf _ | .tie _) → let n := fs.countP (·.1 matches .leaf _); let f w := prodF (fun _ => w) 0 fs e
    (n = 0 → ∀ x y : List ℕ → F, f x = f y) ∧ (n = 1 → f (a • w + (1 - a) • w') = a * f w + (1 - a) * f w')
  | [], _ => by simp [prodF]
  | (h, l) :: fs, k => by
    obtain ⟨k, r⟩ := Bool.and_eq_true_iff.1 k
    obtain ⟨zero, one⟩ := prod_line a w w' e r
    cases h <;> cases k <;> simp only [prodF, List.map_cons, List.prod_cons, List.countP_cons] at zero one ⊢
    · exact ⟨nofun, fun n => by rw [zero (by simpa using n) _ w, zero (by simpa using n) w' w]; simp [Head.val]; ring⟩
    · exact ⟨fun n x y => by rw [zero n x y]; rfl, fun n => by rw [one n]; simp only [Head.val]; ring⟩
theorem over_line {F} [CommRing F] (a b : F) (f g : Env → F) : ∀ vs e, sumOver vs (fun e => a * f e + b * g e) e = a * sumOver vs f e + b * sumOver vs g e
  | [], _ => rfl
  | _ :: vs, _ => by simp only [sumOver, over_line a b f g vs, Finset.mul_sum, Finset.sum_add_distrib]
theorem read_line {p laid} (h : ∀ x ∈ laid, linear x) (a : ZMod p) (w w' n l) : Bridge.read laid (fun _ => a • w + (1 - a) • w') n l = a * Bridge.read laid (fun _ => w) n l + (1 - a) * Bridge.read laid (fun _ => w') n l := by
  unfold Bridge.read; cases f : List.find? _ laid; · simp
  rename_i x; simp only [Option.elim]; split; swap; · simp
  rw [sumT, sumT, sumT, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun t m => ?_)
  obtain ⟨one, k⟩ := of_decide_eq_true (List.all_eq_true.1 (h x (List.mem_of_find?_eq_some f)) t m)
  rw [Term.val, Term.val, Term.val, show prodF _ _ _ = _ from funext fun e => (prod_line a w w' e k).2 one, over_line]; ring

theorem minus [Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) (road : setup.layout.lineup matches .ten _ | .every ..) {u}
    (f : (setup.layout.laid.getD 0 []).find? (·.n = ⟨.weight, 0, "embedding/lines"⟩) = some u) (le : List.Forall₂ (· ≤ ·) [0, 0] (tops u.axes)) (v : ℤ) (few : -1 ≤ v ∧ v ≤ 0) :
    ∃ w : setup.Weights, tensors .weight (setup.layout.laid.getD 0 []) w.1 0 "embedding/lines" [0, 0] = v := by
  obtain ⟨z, e⟩ := pair_blank _ _ made.2 0 Lineup.length_members.1
  obtain ⟨P, first⟩ : ∃ P, P ∈ (pair setup.schedules setup.layout)[0]? := ⟨_, List.getElem?_eq_getElem Lineup.length_members.1⟩
  obtain ⟨S, ten⟩ : ∃ S, setup.layout.lineup.core = .ten S := by revert road; cases setup.layout.lineup <;> simp [Lineup.core]
  obtain ⟨ok, is⟩ := Eval.Transformer.Keygen.players ten (Single.served made.2)
  replace is := (is P (List.mem_of_getElem? first)).1
  obtain ⟨b, mb, old⟩ := z.1.2.2.1.1
  rw [e, List.getElem?_map, show (pair setup.schedules setup.layout)[0]? = _ from first] at mb; cases mb
  have room : Cards.memberFaults setup.schedules setup.layout = [] := List.isEmpty_iff.1 tie.holds
  rw [Cards.memberFaults, if_neg (by revert road; cases setup.layout.lineup <;> simp)] at room
  generalize g : setup.layout.at .weight z.1.1 z.1.1 = T at old
  have small i k l : 2 * |T i k l| < Spec.prime := by subst g; exact least_small prime_eq _
  let T' : Spec.Tensors := fun i k => if i = 0 ∧ k = "embedding/lines" then fun _ => v else T i k
  have small' i k l : 2 * |T' i k l| < Spec.prime := by unfold T'; split; exacts [(show 2 * |v| ≤ 2 by have := abs_le.2 ⟨few.1, few.2.trans zero_le_one⟩; omega).trans_lt (by decide), small ..]
  have served : (Lineup.ten S).served := Bool.and_eq_true_iff.2 ok
  rw [is, Ten.Allowed.format_iff served small] at old
  obtain ⟨y, e, -, agree⟩ := pair_onto _ _ made.1 room z first small' (by
    rw [is, Ten.Allowed.format_iff served small']
    exact ⟨old.1, fun _ _ => by have : (0 : ℤ) < 2 ^ (S.embedding - 1) := (by positivity); simp only [T', and_self, if_true]; omega, old.2.2⟩)
  have n : u.n = ⟨.weight, 0, "embedding/lines"⟩ := by simpa using List.find?_some f
  have := agree u (List.mem_filter.2 ⟨List.mem_of_find?_eq_some f, by simp [n]⟩) _ le
  rw [n, Layout.at, e] at this
  exact ⟨Proof.loose setup y.1 (unfixed_ofRead read _), this⟩
end

open Statements Proofs.Front Proofs.Closed Proofs.Extra.Bite Proofs.Extra.Commits
/-- Integer weights, each entry a sum of entries of the matrix. -/
def Plain (c : Closed) : Prop := let L := (c.V.contents 0).layout; (L.lineup matches .ten _ | .every ..) ∧ ∀ x ∈ L.laid.headD [], linear x
/-- The first entry is free and small. -/
def Cornered (Is : (List ℕ → Scalar) → Prop) : Prop := ∀ s, Is s → (∀ b : Bool, Is (Function.update s [0, 0] b.toNat)) ∧ s [0, 0] ≠ 2 ^ 100
def Leaves (S : CommitmentFormat) : Prop := ∃ x y, ∃ a : Scalar, ∀ v : S.Secret, (Extra.Commits.inner S (a • S.matrix x 0 + (1 - a) • S.matrix y 0)).1 ≠ v.1
/-- What plans show of the layout. -/
def Laid (c : Closed) : Prop := let F := c.V.rooms.setup 0
  hasFreeTensor (c.V.variant 0) ∧ (KL.Bridge.Formed F.schedules F.layout ∧ KL.Bridge.pairBlank F.schedules F.layout = []) ∧ Nonempty c.V.iop.Safeguard
def Lines (c : Closed) : Prop := Laid c → ∀ g, Leaves (c.V.format g)
theorem line (S : CommitmentFormat) (a : Scalar) (x y : S.Secret) : arrayOf (Extra.Commits.inner S (a • S.matrix x 0 + (1 - a) • S.matrix y 0)).1 = a • arrayOf x.1 + (1 - a) • arrayOf y.1 := by
  rw [← inner_matrix S x 0, ← inner_matrix S y 0]
  funext l; simp only [arrayOf, within, Pi.smul_apply, Pi.add_apply]; split_ifs <;> rfl
theorem bites (c : Closed) (laid : Laid c) (k : Plain c) : let S := c.V.format false; ∃ w w', ∃ a : Scalar,
    ¬ KL.Eval.IsMember c.spec.resolvedText (tensorReaders.model c.spec.resolvedText ((c.code false).tensors (a • S.matrix w 0 + (1 - a) • S.matrix w' 0))) := by
  letI := intake fun _ => c
  obtain ⟨x, pin, texts, own, e, r, tie⟩ := Tie.tie_at (passes (fun _ => c) 0) (is (fun _ => c) 0) 0
  have s : spot (c.V.rooms.setup 0).layout.lineup = ("embedding/lines", [0, 0]) := by
    have := k.1; revert this; show _ → spot (c.V.contents 0).layout.lineup = _; cases (c.V.contents 0).layout.lineup <;> simp [spot]
  obtain ⟨u, f, le⟩ := (Option.any_eq_true ..).1 laid.1
  replace f : List.find? (·.n = ⟨.weight, 0, (spot (c.V.rooms.setup 0).layout.lineup).1⟩) _ = some u := f
  replace le : List.Forall₂ (· ≤ ·) (spot (c.V.rooms.setup 0).layout.lineup).2 _ := (of_decide_eq_true le).1
  rw [s] at f le
  have some := minus _ r tie laid.2.1 k.1 (List.headD_eq_getD ▸ f) le
  obtain ⟨w, one⟩ := some (-1) (by decide); obtain ⟨w', zero⟩ := some 0 (by decide)
  let a : ZMod HashCore.F128.p128 := -2 ^ 100
  obtain ⟨N, n, no⟩ := weights tie (w := KL.Bridge.tensors .weight ((c.V.contents 0).layout.laid.headD []) (a • w.1 + (1 - a) • w'.1)) fun l m => by
    rw [s] at m ⊢; obtain rfl : l = [0, 0] := by obtain _ | ⟨p, _ | ⟨q, ⟨⟩⟩⟩ := m; simp_all
    rw [KL.Bridge.tensors, read_line k.2, ← ZMod.coe_valMinAbs (KL.Bridge.read _ (fun _ => w.1) ..), ← ZMod.coe_valMinAbs (KL.Bridge.read _ (fun _ => w'.1) ..), List.headD_eq_getD]
    exact (congrArg₂ (fun n n' : ℤ => (a * n + (1 - a) * n').valMinAbs) one zero).trans (by decide +kernel)
  refine ⟨c.V.weightsOf w, c.V.weightsOf w', a, fun y => no ?_⟩
  rw [← e] at y
  change KL.Eval.IsMember _ ((x.read.opened (tensorsOf _ _)).getD _) at y
  erw [line, c.V.arrayOf_weightsOf w, c.V.arrayOf_weightsOf w', Check.tensors_eq, n] at y; exact y
theorem bitten (c : Closed) (laid : Laid c) (k : Plain c) : Leaves (c.V.format false) := by
  obtain ⟨w, w', a, no⟩ := bites c laid k; obtain ⟨-, ⟨_, _, _, _, e⟩, m, -⟩ := tells c; rw [e] at m
  exact ⟨w, w', a, fun v e => no ((congrArg (fun x => KL.Eval.IsMember _ (tensorReaders.model _ (tensorsOf _ (arrayOf x)))) e).mpr ((Tie.served_model _).1 (m v)))⟩
theorem guards (c : Closed) (laid : Laid c) (k : Cornered (c.V.rooms.setup 0).meaning.Shaped) : Leaves (c.V.format true) := by
  obtain ⟨s, a, b⟩ := c.V.safeguardEquiv laid.2.2.some
  let v (z : Bool) := c.V.safeguardEquiv.symm ⟨Function.update s [0, 0] z.toNat, funext fun l => by
    by_cases e : l = [0, 0]
    · exact if_pos (e ▸ .cons (Nat.zero_le _) (.cons (Nat.zero_le _) .nil))
    · rw [KL.clip, Function.update_of_ne e]; exact congrFun a l, (k s b).1 z⟩
  refine ⟨v true, v false, 2 ^ 100, fun g e => (k _ (c.V.safeguardEquiv g).2.2).2 ?_⟩
  have := (congrArg arrayOf e).symm.trans (line ..)
  erw [c.V.arrayOf_safeguardEquiv_symm, c.V.arrayOf_safeguardEquiv_symm] at this
  exact (congrFun this [0, 0]).trans (show (2 ^ 100 * (1 : ℕ) + (1 - 2 ^ 100) * (0 : ℕ) : Scalar) = 2 ^ 100 by simp)
end Proofs.Multiples
