-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAgainBehind.lean: if two kits have equal codes, other frames and all counts, then tree, tied secrets and rules exist. No such kits are shown, nor a plan that meets Tries; not under roots, nor for a safeguard's tree. -/
import KL.FinalAgain
import KL.FinalKeyedTables
import KL.TwinQuiet
noncomputable section
namespace KL.Final.Ring.Again
open KL.Klv KL.Bond VerifiableInference
/-- **Tries alone**: with a tree for each seal nothing more is asked of the secrets. -/
def alone (J : Ring) (tries : Fin J.n → ℕ) : J.Again := ⟨id, tries, fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ _ e _ => e⟩
/-- Without further records or tries, Ring.HasRoom is enough if the first tables have pads. -/
theorem alone_hasRoom {J : Ring} (room : J.HasRoom) (pads : ∀ j, (J.halfOf j).code.skip ≠ 0) : (alone J 0).HasRoom := ⟨room, ⟨by simpa [ties, alone] using room.few, fun _ => Nat.zero_le _⟩, fun j => by
  have a := room.tails j; let o := J.owner j; let P := ((J.site o.1).provider.taking (J.tables o.1)).toStaff
  have b := (Troupe.lives_word (C := (J.site o.1).troupe (J.tables o.1)) (L := J.fleet.L o.1) (K := J.fleet.K o.1) 0 (J.fleet.first o.1) P.blank 0 0 (Rooms.Proof.steady P).1.1 false o.2).1.1.2
  rw [Beside.Proof.stamp] at b
  simp only [Half.reach, Code.reach, if_neg (pads j)] at a
  exact ⟨by simpa [points, alone] using a, by
    have c : (J.halfOf j).code.skip + 2 ≤ (J.halfOf j).tail := b.resolve_left (pads j)
    simpa [alone, Finset.filter_eq', add_comm] using c⟩, fun _ => .inl rfl⟩
variable (site : Fin 2 → Site) (tables : ∀ i, (site i).member.Tables)
/-- Two kits without roots, each with seals of its own. -/
abbrev two : Ring := ⟨2, 4, site, fun i guard => bif guard then ![2, 3] i else ![0, 1] i, ![(0, false), (1, false), (0, true), (1, true)], by decide,
  fun i guard => by fin_cases i <;> cases guard <;> exact ⟨rfl, rfl, fun _ => rfl⟩, tables, ⟨0, 0, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩⟩
/-- **The premises can be met with two seals on one tree and further tries**: by two kits whose weights' texts differ in their frames, if coins and pads have the room. All secrets with one vector of weights are tied and have rules; without first rooms they stand in. -/
theorem isNotEmpty (tries : Fin 2 → ℕ) (form : let a := (site 0).half false; let b := (site 1).half false; (b.code, b.rows, b.tail) = (a.code, a.rows, a.tail) ∧ a.frame ≠ b.frame)
    (renews : ∀ i, (site i).member.Renews ∧ (site i).budget.batches ≤ 2 ^ 15) (few : ∑ i, ((site i).budget.links + 1) + ∑ i, tries i ≤ 2 ^ 16 ∧ ∀ i, tries i ≤ 16) (spares : ∀ i guard, (site i).Spares guard)
    (tails : let points i guard := (site i).points guard + tries i * asked (((site i).papers.pair.side guard).offline false).moves given
      (let a := (site 0).half false; points 0 false + points 1 false ≤ a.code.skip ∧ 4 + a.code.skip ≤ a.tail) ∧ ∀ i, let a := (site i).half true; points i true ≤ a.code.skip ∧ 2 + a.code.skip ≤ a.tail)
    (pads : ∀ i, tries i = 0 ∨ ∀ guard, let plans := (site i).provider.plans 0; ((site i).papers.pair.side guard).Tries (bif guard then plans.guard else plans.model).1.view (tries i)) :
    let J := two site tables; ∃ G : J.Again, (G.tries = tries ∧ G.tree (J.master 0 false) = G.tree (J.master 1 false) ∧ J.master 0 false ≠ J.master 1 false) ∧ G.HasRoom ∧
      ∀ own : ∀ i, (site i).member.Secrets, (own 0).1.1 = (own 1).1.1 → ∃ x : J.circle.Secrets, x.own = own ∧ (Ring.Tied x ∧ G.Tied (rowsHeld x)) ∧ (∃ rules : Rules x, G.Tied rules.held) ∧
        ((∀ i room, ¬(site i).provider.first room) → x.Quiet) := by
  intro J
  obtain ⟨form, apart⟩ := form; obtain ⟨⟨p, q⟩, r⟩ := tails
  have e := Prod.mk.inj form; have e' := Prod.mk.inj e.2
  have reach {h : Half} {n} (a : n ≤ h.code.skip) (b : 2 + h.code.skip ≤ h.tail) : n + 2 ≤ h.reach := by simp only [Half.reach, Code.reach]; split <;> omega
  have sum (on : Fin 4 → Fin 4) (f : Fin 2 → Bool → ℕ) (j : Fin 4) : ∑ i, ∑ g with on (J.master i g) = j, f i g = (if on 0 = j then f 0 false else 0) + (if on 1 = j then f 1 false else 0) + (if on 2 = j then f 0 true else 0) + if on 3 = j then f 1 true else 0 := by
    refine (Fin.sum_univ_two _).trans ?_; simp only [Finset.sum_filter, Fintype.sum_bool]; exact (show ∀ a b c d : ℕ, c + a + (d + b) = a + b + c + d by omega) _ _ _ _
  refine ⟨⟨![0, 0, 2, 3], tries, fun j => ?_, fun i j => ?_⟩, ⟨rfl, rfl, (by decide : (0 : Fin 4) ≠ 1)⟩, ⟨⟨renews, le_trans (Nat.le_add_right ..) few.1, spares, fun j => ?_, ⟨(by decide : 2 ≤ 16), Nat.zero_le _⟩, nofun,
    fun i => ⟨_, 0, ⟨le_rfl, Nat.mul_le_mul_left _ (renews i).1.2.2⟩, ⟨Nat.zero_le _, nofun⟩, fun _ => Nat.zero_le _⟩, nofun⟩, few, fun j => ?_, pads⟩, fun own one => ?_⟩
  · fin_cases j; exacts [⟨rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, form, nofun⟩, ⟨rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, fun _ => rfl⟩]
  · fin_cases i <;> fin_cases j <;> first | exact fun _ _ => rfl | exact fun _ u => absurd u apart | exact fun _ u => absurd u.symm apart | exact fun u => nomatch congrArg Fin.val u
  · have := r 0; have := r 1
    refine reach ((sum id _ j).trans_le ?_) ?_ <;> fin_cases j <;> simp [J, e.1, e'.2] at * <;> omega
  · have := r 0; have := r 1
    have count : ∀ j : Fin 4, (Finset.univ.filter (![0, 0, 2, 3] · = j)).card = ![2, 0, 1, 1] j := by decide
    refine ⟨(sum _ _ j).trans_le ?_, (congrArg (2 * · + _) (count j)).trans_le ?_⟩ <;> fin_cases j <;> simp [J, halfOf, points, e.1, e'.2] at * <;> omega
  have tied : Ring.Tied (J := J) ⟨own, nofun, nofun⟩ := fun i => by fin_cases i <;> exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨rules⟩ := Ring.tables_giveRules tied
  exact ⟨⟨own, nofun, nofun⟩, rfl, ⟨tied, fun j => by fin_cases j; exacts [rfl, funext fun _ => one.symm, rfl, rfl]⟩, ⟨rules, fun j => by fin_cases j; exacts [rfl, funext fun _ => one.symm, rfl, rfl]⟩, fun total => standIns.1 total _⟩
/-- Such secrets exist if both texts read the weights alike. -/
theorem someAreAlike (one : OneReading fun i => (site i).rooms.setup 0) : ∃ own : ∀ i, (site i).member.Secrets, (own 0).1.1 = (own 1).1.1 := by
  choose x _ using fun i => (site i).member.someQuiet
  obtain ⟨all, e⟩ := one.spread 0 (x 0).1
  exact ⟨fun i => (all i, (x i).2), (e 0).trans (e 1).symm⟩
end KL.Final.Ring.Again
