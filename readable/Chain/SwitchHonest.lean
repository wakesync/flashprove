-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover at the switch. -/
import Chain.Switch
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct Binary.V
variable [Setting] [Unclassed] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → Direct.F} {x : Switch.V} {pieces : List Table.V} {n : ℕ}
local notation "c" => Setting.parameters.cards
attribute [local irreducible] Bin.word Bin.ext bitsOfE Direct.spell elementM
theorem toSpell_switched (m : Mind) (terms key k n) : (m.switched terms).toSpell key k n false =
    fun h card i => elementM (m.get "table" · h) terms (128 / c * card + i) := funext₃ fun h card i => by
  rw [Mind.toSpell, if_neg nofun, Mind.switched, Mind.operand_operands, ← Bin.words (elementM ..), Bin.ext]
  exact sum_congr rfl fun _ _ => congrArg (_ * Bin.word ·) (ZMod.val_cast_of_lt ((Bin.co_lt ..).trans (by decide)))
theorem worded_of_right (st : a.Steady g) {t h} (u : a.Roots g t) (p : a.L.path h) : (Table.asHashed.V t).Worded (a.θ h) (g.Ω h) :=
  fun card h0 j1 h1 y h2 k h3 => ((st.hashed _ u.2.2.2).2 h card h0 j1 h1 y h2 k h3).trans <| spell_congr fun j hj => by
    have : 2 * k + j / 32 < t.J2 * Table.rows.V t := by rw [hashed_rows u.1] at h3; change k < t.J2 * _ / 2 at h3; omega
    refine (congrFun (if_pos u.1) _).trans (IsBit.cast ?_).symm
    rw [← Nat.div_add_mod (_ + _) (Table.rows.V t)]
    exact ((u.2.1.2.2 h p).2 _ h1 _ (Nat.div_lt_of_lt_mul (mul_comm t.J2 _ ▸ this)) _ h2 _ h0 _ (by omega)).1 _
      (Nat.mod_lt _ (Nat.pos_of_mul_pos_left this.pos))
theorem hp_switch (st : a.Stands g r) (le : n ≤ a.s.count) (few : x.groups.length ≤ 2) (roots : ∀ t ∈ x.tables, ∃ u, a.Roots g u ∧ Table.asHashed.V u = t)
    (short : x.phi.Short ∧ ∀ y ∈ x.groups, y.2.Short) (zero : ∀ h, a.L.good h → x.worth (a.θ h) = 0) :
    hp A (StateT.lift (switch.V x pieces)) a.w a.L fun e w L => ∃ Ω, let b : Spot' := ⟨w, L, a.ν⟩; a.Till g b { g with Ω } r ∧
      a.Grows n g b { g with Ω } ∧ w.1 = a.w.1 ∧ e.Fine b.s ∧ ∀ h D μ, L.Allows h D μ → L.valid h → e.Holds μ := by
  let _ := A.judge
  obtain ⟨⟨S, b, q, i, o, s⟩, L, ν⟩ := a
  refine hp_lift ?_
  delta switch.V; hp_step
  have dvd := of_decide_eq_true ‹_›
  have same {o' s' L'} (u : o.After s L o' s' L') : L'.mind.get "table" = L.mind.get "table" := u.registers _ (by decide)
  have settled {h h'} (e : L.Same h h') i : L.mind.get "table" i h = L.mind.get "table" i h' := congrFun (st.1.tables h h' e) i
  refine hp_mono (serves_newSheet.carries st.1.sure st.1.b.1 0) ?_
  rintro sheet ⟨o₁, s₁⟩ _ ⟨u, -, ⟨⟩, -⟩; hp_step
  refine hp_mono (hp_mapM (fun l ks p L' => ∃ b' o', p = (b', q, i, o', s₁) ∧ b.Carries g.Ω o s L 0 b' g.Ω o' s₁ L' 0 ∧ b'.hashed = b.hashed ∧
    ks.length = l.length ∧ ∀ y ∈ ks.zip l, ∃ z ∈ b'.spelled[y.1]?.map (·.bits), z.shape = [c, 128 / c, 128] ∧
      L'.Spells z fun h card j => elementM (L.tables h) y.2.1 (128 / c * card + j)) ⟨_, _, rfl, u, rfl, rfl, nofun⟩ ?_) ?_
  · rintro _ y _ _ _ L' - ⟨b', _, rfl, u, e, len, all⟩; hp_step
    have v := carries_think u.below u.sure (f := (·.switched y.1)) (Mind.keeps_operands _ _) 0
    refine hp_spell v.below v.sure (fun _ => ?_) fun z _ _ shape _ spells _ w => ⟨_, _, rfl, u.trans (v.trans (w 0)), e, by simp [len], ?_⟩
    · exact fun h h' e => by simp only [Ledger.think, Mind.switched, Mind.operand_operands, same u.after, settled ((u.trans v).after.le.same h h' e)]
    rw [Ledger.think, toSpell_switched, same u.after] at spells; rw [List.zip_append len]
    exact List.forall_mem_append.2 ⟨fun y m => (all y m).imp fun _ => .imp bits_spelt (.imp_right (·.after (v.trans (w 0)).after)),
      List.forall_mem_singleton.2 ⟨z, by simp [spelling], shape, spells⟩⟩
  rintro ks _ L₁ ⟨b₁, _, rfl, u, hashed, len, all⟩
  hp_use hp_add u.below u.sure
  rintro digits ⟨o₂, _⟩ L₁ ⟨rfl, rfl, -, reads, even, -, shape, -, fill⟩
  obtain ⟨has, v⟩ := fill (fun h l => if (x.count (L₁.mind.get "table" · h) (128 / c * l[0]! + l[1]!)).testBit l[2]! then 1 else 0) fun h h' e _ => by
    simp only [same u.after, settled (u.after.le.same h h' e)]
  hp_step
  rw [show L₁.think _ = L₁.think (·.fill digits fun h l => if (x.count (L₁.mind.get "table" · h) (128 / c * l[0]! + l[1]!)).testBit l[2]! then 1 else 0) by
    simp only [Ledger.think, Mind.setBits]]
  hp_use serves_commit.carries (v 0).below (v 0).sure 0
  rintro - ⟨o₃, s₃⟩ L₃ ⟨w, -, -⟩
  hp_sure wp_fixed (fineP w.below)
  rintro - s₄ ⟨gain, fixed⟩; hp_step
  replace gain := gain.to_at ‹_› ‹_›
  replace has := has.after w.after; rw [same u.after] at has
  replace all (y : Group) (m : y ∈ ks.zip x.groups) : (y.bits b₁).shape = [c, 128 / c, 128] ∧ Ledger.Spells L₃ (y.bits b₁)
      fun h card j => elementM (L.tables h) y.2.1 (128 / c * card + j) := by
    obtain ⟨_, a, e⟩ := all y m; exact Group.bits_eq a ▸ ⟨e.1, e.2.after ((v 0).trans w).after⟩
  have index {j} (m : j < 128) : j / (128 / c) < c ∧ j % (128 / c) < 128 / c := by
    rw [← Nat.div_mul_cancel dvd] at m; exact ⟨Nat.div_lt_of_lt_mul m, Nat.mod_lt _ (Nat.pos_of_mul_pos_right m.pos)⟩
  have right {h D μ} (p : L₃.Allows h D μ) (y : Group) (m : y ∈ ks.zip x.groups) : (y.bits b₁).Bits (128 / c) 128 μ ∧ y.Right b₁ μ (L.tables h) :=
    ⟨fun _ a _ d _ e => (all y m).2 h D μ p _ (by rw [(all y m).1]; exact .cons a (.cons d (.cons e .nil))) ▸ bitsOfE_bit .., fun j a =>
      (Ledger.Spells.element (F := ⟨_, []⟩) (all y m).2 (all y m).1 p (index a).1 (index a).2).trans (by rw [Nat.div_add_mod])⟩
  refine hp_of (wp_weighGroups 0 0 0 0 dvd gain.fine (w.sure.mono fun _ _ => gain.keeps _) fun y m => (all y m).1) ?_
  rintro _ _ ⟨rfl, b₂, s₅, rfl, k⟩; hp_step
  have z := carries_gains w.below w.sure (gain.then k.gains) 0; have ok := z.sure
  replace z := z.trans (carries_changes (b' := { b₂ with done := pieces.map Table.asHashed.V ++ b₂.done }) (R' := 0) z.below ok (by
    have := k.shaped; have e := k.spelled; rw [k.same] at this ⊢
    exact { this, ok with spelt := e ▸ ok.spelt, masks m v := (ok.masks m v).same (e ▸ List.prefix_refl _) fun _ => le_rfl })
    (by rw [k.same]; exact ⟨rfl, rfl, rfl⟩) fun h D μ p _ => congrArg (· + _) (k.honest _ _ _ _ fun y m => ⟨fun t a => ?_, (right p y m).2⟩))
  swap
  · obtain ⟨_, d, e⟩ := roots _ (mem_tables m t a)
    exact e ▸ worded_of_right st.1 d ((u.trans ((v 0).trans w)).after.le.path p.path)
  replace u := u.trans ((v 0).trans (w.trans z))
  refine hp_mono (serves_hashTables (List.forall_mem_nil _) _ u.below u.sure) ?_
  rintro _ _ L₆ ⟨b₆, Ω, _, s₆, rfl, goes, ⟨rfl, gains, e, -⟩, back⟩; hp_step
  have t := st.goes (ν := ν) (u.toGoes.trans goes) (fun _ _ _ => rfl) (fun t m => .inl (by rwa [e, k.same, List.map_nil, List.nil_append, hashed] at m))
    fun h D μ p v y => back h D μ p.1 v trivial y ∘ u.owes (goes.after.allows h D μ p.1).1 (goes.after.le.good h ⟨p.1.path, v⟩).2 y
  refine ⟨Ω, t, t.1.grows st.1 le .refl rfl fun _ _ => .inl, rfl, (k.fine dvd reads ⟨even, fixed⟩).mono gains.keeps, fun h D μ p v => ?_⟩
  have digit {card j d} (a : card < c) (e : j < 128 / c) (f : d < 32) := has h D μ (goes.after.allows h D μ p).1 _
    (by rw [shape]; exact .cons a (.cons e (.cons f .nil)))
  refine ⟨fun j m => ?_, fun _ a _ e _ f => by rw [digit a e f, IsBit]; dsimp only; split <;> simp⟩
  replace digit d (f : d < 32) : digits.numbered μ d j = if (x.count (L.tables h) j).testBit d then 1 else 0 := by
    simpa [Nat.div_add_mod] using! digit (index m).1 (index m).2 f
  refine ⟨?_, (digit 0 (by decide)).trans (parity (zero h (t.1.grown.le.good h ⟨p.path, v⟩)) (bits_bit _)
    ⟨short.1 _, List.forall_mem_map.2 short.2⟩ j m)⟩
  rw [sum_right dvd len (right (goes.after.allows h D μ p).1), ← Nat.mod_eq_of_lt (x.count_lt few j), ← sum_testBit]
  exact sum_congr rfl fun d f => by rw [digit d (mem_range.1 f)]
end Readable.Chain
