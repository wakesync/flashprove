-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The switch is sound. -/
import Chain.Weighing
import Chain.Grows
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct Binary.V
variable [Setting] [Unclassed] {μ : Meanings} {Ω : Hashes} {θ : Tabs Direct.F} {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State}
  {x : Switch.V} {pieces : List Table.V}
local notation "c" => Setting.parameters.cards
theorem worded_of_low {t} (low : ∀ card < c, ∀ j1 a k, Ω t card j1 a k = .ofB (Ω t card j1 a k).c0) (is : θ t.id = Ω.bits t) : t.Worded θ Ω := fun card hc j1 h1 a h2 k h3 => by
  have this e : spell 64 (bitsOfE (p := prime) (.ofB e)) = .ofB e := (spell_low _).symm.trans (.trans (spell_congr fun j m => by
    split; exacts [rfl, by simp [bitsOfE, Ef.co, Ef.ofB, show j / 64 = 1 by omega]; exact Nat.zero_testBit _]) (spell_bitsOfE _))
  rw [low card hc, ← this, ← low card hc]; refine spell_congr fun j hj => ?_
  rw [is, (Ω.bits_bit ..).cast, Hashes.bits, clip, if_pos (.cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil)))))]
  simp only [List.getD_cons_succ, List.getD_cons_zero]; congr 2 <;> omega
theorem bits_spelt {k : ℕ} {y z sheet} (h : y ∈ b.spelled[k]?.map (·.bits)) : y ∈ (b.spelt sheet z).spelled[k]?.map (·.bits) := by
  obtain ⟨F, e, rfl⟩ := Option.map_eq_some_iff.1 h; simp [spelt, Array.getElem?_push, e, (Array.getElem?_eq_some_iff.1 e).1.ne]
theorem Group.bits_eq {y : Group} {z} (h : z ∈ b.spelled[y.1]?.map (·.bits)) : y.bits b = z := by
  obtain ⟨F, e, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Group.bits, getElem!_def, e]
/-- The sums of the end count the set bits. -/
theorem sum_right {ks : List ℕ} {digits phi} (dvd : c ∣ 128) (len : ks.length = x.groups.length) (h : ∀ y : Group, y ∈ ks.zip x.groups →
    (y.bits b).Bits (128 / c) 128 μ ∧ y.Right b μ θ) (j) :
    End.V.counted μ ⟨(ks.zip x.groups).map fun y : Group => (y.bits b, y.2.2.bits), digits, phi⟩ j = x.count θ j := by
  refine sum_count ?_ j
  conv => arg 3; rw [← List.map_snd_zip len.ge, List.map_map]
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun y m => ⟨rfl, bits_bit _, fun n u j v => ⟨?_, bitsOfE_bit ..⟩⟩))
  exact spell_inj ((h y m).1.numbered dvd n u) (fun _ _ => bitsOfE_bit ..) (((h y m).2 n u).trans (spell_bitsOfE _).symm) j v
theorem Switch.V.count_lt (few : x.groups.length ≤ 2) (j) : x.count θ j < 2 ^ 32 :=
  (setBits_le j).trans_lt (by rw [List.length_map]; omega)
theorem Weighs.fine [Judge] {W l b' s'} {digits : SecretV} {phi} (h : Weighs μ Ω W θ b s l b' s') (dvd : c ∣ 128) (u : digits.Squared (128 / c) 32)
    (v : Even digits.key ∧ s.Fixed digits.key) : End.V.Fine ⟨l.map fun y : Group => (y.bits b, y.2.2.bits), digits, phi⟩ s' :=
  ⟨dvd, u, List.forall_mem_map.2 fun y m => (h.each y m).1.1, List.forall_mem_cons.2 ⟨v.imp_right (h.gains.keeps _),
    List.forall_mem_map.2 (List.forall_mem_map.2 fun y m => (h.each y m).1.2)⟩⟩
theorem mem_tables {ks : List ℕ} {y : Group} (m : y ∈ ks.zip x.groups) : ∀ z ∈ y.2.1, z.table ∈ x.tables :=
  fun _ u => List.mem_flatMap.2 ⟨_, (List.of_mem_zip m).2, List.mem_map_of_mem u⟩
variable {γ : Ghost} {w : All} {n r}
/-- **The switch.** -/
theorem wp_switch (fine : γ.Fine w) (few : x.groups.length ≤ 2) (roots : ∀ t ∈ x.tables, ∃ u, γ.Roots w u ∧ Table.asHashed.V u = t) :
    wp (StateT.lift (switch.V x pieces)) w fun e w' => ∃ γ', γ.Step w r γ' w' r (e.Holds γ'.μ → x.worth γ.θ = 0) ∧ γ.Grows n w γ' w' ∧
      (w'.1 = w.1 ∧ w'.2.d = w.2.d) ∧ e.Fine w'.2.s := by
  obtain ⟨S, b, q, i, o, s⟩ := w
  refine wp_lift ?_
  delta switch.V; wp_steps
  have dvd := of_decide_eq_true ‹_›
  refine (ClaimMoves.refl (r := γ.rider (S, b, q, i, o, s) r) (R := 0) fine.low.o fine.low.b).spec spec_newSheet fun sheet μ _ _ g _ => ?_
  wp_steps
  refine wp_mono (wp_mapM (fun l ks p => ∃ b' o' s', p = (b', q, i, o', s') ∧ ClaimMoves γ.μ γ.Ω b o s _ 0 μ γ.Ω b' o' s' 0 ∧ ks.length = l.length ∧
    ∀ k ∈ ks, ∃ y ∈ b'.spelled[k]?.map (·.bits), y.shape = [c, 128 / c, 128]) ⟨_, _, _, rfl, g, rfl, nofun⟩ ?_) ?_
  · rintro _ _ _ _ _ - ⟨b', _, _, rfl, g, len, all⟩; wp_steps
    exact g.wp_spell fun y _ _ g _ shape => ⟨_, _, _, rfl, g, by simp [len], List.forall_mem_append.2
      ⟨fun k m => (all k m).imp fun _ => .imp_left bits_spelt, List.forall_mem_singleton.2 ⟨y, by simp [spelt], shape⟩⟩⟩
  rintro ks _ ⟨b₁, _, _, rfl, g, len, all⟩; wp_steps
  refine g.spec spec_add_stops fun digits _ _ _ g hd => ?_
  wp_steps
  refine g.spec spec_commit fun _ ν o₁ _ g _ => ?_
  wp_use wp_fixed g.fine.state.1
  rintro - s₁ ⟨u, fixed⟩; wp_steps
  replace g := g.gains (u.to_at ‹_› ‹_›)
  refine wp_mono (wp_weighGroups ν γ.Ω (·.value) γ.θ dvd g.fine.state.1 g.ok.toShaped fun y m =>
    let ⟨_, a, e⟩ := all _ (List.of_mem_zip m).1; Group.bits_eq a ▸ e) ?_
  rintro _ _ ⟨rfl, b₂, s₂, rfl, k⟩; wp_steps
  have l := fine_gains g.fine k.gains
  refine wp_mono (spec_hashTables _ (γ.rider (S, b, q, i, o, s) r) l.1 (Ω := γ.Ω) { k.shaped with
    laid := by rw [k.same]; exact g.ok.laid, good := by rw [k.same]; exact g.ok.good }) ?_
  rintro - _ ⟨_, Ω, b₃, _, s₃, rfl, l₃, words, f₃, ok₃, ⟨rfl, rfl, gains, -⟩, back⟩; wp_steps
  replace l := later_trans g.later (later_trans l.2 l₃)
  refine ⟨_, (fun a => ⟨a, a.later.grows fun _ _ => .inl, ⟨rfl, rfl⟩, (k.fine dvd ⟨hd.2.2.2.1, hd.1⟩ ⟨hd.2.2.2.2.1, fixed⟩).mono gains.keeps⟩)
    (fine.stepB l l.keeps f₃ (g.words.trans (by rw [k.same] at words; exact words)) ok₃ fun z => ?_)⟩
  obtain ⟨a, ⟨zero, bits⟩, -⟩ := back z
  obtain ⟨zero, right⟩ := k.sound strictly (fun y m z u => let ⟨_, a, e⟩ := roots _ (mem_tables m z u)
    worded_of_low (g.ok.low ((k.each y m).2 z u).1) (e ▸ a.2.2.2.trans (under_plain a.1 _))) zero
  refine ((g.done trivial).2.2.2.2.2 ⟨k.gains.holds a, zero, (k.bits bits).1⟩).imp_right (.imp_right fun _ ⟨e, d⟩ => ?_)
  rw [Switch.V.worth, onBits_count, CharTwo.add_eq_zero, WordsG.V.at, valueAt']
  refine sum_congr rfl fun j m => congrArg _ ?_
  rw [mem_range] at m
  exact (congrArg _ (e j m).2).symm.trans (lowest ((x.count_lt few j).trans (by decide)) (d.numbered dvd j m)
    ((sum_right dvd len (fun y m => ⟨(k.bits bits).2 y m, right y m⟩) j).symm.trans (e j m).1)).symm
end Readable.Chain
