-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberFramed.lean: each member of a framed spec has tensors in the class's format that run as it does. -/
import KL.MemberInts
import KL.MemberHybridSeated
import KL.MemberGeneral
import KL.MemberWithin
import KL.MemberDark
import KL.CcBackInts
import KL.CcBackSuper
import KL.CcBackWide
import KL.BudgetQuiet
import KL.BudgetParts
import KL.LotsBudget
import KL.ReadTop
import KL.EvalRequireSame
namespace KL.Menu
open Spec Eval Views
open Dsl.Cost (dense partings)
attribute [-instance] Depth.plain
attribute [local instance] Depth.reach
theorem blocks_at {S : Scheme} (N : Network S) (i) : N.written.blocks i = (N.layers[i]?.getD []).map (S.written · |>.inLayer i) := by
  have := blocks_text (E := N.ends) (n := N.layers.length) (f := (N.layers[·]?.getD [])) i
  rw [show (List.range N.layers.length).map (N.layers[·]?.getD []) = N.layers from List.ext_getElem (by simp) (by simp +contextual)] at this
  exact this.trans (by split; exacts [rfl, by rw [List.getElem?_eq_none (by omega)]; rfl])
theorem dense_none {S : Scheme} {N : Network S} {i} (e : N.layers[i]? = none) : dense (N.written.blocks i) = 0 := by rw [blocks_at, e]; exact (by decide +kernel : dense [] = 0)
theorem fewest_of : ∀ p ≤ 4, ∀ g ≤ 64, p = partsOf (p * g) → Afford.fewest p g := by decide +kernel
variable {spec : Dsl.Spec} [P : Depth] {D : Llama.Dial} {w : Tensors} {family} (h : spec.framed = .ok (.menu P D)) (m : family ∈ spec.families) {S : Scheme} {N : Network S}
/-- The fewest parts, but where budgets ask for others. -/
def Divided (N : Network S) (parts : ℕ → ℕ) : Prop := (∀ i, let n := dense (N.written.blocks i); parts i = partsOf n ∨ Depth.budgets ≠ [] ∧ dear n) ∧ (∀ i < layers, parts i ∈ partings S.numerics (N.written.blocks i)) ∧
  (Depth.budgets ≠ [] → Budget.Keeps layers Depth.budgets (N.written.counts Depth.grain parts))
include h m in
theorem divided (n : S.numerics ≠ .hybrid) (a : spec.Affords family N.written) (some : ∀ i, ∃ p ≤ 4, ∃ g ≤ 64, 0 < p ∧ dense (N.written.blocks i) = p * g) : ∃ parts, Divided N parts := by
  by_cases e : Depth.budgets = []
  · refine ⟨_, fun _ => .inl rfl, fun i _ => ?_, (absurd e ·)⟩; obtain ⟨p, a, g, b, c, d⟩ := some i
    rw [partings, if_neg n, List.mem_filter, decide_eq_true_eq, d]
    exact (Dsl.partsOf_least _ (by nlinarith) p (by simp; omega) ⟨Nat.mul_mod_right .., by rwa [Nat.mul_div_cancel_left _ c]⟩).1
  obtain ⟨parts, b, c⟩ := required h m a e; have := Dsl.Model.least_parts n b c
  exact ⟨_, fun i => by dsimp only; split; exacts [.inr ⟨e, ‹_›⟩, .inl rfl], this.1, fun _ => this.2⟩
theorem Divided.split {parts} (d : Divided N parts) (n : S.numerics ≠ .hybrid) {i} (hi : i < layers) : let n := dense (N.written.blocks i); parts i ≤ 4 ∧ n / parts i ≤ 64 ∧ n = parts i * (n / parts i) := by
  have := d.2.1 i hi; rw [partings, if_neg n, List.mem_filter, decide_eq_true_eq] at this
  exact ⟨by have := this.1; simp at this; omega, this.2.2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero this.2.1)).symm⟩
theorem Divided.late {parts} (d : Divided N parts) {i} (hi : N.layers.length ≤ i) : parts i = 1 := by
  have := d.1 i; rw [dense_none (List.getElem?_eq_none hi)] at this; exact this.resolve_right (by rintro ⟨-, ⟨⟩⟩)
variable (s : fulfilled D) {who : Owner} (p : who.Present)
include h s p in
theorem named_in : ∃ F ∈ families D, F.name = who.word := by
  cases f : Depth.far; · exact ⟨_, families_near (D := D) f ▸ (mem_present (framed_parted h)).2 ⟨who, p, rfl⟩, name_of _⟩
  obtain ⟨x, rfl, -, e⟩ := reached.cells (fulfilled.far s f).1; let _ : Reach.Deal := ⟨2⟩; rw [e]; cases who
  exacts [p.elim, ⟨_, (Reach.mem_families x).2 (.inl ⟨p, rfl⟩), rfl⟩, ⟨_, (Reach.mem_families x).2 (.inr (.inl ⟨p, rfl⟩)), rfl⟩, ⟨_, (Reach.mem_families x).2 (.inr (.inr rfl)), rfl⟩]
/-- What a layout asks beside the format. -/
def Spare (D : Llama.Dial) (w : Tensors) : Prop := Sparse D w ∧ (Depth.budgets = [] → Afford.Lean (families D) w)
theorem Divided.keeps {read parts} (d : Divided N parts) (H : Housed D who read N parts w) {k} (u : (who, k) ∈ [(.ints, "mask/dense"), (.wide, "mask/wide/dense")]) (n : Depth.budgets ≠ []) :
    Budget.Keeps layers Depth.budgets (N.written.counts Depth.grain fun i => if i < depth w then Mask.live ⟨i + 1, k, Parts.part, 1⟩ w else 1) := by
  convert d.2.2 n with i; split; exacts [H.parts i ‹_› k u, (d.late (H.deep ▸ not_lt.1 ‹_›)).symm]
include h s in
theorem Housed.closes {read parts laid} (H : Housed D who read N parts w) (p : who.Present) (a : aloof D ∧ ∃ v, (narrow D).Format v) (name : S.numerics.whole ∧ named S.numerics = who.word) (patched : ∀ lines, compile D spec = .ok lines → Patched D lines w) (dark : Dark w)
    (agrees : affordable Depth.budgets (families D) → Agrees (families D) w (read w).written laid) (keeps : Depth.budgets ≠ [] → Budget.Keeps layers Depth.budgets (N.written.counts Depth.grain laid))
    (least : ∀ i < depth w, ∀ k ∈ ["mask/dense", "mask/wide/dense"], ownerOf (k ++ "*") = who → Least w ⟨i + 1, k, Parts.part, 1⟩ ⟨i + 1, k ++ "_groups", Parts.group, 1⟩) (B q) :
    ∃ u, (Tiny u ∧ ((Menu.lined D Ends.oneSlot).at B q).Format u ∧ Spare D u) ∧ Cousins u w := by
  obtain ⟨-, lines, ⟨c, e⟩, -, held, cut⟩ := Dsl.Spec.framed_neat h; have paid := affordable_of_format e a.2.choose_spec
  obtain ⟨u, ⟨x, y, z⟩, v⟩ := H.lined (B' := B) (q := q) (B := Ends.oneSlot) s (fun _ => families_countable s) a.1 held e (patched _ c) cut dark
    (fun n => ⟨paid n, (agrees (paid n)).returns (quiet s (framed_parted h) H.format.1 name.1 (name.2 ▸ named_in h s p) (name.2 ▸ H.lit)) (H.text ▸ keeps n)⟩) rfl
  refine ⟨u, ⟨x, y, z, fun n ⟨i, k, _, _⟩ _ b _ r => ?_⟩, v⟩
  obtain ⟨⟨⟨pos, le⟩, o⟩, ⟨⟩, rfl⟩ := of_decide_eq_true r; obtain _ | i := i; · cases pos
  have t : ∀ k ∈ ["mask/dense", "mask/wide/dense"], (hosted (k ++ "*") ∧ hosted (k ++ "_groups" ++ "*")) ∧ ownerOf (k ++ "*") ≠ .all ∧ k ++ "*" ∈ ["mask/dense*", "mask/wide/dense*"] := by decide +kernel
  replace t := t k o; have := layers_le; dsimp only at le
  simp only [Mask.live, Mask.name, v _ _ t.1.1, v _ _ t.1.2]
  by_cases on : i < depth w ∧ ownerOf (k ++ "*") = who
  · exact fewest_of _ ((Nat.div_le_self ..).trans (Super.Hybrid.live_le ⟨_, k, Parts.part, 1⟩)) _ ((Nat.div_le_self ..).trans (Super.Hybrid.live_le ⟨_, _, Parts.group, 1⟩)) ((least i on.1 k o on.2).resolve_right (·.1 n))
  rw [show w (i + 1) (k ++ "*") = 0 from (not_and_or.1 on).elim (fun c => H.idle i le (not_lt.1 c) _ t.2.2) fun c => H.others _ t.2.1 c _ _ (owner_low (by omega) _)]; simp [Afford.fewest]
include h s
theorem all_off : ∀ o : Owner, o.Present → Off (familyOf D o) o := by
  obtain rfl := (Dsl.Spec.framed_neat h).1; have y := framed_parted h; have c := (near_suited s).1
  exact fun | .all, p => p.elim | .ints, _ => Transformer.ints_off (d := true) c y | .super, _ => Hybrid.super_off s y | .wide, p => General.off c p
/-- **Each member of a framed spec has tensors in the class's format**; their copies run as it does. -/
theorem framed_lays (a : aloof D ∧ ∃ v, (narrow D).Format v) (B q) {M} (member : IsMember spec M) : ∃ u, (Tiny u ∧ ((lined D Ends.oneSlot).at B q).Format u ∧ Spare D u) ∧ ∀ v, Cousins v u → (eval spec (spec.seated P v)).Equivalent (eval spec M) := by
  obtain ⟨rfl, lines, ⟨made, -⟩, ⟨plain, tidy⟩, -⟩ := Dsl.Spec.framed_neat h; have y := framed_parted h; have off := all_off h s; have home : spec.hosted = .ok () := (let ⟨_, _, _, _, k, _⟩ := Dsl.Spec.framed_ok h; k); have grain := Dsl.Spec.hosted_stepped home
  obtain ⟨⟨-, con, -⟩, ⟨far, -⟩, -⟩ := framed_sizes h; replace far : Depth.far = decide (8192 < Depth.context) := con ▸ far
  have sw {u v w : Tensors} (a : Cousins v u) (b : Cousins u w) : Cousins v w ∧ v 0 "mask/ints/family" = w 0 "mask/ints/family" ∧ v 0 "mask/super/family" = w 0 "mask/super/family" :=
    have c : Cousins v w := fun i k x => (a i k x).trans (b i k x); ⟨c, c _ _ (by decide +kernel), c _ _ (by decide +kernel)⟩
  have own : owner 0 "mask/ints/family" = .ints ∧ owner 0 "mask/super/family" = .super := by decide +kernel
  cases M <;> rename_i N <;> obtain ⟨family, m, is, paid, b⟩ := member <;> obtain ⟨-, -, fit, -⟩ := plainly_ok plain m <;> replace paid := paid.affords <;> have pile := (of_decide_eq_true fit).2.1
  · have span : Transformer.Spanned := by rw [Transformer.Spanned, far, decide_eq_true_eq]
    obtain ⟨⟨L, key⟩, floor⟩ := lodged_transformer fit is paid fun x u => by
      unfold Transformer.InBounds at b; dsimp only at b; split at b
      · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem u; obtain ⟨_, _, _, _, _, _, e, -⟩ := b.1 i lt; exact ⟨_, _, _, _, _, _, (List.getElem?_eq_some_iff.1 e).2⟩
      · obtain ⟨-, _, _, -, -, l⟩ := b; obtain ⟨_, _, _, _, _, _, _, e, -⟩ := l x u; exact ⟨_, _, _, _, _, _, e⟩
    obtain ⟨-, _, _, -, -, l⟩ : Transformer.CommitBounds N := (if_neg (by simp [key])).mp b
    have big i : N.layers[i]? = none ∨ ∃ x B t r e, N.layers[i]? = some [x, .feedForward B t r e] ∧ ∃ p ∈ Finset.Icc 1 4, ∃ g ∈ Finset.Icc 1 64, B.mlp.hidden = 128 * (p * g) ∧ dense (N.written.blocks i) = p * g := by
      cases e : N.layers[i]?; · exact .inl rfl
      obtain ⟨A, _, B, _, _, _, _, rfl, -, -, ⟨-, ⟨⟨p, u, g, v, k⟩, -⟩, -⟩, -⟩ := l _ (List.mem_of_getElem? e)
      exact .inr ⟨_, _, _, _, _, rfl, p, u, g, v, k, by rw [blocks_at, e]; exact (Transformer.text A B i 0 0 0).2.1.trans (by omega)⟩
    obtain ⟨parts, d⟩ := divided h m (by decide) paid fun i => by
      obtain e | ⟨_, _, _, _, _, -, p, u, g, v, -, k⟩ := big i; · exact ⟨1, by omega, 0, by omega, one_pos, dense_none e⟩
      rw [Finset.mem_Icc] at u v; exact ⟨p, u.2, g, v.2, u.1, k⟩
    obtain ⟨w, H, -⟩ := (Transformer.seated (d := true) s y span ⟨⟨key, L.vocab, L.context⟩, L.depth.2, fun f g lt => let ⟨j, u, _, _, _, e, k⟩ := floor f g lt; ⟨j, u, fun _ _ _ x => by cases e.symm.trans x; exact k⟩, steps_transformer (grain _ m) is, (show N.ends.context = Depth.context from L.context) ▸ ⟨con ▸ Int.even_of (Dsl.Spec.hosted_ok home).1.2, cased_transformer (Dsl.Spec.hosted_cased home _ m) is ⟨congrArg Dsl.Value.number (of_decide_eq_true fit).1.2.2, (framed_sizes h).2.1.1 ▸ far⟩⟩⟩ b (parts := parts) fun i x B t r e k => by
      obtain z | ⟨_, _, _, _, _, z, p, -, g, -, u, v⟩ := big i <;> cases k.symm.trans z
      have := d.split (by decide) ((List.getElem?_eq_some_iff.1 k).1.trans_le L.depth.2); exact ⟨this.1, _, this.2.1, by rw [← this.2.2, v, u]⟩).housed s y L.present off
    obtain ⟨u, f, c⟩ := H.closes h s L.present a ⟨rfl, rfl⟩ (fun _ c => Ints.patched s y L.present span tidy c H (fun i _ => d.1 i) m is) (dark_ints h s m pile H L.present is) (Transformer.agrees s y H.format.1 · far L.present H.lit)
      (d.keeps H (.head _))
      (fun i lt => List.forall_mem_cons.2 ⟨fun _ => Ints.least s y L.present H (fun i _ => d.1 i) i lt, List.forall_mem_singleton.2 (absurd · (by decide +kernel))⟩) B q
    refine ⟨u, f, fun v k => ?_⟩; obtain ⟨k, e, -⟩ := sw k c
    rw [Dsl.Spec.seated, if_pos ⟨L.present, e ▸ H.lit⟩, Dsl.Spec.openedInts, Transformer.readInts_cousins k]; exact (H.alike _).symm
  · obtain ⟨L, fine⟩ := lodged_hybrid fit is
    obtain ⟨w, H, -⟩ := (Hybrid.seated s y ⟨L.present, L.vocab, L.context, far, L.depth.2, fine, (framed_sizes h).2.1.1 ▸ steps_hybrid (grain _ m) is, (framed_sizes h).2.1.1 ▸ cases_hybrid (Dsl.Spec.hosted_cased (let ⟨_, _, _, _, k, _⟩ := Dsl.Spec.framed_ok h; k) _ m) is⟩ b 1).housed s y L.present off
    obtain ⟨u, f, c⟩ := H.closes h s L.present a ⟨rfl, rfl⟩ (fun _ c => Super.patched s y L.present tidy c H m is) (dark_super h s m pile H L.present is) (Hybrid.agrees s y H.format.1 · L.present H.lit _)
      (fun n => let ⟨_, t, k⟩ := required h m paid n; k.mono fun i lt _ x => ⟨x, fun _ _ => by simp only [Dsl.Model.counts, Dsl.Cost.counts, ite_self, List.mem_singleton.1 (t i lt), le_refl]⟩)
      (fun _ _ k u x => absurd x (by clear * - u; revert k; decide +kernel)) B q
    refine ⟨u, f, fun v k => ?_⟩; obtain ⟨k, e, g⟩ := sw k c
    rw [Dsl.Spec.seated, e, g, H.others .ints nofun nofun _ _ own.1, if_neg (by simp), if_pos (.inr ⟨L.present, H.lit⟩), Dsl.Spec.openedSuper, Hybrid.opened_cousins y k, ← con]; exact (H.alike _).symm
  · have L := lodged_general fit is; have short := framed_short h (Bool.eq_false_iff.2 fun x => absurd (L.present.symm.trans (far_parted x).2.1) nofun)
    have ⟨_, _, _, rope, _, _, ⟨_, _, _, _, _, turns⟩, _, l⟩ := b
    obtain ⟨f, pick, pos, patched⟩ := Wide.patched (rope := rope) s L.present tidy plain made m is fun x u => let ⟨A, M, e, k, _⟩ := l x u; ⟨A, M, e, k.2.2.2⟩
    have big i A (M : General.TiledMLP) (e : N.layers[i]? = some [.attention A, .tiledMLP M]) : dense (N.written.blocks i) = M.dense_tiles := by rw [blocks_at, e]; exact (General.text A M i 0 0 0).2.1.trans (Nat.zero_add _)
    obtain ⟨parts, d⟩ := divided h m (by decide) paid fun i => by
      cases e : N.layers[i]?; · exact ⟨1, by omega, 0, by omega, one_pos, dense_none e⟩
      obtain ⟨A, M, rfl, -, _, _, -, -, ⟨⟨p, u, g, v, k⟩, -⟩, -⟩ := l _ (List.mem_of_getElem? e); rw [Finset.mem_Icc] at u v; exact ⟨p, u.2, g, v.2, u.1, (big i A M e).trans k⟩
    obtain ⟨w, H, lays⟩ := (General.seated (C := ⟨fun i => (parts i, dense (N.written.blocks i) / parts i), (rope <| f ·), pick⟩) s L.present ⟨⟨L.vocab, L.context⟩, L.depth, steps_general (grain _ m) is, short, fixed_general (Dsl.Spec.hosted_cased (let ⟨_, _, _, _, k, _⟩ := Dsl.Spec.framed_ok h; k) _ m) (of_decide_eq_true fit).1.2.2 is⟩ b ⟨fun a => General.rows_up L.present short ▸ L.context ▸ turns _,
      fun i x u => have e := General.pair_iff.1 u; ⟨big i _ _ e ▸ d.split (by decide) ((List.getElem?_eq_some_iff.1 e).1.trans_le L.depth.2), pos i _ _ e⟩⟩).housed s y L.present off
    have least i A M e := big i A M e ▸ d.1 i
    obtain ⟨u, f, c⟩ := H.closes h s L.present a ⟨rfl, rfl⟩ (fun _ c => by cases made.symm.trans c; exact patched w _ H (let ⟨a, b, c, d, e⟩ := lays.more; ⟨a, b, c, d, e⟩) least) (dark_wide h s m pile H L.present is) (General.agrees s y H.format.1 · L.present H.lit)
      (d.keeps H (.tail _ (.head _)))
      (fun i lt => List.forall_mem_cons.2 ⟨(absurd · (by decide +kernel)), List.forall_mem_singleton.2 fun _ => let ⟨A, M, e, _⟩ := l _ (List.getElem_mem (H.deep ▸ lt)); have e := e ▸ List.getElem?_eq_getElem _; Wide.least s L.present H lt e (least i A M e)⟩) B q
    refine ⟨u, f, fun v k => ?_⟩; obtain ⟨k, e, g⟩ := sw k c
    rw [Dsl.Spec.seated, e, g, H.others .ints nofun nofun _ _ own.1, H.others .super nofun nofun _ _ own.2, if_neg (by simp), if_neg (by simpa using Bool.eq_false_iff.2 fun x => absurd (L.present.symm.trans (far_parted x).2.1) nofun), Dsl.Spec.openedWide, General.read_cousins k]; exact (H.alike _).symm
  exact absurd (is.1.1 ▸ (of_decide_eq_true fit).1.1) nofun
end KL.Menu
