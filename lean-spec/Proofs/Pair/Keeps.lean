-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalMemberFamily

/-! In the integer schemes the committed model keeps the member's written form. -/

noncomputable def KL.Final.writtenOf : KL.Eval.LanguageModel → KL.Dsl.Model | .transformer N | .hybrid N | .general N | .bf16 N => N.written
theorem KL.Final.scheme_written (M) : (KL.Final.writtenOf M).scheme = KL.Final.schemeOf M := by cases M <;> rfl

namespace KL.Menu
open Spec Eval Views
open Dsl.Cost (dense partings)
attribute [-instance] Depth.plain
attribute [local instance] Depth.reach
variable {spec : Dsl.Spec} [P : Depth] {D : Llama.Dial} (h : spec.framed = .ok (.menu P D)) (s : fulfilled D)
include h s
theorem framed_keeps (a : aloof D ∧ ∃ v, (narrow D).Format v) (B q) {M} (member : IsMember spec M) : ∃ u, (Tiny u ∧ ((lined D Ends.oneSlot).at B q).Format u ∧ Spare D u) ∧ ∀ v, Cousins v u → (eval spec (spec.seated P v)).Equivalent (eval spec M) ∧ Final.writtenOf (spec.seated P v) = Final.writtenOf M := by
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
    rw [Dsl.Spec.seated, if_pos ⟨L.present, e ▸ H.lit⟩, Dsl.Spec.openedInts, Transformer.readInts_cousins k]; exact ⟨(H.alike _).symm, H.text⟩
  · obtain ⟨L, fine⟩ := lodged_hybrid fit is
    obtain ⟨w, H, -⟩ := (Hybrid.seated s y ⟨L.present, L.vocab, L.context, far, L.depth.2, fine, (framed_sizes h).2.1.1 ▸ steps_hybrid (grain _ m) is, (framed_sizes h).2.1.1 ▸ cases_hybrid (Dsl.Spec.hosted_cased (let ⟨_, _, _, _, k, _⟩ := Dsl.Spec.framed_ok h; k) _ m) is⟩ b 1).housed s y L.present off
    obtain ⟨u, f, c⟩ := H.closes h s L.present a ⟨rfl, rfl⟩ (fun _ c => Super.patched s y L.present tidy c H m is) (dark_super h s m pile H L.present is) (Hybrid.agrees s y H.format.1 · L.present H.lit _)
      (fun n => let ⟨_, t, k⟩ := required h m paid n; k.mono fun i lt _ x => ⟨x, fun _ _ => by simp only [Dsl.Model.counts, Dsl.Cost.counts, ite_self, List.mem_singleton.1 (t i lt), le_refl]⟩)
      (fun _ _ k u x => absurd x (by clear * - u; revert k; decide +kernel)) B q
    refine ⟨u, f, fun v k => ?_⟩; obtain ⟨k, e, g⟩ := sw k c
    rw [Dsl.Spec.seated, e, g, H.others .ints nofun nofun _ _ own.1, if_neg (by simp), if_pos (.inr ⟨L.present, H.lit⟩), Dsl.Spec.openedSuper, Hybrid.opened_cousins y k, ← con]; exact ⟨(H.alike _).symm, H.text⟩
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
    rw [Dsl.Spec.seated, e, g, H.others .ints nofun nofun _ _ own.1, H.others .super nofun nofun _ _ own.2, if_neg (by simp), if_neg (by simpa using Bool.eq_false_iff.2 fun x => absurd (L.present.symm.trans (far_parted x).2.1) nofun), Dsl.Spec.openedWide, General.read_cousins k]; exact ⟨(H.alike _).symm, H.text⟩
  exact absurd (is.1.1 ▸ (of_decide_eq_true fit).1.1) nofun
end KL.Menu

namespace Proofs.Pair.Key
open KL KL.Final KL.Klv KL.Bridge KL.Ends KL.Spec
theorem keepsText [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {depth D} (e : setup.layout.lineup = .menu depth D) {M} (member : Eval.IsMember x.read M) :
    ∃ w : setup.Weights, ∃ N ∈ x.read.opened w.tensors, (Eval.eval x.read N).Equivalent (Eval.eval x.read M) ∧ writtenOf N = writtenOf M := by
  obtain ⟨walk, framed⟩ := Dsl.Spec.framed_of (Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec) e
  have s := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 made.2).1)).1).1; rw [e] at s
  obtain ⟨z, -⟩ := pair_blank _ _ made.2 0 Lineup.length_members.1
  have room : Cards.memberFaults setup.schedules setup.layout = [] := List.isEmpty_iff.1 tie.holds
  rw [Cards.memberFaults, if_pos (by rw [e])] at room
  obtain ⟨lie, word⟩ := Cards.room_lie _ _ e room
  have zero (v : List ℕ → ZMod HashCore.F128.p128) : setup.layout.branch v = 0 := by simp [Layout.branch, word, sumT]
  obtain ⟨b, mb, any⟩ := (Proof.inFormat (Proof.loose setup z.1 (unfixed_ofRead read _))).1.1
  rw [zero, List.getElem?_map, pair, pairAt, Setup.members, e] at mb; cases mb
  obtain ⟨u, f, k⟩ := Menu.framed_keeps framed (of_decide_eq_true s).1 ⟨word.2, _, any.1⟩ _ _ member
  obtain ⟨y, -, agree⟩ := Cards.roomed _ _ e room made.1 z f.1 f.2.1 f.2.2.1 f.2.2.2
  have same := Shapes.same lie agree
  refine ⟨Proof.loose setup y.1 (unfixed_ofRead read _), _, Dsl.Spec.opened_framed walk, k _ (Twins.cousins ?_)⟩
  show Twins (setup.layout.at .weight y.1.1 y.1.1) u
  rw [Cards.read, Layout.at, zero] at same agree; rw [Layout.at, zero]; exact Shapes.twins (fun _ _ _ => f.2.2.1.shaped) same agree
theorem keeps [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {depth D} (e : setup.layout.lineup = .menu depth D) {M} (member : Eval.IsMember x.read M) :
    ∃ w : setup.Weights, ∃ N ∈ x.read.opened w.tensors, (Eval.eval x.read N).Equivalent (Eval.eval x.read M) ∧ schemeOf N = schemeOf M :=
  let ⟨w, N, a, b, c⟩ := keepsText setup read tie made e member; ⟨w, N, a, b, by rw [← scheme_written, c, scheme_written]⟩
theorem oneText {x N N'} (a : Eval.Transformer.Written x N) (b : Eval.Transformer.Written x N') : N.written = N'.written := by
  have l {N} (a : Eval.Transformer.Written x N) : N.layers.map (fun l => Dsl.Value.list (l.map Eval.Transformer.scheme.written)) = x.layers.map fun y => .list [y.1.written, y.2.written] :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (a.2.imp (by rintro _ _ ⟨_, _, _, _, rfl⟩; rfl)))
  unfold Eval.Network.written; rw [l a, l b]
  exact congrArg (fun E : Eval.Int.Ends => Dsl.Model.mk _ (_ :: E.fields) _ _) (a.1.trans b.1.symm)
/-- Outside bf16 each member is committed as it is written. -/
theorem asWritten [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {M} (member : Eval.IsMember x.read M) :
    ∃ w : setup.Weights, ∃ N ∈ x.read.opened w.tensors, (Eval.eval x.read N).Equivalent (Eval.eval x.read M) ∧ ((writtenOf M).scheme ≠ .bf16 → writtenOf N = writtenOf M) := by
  have d := Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec
  obtain ⟨U, walk, key, -⟩ := Dsl.Spec.derives_ok d
  obtain ⟨model, one, -, k⟩ | k := Dsl.Spec.walk_ok walk; swap
  · obtain ⟨P, D, rfl⟩ : ∃ P D, U = .menu P D := by obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok k; exact ⟨_, _, rfl⟩
    have e : setup.layout.lineup = .menu P D := by revert key; cases setup.layout.lineup <;> intro k <;> cases k; rfl
    obtain ⟨w, N, a, b, c⟩ := keepsText setup read tie made e member; exact ⟨w, N, a, b, fun _ => c⟩
  obtain ⟨w, N, a, member', b⟩ := Proof.members setup read tie made M member
  refine ⟨w, N, a, b, fun ints => ?_⟩
  obtain ⟨-, S, walked, -⟩ | ⟨floats, -⟩ := k; swap
  · cases M <;> obtain ⟨_, f, i, -⟩ := member <;> rw [one] at f <;> cases List.mem_singleton.1 f <;> exact absurd (i.1.1.symm.trans floats) ints
  obtain ⟨y, ⟨numbers, -⟩, -⟩ := Dsl.Model.ten_sized walked
  have all {M} (member : Eval.IsMember x.read M) : ∃ N, M = .transformer N ∧ Eval.Transformer.Written y N := by
    cases M <;> obtain ⟨_, f, i, -, b⟩ := member <;> rw [one] at f <;> cases List.mem_singleton.1 f <;> have z := (Dsl.Model.numbers_ok numbers).2.2.1.symm.trans i.1.1
    rotate_left; iterate 3 exact Dsl.Scheme.noConfusion z
    exact ⟨_, rfl, Eval.Transformer.written_of numbers i (by rwa [Eval.Transformer.InBounds, if_pos (Dsl.Model.keygen numbers i)] at b)⟩
  obtain ⟨_, rfl, p⟩ := all member; obtain ⟨_, rfl, q⟩ := all member'
  exact oneText q p
end Proofs.Pair.Key
