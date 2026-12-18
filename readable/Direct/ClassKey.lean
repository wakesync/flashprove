-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key of a class is valid, and plans serve it. -/
import Direct.ClassPages
import Direct.ClassPlans
import Direct.OnceCommit
import Direct.HonestFormatText
noncomputable section
namespace Readable.Inputs
open KL KL.Klv KL.Bridge Direct Roll
variable {x : Inputs} {C lines T}
theorem classed (m : x.menu = some (C, lines)) : x.Classed := fun T e =>
  ⟨class_once_twinned m e, by obtain ⟨_, -, rfl⟩ := texts_menu m e; exact ⟨@guard_twinned (_) _, rfl, rfl⟩, class_batch_twinned m e⟩
variable {passes K N L S Y d text} (k : x.ClassKeyed C lines passes K N L) (c : K.listing.blinded.ClassConstant N L S Y d text)
include k
theorem ClassKeyed.terms : K.terms = C.terms := let ⟨_, o⟩ := key_opened k.key; (congrArg (·.terms) o.is).trans (menu_terms k.menu).1.symm
theorem ClassKeyed.matches (one : Single L S Y) : let _ := C.outline Menu.allChannels; Matches (S.at Ends.oneSlot K.terms.toManner) := by
  intro _; obtain ⟨layers, blocks, v⟩ := k.sizes; have cards := (menu_terms k.menu).2
  have := one.models; rw [Setup.models, k.layout.1, k.kind.2.1] at this; cases this
  have a : @Menu.layers (C.depth lines) = C.host.layers ∧ @Menu.Depth.blocks (C.depth lines) = 64 := by
    unfold Menu.layers Menu.Depth.blocks Menu.Class.depth; cases C.chunks <;> simp only [if_true, Nat.succ_ne_zero, if_false] <;> omega
  rw [k.terms]
  refine ⟨rfl, congrArg (· + 1) a.1, rfl, (congrArg (8 * · * 16 * 32) a.2).trans ?_, rfl, rfl, (congrArg (8 * · * 16 * 32) a.2).trans v.symm⟩
  show _ = volume ({ name := "v_owner", size := C.cards, isCard := true } :: (Model.cutLines (2 ^ 18) C.cards 11).tail); rw [cards]; decide +kernel
include c
theorem class_guard : let _ := C.outline Menu.allChannels; 0 < C.terms.vocabulary ∧
    ∀ s, (pairMeaning (K.listing.blinded.slim N).unfed L).Shaped s ↔ RowsFit (rawAt s 0) (rawAt s 1) := by
  intro _; obtain ⟨⟨-, one, -⟩, -, stock, ends, -⟩ := c
  exact ⟨k.sizes.2.2 ▸ by decide, fun s => guards_iff k.layout.2.1 s k.layout.2.2 (one.pair ..) (k.matches one) (ends _ (by erw [one.pair]; exact .head _)) (show C.terms.prompted = _ from k.terms ▸ stock.1)⟩
/-- **The key is valid, and plans serve it.** -/
theorem class_key (s : x.Sited C lines K L) (certs : Certificates) (n : K.Numbers) : let B := K.listing.blinded
    let v := B.variant N L (B.job N L S Y) (pairMeaning (B.slim N).unfed L) none
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart) ∧
    ∃ P, (v.key.Lends N v.picks v.asides P ∧ ∀ X ∈ [P, Statements.withCommonTape P], Key.Served v.files.schedules X ∧ v.Planned X) ∧
      B.Voiced x N L (B.job N L S Y) (pairMeaning (B.slim N).unfed L) P := by
  intro B v
  obtain ⟨⟨snug, one, shapes⟩, sizes, stock, ends, roomy, data, blank, -⟩ := id c
  let J := B.job N L S Y; let M := pairMeaning (B.slim N).unfed L; let H := listing B N; let A := B.asides N L J M
  obtain ⟨worded, -, t, -, kept, once⟩ := (classed k.menu).tidy k.key
  obtain ⟨T, o⟩ := key_opened k.key; obtain ⟨v₀, shaped⟩ := class_guard k c; obtain ⟨_, -, is⟩ := texts_menu k.menu o.texts
  simp only [List.forall_mem_cons] at kept once
  obtain ⟨⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, -⟩ := once
  have near {P : Program} (h : P.Laid) (i : P.index.isSome) : P.near.map (·.2) = some indexRule :=
    let ⟨y, m⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.trans i : P.near.isSome); by rw [Program.near, m, indexRule, ← (h.near y m).1]; rfl
  have w : K.weights = _ := congrArg (·.weights) o.is; have g : K.safeguard = _ := congrArg (·.safeguard) o.is
  have framed {D : Committed} {f : Frame} (e : D = f.committed D.commit D.link) (z : D.Sized) : Framed D f ∧ 0 < f.cards ∧ f.rows.sum ≠ 0 := by
    rw [e] at z ⊢; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, z.2.2.1⟩, Nat.pos_of_mul_pos_right z.2.2.2.1, (Nat.pos_of_mul_pos_left z.2.2.2.1).ne'⟩
  have sw := (n.2.2.2 false).1; have sg := (n.2.2.2 true).1
  have fw := framed w sw; have fg := framed g sg
  have guard : ProvesOnce T.guardProof T.guardFrame M.Shaped ∧ OnceProved T.guardProof (.commit x true) T.guardFrame M.Shaped := by
    rw [is] at fg ⊢; let _ := C.outline Menu.allChannels
    exact ⟨(guard_proves k.layout.2.1 v₀ fg.2.2).mono fun s => (shaped s).2, have c := (menu_terms k.menu).2
      commit_proved ⟨c, c⟩ (fun s => (shaped s).1) ⟨.cons guardRows.den .nil, _, ⟨guardFormat.den, .classGuard k.menu rfl⟩, states_guard k.layout.2.1 v₀⟩⟩
  obtain ⟨valid, planned⟩ := k.formed.stocked certs snug one shapes ⟨fun g l => by
    cases g <;> cases l
    · obtain ⟨y, W, b, h⟩ := class_once k c s o.texts fw.2.2
      simpa only [true_imp_iff, Bool.false_eq_true, if_false] using h.enforces (K := K.listing) worded.1 t ((b.gives o.weights.1).1.expands k.checked ⟨a₁, fun _ => near kept.2.1.2 a₃⟩) fw.1
    · exact ((link_proves fw.2.1).mono fun _ _ => nofun).enforces (R := fun w => true = false → M.Format w) t (o.weights.2.expands k.checked ⟨a₂, nofun⟩) fw.1
    · exact (guard.1.mono fun _ h _ => h).enforces (R := fun w => false = false → _) t (o.safeguard.1.expands k.checked ⟨b₁, fun _ => near kept.2.2.2.1.2 b₃⟩) fg.1
    · exact ((link_proves fg.2.1).mono fun _ _ => nofun).enforces (R := fun w => true = false → M.Shaped w) t (o.safeguard.2.expands k.checked ⟨b₂, nofun⟩) fg.1,
    (class_shown k c s worded kept.1.2 M).shows worded.2.2 (by unfold Key.job; cases Key.shared _ <;> rfl)⟩ sizes stock ends
  have r := k.formed.orderly snug
  have lists : J.Lists B N := by
    have kind := k.formed.kind (H := {}) (A := ⟨fun _ => {}, {}, [], [], []⟩)
    unfold J Key.job; cases e : B.shared
    · exact flat_lists r.apart.of_cons (by simpa [B, e, Key.papers, Key.thin, Key.papersBy, stock.1] using kind)
    · exact packed_lists r.apart.of_cons stock.1
  have placed := lists.placed snug r.told r.apart
  obtain ⟨mask, masks, batch⟩ := class_batchProved k c s o.texts M
  have vows m := (Key.promise_kept (H := H) (maskOf := m) t placed lists snug.blind).1
  obtain ⟨pins, q, ahead, own, batch, of⟩ := batch.voiced k.checked o.batch worded.2.2 (congrArg (·.kinds) o.is) t vows
  have voiced g l : ∃ p future, Parameters.owns p = 0 ∧ ∃ v : ((B.side g).program l).Voiced (B.onceGiven N p future g l) [(givenAns, .answers KL.given givenZ)]
      (fun _ w => (if g then M.Shaped else M.Format) (w wts) ∧ clip ((B.slim N).pair.side g).shape (w wts) = w wts) ⊤ (B.onceRig N H A g l) (B.side g).start,
      v.Of (T.once x g l).1 (T.once x g l).2.1 (T.once x g l).2.2 := by
    cases g <;> cases l
    · exact (class_onceProved k c s o.texts).voiced (K := K.listing) k.checked o.weights.1 worded.1 w sw a₁ a₃
    all_goals refine .imp (fun _ => .imp fun _ => .imp_right (.elim · fun (z : Program.Spoken ..) (h : z.Of ..) => ⟨_, h.voiced⟩)) ?_
    exacts [(link_proved ..).spoken k.checked o.weights.2 (congrArg ({ · with commit := B.weights.commit }) w) sw a₂ nofun,
      guard.2.spoken k.checked o.safeguard.1 g sg b₁ fun _ => b₃, (link_proved ..).spoken k.checked o.safeguard.2 g sg b₂ nofun]
  choose p future owns voiced from' using voiced
  let z : B.Honest N H A (B.promise N L J M (mask ahead)) := ⟨(·.elim q fun i => p i.1 i.2), (·.elim ahead fun i => future i.1 i.2),
    ⟨fun i => owns i.1 i.2, own⟩, voiced, batch⟩
  have runs := valid.1.passes.toRuns
  obtain ⟨y, rules, served, named⟩ := Key.planned ⟨t, k.formed.coded, runs.sized.1, runs.form, ⟨z.batch.recorded (.head _), fun g l => (z.once g l).recorded (.head _)⟩,
    Key.hides_blinded.1.trans n.2.1, .refl _, fun _ _ => List.nil_sublist _⟩ (prepared_safe (M := M) runs.prepared).1 (vows _) z k.formed.indexed (k.formed.listed.2.2.trans_ne (by decide +kernel)) (.head _)
    k.formed.budget runs.doors ⟨pins, n.2.2.1⟩ (Key.promise_kept (H := H) (maskOf := mask ahead) t placed lists snug.blind).2
  refine ⟨valid, y.scrolls, ⟨⟨_, _, vows _, ⟨z⟩, y, rules.1, rfl⟩, fun X m => ?_⟩,
    ⟨T, mask, _, ⟨o.texts, masks⟩, z, rfl, y, ⟨rfl, rules⟩, ⟨from', of⟩, named, Key.promise_unnamed t lists y rules⟩, Key.promise_signed t lists y (served _ (.head _)).2.1⟩
  obtain ⟨s, promised⟩ := served X m
  exact ⟨s, planned X s.1.1 ⟨s.2.1.2, s.2.2.1.1⟩ roomy ⟨data.1, data.2, promised⟩ blank⟩
end Readable.Inputs
