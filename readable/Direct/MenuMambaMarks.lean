-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The marks of the edges of windows, for any digits. -/
import Direct.MenuMambaSpec
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Readable.Direct.Super
open Function (update update_of_ne update_self)
open Finset (range)
open KL.Super.Hybrid (head)
open Nemotron (tok cell)
variable [Setting] {Z : Zone}
theorem _root_.Readable.Direct.Zone.Spans.less {D E : Dict} {A} (h : Z.Spans E A) (s : D ⊆ E) (l : ∀ u ∈ E.axes, u ∈ D.axes ∨ ∀ i, Z.live u i) : Z.Spans D A :=
  ⟨fun up v m b i lt k => h.1 up v m b i lt fun j => (l v j).elim k (· i), fun η r a => (h.2 η r a).mono s⟩
variable [Booked] [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo] {K : Masks} {H : Known} [Zn Z] [Kit K]
  {m : Menu.View} [Kinded Z m] {i n : ℕ}
abbrev markFields : List (String × ℕ) := edgeDigits.map (·.1, 1) ++ [("spare", 0)]
include G Z in
theorem words_marks (len : edgeDigits.length = n ∧ 0 < n ∧ n ≤ 4) (c g) : Does (words.V m "marks" (mixerHeads ++ [edge, mark]) (edgeDigits.map (·.1, 1)) false) fun p l =>
    l = [.table p.grid c g] ∧ Lain p (wordAxes m (mixerHeads ++ [edge, mark])) (edgeDigits.map (·.1, 1)) 0 false ∧ mark ∈ p.grid.slots := by
  have w : ((edgeDigits.map (·.1, 1)).map (·.2)).sum = n := by simp [Function.comp_def, len.1]
  have a : 0 < Bd.group.size := by have := G.group.size _ (.head _); simp [Readable.bare] at this; omega
  have e : firstSlot (mixerHeads ++ [edge, mark]) (roundUp n 4) = 3 := by
    rw [show roundUp n 4 = 4 by simp only [roundUp, ceilDiv]; omega]
    simp [firstSlot, mixerHeads, List.findIdx_cons, G.member.1, boundedOf, axis, edge, mark, show ¬Bd.group.size * 1024 * 4 ≤ 256 by omega, log2]; decide +kernel
  have k : card :: [] ++ [m.slot, span] ++ mixerHeads ++ [edge, mark] ++ [Model.pos] = wordAxes m (mixerHeads ++ [edge, mark]) := by simp [wordAxes, Menu.View.tokens, Classy.position]
  unfold Hybrid.words.V Hybrid.laid.V; simp only [List.splitAt_eq, w, e]
  rw [List.find?_cons_of_pos (by show decide (64 * n % 4 = 0) = true; simp; omega), Option.getD_some,
    show roundUp n (4 / (Readable.volume (List.drop 3 (mixerHeads ++ [edge, mark]))).gcd 4) - n = 0 by show roundUp n (4 / Nat.gcd 64 4) - n = 0; simp [roundUp, ceilDiv]]
  refine .one (.tableOn c g ((Inner.fitted Z (m := m) (on := mixerHeads ++ [edge, mark])).sub fun a j => wordAxes_perm.subset
    (k ▸ List.mem_append_left _ (List.mem_cons_of_mem _ j))) (by simp [Unmasked, Model.pos, axis])) fun t ⟨F, s, _, _, _, _, o, _⟩ =>
    .pure ⟨rfl, ⟨F, (Fielded.of F).left, s.trans k, by simp [F.width, widthOf], rfl, rfl⟩, o ▸ .tail _ (.head _)⟩
/-- **The marks**, whose two rules have these values. -/
theorem marking_of {z z'} (len : edgeDigits.length = n ∧ 0 < n ∧ n ≤ 4) (off : edgeDigits.map (offset markFields ·.1) = (List.range n).map (·, 1))
    (up : (offset markFields "upper").1 + (offset markFields "upper").2 ≤ n)
    (tab : S.marks = ⟨marksCell i, n, [], ⟨[z, z'], (marksCell i, n) :: (List.range 32).map fun k => (S.marksAt i (.on [KL.Super.Axis.edge]) (.num k), n), []⟩⟩)
    (ruly : ∀ y ∈ [z, z'], Loose K y ∧ Exactly K (onHeads [edgeD]) y.free)
    (val : ∀ x e, H x → Ok e → let b j := (marksCell i).bits x.W (update e Nemotron.Axis.mark j)
      (K.sums z).val x.W e = ∑ j ∈ range 32, (((List.range n).map fun k => 64 ^ k * b j k).sum + if Hybrid.far then 64 * spell (b j) (offset markFields "upper").1 (offset markFields "upper").2 *
        (if M.spans ≤ 32 * j then 1 else 0) else 0) - ((List.range n).map (64 ^ ·)).sum ∧
      (K.sums z').val x.W e = ∑ j ∈ range 32, j * (edgeDigits.zipWith (fun c k => (c.2.1 : ℤ) * b j k) (List.range n)).sum - (K.sums (S.edges i)).val x.W e) :
    Marking K Z H m i := fun edges H' tabs mem known => by
  unfold Hybrid.marks.V
  refine (words_marks (Z := Z) len (cell i "mamba/steps/marks") (groupsOf [(head, hA), edgeD, markD])).one fun p ⟨L, slots⟩ => ?_
  have B := berth (K := K) (Z := Z) [(head, hA), edgeD, markD] (mixerHeads ++ [edge, mark]) i "mamba/steps/marks" L wordAxes_perm
  change Berth _ _ _ _ (marksCell i) _ at B
  have w : p.grid.table.width = n := by simp [L.width, widthOf, Function.comp_def, len.1]
  extract_lets hots apart go
  have e : hots = (List.range n).map (p.grid.run · 1) := by
    simpa [hots, L.plain.1, L.on.field, Function.comp_def] using congrArg (List.map fun y : ℕ × ℕ => p.grid.run y.1 y.2) off
  have e' : apart = (List.range n).map (64 ^ ·) := List.ext_getElem (by simp [apart, e]) (by simp [apart])
  let D := onHeads [edgeD]; have V : Dict.Valid ([markD] ++ D) := Dict.valid _
  have s₁ : D ⊆ onHeads [edgeD, markD] := by unfold D; part_of
  have s₂ : onHeads [edgeD, markD] ⊆ [markD] ++ D := by unfold D; part_of
  have free : ∀ u ∈ [mark], ∀ i, Z.live u i := KindZone.all _
  have spans : Z.Spans D (Grid.sized.V p.grid) := B.spans.less s₁ fun u j => by
    by_cases c : u = mark; · exact .inr (free u (by simp [c]))
    left; simpa [D, Dict.axes, c] using j
  have planes {x} (s : B.Has x) : List.Forall₂ (Zoned Z x ([markD] ++ D)) hots ((List.range n).map fun k e => (marksCell i).bits x.W e k) := by
    simpa [e, List.forall₂_same] using fun k lt => (s.2.plane (w ▸ lt)).mono s₂
  suffices ∀ past, (∀ x, B.Has x → Zoned Z x ([markD] ++ D) past fun e => if Hybrid.far then 64 * spell ((marksCell i).bits x.W e) (offset markFields "upper").1
      (offset markFields "upper").2 * (if M.spans ≤ 32 * e Nemotron.Axis.mark then 1 else 0) else 0) → Does (go past) fun hots l => (∀ a ∈ hots, Scan.Own a) ∧
      Spoken H' (.table p.grid (cell i "mamba/steps/marks") (groupsOf [(head, hA), edgeD, markD]) :: l) [cell i "mamba/steps/marks"] (Told K S.marks.own {}) tabs (Hots i Z · hots) by
    refine .ite (fun f => .made (makes_marking Names.bare) fun y Y => this _ fun x s => ?_) fun f => this _ fun x s => (Zoned.ofNat (k := 0)).congr (by simp [f])
    rw [L.plain.1, String.empty_append, L.on.field]
    exact (((Zoned.ofNat (k := 64)).mul ((Zoned.run s.2 (w ▸ up)).mono s₂)).mul (Is.shows Y (g := fun e => if M.spans ≤ 32 * e Nemotron.Axis.mark then 1 else 0)
      fun η e m => by simp [m.get (.head _)]).on).congr (by simp [f])
  intro past P
  simp only [go, Part.rule.V, L.on.hashed, Bool.false_eq_true, if_false]
  refine .one .own fun _ _ => .made (makes_counting Names.bare) fun y Y => .one .own fun _ _ => .pure ⟨e ▸ List.forall_mem_map.2 fun _ _ => ⟨le_rfl, fun _ => .self (.run B.fair)⟩, by
    simp [Event.Inside], ?_⟩
  have one x (k : H' x) (s : B.Has x) : Eqs Z x D _ ((K.sums z).val x.W) := ((((Zoned.weighed (cs := apart) (planes s)).add (P x s)).sums' (A := [mark]) [markD] V (.refl _) free).sub
    (.intCast (z := apart.sum))).1.congr fun η e m _ => by
      rw [(val x e (known x k).1 m.ok).1, e']; simp only [summed, Dict.vars, List.map, List.zipWith_map, List.zipWith_self, update_self]; rfl
  have two x (k : H' x) (s : B.Has x) : Eqs Z x D _ ((K.sums z').val x.W) := ((((Is.shows Y (g := fun e => e Nemotron.Axis.mark) fun η e m => by simp [m.get (.head _)]).on.mul
    (Zoned.weighed (cs := edgeDigits.map (·.2.1)) (planes s))).sums' (A := [mark]) [markD] V (.refl _) free).sub (known x k).2.2).1.congr fun η e m _ => by
      rw [(val x e (known x k).1 m.ok).2]; simp only [summed, Dict.vars, List.map, List.zipWith_map, update_self]; rfl
  have new : Nemotron.Axis.mark ∉ Spec.varsOf (tok S.B S.heads ++ [.on [KL.Super.Axis.edge]]) := fun j => by
    have := (List.nodup_cons.1 V.vars).1; revert j; free_simp [Free.token, Scene.heads]; simp [D, Seats.dict] at this; tauto
  have cut k : S.marksAt i (.on [KL.Super.Axis.edge]) k = ⟨cell i "mamba/steps/marks", (tok S.B S.heads ++ [.on [KL.Super.Axis.edge]]) ++ [k]⟩ := by simp [Scene.marksAt]
  refine (B.table ⟨w, len.2.1⟩ (fun x k => (known x k).2.1.fit) (.ownK V.tail z (ruly _ (.head _)) B.fair spans (fun x k => ⟨k.2.2.1.mono s₁, one x k.1 k.2.2⟩)
    (.ownK V.tail z' (ruly _ (.tail _ (.head _))) B.fair spans (fun x k => ⟨k.2.2.1.mono s₁, two x k.1 k.2.2⟩) (.nil fun x k => ?_))) fun _ => ?_).mono
    (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · simpa [Hots, e, len.1, List.forall₂_same] using fun j lt => (k.2.2.2.plane (w ▸ lt)).congr (g := ((marksCell i).plane j).val x.W) fun _ _ _ _ => rfl
  · refine .maskedPlace mem B.valid B.fair B.spans (tab ▸ ⟨rfl, w.symm⟩) (tab ▸ B.spells) ?_ fun x k => ⟨(known x k.1).2.1.fit, fun _ η e m j y => ?_⟩ <;> rw [tab]
    · exact List.forall_mem_cons.2 ⟨B.exact.sub fun _ => id, fun u j v o => ((ruly u j).2.sub (fun _ => id) v o).imp_right fun c => List.map_subset _ s₁ c⟩
    have s : B.Has x := ⟨(known x k.1).2.1.fit, Spread.on (k.2 _ (.head _)) B.fair B.spells B.spans.1⟩
    have here := y η ⟨m.range, fun _ _ => rfl⟩ ((B.spans.live B.fair m.range).2 j)
    have m' : Match D η e := m.mono s₁; have j' : Z.In D η := j.mono s₁
    refine ⟨List.forall_mem_cons.2 ⟨((one x k.1 s).zero_at m' j').1 (here _ (.tail _ (.head _)) rfl), List.forall_mem_singleton.2
      (((two x k.1 s).zero_at m' j').1 (here _ (.tail _ (.tail _ (.head _))) rfl))⟩, List.forall_mem_cons.2 ⟨w ▸ (s.2.bits_at m j).1 (here _ (.head _) rfl),
      List.forall_mem_map.2 fun a lt => ?_⟩, nofun⟩
    have r := m.range.update (v := mark) (List.mem_range.1 lt)
    have m₂ := m'.cons V r fun u c => update_of_ne (by simpa using c) ..
    rw [index_one, update_self] at m₂
    have j₂ : Z.In (onHeads [edgeD, markD]) (update η mark a) := ⟨j.1, fun u c => by
      by_cases o : u = mark; exacts [free u (by simp [o]) _, by rw [update_of_ne o]; exact j.2 u c]⟩
    have := (s.2.bits_at (m₂.mono s₂) j₂).1 (y _ ⟨r, fun u c => update_of_ne (by rintro rfl; exact c (List.mem_append_left _ slots)) ..⟩
      ((B.spans.live B.fair r).2 j₂) _ (.head _) rfl)
    rw [w, marksCell, cut] at this; rw [cut]; unfold Cell.bits at *; rwa [vals_fixed new] at this
  · simp only [told_iff, tab, List.forall_mem_cons, List.forall_mem_map, marksCell, cut]
    refine ⟨fun h => ⟨⟨⟨h.2.1, h.2.2.1, nofun⟩, ⟨h.1, fun a lt => ?_⟩, nofun⟩, fun _ => ⟨nofun, nofun, nofun⟩⟩, fun h => ⟨h.1.2.1.1, h.1.1.1, h.1.1.2.1, trivial⟩⟩
    have le : a ≤ Nemotron.Axis.mark.top := Nat.le_of_lt_succ (List.mem_range.1 lt)
    exact ⟨h.1.1.fixed le new, h.1.2.fixed le nofun (by rwa [Kit.closed, List.append_nil])⟩
end Readable.Direct.Mamba
