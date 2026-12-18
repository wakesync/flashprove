-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The public tensors of the family wide. -/
import Direct.MenuWidePublic
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct.Broader
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron Function KL.Broad
open KL.Menu (Depth)
open KL.Wide (keysApart)
attribute [local instance] KL.Broad.aimed
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts)
variable {B L}
omit M S O in
theorem product_eq {a b : Tensor.V} (h : a.axes ≠ []) (h' : b.axes ≠ []) : a * b = ⟨(a.axes ++ b.axes).eraseDups, (united a b a).terms.flatMap fun s =>
    (united a b b).terms.map (TermOf.times.V s · (b.axes.zip b.axes) (TermOf.unused.V s))⟩ := by
  obtain ⟨_, _, _, ⟨-, c⟩ | ⟨-, c⟩, -⟩ | e := mul_cases a b; exacts [(h' (axes_of_number c)).elim, (h (axes_of_number c)).elim, e]
include S in
theorem lasts {u w : Atom.V} (near : Depth.far = false) (h : ShowsOn u (channels.take 1) fun η => Readable.wordOf "model/wide/last" (index (Readable.bare (channels.take 1)) η))
    (g : let A := channels.tail.dropLast; ShowsOn w A fun η => if decide (index (Readable.bare A) η + 1 = Readable.volume A) then 1 else 0) {x : Site.V} (e : x.last = some ((u : Tensor.V) * w))
    (y) (k : WideWording y) : Lasts x y := by
  rintro _ c; cases e.symm.trans c; have r := k.last near
  have f := (h.2 0).1; have f' := (g.2 0).1
  refine ⟨?_, fun Z D l m => ?_⟩
  · rw [product_eq (by rw [show (u : Tensor.V).axes = _ from h.1.1.1.1, S.channels]; nofun) (by rw [show (w : Tensor.V).axes = _ from g.1.1.1.1, S.channels]; nofun)]
    simp [united, Tensor.reads.V, TermOf.times.V, TermOf.renamed.V, h.1.2, g.1.2]
  have a : Z.Lights D (Bounds' (channels.take 1)) := l.mono (fun _ => id) fun _ _ ⟨w, i, j⟩ => ⟨w, List.mem_of_mem_take i, j⟩
  have b : Z.Lights D (Bounds' channels.tail.dropLast) := l.mono (fun _ => id) fun _ _ ⟨w, i, j⟩ => ⟨w, List.mem_of_mem_tail (List.mem_of_mem_dropLast i), j⟩
  rw [S.channels] at h g a b m
  have split {η e} (q : Match D η e) : let i := e KL.Menu.channel; i < 8192 ∧ η (axis "d0" 16) = i / 512 ∧
      index [axis "d1" 2, axis "d2" 2, axis "d3" 2, axis "d4" 2] η = i / 32 % 16 := by
    have := q.get m; have := q.range (axis "d0" 16) (by decide); have := q.range (axis "d1" 2) (by decide); have := q.range (axis "d2" 2) (by decide)
    have := q.range (axis "d3" 2) (by decide); have := q.range (axis "d4" 2) (by decide); have := q.range (axis "d" 32) (by decide)
    simp [index, channelTail, Readable.volume, axis, Readable.bare, boundedOf] at *; omega
  have := (Zoned.shows (x := y) (g := fun e => y.W ⟨.weight, 0, "live/last"⟩ [512 * (e KL.Menu.channel / 512) + 480]) h a fun η e q _ => ?_).mul
    (Zoned.shows (g := fun e => if e KL.Menu.channel / 32 % 16 = 15 then 1 else 0) g b fun η e q _ => ?_)
  · refine ⟨⟨this.fair, fun η e q i => (this.1.2 η e q i).trans ?_⟩, this.2⟩
    have := (split q).1; simp only [lastEx, Ints.weight, each, List.map, Ex.val_leaf, vals, Ix.val_on]; push_cast
    rw [r _ (by omega), if_pos (by omega), show (radix [KL.Menu.channel]).val e = e KL.Menu.channel by simp, r _ this, show (512 * (e KL.Menu.channel / 512) + 480) / 512 = e KL.Menu.channel / 512 by omega]
    split <;> simp
  · have := split q; rw [r _ (by omega), if_pos (by omega), show (512 * (e KL.Menu.channel / 512) + 480) / 512 = e KL.Menu.channel / 512 by omega, ← this.2.1]; simp [index, show Readable.bare [] = [] from rfl]
  · have := (split q).2.2; push_cast; refine if_congr (decide_eq_true_iff.trans ?_) rfl rfl
    show index [axis "d1" 2, axis "d2" 2, axis "d3" 2, axis "d4" 2] η + 1 = 16 ↔ _; omega
theorem distant (seats : KL.Menu.seats B) {u v w : Atom.V} : let a := axis "spans_apart" allSpans.size; let k := axis "keys_apart" 64
    (Shows u ([Menu.row, fold] ++ [a]) fun η => if index [a] η = (Menu.folded.map fun q => q.1 - q.2).getD (index [Menu.row, fold] η) 0 then 1 else 0) →
    (Shows v [Menu.row, fold] fun η => ((Menu.folded.map fun q => if q.1 < q.2 then 0 else 1).getD (index [Menu.row, fold] η) 0 : ℤ)) →
    (Shows w ([Model.pos, Model.key] ++ [k]) fun η => if index [k] η = ((List.range 1024).map fun i => 32 + i / 32 - i % 32).getD (index [Model.pos, Model.key] η) 0 then 1 else 0) →
    Distant B L ((u : Tensor.V) * v * w) := fun hu hv hw => by
  let _ := KL.Menu.fold B; obtain ⟨tl, _, -⟩ := seats_tiled seats
  refine ⟨?_, fun y g t => ?_⟩
  · have n := Names.nodup [Menu.row, fold, axis "spans_apart" allSpans.size, Model.pos, Model.key, axis "keys_apart" 64]
    have e := congrArg (·.axes) (product_eq (a := u) (b := v) (by simp [hu.1]) (by simp [hv.1]))
    rw [product_eq (by rw [e]; simp [hu.1, List.eraseDups_cons]) (by simp [hw.1]), e]; simp only [hu.1, hv.1, hw.1, farAxes]
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    generalize axis "spans_apart" allSpans.size = a at *; generalize axis "keys_apart" 64 = k at *; generalize Menu.row = r at *; generalize fold = f at *
    generalize Model.pos = p at *; generalize Model.key = q at *
    obtain ⟨⟨a1, a2, a3, a4, a5, -⟩, ⟨b1, b2, b3, b4, -⟩, ⟨c1, c2, c3, -⟩, ⟨d1, d2, -⟩, ⟨e1, -⟩, -⟩ := n
    simp [List.eraseDups_cons, List.removeAll, *, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2,
      Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1]
  · refine (((Is.shows (g := (datum "wide/distance" [tileVar B, KL.Wide.apart Spec.Reach.spans]).val y.W) hu fun η e m => ?_).mul
      (Is.shows (g := (1 - datum "spare" [tileVar B]).val y.W) hv fun η e m => ?_)).mul (Is.shows hw fun η e m => ?_)).congr fun _ _ _ => rfl
    · rw [← m.get (.tail _ (.tail _ (.head _))), ← m.get (A := [_]) (.head _), g.2.datum m.ok (.tail _ (.head _)), List.getD, List.getElem?_map, folded_get seats (m.ok _)]; simp
    · rw [← m.get (.tail _ (.tail _ (.head _))), Ex.val_sub, t.1.datum m.ok (List.mem_append_left _ (List.mem_append_right _ (.head _))), List.getD, List.getElem?_map, folded_get seats (m.ok _)]
      simp [tileRow, tileColumn, Fold.on]; split <;> simp
    · have p : e Spec.pos ≤ 31 := m.ok _; have q : e Axis.key ≤ 31 := m.ok _
      rw [← m.get (A := [_]) (.tail _ (.head _)), List.getD_eq_getElem _ _ (by simp [index, m.tok (v := Spec.pos) (a := Model.pos), m.tok (v := Axis.key) (a := Model.key), show Model.key.size = 32 from rfl]; omega)]
      simp [index, m.tok (v := Spec.pos) (a := Model.pos), m.tok (v := Axis.key) (a := Model.key), show Model.key.size = 32 from rfl]
      congr 1; apply propext; omega
theorem makes_family {C} (near : Depth.far = false) (seats : KL.Menu.seats B) (c : Commons B L C) : Makes (Menu.Broad.family.V C) fun F => ∃ x d,
    (Sited B L x ∧ Distant B L d ∧ x.layer = "start" ∧ x.m = kindView "start" "wide" "family") ∧ F = ⟨x.m, Site.forms.V x, Site.headForm.V x,
      fun given into => StateT.lift (Menu.View.own.V x.m given) >>= fun a => Menu.Broad.leave.V x a 0 into [],
      fun i before into => StateT.lift (Site.kind.V x "block" s!"layer{i}") >>= fun y => (Menu.Broad.block.V y d before).run [] >>= fun r =>
        Menu.Broad.leave.V y r.1 1 into r.2⟩ := by
  have wide : Sized channels := (Zone.Marks.sized (Z := zoneAt "" True)).1
  refine makes_wideAxles.bind ?_; rintro _ rfl
  refine (showsOn_told ⟨wide.1.sub (List.take_subset ..), fun v m => wide.2 v (List.mem_of_mem_take m)⟩).bind fun u ⟨_, hu⟩ =>
    (showsOn_marking ⟨wide.1.sub fun _ m => List.mem_of_mem_tail (List.mem_of_mem_dropLast m), fun v m => wide.2 v (List.mem_of_mem_tail (List.mem_of_mem_dropLast m))⟩).bind fun w hw =>
    (makes_site c seats (A := angled) Names.bare).bind fun x ⟨p, a, _, l, n, m⟩ => .bind (Q := fun s => ∃ y : Atom.V, s = y ∧ _) ((makes_mapOf' Names.bare).bind fun y h => .pure ⟨y, rfl, h⟩) ?_
  rintro _ ⟨y, rfl, hy⟩
  exact (makes_numbers' Names.bare).bind fun z hz => (makes_mapOf' Names.bare).bind fun o ho =>
    .pure ⟨x, _, ⟨⟨p, a, l ▸ rfl, lasts near hu hw l⟩, distant seats hy.1 hz.1 ho.1, n, m⟩, rfl⟩
end Readable.Direct.Broader
