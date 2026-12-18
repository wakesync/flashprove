-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention of the hybrid family on requests of several chunks (KL.Super.Hybrid.Far.AttentionRules). -/
import Direct.MenuFarScored
import Direct.MenuSuperFamily
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open KL.Reach (Deal room atTop farLayer fetched gathered)
open Readable.Menu.Hybrid
open Readable.Menu.Far (farFold)
open Nemotron (laid prescribed cell tok each)
open Nemotron.Axis (c keyspan)
open KL.Super (afterNarrow)
open KL.Super.Hybrid (keyHead attended ending middle AttentionRules.heads AttentionRules.weight AttentionRules.scores AttentionRules.words AttentionRules.pairs)
open KL.Super.Hybrid.Far (dropping storedKeys)
open KL.Super.Hybrid.Far.AttentionRules
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [S : Classy room] [Menu.Reach] [Deal] {L : Starts} {C : Menu.Common.V}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes roomFold
theorem attend_owned {i} (le : i + 1 < 128) : Owned "attention/" KL.Super.Hybrid.Far.keys (i + 1) (farNames i) := by
  let near := ["project/queries", "project/q", "project/keys", "project/k", "project/v", "attend/words", "row_top", "near/tops", "near/top", "scores/table", "scores/weights",
    "near/total", "near/mix", "attend/mix", "average/table", "average/o", "add/rest", "add/sums", "add/root", "add/factor"].map ("attention/" ++ ·)
  let far := ["k", "v", "tops", "top", "scores/table", "scores/weights", "total", "mix"].map ("attention/far/" ++ ·)
  let j := 256 + (i + 1); let n l key := Nemotron.cell (farLayer j l) ("attention/far/" ++ key)
  have a : Owned "attention/" KL.Super.Hybrid.Far.keys (i + 1) (near.map (Nemotron.cell j)) := .cells (by omega) (by decide +kernel)
  have b l : Owned "attention/" KL.Super.Hybrid.Far.keys (i + 1) (far.map (Nemotron.cell (farLayer j l))) := .cells (by unfold farLayer; omega) (by decide +kernel)
  have p : (farNames i).Perm (near.map (Nemotron.cell j) ++ (List.range Deal.pieces).flatMap fun l => far.map (Nemotron.cell (farLayer j l))) := List.perm_iff_count.2 fun y => by
    have u := (List.flatMap_append_perm (List.range Deal.pieces) (fun l => [n l "tops", n l "top"]) fun l => [n l "scores/table", n l "scores/weights", n l "total", n l "mix"]).count_eq y
    have w := (List.flatMap_append_perm (List.range Deal.pieces) (fun l => [n l "k", n l "v"]) fun l =>
      [n l "tops", n l "top"] ++ [n l "scores/table", n l "scores/weights", n l "total", n l "mix"]).count_eq y
    have e : cutNames (attended (i + 1)) = ["rest", "sums", "root", "factor"].map (Nemotron.cell j <| "attention/add/" ++ ·) := rfl
    simp only [farNames, segs, nearSeg, farSeg, e, near, far, n, j, List.flatMap_cons, List.flatMap_map, List.map_cons, List.map_nil, List.count_append,
      List.count_cons, List.count_nil, List.cons_append, List.nil_append, String.reduceAppend] at u w ⊢
    omega
  refine ⟨p.nodup_iff.2 (a.1.append (List.nodup_flatMap.2 ⟨fun l _ => (b l).1, List.nodup_range.imp fun ne y u w => ?_⟩) fun y u w => ?_), fun y m => ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; obtain ⟨_, -, e⟩ := List.mem_map.1 w
    have := congrArg (·.layer) e; simp only [Nemotron.cell, farLayer] at this; omega
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; obtain ⟨_, -, w⟩ := List.mem_flatMap.1 w; obtain ⟨_, -, e⟩ := List.mem_map.1 w
    have := congrArg (·.layer) e; simp only [Nemotron.cell, farLayer] at this; omega
  exact (List.mem_append.1 (p.subset m)).elim (a.2 y) fun m => let ⟨l, _, m⟩ := List.mem_flatMap.1 m; (b l).2 y m
omit S in
theorem Seg.dimmed {K : Masks} {x} (s : Seg) : Dimmed K x s.rules ↔ Dimmed K x ⟨joinRules dropping 14 s.words 1 ++ [.leaf s.top (lineOf []) - (s.asked - .num (2 ^ 17) *
    Direct.steps dropping 14 s.words)], [(s.words, 62)], []⟩ ∧ ∀ z ∈ [markRule dropping 14 s.words s.marks 1, .leaf s.weights s.scores.ixs - KL.Super.AttentionRules.fallen s.scores,
      .leaf s.total (lineOf []) - s.summed, .leaf s.mix (lineOf [cD]) - s.mixed], x.Zero (K.rule z) := by
  simp only [masked_iff, Seg.rules, KL.Super.Hybrid.Far.AttentionRules.segment, Reach.topsZero, joinRules, markRule, Direct.steps, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  same_list
/-- **Attention.** -/
theorem attendsFar {ps} (P : Commons room L C) (p : List.Forall₂ FarPieced (List.range Deal.pieces) ps) (ok : Deal.ok) : Makes (Far.attention.V C ps) fun a =>
    ∀ layer i [LayerNo layer i] (K : String → Masks) H, K "attention" = under i "attention" storedKeys → (∀ x, H x → PlainWording x ∧ HasTiles room L x ∧ Based Deal.data x.W) →
      Closes room "attention" (attended (i + 1)) a H layer i (farNames i) K (farPart i) := by
  unfold Far.attention.V
  rw [bind_assoc]
  refine (makes_numbers Names.bare (by simp [Far.seat, far_axes])).bind fun u hu => .pure fun layer i Y K H e h w old into cd => ?_
  have coarse x (d : Based Deal.data x.W) : Is x (lineOn []) u (factor.val x.W) := .shows hu fun η e m => by
    have := index_seat' m (by simp [tok_room]); have : e room.card ≤ 7 := m.ok _
    rw [List.getD_eq_getElem _ _ (by simp [Far.seat, far_axes] at *; omega)]
    simp [factor, Deal.val_coarser d m.ok, Far.chunk, *]
  let H₀ x := H x ∧ Weights layer i w x ∧ Entered room (zone layer "attention") (kindOf layer "attention") old (middle room i) x ∧ Target room into (Nemotron.cell (i + 1) "stream") (Nemotron.cell (i + 1) "stream/x") x
  let tabs := tabsOf K [farPart i]
  have tb t (m : t ∈ (farPart i).tabs) : (under i "attention" storedKeys).tab t ∈ tabs := e ▸ List.mem_append_left _ (List.mem_map_of_mem m)
  have ts s (m : s ∈ segs i) : (under i "attention" storedKeys).tab s.tab ∈ tabs := tb _ <| .tail _ <| by
    obtain rfl | m := List.mem_cons.1 m; · exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))
    obtain ⟨l, j, rfl⟩ := List.mem_map.1 m; exact List.mem_append_right _ (List.mem_map_of_mem j)
  have tw : (Deal.n * positions - 1).size = ties := by rw [far_axes.2.2.2.2.2.2, mul_comm]; rfl
  have few : ties = 14 ∨ ties = 15 ∨ ties = 16 ∨ ties = 17 := by unfold ties; rcases ok with e | e | e | e <;> rw [e] <;> decide
  unfold Ends
  simp only [tw]
  refine (Does.projected (st := storedKeys) (H := H₀) (by decide +kernel) ⟨tb _ (.tail _ (.head _)), tb _ (.tail _ (.tail _ (.head _)))⟩
    fun x k => ⟨(h x k.1).1, k.2.1, k.2.2.1⟩).bind fun ⟨q, k, v⟩ l₀ ⟨⟨i₀, bq⟩, T₀⟩ => ?_
  let H₁ x := H₀ x ∧ Projected layer i q k v x
  refine (Does.along (H := H₁) (tabs := tabs) p fun l m y a => Does.piece a ok (List.mem_range.1 m) fun x k => ⟨⟨(h x k.1.1).1, (h x k.1.1).2.2⟩, k.2⟩).bind
    fun ys l₁ ⟨⟨i₁, s₁⟩, T₁⟩ => (Does.words (zone layer "attention") (Nemotron.cell (256 + (i + 1)) "attention/attend/words") (lineGroups []) ((4 - (31 + ties + 25 + 62 + 62) % 4) % 4)
      (by rcases few with e | e | e | e <;> rw [e] <;> found) (by simp)).bind fun t l₂ ⟨L₂, N⟩ => ?_
  have B := Berth.each (K := (under i "attention" storedKeys)) (Z := (zone layer "attention")) (n := Nemotron.cell (256 + (i + 1)) "attention/attend/words") [qD, hD] N.on.fair (N.sized ▸ wordAxes_perm) (Dict.valid _) (.of_eq rfl) plainly (by found) (by simp [Dict.vars])
  have wd : 31 + ties + 25 + 62 + 62 ≤ t.grid.table.width := by rw [N.width]; simp [widthOf]; omega
  have fld key f n (a : key ∈ ["top", "ties", "factor", "rest", "room"]) (b : offset [("top", 31), ("ties", ties), ("factor", 25), ("rest", 62), ("room", 62)] key = (f, n)) :
      Grid.field.V t.grid (t.start ++ key) = t.grid.run f n := by rw [N.fielded.field key a, b, zero_add]
  rw [fld "top" 0 31 (by decide) rfl, fld "factor" (31 + ties) 25 (by decide) (by simp [offset]), fld "rest" (31 + ties + 25) 62 (by decide) (by simp [offset, add_assoc]),
    fld "room" (31 + ties + 25 + 62) 62 (by decide) (by simp [offset, add_assoc])]
  let cw := AttentionRules.words room (256 + (i + 1))
  have run {x f n} (s : B.Has x) (le : f + n ≤ 31 + ties + 25 + 62 + 62) : Zoned (zone layer "attention") x (lineOn []) (t.grid.run f n) ((cw.number f n).val x.W) := .run s.2 (by omega)
  have all : List.Forall₂ (Suited layer i storedKeys) (segs i) (nearOf layer C q k v :: ys) := .cons near_suited (List.forall₂_map_left_iff.2 s₁)
  refine .one (.storedOn (Nemotron.cell (256 + (i + 1)) "attention/row_top") (lineGroups []) (Zone.Marks.sized (zone layer "attention")).1.1) fun top ht => ?_
  let H₂ x := (H₀ x ∧ B.Has x) ∧ Zoned (zone layer "attention") x (lineOn []) top ((rowTop (256 + (i + 1))).val x.W)
  refine (Does.along (H := H₂) (tabs := tabs) all fun s _ y a => Does.topped a fun x k => ⟨(h x k.1.1.1).1, k.2⟩).bind fun tops l₃ ⟨⟨i₃, s₃⟩, T₃⟩ => ?_
  let H₃ x := H₂ x ∧ List.Forall₂ (fun s y => Tops layer i storedKeys (rowTop (256 + (i + 1))) s y x) (segs i) tops
  have words (s : Seg) {z} (h : Planar s.words z) (E) : z.free ⊆ varsOf (lineOf E) := fun a m => by
    have : a ∈ varsOf (lineOf []) := h.free m
    simp only [Free.tok, Dict.vars, List.map_append, List.mem_append] at this ⊢; simp at this ⊢; clear * - this; tauto
  obtain ⟨f₁, v₁⟩ := joined_facts (i := i) (fun s => atTop dropping 14 s.words) (fun _ => Planar.number.sums _) fun s => words s .number []
  obtain ⟨f₂, v₂⟩ := joined_facts (i := i) Seg.totals (fun _ => by simp [Seg.totals, Reach.weighed]) fun s =>
    List.append_subset.2 ⟨words s (by simp [Reach.weighed]) [], fun _ => id⟩
  obtain ⟨f₃, v₃⟩ := joined_facts (i := i) Seg.mixes (fun _ => by simp [Seg.mixes, Reach.weighed]) fun s =>
    List.append_subset.2 ⟨words s (by simp [Reach.weighed]) [cD], fun _ => id⟩
  refine .assoc (Does.bind (Tending.hold (S := B) (H := H₃) (f := 0 + 31) (z := gathered 1 (atTop dropping 14 (nearSeg i).words) (fun l => atTop dropping 14 (farSeg i l).words) - 1) (N.fielded.pick [("ties", ties)] 31 (by simp [offset])) (by omega)
    ⟨List.append_subset.2 ⟨f₁, List.nil_subset _⟩, fun x _ k => ?_⟩) fun _ l₄ T₄ => .pure_bind ((Does.along (H := H₂) (tabs := tabs) s₃ fun s m y a =>
      Does.scored (s := s) (q := y) (st := storedKeys) (i := i) (layer := layer) (r := rowTop (256 + (i + 1))) a (ts s m) fun x k => (h x k.1.1.1).1).bind fun sums l₅ ⟨⟨i₅, _⟩, T₅⟩ => ?_))
  · refine ((zoned_joined (f := fun s => atTop dropping 14 s.words) (List.Forall₂.mp (fun s y a b => ?_) k.2 s₃)).sub
      (.ofNat (k := 1))).congr fun _ _ _ _ => by rw [Masks.sums_sub, Ex.val_sub, v₁]; rfl
    exact a.1.back _ (by simp) _ _ (b.2.1.tops ▸ .run a.2.1 (by rw [b.2.1.width]; decide))
  let H₄ x := H₂ x ∧ List.Forall₂ (fun s y => Zoned (zone layer "attention") x (lineOn []) y.1 ((s.back s.totals).val x.W) ∧ Zoned (zone layer "attention") x (lineOn [cD]) y.2 ((s.back s.mixes).val x.W)) (segs i) sums
  rw [List.unzip_fst, List.unzip_snd]
  refine Does.bind (Tending.flipped (S := B) (H := H₄) (cw.number (31 + ties + 25) 62 + cw.number (31 + ties + 25 + 62) 62 + 1) (factor * joinedOf (256 + (i + 1)) "total" laced)
      ⟨.sub rfl, fun a => ?_⟩ N.on.hashed fun x s k => ?_) fun _ l₆ T₆ =>
    Does.bind (Tending.rule (S := B) (H := H₄) rfl (cw.number (31 + ties) 25 * (cw.number (31 + ties + 25) 62 + cw.number (31 + ties + 25 + 62) 62 + 1) +
      cw.number (31 + ties + 25) 62 - .num (2 ^ 68)) ⟨.sub rfl, fun a => ?_⟩ fun x s k => ?_) fun _ l₇ T₇ =>
    .one (.storedOn (Nemotron.cell (256 + (i + 1)) "attention/attend/mix") (lineGroups [cD]) (bq.2.1 ▸ (Zone.Marks.sized (zone layer "attention")).1.1)) fun y hy =>
    (averaged (st := storedKeys) (tabs := tabs) (r := middle room i) (spare := 1) (H := fun x => (H₀ x ∧ B.Has x) ∧
      Zoned (zone layer "attention") x (lineOn [cD]) y ((Spec.Ex.leaf (Nemotron.cell (256 + (i + 1)) "attention/attend/mix") (lineOf [cD])).val x.W)) (z := scaled (256 + (i + 1))) (by found) cd (by decide +kernel)
      ⟨tb _ (.tail _ (.tail _ (.tail _ (.head _)))), tb _ (.head _)⟩ ⟨?_, (middle_facts (K := K "")).2⟩ middle_facts.1
      fun x a => ⟨⟨(h x a.1.1.1).1, a.1.1.2.1, a.1.1.2.2.1⟩, a.1.1.2.2.2, ?_⟩).mono fun s l₈ ⟨⟨i₈, b⟩, T₈⟩ => ⟨⟨?_, b⟩, ?_⟩
  · have : a ∈ (joinedOf (256 + (i + 1)) "total" laced).free → _ := @f₂ a
    clear * - this
    free_simp [cw, AttentionRules.words, KL.Super.entry, factor, Reach.coarser, Spec.datum, Free.token, Dict.vars, List.map, List.cons_append, List.nil_append, Nat.ofNat_pos] at this ⊢; grind
  · have r := ((run s (f := 31 + ties + 25) (n := 62) (by omega)).add (run s (f := 31 + ties + 25 + 62) (n := 62) (by omega))).add (.ofNat (k := 1))
    have j := (coarse x (h x k.1.1.1.1).2.2).on.mul (zoned_joined (f := Seg.totals) (k.2.imp fun _ _ => And.left))
    exact ⟨(j.sub r).congr fun _ _ _ _ => by rw [← v₂]; simp [factor, Reach.coarser, Spec.datum]; exact .inl rfl, .sub_right (FormOn.wears (by form_on) r.fair) j.fair⟩
  · clear * -; frees [cw, AttentionRules.words, KL.Super.entry, Dict.vars, List.map, Nat.ofNat_pos]
  · have p := run s (f := 31 + ties + 25) (n := 62) (by omega); have := run s (f := 31 + ties + 25 + 62) (n := 62) (by omega)
    have := run s (f := 31 + ties) (n := 25) (by omega)
    exact ⟨.congr (by lit) fun _ _ _ _ => by simp, .sub_left (.add_right (FormOn.run.wears p.fair) (by fair)) (by fair)⟩
  · clear * -; free_simp [scaled, factor, Reach.coarser, Spec.datum, AttentionRules.words, KL.Super.entry, KL.Super.stored, AttentionRules.heads, Free.token, Nat.ofNat_pos]; tauto
  · exact ((((coarse x (h x a.1.1.1).2.2).on.mul (run a.1.2 (f := 31 + ties) (n := 25) (by omega))).mono (by amid)).mul a.2).congr fun _ _ _ _ => by
      simp [scaled, factor, Reach.coarser, Spec.datum, KL.Super.stored, cw]; exact .inl rfl
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨i₀, i₁, L₂.inside B, trivial, i₃, T₄.calm, i₅, T₆.calm, T₇.calm, trivial, i₈⟩
  rw [show Atom.sized.V q = (kindOf layer "attention").tokens ++ Hybrid.queries ++ entries from bq.2.1.trans (List.append_assoc ..).symm] at hy
  rw [← List.append_nil l₈]
  refine Tells.recast (T₀.append (fun _ => id) (fun _ => id) (T₁.append (fun x a => ⟨a, p.imp fun _ _ _ => trivial⟩) (fun _ => id)
    (L₂.first N B (by simp [widthOf]) (fun x a => fit_line (h x a.1.1.1).1 [])
    (Tells.line (st := storedKeys) [] (cw.number 0 31 - .num (2 ^ 30 - 1)) (.inl ⟨rfl, rfl⟩) ht ⟨by found, Planar.free (c := cw) (by simp)⟩ (fun x a => ⟨(h x a.1.1.1.1).1, ?_⟩)
    (.know H₂ (fun x a => ⟨⟨a.1.1.1.1, a.1.2.2⟩, a.2⟩)
    (T₃.append (fun x a => ⟨a.2, .cons (near_works P (h x a.2.1.1.1).1 (h x a.2.1.1.1).2.1 a.1.1.1.1.2) (List.forall₂_map_left_iff.2 a.1.1.1.2)⟩) (fun _ => id)
    (T₄.ahead (fun x a => ⟨a.1.2.1.2, a.1.2, a.2⟩) (T₅.append (fun x a => ⟨a.1.1.2, a.1.2⟩) (fun _ => id)
    (.know H₄ (fun x a => ⟨a.1.1.1.2, a.2⟩) (T₆.ahead (fun x a => ⟨a.2.1.1.2, a.2⟩) (T₇.ahead (fun x a => ⟨a.1.2.1.1.2, a.1.2⟩)
    (Tells.line (st := storedKeys) [cD] (joinedOf (256 + (i + 1)) "mix" AttentionRules.heads) (.inr ⟨rfl, rfl⟩) hy ⟨by found, f₃⟩ (fun x a => ⟨(h x a.1.1.2.1.1.1.1).1,
      (zoned_joined (f := Seg.mixes) (a.1.1.2.2.imp fun _ _ => And.right)).congr fun _ _ _ _ => (v₃ ..).symm⟩)
    (T₈.append (fun x a => ⟨a.1.1.1.2.1.1, a.2⟩) (fun _ => id) (.nil fun _ => And.right)))))))))))))) (.of_eq (by simp only [farNames, List.nil_append, List.append_nil])) fun x _ => ?_
  · have := run a.2.2 (f := 0) (n := 31) (by omega)
    exact Zoned.congr (by lit) fun _ _ _ _ => by simp
  have far l : Dimmed (K "attention") x (farRules (256 + (i + 1)) l) ↔ Dimmed (K "attention") x (farSeg i l).rules ∧ ∀ z ∈ copies i l, x.Zero ((K "attention").rule z) := by
    simp only [masked_iff, farRules, Seg.rules, KL.Super.Hybrid.Far.AttentionRules.segment, List.forall_mem_append, and_assoc]
    exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩)
  have near : nearRules (256 + (i + 1)) = (nearSeg i).rules := rfl
  have wf : widthOf [("top", 31), ("ties", ties), ("factor", 25), ("rest", 62), ("room", 62)] = 31 + ties + 25 + 62 + 62 := by simp [widthOf]; omega
  simp only [known, farPart, KL.Super.Hybrid.Part.rules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, masked_all, List.map_cons,
    KL.Super.Hybrid.Far.AttentionRules.tabs, others, List.forall_mem_append, List.forall_mem_map, far, near, Seg.dimmed, segs, List.map_append, List.map_nil, forall_and,
    rowRules, KL.Super.padded, dimmed_laid (zs := _ ++ _), dimmed_laid (zs := []), wf, known_zero, Nemotron.divide, projections, masked_append, KL.Super.Hybrid.Site.rules, ending]
  rw [e]
  exact ⟨fun ⟨⟨a, b, c, d, e⟩, f, g, h, ⟨j, j'⟩, k, ⟨⟨l, l'⟩, ⟨m, m'⟩, ⟨n, n'⟩, ⟨o, o'⟩, p, p'⟩, q, r, s, t, u, v, w⟩ =>
      ⟨⟨v, ⟨a, b, t, l⟩, l'⟩, ⟨⟨g, ⟨c, d, e, h, k, s, u⟩, q, r⟩, ⟨j, m, n, o, p⟩, ⟨j', m', n', o', p'⟩, f⟩, w⟩,
    fun ⟨⟨v, ⟨a, b, t, l⟩, l'⟩, ⟨⟨g, ⟨c, d, e, h, k, s, u⟩, q, r⟩, ⟨j, m, n, o, p⟩, ⟨j', m', n', o', p'⟩, f⟩, w⟩ =>
      ⟨⟨a, b, c, d, e⟩, f, g, h, ⟨j, j'⟩, k, ⟨⟨l, l'⟩, ⟨m, m'⟩, ⟨n, n'⟩, ⟨o, o'⟩, p, p'⟩, q, r, s, t, u, v, w⟩⟩
end Readable.Direct.Super
