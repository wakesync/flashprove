-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A segment of keys of the family ints: its words, scores and sums (KL.Reach.Int.nearRules, farRules). -/
import Direct.MenuFarDeal
import Direct.MenuAverage
import Direct.Twins.MenuFarInteger
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu
open KL.Reach (Deal room atTop topsWidth topsSeen)
open KL.Reach.Int (halving)
open Nemotron (tok)
variable [Setting] [Booked] {Z : Zone} {K : Masks} {D : Dict} {H R post : Known} {t : Grid.V} {c : Spec.Cell} {g : List Axes} {l l' : Log} {names : List Nm}
  {tabs : List Tab}
/-- A prescribed table with its entry constraints and its own ones. -/
theorem Tells.prescribedOn {w r zs} {as : List Tensor.V} (V : D.Valid) (sp : Spells D c.ixs g) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t))
    (laid : Covers g (Grid.axes.V t)) (width : t.table.width = w ∧ 0 < w)
    (o : Exactly K D (Spec.varsOf c.ixs) ∧ ∀ v ∈ Spec.varsOf c.ixs ++ K.switch.free, v.name ≠ 94) (f : ∀ x, H x → Fit' K Z x D)
    (N : EntersOn t l r ∧ ∀ z ∈ r c, Entry c z) (own : List.Forall₂ (fun a z => (Loose K z ∧ Exactly K D z.free) ∧
      ∀ x, H x → SitsOn Z x D t c → Eqs Z x D a ((K.sums z).val x.W)) as zs) (m : K.tab ⟨c, w, [], ⟨zs ++ r c, [(c, w)], []⟩⟩ ∈ tabs)
    (h : Tells (fun x => H x ∧ SitsOn Z x D t c) l' names R tabs post) :
    Tells H (.table t c.table g :: (l ++ (as.map (.own t) ++ l'))) (c.table :: names) (fun x => Dimmed K x ⟨zs ++ r c, [(c, w)], []⟩ ∧ R x) tabs post := by
  have owns {as zs} (own : List.Forall₂ (fun a z => (Loose K z ∧ Exactly K D z.free) ∧ ∀ x, H x → SitsOn Z x D t c → Eqs Z x D a ((K.sums z).val x.W)) as zs) :
      Tells (fun x => H x ∧ SitsOn Z x D t c) (as.map (.own t) ++ l') names (fun x => (∀ z ∈ zs, x.Zero (K.rule z)) ∧ R x) tabs post := by
    induction own with
    | nil => simpa using h
    | cons p _ ih => simpa only [List.forall_mem_cons, and_assoc, List.map_cons, List.cons_append] using Tells.ownK V _ p.1 G u (fun x k => ⟨f x k.1, p.2 x k.1 k.2⟩) ih
  refine (Tells.tableK V sp G u laid width o f ((Tells.entries V N.1 u N.2 o.1 (fun x k => ⟨f x k.1, k.2⟩) (owns own)).mono (fun x k => ⟨k.1, k.2.2⟩) .rfl
    (fun _ _ => .rfl) fun _ => id) fun _ => .masked m V G u ⟨rfl, width.1.symm⟩ sp ?_ fun x k => ⟨f x k.1, fun kp η e p i y => ?_⟩).mono (fun _ => id) .rfl
    (fun x _ => by simp only [masked_iff, List.forall_mem_append, List.forall_mem_singleton]; simp; tauto) fun _ => id
  · refine List.forall_mem_cons.2 ⟨o.1.sub fun _ => id, List.forall_mem_append.2 ⟨?_, fun z k => ((N.2 z k).fits o.1).2.2.sub fun _ => id⟩⟩
    clear m owns; induction own with
    | nil => nofun
    | cons p _ ih => exact List.forall_mem_cons.2 ⟨p.1.2.sub fun _ => id, ih⟩
  have s : SitsOn Z x D t c := Spread.on (k.2 _ (.head _)) G sp u.1
  refine ⟨List.forall_mem_map.2 (List.forall_mem_append.2 ⟨?_, fun z j => ?_⟩), List.forall_mem_singleton.2 (width.1 ▸ (s.bits_at p i).1 (y _ (.head _) rfl)), nofun⟩
  · have y' a (m : a ∈ as) : a.val x.θ η = 0 := y (.own t a) (by simp [m]) rfl
    have hx := k.1; clear m owns k h y kp; revert y'; induction own with
    | nil => exact fun _ => nofun
    | cons q _ ih => exact fun y' => List.forall_mem_cons.2 ⟨((q.2 x hx s).zero_at p i).1 (y' _ (.head _)), ih fun a m => y' a (List.mem_cons_of_mem _ m)⟩
  · rw [((N.2 z j).fits o.1).1]; exact N.1.own s p i (fun v m => y v (by simp [m])) z j
theorem Does.third {α β γ δ ε} {a : RV α} {b : RV β} {c : α → β → RV γ} {f : γ → δ} {k : δ → RV ε} {Q}
    (h : Does (a >>= fun u => b >>= fun v => c u v >>= fun w => k (f w)) Q) : Does (a >>= fun u => b >>= fun v => (c u v >>= fun w => Pure.pure (f w)) >>= k) Q := h
variable [M : Outline] [Menu.Reach] [S : Classy room] [Deal]
/-- The names of a segment's tensors. -/
structure Segment where
  (tops top total mix coarse fine product : Nm) (scores : Spec.Cell)
def Segment.cells (N : Segment) : List Nm := [N.scores.table, N.coarse, N.fine, N.product, N.total, N.mix]
def marksOf (C : Cells) (G : ℕ) (c : Spec.Cell) : Spec.Ex := pow2 14 * c.plane (G + C.size) + c.plane (G + C.size - 1)
def Segment.rules (N : Segment) (C : Cells) (G : ℕ) (line lines : List Spec.Ix) (sumOf : Spec.Ex → Spec.Ex) (top seen v : Spec.Ex) : Rules :=
  let t : Spec.Cell := ⟨N.tops, line⟩; let c := N.scores; let on n := Spec.Ex.leaf n c.ixs
  ⟨topsSeen halving (2 ^ (C.cell + 1)) (34 - C.cell) t (sumOf (marksOf C G c)) top (.leaf N.top line) seen ++
    ([on N.coarse - C.stepOf G c, on N.fine - C.factorOf G c, on N.product - on N.coarse * on N.fine] ++
      [.leaf N.total line - sumOf (on N.product), .leaf N.mix lines - sumOf (on N.product * v)]), [(t, topsWidth halving (34 - C.cell))], []⟩
/-- A tensor of a kind with these values. -/
def Share (Z : Zone) (x : Both) (D : Dict) (a : Tensor.V) (z : Spec.Ex) : Prop := Zoned Z x D a (z.val x.W) ∧ Off x a fun _ => ¬Z.up
variable (Z K) [Usual K] (x : Site.V) [Kinded Z x.m] {parts : Axes} [Z.Marks (parts ++ x.toAxles.query :: x.toAxles.heads)] [Z.Marks (parts ++ x.toAxles.queries)] (P : Dict)
theorem Does.joined {C G p seen top keys scores scored sums zs names' R'} {known : Tensor.V × Tensor.V → Known} (N : Segment) (sumOf : Spec.Ex → Spec.Ex) (r s v : Spec.Ex)
    (ok : C.ok G ∧ C.cell ≤ 30) (few : C.rule.length ≤ C.size + C.pins ∧ C.coarse ≠ [] ∧ C.high ≠ [])
    (V : (P ++ Seats.dict room).Valid ∧ ((P ++ inOneHead) ++ Seats.dict room).Valid ∧ D.Valid) (lacks : K.Lacks [13, 14, 93])
    (ax : (Readable.bare (parts ++ x.toAxles.query :: x.toAxles.heads)).Perm P.axes) (fresh : ∀ v ∈ P.vars, v.name ≠ 93 ∧ v.name ≠ 94)
    (stores : ∀ n ∈ [N.top, N.total, N.mix, N.coarse, N.fine, N.product], K.stored n) (sp : Spells D N.scores.ixs g)
    (o : Exactly K D (Spec.varsOf N.scores.ixs) ∧ ∀ v ∈ Spec.varsOf N.scores.ixs ++ K.switch.free, v.name ≠ 94) :
    let line := tok room P.vars; let lines := tok room (P ++ inOneHead).vars; let L := P ++ Seats.dict room; let L' := (P ++ inOneHead) ++ Seats.dict room
    let c := N.scores; let on n := Spec.Ex.leaf n c.ixs; let T : Spec.Cell := ⟨N.tops, line⟩
    (∀ z ∈ [r, s, sumOf (marksOf C G c), sumOf (on N.product)], z.free ⊆ Spec.varsOf line) → (sumOf (on N.product * v)).free ⊆ Spec.varsOf lines →
    K.head (sumOf (marksOf C G c)) = none → (∀ z ∈ zs, Loose K z ∧ Exactly K D z.free) →
    (∀ y, H y → Fit' K Z y L ∧ Fit' K Z y D ∧ Zoned Z y L seen ((K.sums s).val y.W) ∧ Zoned Z y L (p.asked top) ((K.sums r).val y.W)) →
    Does keys (fun k l => (∀ v ∈ l, v.Inside) ∧ Tells H l names' R' [] (known k)) →
    Does scores (fun t l => l = [.table t c.table g] ∧ FieldsOn t (cellFields C G) false ∧ Z.Spans D (Grid.sized.V t) ∧ Covers g (Grid.axes.V t)) →
    (∀ u k t gap, FieldsOn t (cellFields C G) false → Does (scored u (Prod.fst k) t gap) fun _ l => ∃ as : List Tensor.V, l = as.map (.own t) ∧
      List.Forall₂ (fun a z => ∀ y, H y → known k y → Zoned Z y L u ((Spec.Ex.leaf N.top line).val y.W) → SitsOn Z y D t c →
        Zoned Z y D gap ((C.argument G c).val y.W) → Eqs Z y D a ((K.sums z).val y.W)) as zs) →
    (∀ y a z, H y → Zoned Z y D a (Spec.Ex.val y.W z) → K.sums z = z → Zoned Z y L (sums a) ((K.sums (sumOf z)).val y.W) ∧
      ∀ k, known k y → Zoned Z y L' (sums (a * k.2)) ((K.sums (sumOf (z * v))).val y.W)) →
    let b := tab c (C.width G) [] (zs ++ C.rules G c)
    Does (Far.joined.V x C p parts seen top keys scores scored sums) fun y l => (∀ v ∈ l, v.Inside) ∧ ∃ a a' a'', y = (p.back a, p.back a', p.back a'') ∧
      ((∃ t, FormOn t a) ∧ ∀ b ∈ [a, a', a''], card ∈ b.axes) ∧
      Tells H l (N.tops :: N.top :: names' ++ N.cells) (fun y => R' y ∧ Dimmed K y b.own ∧ Dimmed K y (N.rules C G line lines sumOf r s v)) [K.tab b] fun y =>
        Share Z y L a (atTop halving (34 - C.cell) T) ∧ Share Z y L a' (Reach.weighed halving T * .leaf N.total line) ∧
        Share Z y L' a'' (Reach.weighed halving T * .leaf N.mix lines) := by
  intro line lines L L' c on T free free' head loose kn hk hs hr hsum b
  have lt : 0 < 34 - C.cell := by omega
  have pos := size_pos ok.1
  have kz : KindZone Z := (Kinded.toInner (m := x.m)).toKindZone
  have ax' : (Readable.bare (parts ++ x.toAxles.queries)).Perm (P ++ inOneHead).axes := by
    rw [show parts ++ x.toAxles.queries = (parts ++ x.toAxles.query :: x.toAxles.heads) ++ pair :: coordinate by simp [Axles.queries, Axles.keys], bare_append,
      bare_eq (A := pair :: coordinate) Names.bare, Dict.axes, List.flatMap_append]
    exact ax.append (by simp)
  simp only [List.forall_mem_cons] at free stores
  unfold Far.joined.V Far.marked.V
  refine .one (.siteWords Z x N.tops (Seats.groups room ++ P.map (·.2))) fun u U => ?_
  have Y : FarSegmented u halving (34 - C.cell) := FieldsOn.segmented (more := []) (by simpa using U.toFieldsOn) rfl ⟨by decide, lt⟩
  have seat : Seat K Z L u T := ⟨V.1, spans_kind P ax U.sized, Usual.exact K P, fun q m k => lacks q m (by simp at k ⊢; omega), fun v k => by
    simp only [T, line, Free.tok, Free.token, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with (rfl | rfl | rfl | rfl) | k; exacts [nofun, nofun, nofun, nofun, (fresh v k).1]⟩
  refine (Does.lowered Y).bind fun w l₁ ⟨⟨i₁, form⟩, val, low⟩ => .one (.siteStore Z x N.top (Seats.groups room ++ P.map (·.2))) fun a st =>
    hk.bind fun k l₂ ⟨i₂, keys⟩ => .one hs fun t ⟨F, span, laid⟩ => (Does.cellsOn F ok.1 few.1).bind fun e l₃ ⟨E, forms, cv⟩ =>
    (hr a k t e.1 F).bind fun _ _ ⟨as, q, own⟩ => ?_
  subst q
  obtain ⟨y0, c0, s0⟩ : ∃ x c, SitsOn (Zone.mk False fun _ _ => True) x [] t c :=
    ⟨⟨0, 0, false, by simp [Spec.prime]⟩, c, ⟨F.fair, nofun⟩, fun _ _ _ i => i.1.elim⟩
  refine .third <| Does.weightsOn Z K N.coarse N.fine N.product (C.stepOf G c) (C.factorOf G c) F.fair V.2.2 sp span laid ⟨forms.2.1 few.2.1, forms.2.2 few.2.2⟩
    ⟨(cv _ _ _ _ s0).2.1.fair, (cv _ _ _ _ s0).2.2.fair⟩ ⟨⟨stores.2.2.2.1, stores.2.2.2.2.1, stores.2.2.2.2.2.1⟩, o.1,
      List.append_subset.2 ⟨Planar.cells.2.1.free, Planar.cells.2.2.free⟩⟩ fun p l₄ i₄ wt => ?_
  refine .one .ruled fun _ _ => ?_
  refine .one (.siteStore Z x N.total (Seats.groups room ++ P.map (·.2))) fun tot ht => ?_
  refine .one (.siteStore Z x N.mix (Seats.groups room ++ (P ++ inOneHead).map (·.2))) fun mix hm => ?_
  refine .pure ⟨?_, _, _, _, rfl, ⟨⟨u, .field⟩, ?_⟩, ?_⟩
  · have := E.inside; simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    exact ⟨trivial, fun v m => (i₁ v m).1, trivial, i₂, trivial, this, fun _ _ => trivial, fun v m => (i₄ v m).1, trivial, trivial, trivial, nofun⟩
  · have : card ∈ Grid.axes.V u := (U.axes' Z).symm.subset (by simp [tokens])
    simp [mem_mul, form.axes.1, (FormOn.field (t := u)).axes.1, this]
  have wt' : t.table.width = C.width G := by simp [F.width, cellFields, Cells.width, add_assoc]
  have lit {A} [Z.Marks A] {E : Dict} (p : (Readable.bare A).Perm E.axes) : Z.Lights (E ++ Seats.dict room) (Bounds' (x.m.tokens ++ A)) := (spans_kind E p .rfl).1
  have sw {A} : Z.Switched (x.m.tokens ++ A) := (Kinded.switched (m := x.m)).mono (by simp [View.tokens])
  have marks y (s : SitsOn Z y D t c) : Zoned Z y D (2 ^ 14 * Grid.field.V t "top" + (Tensor.bits.V (Grid.field.V t "code")).getLast!) ((marksOf C G c).val y.W) := by
    obtain ⟨j, hj⟩ : ∃ j, C.size = j + 1 := ⟨C.size - 1, by omega⟩
    unfold Cells.width at wt'
    rw [show Grid.field.V t "top" = t.run (G + C.size) 1 from F.field _, show Grid.field.V t "code" = t.run G C.size from F.field _, bits_run (by omega), hj,
      List.range_succ, List.map_append, List.map_singleton, List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some]
    exact Zoned.congr (by lit) fun _ _ _ _ => by simp [marksOf, hj, pow2]
  refine (Tells.sited Z P V.1 ax U ⟨Y.width, by simp [topsWidth]⟩ (fun v m => (fresh v m).2) (fun y h => (kn y h).1)
    (.append (low K Z L T s _ seat free.2.1 fun y h => ⟨(kn y h.1).1, h.2.2, (kn y h.1).2.2.1⟩) (fun _ => id) (List.nil_subset _)
    (.stored Z P V.1 ax (r - .num (2 ^ (C.cell + 1)) * steps halving (34 - C.cell) T) st ⟨stores.1, ?_⟩ (fun y h => ⟨(kn y h.1.1).1, ?_⟩)
    (.append keys (fun y h => h.1.1.1) (List.nil_subset _)
    (.prescribedOn V.2.2 sp F.fair span laid ⟨wt', by unfold Cells.width; omega⟩ o (fun y h => (kn y h.1.1.1.1).2.1) ⟨E, entry_cells ok.1⟩ ?_ (.head _)
    (.append wt (fun y h => ⟨(kn y h.1.1.1.1.1).2.1, by rw [Planar.cells.2.1.sums, Planar.cells.2.2.sums]; exact (cv _ _ _ _ h.2).2⟩) (List.nil_subset _)
    (.marked (sumOf (marksOf C G c)) s Y seat ⟨head, fun v m => .inr ((List.append_subset.2 ⟨free.2.2.1, free.2.1⟩) m)⟩
      (fun y h => have k := h.1.1.1.1.1; ⟨(kn y k.1).1, k.2.2, (hsum y _ _ k.1 (marks y h.1.2) (by simp [marksOf])).1, (kn y k.1).2.2.1⟩)
    (.stored Z P V.1 ax _ ht ⟨stores.2.1, free.2.2.2.1⟩ (fun y h => have k := h.1.1.1.1.1.1; ⟨(kn y k).1, (hsum y _ _ k h.2 rfl).1.1⟩)
    (.stored Z _ V.2.1 ax' _ hm ⟨stores.2.2.1, free'⟩ (fun y h => have k := h.1.1.1.1.1.1.1; ⟨?_, ((hsum y _ _ k h.1.2 rfl).2 _ h.1.1.1.2).1⟩)
    (.nil fun y h => ?_))))))))) (by simp [U.hashed])).mono (fun _ => id) (by simp [Segment.cells, T, c]) (fun y _ => ?_) fun _ => id
  · exact List.append_subset.2 ⟨free.1, Planar.free (c := T) (z := .num _ * steps ..) (by simp [steps])⟩
  · have := (kn y h.1.1).2.2.2; have := (val _ _ _ _ h.1.2.2).1
    exact (Zoned.congr (by lit) fun _ _ _ _ => by simp [steps, T, line]).1
  · refine ((List.forall₂_and_left ..).2 ⟨loose, own.flip⟩).flip.imp fun a z q => ⟨q.1, fun y h s => q.2 y h.1.1.1.1 h.2 (h.1.2.on (spells_with P rfl fun _ => id) (lit ax)) s (cv _ _ _ _ s).1⟩
  · exact (((kn y k).1.free (v := Llama.pA) lacks.find (KindZone.all [pair])).free (v := Llama.cA) lacks.find (KindZone.all coordinate)).mono (by unfold L; in_dict)
  · have s := h.1.1.1.1.1.1.1.2.2; have z := (val _ _ _ _ s).2
    have off {a} (f : FormOn u a) (G : a.Fair) : Off y a fun _ => ¬Z.up := (f.off G).shut' (sw.mono U.sized.symm.subset)
    refine ⟨⟨Y.tops ▸ .run s (by simp [Y.width, topsWidth]), off .field (.field Y.fair)⟩, ⟨z.mul (h.1.2.on (spells_with P rfl fun _ => id) (lit ax)),
      (off form z.fair).left h.1.2.fair⟩, (z.mono (by unfold L'; in_dict)).mul (h.2.on (spells_with _ rfl fun _ => id) (lit ax')), (off form z.fair).left h.2.fair⟩
  · rw [masked_iff (R := N.rules ..), masked_iff (R := ⟨[_, _, _], _, _⟩)]
    simp only [Segment.rules, topsSeen, joinRules, markRule, steps, List.forall_mem_cons, List.cons_append, List.nil_append, b, tab, List.map_nil, T, c, line, lines,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and]
    same_list
end Readable.Direct
