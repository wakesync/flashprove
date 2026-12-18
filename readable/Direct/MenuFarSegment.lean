-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A segment of keys of the hybrid family (KL.Super.Hybrid.Far.AttentionRules.segment). -/
import Direct.MenuSuperAttend
import Direct.MenuFarDeal
import Direct.Twins.MenuFarHybrid
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
variable [Setting] [Booked]
/-- One step for each pair of the lists. -/
theorem Does.along {α β σ} {ss : List σ} {l : List α} {f : α → RV β} {P : σ → α → Prop} {Q : σ → β → Prop} {H : Known} {pre : σ → α → Known} {post : σ → β → Known}
    {names : σ → List KL.Spec.Nm} {R : σ → Known} {tabs} (h : List.Forall₂ P ss l) (g : ∀ s ∈ ss, ∀ a, P s a → Does (f a) fun b log =>
      ((∀ v ∈ log, v.Inside) ∧ Q s b) ∧ Tells (fun x => H x ∧ pre s a x) log (names s) (R s) tabs (post s b)) :
    Does (l.mapM f) fun bs log => ((∀ v ∈ log, v.Inside) ∧ List.Forall₂ Q ss bs) ∧ Tells (fun x => H x ∧ List.Forall₂ (fun s a => pre s a x) ss l) log (ss.flatMap names)
      (fun x => ∀ s ∈ ss, R s x) tabs fun x => List.Forall₂ (fun s b => post s b x) ss bs := by
  induction h with
  | nil => exact .pure ⟨⟨nofun, .nil⟩, (Tells.nil fun _ _ => .nil).mono (fun _ => id) .rfl (by simp) fun _ => id⟩
  | cons p _ ih =>
    rw [List.mapM_cons]
    refine (g _ (by simp) _ p).bind fun z a ⟨i, t⟩ => (ih fun y m => g y (by simp [m])).bind fun _ _ ⟨j, u⟩ => .pure
      ⟨⟨by simpa only [List.append_nil, List.forall_mem_append] using ⟨i.1, j.1⟩, .cons i.2 j.2⟩, ?_⟩
    exact (t.append (fun _ k => ⟨k.1, by cases k.2; assumption⟩) (fun _ => id) (u.append (fun _ k => ⟨k.1.1, by cases k.1.2; assumption⟩) (fun _ => id)
      (.nil fun _ k => .cons k.1.2 k.2))).mono (fun _ => id) (by simp) (by simp) fun _ => id
namespace Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open KL.Reach (Deal room atTop)
open Readable.Menu.Hybrid
open Nemotron (laid prescribed cell tok each)
open KL.Super.Hybrid.Far (dropping AttentionRules.marks AttentionRules.scoring AttentionRules.segment)
open KL.Super.AttentionRules (fallen gateRule)
variable [Depth] [O : Orderly] [Fact Sane] [M : Outline] [S : Classy room] [Menu.Reach] [Deal] {layer : String} {i : ℕ} [Y : LayerNo layer i] {st : List String}
  {x : Both} {H : Known} {tabs : List Tab}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
local notation "κ" => under i "attention" st
local notation "ζ" => zone layer "attention"
local notation "μ" => kindOf layer "attention"
abbrev lineOf (E : Dict) : List Spec.Ix := tok room (Dict.vars ([qD, hD] ++ E))
abbrev lineOn (E : Dict) : Dict := ([qD, hD] ++ E) ++ Seats.dict room
abbrev lineGroups (E : Dict) : List Axes := Seats.groups room ++ ([qD, hD] ++ E).map (·.2)
/-- The names of a segment, the variables of its scores, and its sums. -/
structure Seg where
  (tops top total mix weights table : Nm) (D : Dict) (back : Spec.Ex → Spec.Ex) (asked marks gap summed mixed : Spec.Ex)
namespace Seg
variable (s : Seg)
def words : Spec.Cell := ⟨s.tops, lineOf []⟩
def scores : Spec.Cell := ⟨s.table, each s.D.vars⟩
def tab : Tab := AttentionRules.scoring s.scores s.gap
def rules : Rules := AttentionRules.segment s.words s.marks s.asked (.leaf s.top (lineOf []))
  [.leaf s.weights s.scores.ixs - fallen s.scores, .leaf s.total (lineOf []) - s.summed, .leaf s.mix (lineOf [cD]) - s.mixed]
def totals : Spec.Ex := Reach.weighed dropping s.words * .leaf s.total (lineOf [])
def mixes : Spec.Ex := Reach.weighed dropping s.words * .leaf s.mix (lineOf [cD])
end Seg
variable (layer i st)
structure Suited (s : Seg) (p : Far.Scored.V) : Prop where
  scores : Does p.scores fun t l => l = [.table t s.table (s.D.map (·.2))] ∧ FieldsOn t (pieceFields KL.Super.Attention.steps ++ [("gates", 17)]) false ∧
    Berth κ ζ s.D t s.scores (s.D.map (·.2))
  stored : (∀ n ∈ [s.top, s.total, s.mix, s.weights], (κ).stored n) ∧ ¬(κ).stored s.tops
  free : (∀ z ∈ [s.asked, s.marks, s.summed], z.free ⊆ varsOf (lineOf [])) ∧ s.mixed.free ⊆ varsOf (lineOf [cD])
  ruly : (κ).head s.marks = none ∧ Ruly κ s.scores (s.gap - KL.Super.Attention.steps.value s.scores 0)
/-- The piece's maps have the values of the segment's sums. -/
structure Works (rowTop : Spec.Ex) (s : Seg) (p : Far.Scored.V) (x : Both) : Prop where
  fit : Fit' κ ζ x s.D
  asked : ∀ a, Zoned ζ x (lineOn []) a (rowTop.val x.W) → Zoned ζ x (lineOn []) (p.toPiece.asked a) (((κ).sums s.asked).val x.W)
  back : ∀ E ∈ [[], [cD]], ∀ a z, Zoned ζ x (lineOn E) a (Spec.Ex.val x.W z) → Zoned ζ x (lineOn E) (p.toPiece.back a) ((s.back z).val x.W)
  gaps : ∀ a, Zoned ζ x (lineOn []) a ((Spec.Ex.leaf s.top (lineOf [])).val x.W) → Zoned ζ x s.D (p.gaps a) (((κ).sums s.gap).val x.W)
  marks : ∀ a, Zoned ζ x s.D a ((AttentionRules.marks s.scores).val x.W) → Zoned ζ x (lineOn []) (p.marks a) (((κ).sums s.marks).val x.W)
  mixed : ∀ a, Zoned ζ x s.D a ((Spec.Ex.leaf s.weights s.scores.ixs).val x.W) → Zoned ζ x (lineOn []) (p.mixed a 1) (((κ).sums s.summed).val x.W) ∧
    Zoned ζ x (lineOn [cD]) (p.mixed a p.values) (((κ).sums s.mixed).val x.W)
abbrev Topped := Far.Scored.V × Grid.V × Tensor.V × Atom.V
/-- The words of a segment, its weight and its top. -/
def Tops (rowTop : Spec.Ex) (s : Seg) (q : Topped) (x : Both) : Prop := Works layer i st rowTop s q.1 x ∧ SitsOn ζ x (lineOn []) q.2.1 s.words ∧
  Zoned ζ x (lineOn []) q.2.2.1 ((Reach.weighed dropping s.words).val x.W) ∧ Zoned ζ x (lineOn []) q.2.2.2 ((Spec.Ex.leaf s.top (lineOf [])).val x.W)
def Placed'' (s : Seg) (q : Topped) : Prop := Suited layer i st s q.1 ∧ FarSegmented q.2.1 dropping 14 ∧ Seat κ ζ (lineOn []) q.2.1 s.words
variable {layer i st} {s : Seg} {r : Spec.Ex}
theorem fit_line (h : PlainWording x) (E) (m : E ∈ [[], [cD]] := by simp) : Fit' κ ζ x (lineOn E) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact (fit_attention h).mono (by within)
/-- A stored tensor on a row's heads. -/
theorem Tells.line {y a n l names R post} (E : Dict) {A : Axes} (z : Spec.Ex) (m : E = [] ∧ A = [] ∨ E = [cD] ∧ A = entries) (h : Stores y ((μ).tokens ++ queries ++ A) a)
    (o : (κ).stored n ∧ z.free ⊆ varsOf (lineOf E)) (s : ∀ x, H x → PlainWording x ∧ Zoned ζ x (lineOn E) a (((κ).sums z).val x.W))
    (t : Tells (fun x => H x ∧ Zoned ζ x (lineOn E) y ((Spec.Ex.leaf n (lineOf E)).val x.W)) l names R tabs post) :
    Tells H (.kept y n (lineGroups E) :: l) (n :: names) (fun x => x.Zero ((κ).rule (.leaf n (lineOf E) - z)) ∧ R x) tabs post := by
  rw [List.append_assoc] at h
  have u : (ζ).Spans (lineOn E) ((μ).tokens ++ (queries ++ A)) := by
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact spans_kind _ (.of_eq rfl) .rfl
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    exact .keptK (Dict.valid _) z (spells_with _ rfl fun _ => id) h (covers_tok h.1.1.2.1 (by rw [bare_append, Inner.tokens (Z := ζ)]; exact .of_eq rfl)) u
      ⟨o.1, .tok lacks _ fun _ => .rfl, o.2⟩ (fun x k => ⟨fit_line (s x k).1 _, (s x k).2.1⟩)
      (t.mono (fun x k => ⟨k.1, k.2.on (spells_with _ rfl fun _ => id) u.1⟩) .rfl (fun _ _ => .rfl) fun _ => id)
theorem Does.topped {p name} {top : Atom.V} (F : Suited layer i st s p) (h : ∀ x, H x → PlainWording x ∧ Zoned ζ x (lineOn []) top (r.val x.W)) :
    Does (words.V μ name (List.rotate queries 2) (Far.segmentFields dropping 14) true >>= fun u => Far.lowered.V dropping u.grid 1 >>= fun y =>
      StateT.lift (stored.V "top" (p.toPiece.asked top - 2 ^ 17 * y.1) ((μ).tokens ++ queries ++ [])) >>= fun z => Pure.pure (p, u.grid, y.2, z)) fun q l =>
      ((∀ v ∈ l, v.Inside) ∧ Placed'' layer i st s q) ∧ Tells (fun x => H x ∧ Works layer i st r s p x) l [s.tops, s.top] (fun x => Dimmed κ x
        ⟨joinRules dropping 14 s.words 1 ++ [.leaf s.top (lineOf []) - (s.asked - .num (2 ^ 17) * Direct.steps dropping 14 s.words)], [(s.words, 62)], []⟩) tabs
        (Tops layer i st r s q) := by
  have : (ζ).Marks (List.rotate queries 2) := Zone.Marks.sub (List.rotate_perm queries 2).subset
  refine (Does.words ζ s.tops (Seats.groups room ++ [qD, hD].map (·.2)) 0 (by computes) (by decide +kernel)).bind fun u l₀ ⟨L, N⟩ => ?_
  have B := Berth.each (K := κ) (Z := ζ) (n := s.tops) [qD, hD] N.on.fair (N.sized ▸ wordAxes_perm) (Dict.valid _) ((List.rotate_perm queries 2).map _) plainly
    F.stored.2 (by simp [Dict.vars])
  have T := N.on.segmented (J := dropping) (past := 14) rfl (by decide)
  have P : Seat κ ζ (lineOn []) u.grid s.words := ⟨B.valid, B.spans, B.exact, lacks, by simp [Seg.words, Free.tok, Free.token, Dict.vars, Batch.card, Batch.slot, Batch.span, Spec.pos]⟩
  refine (Does.lowered T).bind fun y l₁ ⟨⟨i₁, _⟩, v, T₁⟩ => .one (.storedOn s.top (lineGroups []) (Zone.Marks.sized ζ).1.1) fun z hz =>
    .pure ⟨⟨?_, F, T, P⟩, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons]; exact ⟨L.inside B, fun v m => (i₁ v m).1, trivial, nofun⟩
  have fr : (Direct.steps dropping 14 s.words).free ⊆ varsOf (lineOf []) := Planar.free (c := s.words) (by simp [Direct.steps])
  refine Tells.recast (L.first N B (by decide) (fun x k => fit_line (h x k.1).1 []) ((T₁ κ ζ _ s.words 1 _ P (List.nil_subset _)
    fun x k => ⟨k.2.2.1, k.2.2.2, .ofNat⟩).append (fun _ => id) (List.nil_subset _)
    (Tells.line [] (s.asked - .num (2 ^ 17) * Direct.steps dropping 14 s.words) (.inl ⟨rfl, rfl⟩) hz
      ⟨F.stored.1 _ (.head _), List.append_subset.2 ⟨F.free.1 _ (.head _), fr⟩⟩ (fun x k => ⟨(h x k.1.1.1).1, ?_⟩)
      (.nil fun x k => ⟨k.1.1.1.2, k.1.1.2.2.2, (v _ _ _ _ k.1.1.2.2.2).2, k.2⟩)))) .rfl fun x _ => ?_
  · have := k.1.1.2.asked _ (h x k.1.1.1).2; have := (v _ _ _ _ k.1.2.2.2).1
    exact Zoned.congr (by lit) fun _ _ _ _ => by simp [(show Planar s.words (Direct.steps dropping 14 s.words) by simp [Direct.steps]).sums]; rfl
  · simp only [masked_iff, Nemotron.laid, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, if_true, true_and]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨b, c⟩, a⟩, fun ⟨⟨b, c⟩, a⟩ => ⟨a, b, c⟩⟩
theorem Does.scored {q : Topped} (F : Placed'' layer i st s q) (m : (κ).tab s.tab ∈ tabs) (h : ∀ x, H x → PlainWording x) :
    Does (q.1.scores >>= fun t => falling.V ⟨t, "", none⟩ >>= fun y => Grid.rule.V t (q.1.gaps q.2.2.2 - y.1) >>= fun _ =>
      Far.marked.V q.2.1 (q.1.marks (2 ^ 14 * y.2.1 + y.2.1 + Tensor.plane.V (Grid.field.V t "marker") 0)) 1 >>= fun _ =>
      StateT.lift (stored.V "total" (q.1.mixed y.2.2 1) ((μ).tokens ++ queries ++ [])) >>= fun a =>
      StateT.lift (stored.V "mix" (q.1.mixed y.2.2 q.1.values) ((μ).tokens ++ queries ++ entries)) >>= fun b =>
      Pure.pure (q.1.toPiece.back (q.2.2.1 * a), q.1.toPiece.back (q.2.2.1 * b))) fun y l => ((∀ v ∈ l, v.Inside) ∧ True) ∧
      Tells (fun x => H x ∧ Tops layer i st r s q x) l [s.table, s.weights, s.total, s.mix] (fun x => Dimmed κ x s.tab.own ∧ ∀ z ∈ [markRule dropping 14 s.words s.marks 1,
        .leaf s.weights s.scores.ixs - fallen s.scores, .leaf s.total (lineOf []) - s.summed, .leaf s.mix (lineOf [cD]) - s.mixed], x.Zero ((κ).rule z)) tabs fun x =>
        Zoned ζ x (lineOn []) y.1 ((s.back s.totals).val x.W) ∧ Zoned ζ x (lineOn [cD]) y.2 ((s.back s.mixes).val x.W) := by
  obtain ⟨F, T, P⟩ := F
  have o := F.stored.1; have f := F.free.1; simp only [List.forall_mem_cons] at o f
  refine F.scores.bind ?_
  rintro t _ ⟨rfl, N, B⟩
  have w : t.table.width = 64 := N.width
  rw [show Grid.field.V t "marker" = t.run 31 16 from N.field _, plane_run (by omega) (by omega)]
  let H' x := H x ∧ Tops layer i st r s q x
  refine (Does.falling (p := ⟨t, "", none⟩) (S := B) (H := fun _ => True) s.weights rfl (.of N) o.2.2.2.1).bind fun y _ ⟨l₁, l₂, e, T₁, T₂⟩ =>
    Does.bind (Tending.own (S := B) (H := H') _ F.ruly.2 fun x b k => ?_) fun _ l₃ T₃ => .one .ruled fun _ _ =>
    .one (.storedOn s.total (lineGroups []) (Zone.Marks.sized ζ).1.1) fun a ha =>
    .one (.storedOn s.mix (lineGroups [cD]) (Zone.Marks.sized ζ).1.1) fun b hb => .pure ⟨⟨?_, trivial⟩, ?_⟩
  · exact (((k.2.1.gaps _ k.2.2.2.2).sub (T₁.known b trivial).1.1).congr fun _ _ _ _ => by simp [Nemotron.Pieces.value, Nemotron.Pieces.pick]).1
  · subst e; simp only [List.forall_mem_append, List.forall_mem_cons]; exact ⟨⟨trivial, nofun⟩, ⟨T₁.calm, T₂.calm⟩, T₃.calm, trivial, trivial, trivial, nofun⟩
  subst e; rw [List.append_assoc l₁, List.singleton_append]
  refine Tells.recast (B.table (w := 64) ⟨w, by decide⟩ (fun x k => k.2.1.fit) (T₁.ahead (fun x k => ⟨k.2.2, trivial⟩) (T₂.ahead (fun x k => ⟨k.1.2.2, trivial⟩)
    (T₃.ahead (fun x k => ⟨k.1.1.2.2, k.1.1.1⟩) (Tells.marked s.marks 1 T P ⟨F.ruly.1, fun v m => .inr (f.2.1 ((List.mem_append.1 m).resolve_right nofun))⟩
      (fun x k => ⟨fit_line (h x k.1.1.1.1.1) [], k.1.1.1.1.2.2.1, k.1.1.1.1.2.1.marks _ ?_, .ofNat⟩)
    (Tells.line [] s.summed (.inl ⟨rfl, rfl⟩) ha ⟨o.2.1, f.2.2.1⟩ (fun x k => ⟨h x k.1.1.1.1.1, (k.1.1.1.1.2.1.mixed _ k.1.2.on).1⟩)
    (Tells.line [cD] s.mixed (.inr ⟨rfl, rfl⟩) hb ⟨o.2.2.1, F.free.2⟩ (fun x k => ⟨h x k.1.1.1.1.1.1, (k.1.1.1.1.1.2.1.mixed _ k.1.1.2.on).2⟩)
    (.nil fun x k => let u := k.1.1.1.1.1.1.2; ⟨u.1.back _ (by simp) _ _ (u.2.2.1.mul k.1.2), u.1.back _ (by simp) _ _ ((u.2.2.1.mono (by within)).mul k.2)⟩)))))))
    fun e => B.pins m ⟨rfl, w.symm⟩ _ (by same_rules [Seg.tab, AttentionRules.scoring, prescribed, Nemotron.laid, if_true, List.cons_append])
      (List.forall_mem_append.2 ⟨T₁.free, T₃.free⟩) (fun x k => k.2.1.fit) fun x k _ b y η e' p j z =>
      at_both (T₁.pin e (by within) (List.nil_subset _) b trivial y p j z).2 (T₃.pin e (by within) (List.nil_subset _) b k y p j z).2) .rfl fun x _ => ?_
  · have := k.1.1.2.2.1; have := Zoned.ofPlane (k := 31) k.1.1.1.2.2.2 (by omega)
    exact Zoned.congr (by lit) fun _ _ _ _ => by simp [AttentionRules.marks, KL.Super.Hybrid.Far.AttentionRules.atLevel, add_assoc]
  · simp only [known_zero, masked_iff, Seg.tab, AttentionRules.scoring, prescribed, Nemotron.laid, if_true, List.forall_mem_append, List.forall_mem_cons, List.cons_append,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, List.append_nil]
    same_list
end Super
end Readable.Direct
