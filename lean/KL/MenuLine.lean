-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuLine.lean: the families of a frame of functions/menu/classes/formats.json, and its proof obligations for soundness. -/
import KL.GainedCut
import KL.BroadTop
import KL.BroadTotal
import KL.ReachLine
namespace KL.Menu
open Spec
section
attribute [local instance] Depth.reach
variable [Depth] (D : Llama.Dial) (B : Batch)
/-- The families of the class far, by the deal. -/
def dealt (N : Reach.Deal) : List Family := D.cells.elim [] (@Reach.families _ · N)
/-- The families for requests in one slot. Far lays their weights (KL/ReachNear). -/
def nearby : List Family := if Depth.parted then (if Depth.ints then [ints D] else []) ++ (if Depth.super then [super] else []) ++ if Depth.broad then [broad] else [] else @Sized.family _ D _ :: [Super.Hybrid.family]
def families : List Family := if Depth.far then dealt D ⟨2⟩ else nearby D
def checkedAs (fs : List Family) (near : Bool) : Bool := seats B ∧ ok fs ∧ (D.cells.all Llama.suits ∧ near) ∧ Sized.fits B ∧ Sized.cut B ∧ Super.Hybrid.checked B ∧ ¬Depth.plus ∧
  (Depth.parted → parted (intsParts D) Sized.family B ∧ parted superParts Super.Hybrid.family B ∧ parted pickParts leaner B) ∧ (Depth.broad → parted broadParts Broad.family B ∧ Broad.fits B ∧ Broad.tame ∧ Broad.cut B)
def checked : Bool := checkedAs D B (families D) (!Depth.far)
def suited : Bool := checkedAs D B (nearby D) true
/-- In the class far the ends have whole requests, and the layers their chunks. -/
@[noinline] def dealtBodies : List (Thunk Body) := [0, 2, 4, 8, 16].map fun n => Thunk.mk fun _ => Reach.thinned (dealt D ⟨n⟩)
@[noinline] def dealtBody (l : List (Thunk Body)) (N : Reach.Deal) : Body := match l[[0, 2, 4, 8, 16].idxOf N.n]? with | some x => x.get | none => Reach.thinned (dealt D N)
def laced : Body := let M := body (families D); let S := Reach.spread M (dealtBody D (dealtBodies D)); let pick {α} (f : Body → α) := if Depth.far then f S else f M
  { M with outName := pick (·.outName), probedName := pick (·.probedName), cappedEx := pick (·.cappedEx), data := pick (·.data), tabs := pick (·.tabs), rules := pick (·.rules) }
def entire : Ends.Model := { model (families D) B with body := laced D, spread := Depth.far, eased := Depth.parted && !Depth.far }
def reached : Bool := Depth.far ∧ Reach.whole B ∧ D.cells.any (@Reach.checked _ · (Reach.dealOf B))
/-- The rows of the longest request. -/
def Depth.rows (d : Depth) : ℕ := if d.far then 2 ^ 17 else 32 * d.reach.spans
/-- Untrusted. -/
def lineNaming : Naming := if ¬Depth.far then naming (families D) B else let N := naming (dealt D (Reach.dealOf B)) Reach.room; {
  name n := if n.key ∈ ["dealt/embedded", "head/spread"] then some (n.key, 0) else N.name n
  axes := [40, 41, 42].map (⟨32 * B.spans - 1, ·⟩, "card request_span pos") ++ [B.span, Reach.along B].map (·, "card request_span") ++ [B.slot, Reach.asker B].map (·, "request") ++
    [(Reach.room.card, "card"), (Reach.room.slot, "slot"), (Reach.room.span, "span"), (Reach.other, "card"), (Reach.otherSlot, "slot"), (Reach.otherSpan, "span")] ++ N.axes }
variable {D B}
theorem checked.near (c : checked D B) : Depth.far = false := by simpa using (of_decide_eq_true c).2.2.1.2
theorem families_near (h : Depth.far = false) : families D = nearby D := if_neg (h ▸ Bool.false_ne_true)
theorem checked.suited (c : checked D B) : suited D B := by have n := checked.near c; rwa [checked, families_near n, n] at c
theorem laced_near (h : Depth.far = false) : laced D = body (families D) ∧ entire D B = model (families D) B := by
  have a : laced D = body (families D) := by simp only [laced, h, Bool.false_eq_true, if_false]
  exact ⟨a, by simp only [entire, a, h, Bool.not_false, Bool.and_true]; rfl⟩
theorem laced_out : (laced D).out = (body (families D)).out := by unfold laced; generalize body (families D) = M; rfl
theorem format_is : (laced D).Format = (body (families D)).Format := by unfold laced; generalize body (families D) = M; rfl
theorem laced_far (h : Depth.far) : laced D = Reach.spread (body (families D)) fun N => Reach.thinned (dealt D N) := by
  have e : dealtBody D (dealtBodies D) = fun N => Reach.thinned (dealt D N) := funext fun ⟨n⟩ => by
    by_cases m : n ∈ [0, 2, 4, 8, 16]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold dealtBody; dsimp only; rw [List.idxOf_eq_length m, List.getElem?_eq_none (by simp [dealtBodies])]
  simp only [laced, h, e]; rfl
theorem reached.cells (c : reached D B) : ∃ x, D = ⟨some x⟩ ∧ @Reach.checked _ x (Reach.dealOf B) ∧ families D = @Reach.families _ x ⟨2⟩ := by
  obtain ⟨f, -, k⟩ := of_decide_eq_true c; obtain ⟨_ | x⟩ := D; exacts [absurd k Bool.false_ne_true, ⟨x, rfl, k, if_pos f⟩]
theorem line_forced (c : reached D B) : (laced D).Forced B := by
  obtain ⟨x, rfl, k, e⟩ := reached.cells c; have z := of_decide_eq_true c
  rw [laced_far z.1, e]; exact Reach.spread_forced (N := fun N => Reach.thinned (@Reach.families _ x N)) z.2.1 (@Reach.alike _ x (Reach.dealOf B) k) (@Reach.line_deals _ x (Reach.dealOf B) k)
omit D in
theorem dealt_data {x} : let N := Reach.dealOf B; (Reach.spread (body (families ⟨some x⟩)) fun N => Reach.thinned (dealt ⟨some x⟩ N)).data B ⊆ (body [Reach.ints x, Reach.super, Reach.unserved]).data Reach.room ++ Reach.seating B := fun _ m =>
  List.mem_append.2 ((List.mem_append.1 m).imp_left fun m => List.mem_append.2 ((List.mem_append.1 m).imp_right fun m => let ⟨F, a, b⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨F, @Reach.families_sub _ x (Reach.dealOf B) _ a, b⟩))
theorem suited.suits (c : suited D B) (h : B.broad) : suits B ∧ D.Sound := have c := of_decide_eq_true c
  ⟨⟨h, c.1⟩, ⟨(Option.all_eq_true ..).mp c.2.2.1.1⟩⟩
theorem checked.suits (c : checked D B) (h : B.broad) : suits B ∧ D.Sound := suited.suits (checked.suited c) h
omit D B in
theorem near_of_broad [d : Depth] (b : Depth.broad) : Depth.far = false := by obtain ⟨_ | _ | _ | _⟩ := d <;> first | rfl | cases b
theorem mem_nearby {F} : F ∈ nearby D ↔ Depth.parted ∧ (Depth.ints ∧ F = ints D ∨ Depth.super ∧ F = super ∨ Depth.broad ∧ F = broad) ∨
    ¬Depth.parted ∧ (F = @Sized.family _ D _ ∨ F = Super.Hybrid.family) := by
  rw [nearby]; split <;> simp only [List.mem_append, List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false, or_assoc, *, true_and, false_and, not_true, not_false_eq_true, false_or, Bool.false_eq_true]
theorem mem_near {F} (near : Depth.far = false) : F ∈ families D ↔ Depth.parted ∧ (Depth.ints ∧ F = ints D ∨ Depth.super ∧ F = super ∨ Depth.broad ∧ F = broad) ∨
    ¬Depth.parted ∧ (F = @Sized.family _ D _ ∨ F = Super.Hybrid.family) := families_near (D := D) near ▸ mem_nearby
theorem each_nearby (P : Depth → Family → Prop) (c : suited D B) (a : P ‹_› Sized.family) (b : P ‹_› Super.Hybrid.family) (o : Depth.broad → P ‹_› Broad.family)
    (p : ∀ K F m x, parted K F B → P ‹_› F → P ‹_› (F.inParts K m x)) : ∀ F ∈ nearby D, P ‹_› F := by
  have k := (of_decide_eq_true c).2.2.2.2.2.2.2
  have s y := p _ _ [] [] (k.1 y).2.2 (p _ _ _ _ (k.1 y).2.1 b)
  intro F m; obtain ⟨y, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨u, rfl⟩⟩ | ⟨-, rfl | rfl⟩ := mem_nearby.1 m
  exacts [p _ _ _ _ (k.1 y).1 a, s y, p _ _ _ _ (k.2 u).1 (o u), a, b]
theorem each (P : Depth → Family → Prop) (c : checked D B) (a : P ‹_› Sized.family) (b : P ‹_› Super.Hybrid.family) (o : Depth.broad → P ‹_› Broad.family)
    (p : ∀ K F m x, parted K F B → P ‹_› F → P ‹_› (F.inParts K m x)) : ∀ F ∈ families D, P ‹_› F := families_near (D := D) (checked.near c) ▸ each_nearby P (checked.suited c) a b o p
theorem forced_nearby (h : B.broad) (c : suited D B) : ∀ F ∈ nearby D, F.Forced B := have ⟨s, _⟩ := suited.suits c h; have k := of_decide_eq_true c
  each_nearby (fun _ F => F.Forced B) c (Sized.forced_at s k.2.2.2.1) (Super.Hybrid.forced s k.2.2.2.2.2.1)
    (fun p => have g := (k.2.2.2.2.2.2.2.2 p).2; Broad.forced s g.1 g.2.1) fun _ _ _ _ => .inParts
theorem forced (h : B.broad) (c : checked D B) : ∀ F ∈ families D, F.Forced B := families_near (D := D) (checked.near c) ▸ forced_nearby h (checked.suited c)
theorem line_packs (h : B.broad) (c : checked D B) : (body (families D)).Packs B := packs (of_decide_eq_true c).2.1 (forced h c)
end
instance Depth.plain : Depth := ⟨.plain⟩
end KL.Menu
