-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The choice of an expert in the family ints (KL.Sized.router). -/
import Direct.MenuNorm
import Direct.MenuFit
import Direct.Twins.MenuInteger
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Menu Nemotron KL.Sized Finset Function
open KL.Menu (Depth)
attribute [local instance] IntsCut.cut
/-- With the mask of the experts. -/
def withLive (K : Masks) : Masks := K.also [(Sized.expert, ⟨.weight, 0, "live/experts"⟩)]
section
variable {K : Masks} {v : Var}
theorem find_live (no : K.find v = none) : (withLive K).find v = if 15 = v.name then some (Sized.expert, ⟨.weight, 0, "live/experts"⟩) else none := by
  unfold Masks.find at *; rw [withLive, Masks.also, List.find?_append, no]; by_cases h : 15 = v.name <;> simp [h]
theorem masked_live (no : K.find Sized.expert = none) (a) : (withLive K).masked Sized.expert a = Sized.live * a := by rw [Masks.masked, find_live no]; rfl
instance [h : Usual K] : Usual (withLive K) := ⟨List.forall_mem_append.2 ⟨h.lacks, by simp⟩, h.closed, h.stored⟩
end
variable [Setting] [Booked] [Depth] [Orderly] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (i : ℕ)
abbrev onIntsExperts (u : Axis) : Dict := (Sized.expert, Readable.bare (u :: intsExperts)) :: Seats.dict B
/-- The rules of the choice, given the experts' sums and the largest. -/
def choosing (logits best : Spec.Ex) : Rules :=
  let hot := (Sized.choice B i).plane 50; let gap := (Sized.choice B i).number 0 50; let number := datum "number" [Sized.expert]
  { bits := [(Sized.choice B i, 51)]
    zero := [Sized.live * (hot * gap), picked B i 1 - 1, Sized.live * (512 * (best - logits) + number - picked B i number - gap)] }
/-- The one-hot of the chosen expert. -/
def Chosen (Z : Zone) (c : Tensor.V) (x : Both) : Prop :=
  Zoned Z x (onIntsExperts B owner) c (((Sized.choice B i).plane 50).val x.W) ∧ Off x c (¬Z.In (onIntsExperts B owner) ·)
variable {B i} {K : Masks} [U : Usual K] {layer : String} {p : Prop} {x : Both}
theorem Usual.token : ∀ v ∈ varsOf B.token, K.find v = none := by
  simp only [Free.token, List.forall_mem_cons]; exact ⟨U.lacks.find, U.lacks.find, U.lacks.find, U.lacks.find, nofun⟩
theorem Fit'.usual {Z} [KindZone Z] (s : ∀ e, Ok e → K.switch.val x.W e = if Z.up then 1 else 0) : Fit' K Z x (Seats.dict B) := ⟨s, fun q m => by
  rw [Masks.masked_none (Usual.token (B := B) _ (by simp [Seats.dict, Free.token] at m ⊢; rcases m with rfl | rfl | rfl | rfl <;> simp))]
  exact Gate.free fun u k => KindZone.all Model.tokens (by decide +kernel) u (tok_axes.subset (List.mem_flatMap.2 ⟨q, m, k⟩))⟩
variable (no : K.find Sized.expert = none)
include no
theorem exact_live {u} : Exactly (withLive K) (onIntsExperts B u) [Sized.expert] := fun v n => by
  have := (Usual.exact (B := B) (withLive K) [(Sized.expert, Readable.bare (u :: intsExperts))]) v n
  rw [Free.tok, List.mem_append, or_iff_right fun m => n (Usual.token v m)] at this; exact this
theorem Fit'.zero_live {u Z z} (f : Fit' (withLive K) Z x (onIntsExperts B u)) (V : (onIntsExperts B u).Valid) (s : z.free ⊆ varsOf (tok B [Sized.expert])) :
    ZeroIn Z (onIntsExperts B u) ((K.sums z).val x.W) ↔ x.Zero (K.rule (Sized.live * z)) := V.matched fun η e m => by
  have one : ∀ v ∈ (Sized.live * z).free.dedup, (K.masked v 1).val x.W e = 1 := fun v k => by
    rw [Masks.masked_none]; · rfl
    rcases List.mem_append.1 (List.mem_dedup.1 k) with k | k
    · exact List.mem_singleton.1 k ▸ no
    · exact (List.mem_append.1 (Free.tok ▸ s k)).elim (Usual.token v) fun k => List.mem_singleton.1 k ▸ no
  have := f.live (z := K.sums z) (exact_live no) m
  rw [Masks.live, List.dedup_cons_of_notMem List.not_mem_nil, List.dedup_nil, List.foldr_cons, masked_live no] at this
  rw [Loose.mul.rule, Masks.live, Ex.val_mul, val_foldr, List.prod_eq_one (List.forall_mem_map.2 one), one_mul]
  change _ ↔ _ ∣ ((withLive K).switch * (Sized.live * K.sums z)).val x.W e
  erw [this]; split <;> simp [*]
theorem dim_live : Both.Dim (withLive K) x (Sized.choice B i, 51) ↔ Both.Dim K x (Sized.choice B i, 51) ∧ x.Zero (chosenPlanes B i - chosenPlanes B i * Sized.live) := by
  have t := Usual.token (B := B) (K := K); have t' := Usual.token (B := B) (K := withLive K)
  simp only [Free.token, List.forall_mem_cons] at t t'
  simp only [Both.Dim, Masks.zeros, Free.plane, Sized.choice, Ints.cell, Free.tok, Free.token, List.cons_append, List.nil_append, List.filterMap_cons, t, t', no, find_live no,
    Option.map, Sized.expert_name, if_true, List.filterMap_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rfl
theorem Does.choose (y : Site.V) [Kinded (zoneAt layer p) y.m] (e : y.toAxles.experts = intsExperts) {H : Known} {a b : Spec.Ex} {logits best}
    (vars : a.free ⊆ varsOf (tok B [Sized.expert]) ∧ b.free ⊆ varsOf B.token ∧ K.sums b = b)
    (k : ∀ x, H x → (Wording id "dense" x ∧ Based Sized.numbers x.W) ∧ ∀ e, Ok e → K.switch.val x.W e = if p then 1 else 0) : let Z := zoneAt layer p
    Does (Integer.choose.V y logits best) fun c l => ((∀ v ∈ l, v.Inside) ∧ True) ∧ Tells (fun x => H x ∧
      Zoned Z x (onIntsExperts B Menu.share) logits ((K.sums a).val x.W) ∧ Zoned Z x (Seats.dict B) best (b.val x.W)) l [cellKey i "choice"]
      (fun x => Dimmed K x (choosing B i a b) ∧ x.Zero (chosenPlanes B i - chosenPlanes B i * Sized.live)) [] (Chosen B i Z c) := by
  intro Z; let E := Menu.share :: intsExperts; let D := onIntsExperts B Menu.share
  have V : D.Valid := Dict.valid _; have V' : (Seats.dict B).Valid := Dict.valid _
  unfold Integer.choose.V; rw [e]
  refine .assoc <| .made (showsOn_counting (Zone.Marks.sized (Z := Z)).1) fun number counts => .pure_bind <|
    .one (.siteWords Z y (cellKey i "choice") (Seats.groups B ++ [Readable.bare E])) fun t T =>
    .one .zeroProduct fun _ _ => .one .ruled fun _ _ => .one .ruled fun _ _ => .pure ⟨by simp [Event.Inside], ?_⟩
  have w := T.width; simp at w
  fields [T.field]
  have u : Z.Spans D (Grid.sized.V t) := spans_kind [(_, Readable.bare E)] (.of_eq (List.append_nil _).symm) T.sized
  have fit x (h : H x) : Fit' K Z x (Seats.dict B) := Fit'.usual (k x h).2
  have fit' x (h : H x) : Fit' (withLive K) Z x D := (Fit'.usual (K := withLive K) (k x h).2).cons
    (((k x h).1.1.gate_live (.inl rfl)).masked (by rw [find_live no]; rfl))
  have sp : Spells D (tok B [Sized.expert]) (Seats.groups B ++ [Readable.bare E]) := spells_with [(_, _)] rfl fun _ => id
  have off {x} : Off x (t.run 50 1) (¬Z.In D ·) := (Off.run T.fair w.ge).mono fun η r n l => n (u.2 η r l.many)
  have dark {x} : Dark Z x (t.run 50 1) (Readable.bare E) := off.mono fun η _ n l => n.2 fun v m => l.2 v (List.mem_append_left _ m)
  let c := Sized.choice B i; let n := datum "number" [Sized.expert]; let z := 512 * (b - a) + n - picked B i n - c.number 0 50
  have E1 : EntersOn t [.entry t [(t.run 50 1, t.run 0 50)]] fun c => [c.plane 50 * c.number 0 50] :=
    .product fun Z x D c s => ⟨_, _, .run s w.ge, .run s (by omega), by simp⟩
  refine (Tells.tableK (K := withLive K) V sp T.fair u (T.laid Z (.of_eq (List.append_nil _).symm)) ⟨w, Nat.succ_pos _⟩ ⟨Usual.exact _ [(_, _)], ?_⟩ (fun x h => fit' x h.1)
    (.entersOn E1 V u (R' := (·.Zero (K.rule (Sized.live * (c.plane 50 * c.number 0 50))))) (fun x h => ⟨h.2.2, ?_⟩) <|
      .ruleK V' (picked B i 1 - 1) ⟨.sub rfl, ?_⟩ (A := y.m.tokens ++ []) (spans_kind [] .rfl .rfl) (fun x h => ⟨fit x h.1.1, ?_, ?_⟩) <|
      .ruled V (R' := (·.Zero (K.rule (Sized.live * z)))) (fun x h => ⟨⟨T.fair.masks, ?_⟩, ?_, (fit' x h.1.1).zero_live no V ?_⟩) <| .nil fun x h => ?_)
    (by simp [T.hashed])).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · rw [show (withLive K).switch.free = [] from U.closed]; free_simp [Free.token]; rintro _ ((rfl | rfl | rfl | rfl) | rfl) <;> simp [Batch.card, Batch.slot, Batch.span, Spec.pos]
  · exact List.forall_mem_singleton.trans (by
      have := (fit' x h.1.1).zero_live no V (z := c.plane 50 * c.number 0 50) (by frees [c, Sized.choice])
      rwa [Masks.sums_mul, Masks.sums_number] at this)
  · exact (Usual.exact K []).congr' fun v n => by have := Usual.token (B := B) (K := K) v; frees [Sized.picked, Sized.live, Sized.choice, Dict.vars, List.map_nil]
  · have := T.fair
    refine (((FormOn.run.wears (by fair)).sub fun _ m => T.sized.symm.subset (List.mem_append_left _ (by simpa using m))).summed V.proper fun u m _ k => ?_).sub_left (by fair)
    have := (List.nodup_append.1 (show (Readable.bare E ++ (Seats.dict B).axes).Nodup from V.nodup)).2.2 _ k _
      (tok_axes.symm.subset (Inner.tokens (Z := Z) (m := y.m) ▸ mem_bare (by simpa using m)))
    exact this rfl
  · refine ((Zoned.total Sized.expert (.run h.2.2 w.ge) V dark ((k x h.1.1).1.1.gate_live (.inl rfl))).sub .ofNat).congr fun _ _ _ _ => ?_
    simp [Sized.picked, Masks.masked_none no, Sized.live, Sized.choice, Ints.weight, Ints.cell, World.weights, Nemotron.each]
  · exact u.among fun v m _ => mem_sub.2 (.inr (axes_run.trans T.axes.symm ▸ mem_bare m :))
  · obtain ⟨⟨q, hl, hb⟩, -, s⟩ := h
    have num : Zoned Z x D number (n.val x.W) := .shows counts (Zone.lights fun _ m => .inl (List.mem_append_left _ m)) fun η e m _ => by
      have := (k x q).1.2.data _ (.head _) [e Sized.expert] (.cons (m.ok _) .nil)
      simp [n, datum, Nemotron.each, this, ← m.get (.head _)]
    have := (Zoned.total Sized.expert (num.mul (.run s w.ge)) V (.right num.fair dark) ((k x q).1.1.gate_live (.inl rfl))).mono (List.subset_cons_self (Sized.expert, Readable.bare E) _)
    have := hb.mono (List.subset_cons_self (Sized.expert, Readable.bare E) _)
    refine And.left (?_ : Zoned _ _ _ _ _)
    apply Zoned.congr; (· lit); intro _ _ _ _
    simp [z, c, n, vars.2.2, Sized.picked, Masks.masked_none no, Sized.live, Sized.choice, Ints.weight, Ints.cell, World.weights, Nemotron.each, datum, mul_left_comm, mul_comm]
  · have := Free.tok ▸ vars.1; have := vars.2.1; frees [z, c, n, Sized.picked, Sized.live, Sized.choice, datum]
  · have apart := List.nodup_cons.1 (show (Menu.share :: (Readable.bare intsExperts ++ (Seats.dict B).axes)).Nodup from V.nodup)
    have stays {C : Axes} (n : C ⊆ Readable.bare intsExperts ++ (Seats.dict B).axes) : C.map (newName [Menu.share] [owner]) = C :=
      (List.map_congr_left fun a m => by simp [newName, beq_false_of_ne (ne_of_mem_of_not_mem (n m) apart.1)]).trans C.map_id
    refine ⟨((Zoned.run h.2.2 w.ge).rename Names.bare Names.bare (by simp; rfl) (List.forall_mem_cons.2 ⟨?_, fun y m => ?_⟩) ?_).congr fun _ _ _ _ => by simp [Sized.choice, Ints.cell],
      (off.rename Names.bare Names.bare (by simp; rfl)).mono fun η _ n l => n ⟨l.1, List.forall_mem_cons.2 ⟨KindZone.all [owner] (by decide +kernel) _ (.head _) _, fun v m => ?_⟩⟩⟩
    · exact List.mem_cons.2 (.inl (congrArg (Prod.mk _) (List.cons_eq_cons.2 ⟨show newName [Menu.share] [owner] Menu.share = owner by simp [newName], stays (List.subset_append_left ..)⟩)))
    · erw [stays fun _ k => List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, k⟩)]; exact .tail _ m
    · exact List.forall_mem_singleton.2 fun _ _ => KindZone.all [Menu.share] (by decide +kernel) _ (.head _) _
    · have k : Z.live v (η (newName [Menu.share] [owner] v)) := l.2 v (.tail _ m)
      rwa [(List.cons.inj (stays (C := [v]) (List.cons_subset.2 ⟨m, List.nil_subset _⟩))).1] at k
  · simp only [masked_iff, choosing, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => let b := (dim_live no).1 b; ⟨⟨c, a, b.1⟩, b.2⟩, fun ⟨⟨c, a, b⟩, d⟩ => ⟨⟨a, (dim_live no).2 ⟨b, d⟩⟩, c⟩⟩
end Readable.Direct
