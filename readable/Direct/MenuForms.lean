-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The forms of the integer code in a class. -/
import Direct.MenuNormParts
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron
open KL.Menu (channel)
variable [Setting] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (i : ℕ)
variable (Z : Zone) (K : Masks) [Usual K] (x : Site.V) [Kinded Z x.m] [Z.Marks channels] {H : Known}
/-- The forms of G are those of the integer code. -/
structure Integral [KL.Menu.Depth] (G : KL.Menu.Family) (last : Bool) : Prop where
  x : G.x = (-16391, (List.range 14).map fun k => 2 ^ (k + 1))
  features : G.features = codeFinest.map fun q => (q.1, [0, 0, 0] ++ q.2)
  fixed : G.fixed = if last then some ("live/last", [48, 48, 56]) else none
  head : if last then G.ownHead = some KL.Broad.headOf else G.ownHead = none ∧ G.head = [KL.Broad.headForm]
omit S M in
theorem integral_ints [KL.Menu.Depth] [Llama.Dial] : Integral KL.Sized.family false := ⟨rfl, rfl, rfl, rfl, rfl⟩
omit S M in
theorem integral_wide [KL.Menu.Depth] : Integral KL.Broad.family true := ⟨rfl, rfl, rfl, rfl⟩
theorem integral_forms [KL.Menu.Depth] {F : Menu.Family.V} {G byte} (x : Site.V) (g : Integral G x.last.isSome)
    (U : Dict.Valid ((KL.Menu.byte, Readable.bare [byte]) :: onChannels B)) (s : Readable.Sized (byte :: channels)) (last : ∀ y, H y → Lasts x y)
    (e : F.forms = Site.forms.V x ∧ F.headForm = Site.headForm.V x)
    (owner : ∀ y, H y → Eqs .everywhere y (Seats.dict B) (Menu.View.on.V F.owner) ((G.switch 0 "family").val y.W)) : Forms B F G H byte := by
  have lit {A C : Axes} {D : Dict} (s : C ⊆ A) (u : Readable.bare C ⊆ D.axes) : (Zone.of True A).Lights D (Bounds' C) :=
    fun _ v m ⟨w, a, b⟩ i _ h => h (u (b.1 ▸ mem_bare a)) m ⟨w, s a, b⟩
  have some (t : Grid.V) {k n} : t.card ∈ (t.run k n).axes := .head _
  refine ⟨owner, fun t C => ?_, fun t C => ?_⟩ <;> have w := C.width <;> simp at w <;> fields [e, C.field]
  · unfold Site.forms.V; runs
    refine .made (makes_features x codeFinest [()] (fun _ => t.run 3 11) ⟨nofun, rfl⟩) fun y ⟨m, h⟩ => .pure ⟨⟨rfl,
      List.ne_nil_of_mem (mem_add.2 (.inl (mem_mul.2 (.inr (mem_sub.2 (.inl (some t))))))), List.ne_nil_of_mem m⟩, fun i z k s => ⟨Zoned.eqs ?_, ?_⟩⟩
    · have := Zoned.centre (Z := .of True channels) (y := z) (D := onChannels B) (b := 14)
      agree_on [KL.Menu.Form.on, g.x, weigh, spell, Finset.sum_range_succ, List.range_succ]
    refine (h _ z ((Ints.three, [Model.three]) :: onChannels B) Ints.three (fun _ q e => weigh ((KL.Menu.stream B i).bits z.W e) 3 q.2 + q.1) (lit (fun _ => id) fun _ m => .tail _ (List.mem_append_left (Seats.dict B).axes m))
      (.tail _ (.head _)) (.head _) (last z k) fun _ _ q m => ?_).congr fun η e m _ => ?_
    · exact ((((s.mono (List.subset_cons_self ..)).weighed (by omega) (by revert q; decide)).add .intCast).congr fun _ _ _ _ => by rw [Cell.val_form]).1
    · have : e Ints.three ≤ 2 := m.ok _
      unfold KL.Menu.featuresOn; rw [g.fixed, g.features]
      cases x.last.isSome <;> simp only [KL.Menu.formsOn, KL.Menu.Form.on, lastEx, Ints.weight, each, List.map, Ex.val_upTo, Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_tie,
        Ex.val_num, val_var, val_num, Cell.val_form, Bool.false_eq_true, if_true, if_false] <;> generalize e Ints.three = j at * <;> interval_cases j <;>
        simp [Finset.sum_range_succ, codeFinest, KL.Menu.pick, weigh, Code.feature, Spec.bit] <;> ring
  · unfold Site.headForm.V; runs
    refine .made (showsOn_mapOf (A := []) (B := [byte]) ⟨s.1.sub (by simp), fun v m => s.2 v (by simp_all)⟩) fun u ⟨o, _⟩ => .pure ⟨⟨rfl,
      List.ne_nil_of_mem (mem_mul.2 (.inl (by rw [show (u : Tensor.V).axes = _ from o.1.1.1.1]; exact .head _)))⟩, fun z k s => Zoned.eqs ?_⟩
    let D : Dict := (KL.Menu.byte, Readable.bare [byte]) :: onChannels B
    have := s.mono (List.subset_cons_self (KL.Menu.byte, Readable.bare [byte]) _)
    have : Zoned (.of True (byte :: channels)) z D u fun e => if e KL.Menu.byte = 0 then 1 else 0 :=
      .shows o (lit (by simp) (List.subset_append_left ..)) fun η e m _ => by simp [m.get (.head _), show Readable.bare [] = [] from rfl, index]
    have h := g.head; unfold KL.Menu.headOn
    cases c : x.last with
    | none =>
      simp [c] at h; simp only [h, Option.elim]; lit_at η e m i; have : e KL.Menu.byte ≤ 2 := m.ok _
      simp only [KL.Menu.formsOn, Ex.val_upTo, Ex.val_mul, Ex.val_tie, val_var, val_num]; generalize e KL.Menu.byte = j at *
      interval_cases j <;> simp [Finset.sum_range_succ, KL.Menu.pick, KL.Menu.Form.on, KL.Broad.headForm, weigh, spell, List.range_succ] <;> ring
    | some a =>
      have := (last z k a c).2 (.of True (byte :: channels)) D (lit (by simp) fun _ m => List.mem_append_right _ (List.mem_append_left _ m)) (.tail _ (.head _))
      simp [c] at h; simp only [h, Option.elim]
      agree_on [KL.Broad.headOf, show @KL.Broad.last KL.Broad.rooms = lastEx from rfl, KL.Menu.Form.on, KL.Broad.headForm, weigh, spell, List.range_succ, Finset.sum_range_succ]
end Readable.Direct
