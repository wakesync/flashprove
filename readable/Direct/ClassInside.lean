-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of a class read own arrays inside their shapes: its families read none. -/
import Direct.ClassInsideInts
import Direct.ClassInsideSuper
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Menu Super.Hybrid
attribute [local instance] Depth.reach
variable {T : Ends.Terms} [Depth] {B : Batch} {i : ℕ}
local notation "Bare" => Near T []
local notation "Bares" => Nears T []
structure Unowned (T : Ends.Terms) (F : Family) : Prop where
  (rules : ∀ B i, Nears T [] (F.rules B i)) (promised : ∀ B i, Nears T [] (F.promised B i))
  (now : ∀ B i, Near T [] (F.nowEx B i)) (later : ∀ B i, Near T [] (F.laterEx B i)) (head : ∀ h ∈ F.ownHead, ∀ B, Near T [] (h B))
theorem Unowned.parts {F K m x} (h : Unowned T F) : Unowned T (F.inParts K m x) :=
  ⟨fun _ _ => bares_parts (h.1 ..), fun _ _ => .all (.cons (bares_parts (h.2 ..)) (.cons (bares_halves (h.1 ..)) .nil)), fun _ _ => bare_ex (h.3 ..),
    fun _ _ => bare_ex (h.4 ..), fun _ m B => let ⟨y, k, e⟩ := Option.mem_map.1 m; e ▸ bare_ex (h.5 y k B)⟩
theorem unowned_ints [Llama.Dial] : Unowned T Sized.family := ⟨fun _ _ => (bares_kinds kinds_ints).1,
  fun _ _ => .all (.cons (by bare) (bares_kinds kinds_ints).2), fun _ _ => by bare, fun _ _ => by bare, nofun⟩
theorem unowned_wide : Unowned T Broad.family := ⟨fun _ _ => (bares_kinds kinds_wide).1,
  fun _ _ => .all (.cons (by bare) (bares_kinds kinds_wide).2), fun _ _ => by bare, fun _ _ => by bare, by rintro _ ⟨⟩ _; bare⟩
theorem unowned_far [Reach.Deal] {c} : Unowned T (Reach.Int.family c) := ⟨fun _ _ => (bares_kinds kinds_far).1,
  fun _ _ => .all (.cons (by bare) (bares_kinds kinds_far).2), fun _ _ => .num, (@unowned_ints _ _ (Reach.Int.dial c)).4, nofun⟩
theorem bare_now : Bare (family.nowEx B i) := by cases i <;> bare
theorem unowned_super : Unowned T family :=
  have h B i := bares_parted (T := T) (K := under i) (fun _ => by bare) (fun _ => by bare) (l := roomy B i) (@parts_super ..)
  ⟨fun _ _ => (h ..).1, fun _ _ => (h ..).2, fun _ _ => bare_now, fun _ _ => .num, nofun⟩
theorem unowned_distant [Reach.Deal] : Unowned T Far.family :=
  have h i := bares_parted (T := T) (K := Far.upon i) (fun _ => by unfold Far.upon; split <;> bare) (fun _ => by unfold Far.upon; split <;> bare) (l := Far.roomy i) (@parts_far ..)
  ⟨fun _ _ => (h _).1, fun _ _ => (h _).2, fun _ _ => bare_now (B := Reach.room), fun _ _ => .num, nofun⟩
theorem unowned_unserved : Unowned T Reach.unserved := ⟨fun _ _ => .mk' .nil .nil .nil, fun _ _ => by
  show Bares (ite ..); bare, fun _ _ => .num, fun _ _ => .num, nofun⟩
variable {D : Llama.Dial}
theorem unowned_nearby : All (Unowned T) (nearby D) := ⟨fun F m => by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl | rfl⟩ := mem_nearby.1 m
  exacts [unowned_ints.parts, unowned_super.parts.parts, unowned_wide.parts, unowned_ints, unowned_super]⟩
theorem unowned_dealt {N} : All (Unowned T) (dealt D N) := by
  obtain ⟨_ | c⟩ := D; exact .nil
  exact All.mono (fun _ => @Reach.families_sub _ c N _) (.cons unowned_far.parts (.cons unowned_distant.parts.parts (.cons unowned_unserved .nil)))

/-! ## The families side by side -/
section
variable {fs : List Family} (h : All (Unowned T) fs)
theorem bare_both : All Bare (both fs) := by bare
theorem bares_stream : Bares (streamRules fs B i) := by bare
theorem bares_deeper : Bares (deeper fs B) := by bare
include h
theorem bare_head : All Bare (headRules fs B) := by
  have : All (fun F => Bare (F.switch 0 "family" * headOn B F)) fs := ⟨fun F m => .mul (by bare) (by
    have := (h.1 F m).5; unfold headOn; cases e : F.ownHead; exacts [by bare, .mul .tie (this _ e B)])⟩
  bare
theorem bares_layers : All Bares ((List.range (Menu.layers + 1)).map fun i => .all (streamRules fs B i :: fs.map (·.rules B i))) :=
  .map fun _ => .all (.cons bares_stream (.over ⟨fun F m => (h.1 F m).1 ..⟩))
theorem bare_capped : Bare ((body fs).cappedEx B i) :=
  .total (.over ⟨fun F m => .add ((h.1 F m).3 ..) (both_cases (fun _ => .num) fun _ => (h.1 F m).4 ..)⟩)
theorem bares_honest : Bares ((honest fs).promised B) := .all (.cons bares_deeper (.flat (.any fun _ => .over ⟨fun F m => (h.1 F m).2 ..⟩)))
end
theorem bare_laced : (∀ B, Bares ((laced D).rules B) ∧ Bares ((lineHonest D).promised B) ∧ ∀ i, Bare ((laced D).cappedEx B i)) ∧
    (laced D).outName.kind ≠ .own ∧ ∀ i, ((laced D).probedName i).kind ≠ .own := by
  cases far : Depth.far
  · have h := unowned_nearby (T := T) (D := D)
    rw [(laced_near (B := oneSlot) far).1, honest_near far, families_near far]
    exact ⟨fun _ => ⟨.all (.cons (.mk' ((bare_head h).append bare_both) .nil .nil) (bares_layers h)), bares_honest h, fun _ => bare_capped h⟩,
      Kind.noConfusion, fun _ => Kind.noConfusion⟩
  have h N := unowned_dealt (T := T) (D := D) (N := N)
  rw [laced_far far, show (lineHonest D).promised = (Reach.spreadHonest fun N => honest (dealt D N)).promised from if_pos far]
  refine ⟨fun B => ⟨.all (.cons (bares_as ⟨rfl, rfl⟩ (.all (.cons (.mk' ((bare_head (h _)).append bare_both.filter) .nil .nil) (bares_layers (h _))))) (.cons ?_ .nil)),
    bares_as ⟨rfl, rfl⟩ (bares_honest (h _)), fun i => ?_⟩, Kind.noConfusion, fun _ => Kind.noConfusion⟩
  · bare
  · have := bare_to (s := Reach.aside) (bare_as (x := embedded) (y := Reach.dealtName) ⟨rfl, rfl⟩ (bare_capped (B := Reach.room) (i := i) (h (Reach.dealOf B))))
    refine .sums (.mul ?_ this); bare

/-- **A class's rules and promises** read own arrays inside their shapes. -/
theorem class_inside {own q} : let M := (lined D oneSlot).at B q; 0 < B.cards ∧ 0 < B.slots ∧ 0 < B.spans → M.heats = 0 → Cut M own →
    ownInside M.toTerms own (M.branch.rules ++ (linedHonest D).promised B) := fun ok cold cut => by
  obtain ⟨k, out, probed⟩ := bare_laced (T := ((lined D oneSlot).at B q).toTerms) (D := D)
  refine (Nears.append (near_rules out probed (fun _ => (bare_lean ((k B).2.2 _)).wider) (fun _ => .num) (.wider ?_) cold cut rfl ok)
    (bares_promised (k B).2.1).wider).1
  exact both_cases (fun _ => bares_cut (k B).1) fun _ => (k B).1
end Readable.Roll
