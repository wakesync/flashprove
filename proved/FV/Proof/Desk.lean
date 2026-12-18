-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- desk.rs against KL/Desk.lean. -/
import FV.Gen.Funs
import FV.Given
import FV.Proof.OwnMet
import FV.Proof.Par
import FV.Proof.Seals
open Aeneas Aeneas.Std Result Tie fv
open FV.ByteIo (bytes)
namespace FV.Desk
def Opens (slots masks : ℕ) (found : List UInt8 × KL.File.Tests ℕ) (x : KL.Klv.Veiled) : Prop :=
  KL.File.shownBits (KL.Hash.blake true) slots masks found x.opening = some (x.slot, x.bits)
/-- The receipt passes, and the opening gives the client's bits at the receipt's slot. -/
def Met (slots masks : ℕ) (found : List UInt8 × KL.File.Tests ℕ) (c : files.Client) : Prop :=
  KL.File.receipt (KL.Hash.blake true) slots masks found c.request.prompt c.request.reply (file c.receipt) = some () ∧ Opens slots masks found c.asked.veiled

variable (slots masks : Usize) (root : Std.Array U8 32#usize) {code opener : Slice U8} {kept : Slice value.Val} {q : KL.File.Tests ℕ}
  (holds : Own.Holds code kept q) (reads : Own.Reads opener kept q)
include reads

theorem opens_spec (slot bits : Usize) (f : alloc.vec.Vec U8) :
    desk.opens slots masks root opener kept slot bits f.deref ⦃ _ => Opens slots.val masks.val (bytes root.val, q) ⟨slot.val, bits.val, file f⟩ ⦄ok := by
  unfold desk.opens
  ob Seals.opening_spec _ _ _ q _ => ⟨_, sealed⟩ opened
  ob o_assert _ => _ rfl
  ob reads _ _ => _ gives
  refine ospec_mono (o_assert _) fun _ same => ?_
  have := opened _ gives
  rwa [o_deref, same] at this

theorem veiled_spec (all : Slice files.Veiled) :
    desk.veiled slots masks root opener kept all ⦃ _ => ∀ x ∈ all.val, Opens slots.val masks.val (bytes root.val, q) x.asked ⦄ok := by
  refine ospec_bind (Par.map_all _ fun i => ?_) fun _ h => (ospec_ok _).2 h
  closure; ob o_sidx _ _ => x hx; ob opens_spec _ _ _ reads _ _ _ => _ passes; oend
  rw [hx]; rintro _ ⟨⟩; exact passes

include holds

theorem client_spec (c : files.Client) : desk.client slots masks root code opener kept c ⦃ _ => Met slots.val masks.val (bytes root.val, q) c ⦄ok := by
  unfold desk.client
  ob Seals.receipt_spec _ _ _ q _ _ _ => ⟨slot, sealed⟩ ⟨named, first⟩
  ob holds _ _ _ _ => _ passes
  refine ospec_mono (opens_spec _ _ _ reads _ _ _) fun _ two => ?_
  have one := first passes
  simp only [o_deref] at one named
  rw [← TreeKit.L_arr] at named
  exact ⟨one, Eq.subst (congrArg (KL.Klv.Veiled.mk · _ _) named) two⟩

theorem clients_spec (all : Slice files.Client) :
    desk.clients slots masks root code opener kept all ⦃ _ => ∀ c ∈ all.val, Met slots.val masks.val (bytes root.val, q) c ⦄ok := by
  refine ospec_bind (Par.map_all _ fun i => ?_) fun _ h => (ospec_ok _).2 h
  closure; ob o_sidx _ _ => x hx; ob client_spec _ _ _ holds reads x => _ passes; oend
  rw [hx]; rintro _ ⟨⟩; exact passes
end FV.Desk
