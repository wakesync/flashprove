-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The hybrid family reads no own array. -/
import Direct.ClassBare
namespace Readable.Roll
open KL KL.Spec KL.Ends Super.Hybrid
set_option linter.unusedSectionVars false
variable {T : Ends.Terms} [Shape] [Bytes] [Reach] [Fold] {B : Batch} {i j : ℕ} {f : Bool} {s : Source} {a : Spec.Ex}
local notation "Bare" => Near T []
local notation "Bares" => Nears T []
theorem tabs_scan (g : Near T [] s.step) : All (BareTab T) (MambaRules.tabs B i s) := by bare
theorem tabs_mixer (g : Near T [] s.step) : All (BareTab T) (MambaRules.ownTabs B i j f s) := by bare
theorem bares_scan : All Bares (MambaRules.hashed B i) := by bare
theorem bares_norm (h : Near T [] a) : All Bares (MambaRules.norm B i j f a) := by bare
theorem tabs_attention (g : Near T [] s.step) : All (BareTab T) (AttentionRules.tabs B i s) := by bare
theorem bares_attention : Bares (AttentionRules.others B i) := by bare
theorem tabs_experts (g : Near T [] s.step) : All (BareTab T) (ExpertRules.tabs B i s) := by bare
theorem bares_experts (h : Near T [] a) : All Bares (ExpertRules.others B i s a) := by bare
theorem bares_ending {S : Site} {C k} (h : Near T [] a) (g : Near T [] s.step) (z : Near T [] S.grain) : Bares (ending B i S C k s a) := by bare
theorem tabs_farScan [Reach.Deal] : All (BareTab T) (Reach.MambaRules.tabs i) := by bare
theorem tabs_farMixer [Reach.Deal] : All (BareTab T) (Reach.MambaRules.ownTabs i j f) := by bare
theorem bares_farScan [Reach.Deal] (g : Near T [] s.step) : All Bares (Reach.MambaRules.hashed i s) := by bare
theorem bares_farMixer [Reach.Deal] (h : Near T [] a) : All Bares (Reach.MambaRules.ownOthers i j f a) := by bare
theorem tabs_farAttention [Reach.Deal] (g : Near T [] s.step) : All (BareTab T) (Far.AttentionRules.tabs i s) := by bare
theorem bares_farAttention [Reach.Deal] : Bares (Far.AttentionRules.others i) := by bare
theorem bare_stream : ∀ {i}, Bare (after B i).step | 0 => by bare | _ + 1 => by bare
theorem bare_middle : Bare (middle B i).step := by have := bare_stream (T := T) (B := B) (i := i); bare
theorem parts_super : ∀ {i}, All (BarePart T) (parts B i)
  | 0 => by bare
  | _ + 1 => by bare bare_stream bare_middle bares_ending tabs_scan tabs_mixer bares_scan bares_norm tabs_attention bares_attention tabs_experts bares_experts
theorem parts_far [Reach.Deal] : ∀ {i}, All (BarePart T) (Far.parts i)
  | 0 => parts_super (i := 0)
  | _ + 1 => by
    bare bare_stream bare_middle bares_ending tabs_farScan tabs_farMixer bares_farScan bares_farMixer tabs_farAttention bares_farAttention tabs_experts bares_experts
end Readable.Roll
