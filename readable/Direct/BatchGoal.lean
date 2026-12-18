-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a batch shows: one filling of a branch's tables serves all who accept. -/
import KL.SpecTotal
import KL.SpecKit
import Direct.World
noncomputable section
namespace Readable.Direct
open KL KL.Spec KL.Ends

abbrev Arrays := String → List ℕ → F
theorem prime_cast : Spec.prime = (Readable.prime : ℕ) := by decide +kernel
/-- The world with a reader's own arrays. -/
def owning (W : Spec.World) (own : Arrays) : Spec.World := fun n l => if n.kind = .own then (own n.key l).valMinAbs else W n l
theorem owns_owning {Z W} {own : String → List ℕ → ℤ} : Owns Z (owning W fun k l => own k l) own := fun k _ l => by
  rw [prime_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [owning]
theorem cast_owning {W own k l} : (owning W own ⟨.own, 0, k⟩ l : F) = own k l := by simp [owning]
/-- The rules hold beside each of these arrays. -/
def ServesBranch (b : Branch) (w g : Tensors) (S : Arrays → Prop) : Prop :=
  ∃ W : Spec.World, W.weights = w ∧ W.guard = g ∧ ∀ own, S own → Based b.data (owning W own) ∧ b.rules.Hold (owning W own)
/-- And Q holds. -/
def ServesIf (Q : Spec.World → Prop) (b : Branch) (w g : Tensors) (S : Arrays → Prop) : Prop := ∃ W : Spec.World, W.weights = w ∧ W.guard = g ∧
  ∀ own, S own → (Based b.data (owning W own) ∧ b.rules.Hold (owning W own)) ∧ Q (owning W own)
variable {b : Branch} {Z : Ends.Terms} {slots verdicts slot verdict : ℕ} {w g : Tensors} {S S' : Arrays → Prop} {prompt reply : List ℕ}
theorem ServesBranch.mono (h : ServesBranch b w g S) (s : ∀ own, S' own → S own) : ServesBranch b w g S' := h.imp fun _ x => ⟨x.1, x.2.1, fun o m => x.2.2 o (s o m)⟩
theorem ServesIf.mono {Q} (h : ServesIf Q b w g S) (s : ∀ own, S' own → S own) : ServesIf Q b w g S' := h.imp fun _ x => ⟨x.1, x.2.1, fun o m => x.2.2 o (s o m)⟩
theorem ServesIf.branch {Q} (h : ServesIf Q b w g S) : ServesBranch b w g S := h.imp fun _ x => ⟨x.1, x.2.1, (x.2.2 · · |>.1)⟩
theorem servesIf_true : ServesIf (fun _ => True) b w g S ↔ ServesBranch b w g S := by simp only [ServesIf, ServesBranch, and_true]
variable (f : b.Forced Z slots verdicts) (h : ServesBranch b w g S) (format : b.Format w) (lt : slot < slots) (valid : (request prompt reply).Valid Z)
  (client : S fun k l => (request prompt reply).own Z slot k l)
include f h format lt valid client
theorem ServesBranch.claim : b.claim w prompt reply := by
  obtain ⟨W, rfl, -, all⟩ := h
  exact f.claim (owning W _) slot prompt reply lt valid owns_owning (all _ client).1 format (all _ client).2
theorem ServesBranch.right (few : verdict < verdicts) (reader : S fun k l => unveilOwn slot verdict k l) : b.IsRight w g prompt reply verdict := by
  obtain ⟨W, rfl, rfl, all⟩ := h
  exact f.right (owning W _) (owning W _) slot prompt reply verdict lt few valid owns_owning owns_owning
    (fun n k => by funext l; simp [owning, k]) (all _ client).1 (all _ reader).1 format (all _ client).2 (all _ reader).2
end Readable.Direct
