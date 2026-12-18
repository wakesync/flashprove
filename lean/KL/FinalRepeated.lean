-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRepeated.lean: a list that names kits several times, repeats on one safeguard's master, has secrets and stand-ins if the plain list has. -/
import KL.FinalKits
namespace KL.Final.Beside
variable (J : Beside) {last : ℕ} (kit : Fin (last + 1) → Fin (J.last + 1)) (first : Fin (J.last + 1) → Fin (last + 1)) (names : ∀ i, kit (first i) = i)
/-- Entry e is kit "kit e", on that kit's masters. -/
def repeated : Beside := ⟨last, J.guards, J.site ∘ kit, J.guardOf ∘ kit, first ∘ J.keeper, fun j => (congrArg J.guardOf (names _)).trans (J.keeps j), fun e => by
  simp only [Function.comp, names]; exact ⟨(J.alike _).1.trans (J.alike _).1.symm, (J.alike _).2⟩⟩
theorem repeated_stands (tables : J.Tables) (x : J.Secrets) : (Tied tables x → Tied (J := J.repeated kit first names) (fun e => tables (kit e)) fun e => x (kit e)) ∧
    (Quiet x → Quiet (J := J.repeated kit first names) fun e => x (kit e)) :=
  ⟨fun k e => ⟨(k _).1.trans (k _).1.symm, fun s => ((k (kit e)).2 s).trans (congrArg (fun j => ((tables j).1.1.load s (x j)).2.1) (names _).symm)⟩, fun k _ => k _⟩
end KL.Final.Beside
