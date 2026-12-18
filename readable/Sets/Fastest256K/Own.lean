-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Own
import Sets.Fastest256K.Keys
open KL KL.Klv KL.Bridge Readable Readable.Roll Consts Fastest
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
abbrev honest (P : Every.Plan) : Ends.Honesty := ⟨Every.honest Z P, Z.logit, Ten.blank Z⟩
theorem kept {k} (m : k ∈ keys) (U : Papers) (E) (e : U.terms = terms k.1 ∧ U.slots = k.2.1 ∧ U.verdicts = 256) {own} :
    let L := spread chunked k.2.2.1 k.2.2.2 E; let M := Ends.Model.ofEvery Z k.2.2.1 k.2.2.2; let J := flatJob U L M (honest k.2.2.1)
    Cut (M.at (unshared U L) U.terms.toManner) own → (∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside U.terms own (J.b.rules ++ J.H.promised) := fun cut => by
  obtain ⟨a, b, -⟩ := (meets m U E e).1.1.2.2.2; have z := b _ (.head _); have o : Ends.Model.ok _ := z.2.2
  exact ⟨fun _ => (List.append_nil _).symm ▸ Direct.coherent_every (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 a).1).1 (.of_ok o),
    z.1 ▸ every_inside ⟨o.1.1, o.1.2.2.1, o.1.2.2.2.1⟩ (congrArg (·.heats) e.1) cut⟩
end Fastest256K
