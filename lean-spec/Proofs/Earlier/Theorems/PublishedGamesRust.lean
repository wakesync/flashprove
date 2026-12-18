-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.RustBox
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesRust
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **The Rust verifier accepts only what the explicit verifiers accept.** Take the Rust verifier ("Rust verifier" of STATEMENTS.html, `RustVerifier`) with any string as keys. Let $\mathsf R(x)=1$ if a call on $x$ ends with a yes. Logging is off. For each name $\nu$ and length variant $i$ there are an index key $\mathsf{ik}$ and commit keys $\mathsf{ck},\mathsf{ck}'$, not tied to this string, such that the next two rows hold.
For batch calls with requests $\vec r$ and requests by slot $\vec q$ (`SlotRequest`), the explicit verifier $\mathcal V$ for these ("The explicit verifiers with requests by slot (Lean)" of STATEMENTS.html) and $\Psi'$, $\Psi$ with these commit keys,
$$\mathsf R(\nu,i,b,C,\Psi,\vec r,\vec q)=1\implies{|\vec r|+|\vec q|>0\ \wedge\atop\mathcal V_\nu(i,b',\mathsf{ik},C,\Psi',\vec r,\vec q)=(1^{|\vec r|},1^{|\vec q|})}$$
for some $b'$ that is $b$ or, if $b=\bot$, the empty string.
After a yes of a commit call, the commit string passes for the commitment with BLAKE2b and $\mathsf{ck}$, or $\mathsf{ck}'$ for a safeguard (`Encoding.passes`).
For each name $\nu$ of a same-weights verifier $\mathsf W$ ("The same-weights verifiers (Lean)" of STATEMENTS.html) some commit key gives, with it in $\Psi'$ for the weights and safeguard bits $0$ in $r'$,
$$\mathsf R(\nu,C,C_0,r,\Psi,o)=1\implies\mathsf W_\nu(C,C_0,r',\Psi',o)=1.$$ -/
theorem rustVerifierAcceptsNoMore
    (files : AuxiliaryFiles) (keys : Bytes) :
    let R := rustVerifier files
    (∀ n i, ∃ key weightsKey safeguardKey,
      let P := (publishedProtocols files).protocol n |>.iop
      (∀ layout C strings requests bySlot,
        R.batch n i keys layout C strings requests bySlot →
        (bySlot = [] → requests ≠ []) ∧
        ∃ bytes ∈ [layout, some (layout.getD [])],
          explicitSlotVerifier files n (logging := false) i bytes key C
              { strings with
                weights.key := weightsKey, safeguard.key := safeguardKey }
              requests bySlot =
            (.replicate requests.length true,
              .replicate bySlot.length true)) ∧
      ∀ C string,
        (R.commit n i keys (ofSafeguard := false) C string →
          (P.weights.passes (ofSafeguard := false) P.drawString C
            (weightsKey, string)).evaluate blake2bHash = true) ∧
        (R.commit n i keys (ofSafeguard := true) C string →
          (P.safeguard.passes (ofSafeguard := true) P.drawString C
            (safeguardKey, string)).evaluate blake2bHash = true)) ∧
    ∀ n, ∃ key, ∀ C M r strings opening,
      R.sameWeights n keys C M r strings opening →
      sameWeightsVerifier files n (logging := false) C M
        { r with bits := 0 }
        { strings with weights.key := key } opening := by
  with_reducible_and_instances exact @Bridged.rustVerifierAcceptsNoMore _ files keys

end Statements
