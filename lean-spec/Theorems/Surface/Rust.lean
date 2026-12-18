-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.RustBox
import Statements.Surface.Code.TwinsBoxes
import Proofs.Bridge.Rust

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The Rust verifier accepts only what the explicit verifiers accept.** Take the Rust verifier for the name $\nu$ of a published protocol ("Rust verifier" of STATEMENTS.html, `RustVerifier`), and let $\mathsf R(x)=1$ if a call on inputs $x$ ends with a yes. For each number $i$ of a length variant there is a map $\mathsf{rd}$ that reads key strings (`keyString`) for the explicit verifier of $\nu$ ("The explicit verifiers (Lean)" of STATEMENTS.html) at $i$, such that the rest holds for each byte string $K$ as keys. Let $(\mathsf{ik},\mathsf{ck},\mathsf{ck}')=\mathsf{rd}(K)$.
Take a batch call on $b$, a byte string or $\bot$, commitments $C, C'$, a proof-string tuple $\Psi$ (`HolographicIOP.checkBatch`), a list $\vec r$ of requests to prove with slot proofs, and a list $\vec q$ of requests by slot (`SlotRequest`). Let $\mathcal V_\nu$ be the explicit verifier of $\nu$, $\Psi'$ be $\Psi$ with the commit keys $\mathsf{ck}$ for the weights and $\mathsf{ck}'$ for the safeguard, and $1^m$ the list of $m\in\mathbb N$ ones. For some $b'$ that is $b$ or, if $b=\bot$, the empty string,
$$\begin{aligned} &\mathsf R(i,K,b,C,C',\Psi,\vec r,\vec q)=1\implies|\vec r|+|\vec q|>0 \\ &\qquad{}\wedge\ \mathcal V_\nu(i,b',\mathsf{ik},C,C',\Psi',\vec r,\vec q)=(1^{|\vec r|},1^{|\vec q|}). \end{aligned}$$
After a yes of a commit call at $i$ and $K$, the commit string passes for the commitment with BLAKE2b (`blake2bHash`) and $\mathsf{ck}$, or $\mathsf{ck}'$ for a safeguard (`HolographicIOP.acceptsCommitString`). The theorem is empty unless bytecode is made, which only a program run shows. -/
theorem rustVerifierAcceptsNoMore
    (files : AuxiliaryFiles) (n : ProtocolName) :
    let R := rustVerifier files n
    let P := (publishedProtocols files n).iop
    ∀ i, ∃ read, ReadsKeyStrings (explicitVerifier files n) i read ∧
      ∀ keys, let (key, weightsKey, safeguardKey) := read keys
      (∀ layout C C' shared requests bySlot,
        R.batch i keys layout C C' shared requests bySlot →
        (bySlot = [] → requests ≠ []) ∧
        ∃ bytes ∈ [layout, some (layout.getD [])],
          explicitVerifier files n i bytes key C C'
              { shared with
                weights.key := weightsKey, safeguard.key := safeguardKey }
              requests bySlot =
            (.replicate requests.length true,
              .replicate bySlot.length true)) ∧
      ∀ C string,
        (R.commit i keys .weights C string →
          (P.acceptsCommitString P.weights C
            (weightsKey, string)).evaluate blake2bHash = true) ∧
        (R.commit i keys .safeguard C string →
          (P.acceptsCommitString P.safeguard C
            (safeguardKey, string)).evaluate blake2bHash = true) := by
  with_reducible_and_instances exact @_root_.Bridge.rustVerifierAcceptsNoMore files n

/-! **The Rust verifier accepts only what the same-weights verifiers accept.** Take the Rust verifier for the name $\nu$ of a published protocol ("Rust verifier" of STATEMENTS.html, `RustVerifier`), and let $\mathsf R(x)=1$ if a same-weights call on inputs $x$ ends with a yes. Let $\mathsf W_\nu$ be the same-weights verifier of $\nu$ ("The same-weights verifiers (Lean)" of STATEMENTS.html). Let $C,C_0$ range over commitments, $r$ over requests to prove (`ProofRequest`), $\Psi$ over proof-string tuples (`HolographicIOP.checkBatch`) and $\sigma$ over slot proofs (`HolographicIOP.checkSlot`). There is a map $\mathsf{rd}$ from byte strings to index keys (`IndexKey`) with both of the following.

Let $\mathsf{ck}$ be the commit key for the weights in $\Psi$, $\emptyset$ the empty index key and $\mathsf{ks}$ the key string (`keyString`). If $\mathsf W_\nu(C, C_0, r, \Psi, \sigma) = 1$, then $\mathsf{rd}(\mathsf{ks}(\emptyset, \mathsf{ck}, \emptyset)) = \mathsf{ck}$.
Let $K$ be a byte string, $r'$ be $r$ with safeguard bits $0$, and $\Psi'$ be $\Psi$ with the commit key $\mathsf{rd}(K)$ for the weights. Then
$$\mathsf R(K,C,C_0,r,\Psi,\sigma)=1\implies\mathsf W_\nu(C,C_0,r',\Psi',\sigma)=1.$$
The theorem is empty unless bytecode is made, which only a program run shows. -/
theorem rustVerifierComparesNoMore
    (files : AuxiliaryFiles) (n : ProtocolName) :
    let V := sameWeightsVerifier files n
    ∃ read : Bytes → IndexKey,
      (∀ C C₀ r shared part, V C C₀ r shared part →
        read (keyString {} shared.weights.key {}) = shared.weights.key) ∧
      ∀ keys C C₀ r shared part,
        (rustVerifier files n).sameWeights keys C C₀ r shared part →
        V C C₀ { r with bits := 0 }
          { shared with weights.key := read keys } part := by
  with_reducible_and_instances exact @_root_.Bridge.rustVerifierComparesNoMore files n

end Statements.Surface
