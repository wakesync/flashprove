-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Programs
import Statements.Surface.Code.TwinsBoxes
import Proofs.Bridge.Programs

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **On cache files, the Lean verifier program decides batches as the explicit verifiers, and accepts no more commit strings.** Take the name $\nu$ of a published protocol (`ProtocolName`) and the number $i$ of a length variant. There is a map $\mathsf{rd}$ that reads key strings (`keyString`) for the explicit verifier of $\nu$ ("The explicit verifiers (Lean)" of STATEMENTS.html) at $i$, such that the following holds for the program at each build ("Lean verifier program on cache files" of STATEMENTS.html, `VerifierProgram`). Each request to prove with a slot proof is $\mathsf{req}(\ell)$ for some input line $\ell$, with the program's map $\mathsf{req}$. Take keys $K$, a key cache $F_0$ for $i$ and $K$, any option for logging, and a printed class definition $d$. Let $(\mathsf{ik}, \mathsf{ck}, \mathsf{ck}') = \mathsf{rd}(K)$. Let $\mathsf{dg}$ be the file digest (`fileDigest`) and $u$ the program's class text for $i$, whose beginning is in `labelsContainVerifierDigests`: $d$ _fits_ if $d = \bot$ or $\mathsf{dg}(d) = \mathsf{dg}(u)$. Let $h$ be the concrete hash (`concreteHash`): byte strings $F', F$ _collide_ if $F' \ne F$ and $h(F') = h(F)$.
Take bytes $b$ for a batch layout or $\bot$, commitments $C, C'$, a proof-string tuple $\Psi$ (`HolographicIOP.checkBatch`), input lines $\ell_1, \dots, \ell_m$ with $m \in \mathbb N$, and a list $\vec q$ of requests by slot (`SlotRequest`). Let $\Psi'$ be $\Psi$ with the commit keys $\mathsf{ck}$ for the weights and $\mathsf{ck}'$ for the safeguard, and $\mathcal V(\vec r, \vec q)$ the explicit verifier of $\nu$ on $i, b, \mathsf{ik}, C, C', \Psi'$, a list $\vec r$ of requests and $\vec q$. For $1 \le j \le m$ let $v_j = 1$ if $\mathsf{req}(\ell_j) \ne \bot$ and $\mathcal V$ accepts it as its only request, and $v_j = 0$ otherwise. Let $\vec v'$ be the decisions of $\mathcal V((), \vec q)$ on $\vec q$, with the empty list $()$. If the call reads a commitment cache, let $F$ be one for $F_0$, any commitments $C_0, C'_0$ and $\Psi$. Otherwise let $F = F_0$ and $(C_0, C'_0) = (C, C')$. Let $F'$ not collide with $F$. The batch call on $d, h(F), F', b, C, C', \Psi, (\ell_j)_j, \vec q$ returns $((v_j)_j, \vec v')$ if $F' = F$, $d$ fits and $(C_0, C'_0) = (C, C')$, and $0$ for each line and each request by slot otherwise.
Take a list of commit caches for $F_0$, and a list of cache files of the same length in which no entry collides with the commit cache at its position. Let the commit call on $d$, the hashes $h$ of the commit caches, these files, a role, a commitment $C$ and a commit string accept. Then $d$ fits, and the commit string passes for $C$ with BLAKE2b (`HolographicIOP.acceptsCommitString`, `blake2bHash`) and $\mathsf{ck}$, or $\mathsf{ck}'$ for a safeguard. -/
theorem verifierProgramDecidesAsExplicit
    (files : AuxiliaryFiles) (n : ProtocolName) (i : ℕ) :
    ∃ read, ReadsKeyStrings (explicitVerifier files n) i read ∧
    ∀ build, let L := verifierProgram files n build
    (∀ x, ∃ line, L.requestIn line = some x) ∧
    ∀ keys keyCache, L.IsKeyCache i keys keyCache → ∀ logging printed,
      let (key, weightsKey, safeguardKey) := read keys
      let Fits := ∀ text ∈ printed,
        fileDigest text = fileDigest (L.classText i)
      let NoCollision x y := concreteHash x = concreteHash y → x = y
      (∀ layout C C' (shared : SharedProof) lines bySlot,
        let keyed := { shared with
          weights.key := weightsKey, safeguard.key := safeguardKey }
        let V := explicitVerifier files n i layout key C C' keyed
        let accepted (line : L.Line) : Bool :=
          ∃ x ∈ L.requestIn line, V [x] [] = ([true], [])
        let (_, opened) := V [] bySlot
        ∀ onCommitmentCache written C₀ C₀',
          (if onCommitmentCache
            then L.IsCommitmentCache keyCache C₀ C₀' shared written
            else written = keyCache ∧ (C₀, C₀') = (C, C')) →
        ∀ file, NoCollision file written →
          L.verify onCommitmentCache logging printed (concreteHash written)
              file layout C C' shared lines bySlot =
            if file = written ∧ Fits ∧ (C₀, C₀') = (C, C')
            then (lines.map accepted, opened)
            else (.replicate lines.length false,
              .replicate bySlot.length false)) ∧
      ∀ written, L.AreCommitCaches keyCache written →
      ∀ given, List.Forall₂ NoCollision given written →
      ∀ role C string,
        L.commit logging printed (written.map concreteHash) given role
          C string →
        let P := (publishedProtocols files n).iop
        let check := match role with
          | .weights => P.acceptsCommitString P.weights C (weightsKey, string)
          | .safeguard =>
            P.acceptsCommitString P.safeguard C (safeguardKey, string)
        Fits ∧ check.evaluate blake2bHash = true := by
  with_reducible_and_instances exact @_root_.Bridge.verifierProgramDecidesAsExplicit files n i

/-! **On cache files, the Lean verifier program decides as the same-weights verifiers.** Take the name $\nu$ of a published protocol (`ProtocolName`), the Lean verifier program at any build ("Lean verifier program on cache files" of STATEMENTS.html, `VerifierProgram`) and the same-weights verifier $\mathsf W_\nu$ ("The same-weights verifiers (Lean)" of STATEMENTS.html). Let $C, C_0$ range over commitments, $r$ over requests to prove (`ProofRequest`), $\Psi$ over proof-string tuples (`HolographicIOP.checkBatch`) and $\sigma$ over slot proofs (`HolographicIOP.checkSlot`). There is a map $\mathsf{rd}$ from byte strings to index keys (`IndexKey`) with both of the following.

Let $\mathsf{ck}$ be the commit key for the weights in $\Psi$, $\emptyset$ the empty index key and $\mathsf{ks}$ the key string (`keyString`). If $\mathsf W_\nu(C, C_0, r, \Psi, \sigma) = 1$, then $\mathsf{rd}(\mathsf{ks}(\emptyset, \mathsf{ck}, \emptyset)) = \mathsf{ck}$.
Take keys $K$ and a same-weights cache $F$ for $K$. Let $r'$ be $r$ with safeguard bits $0$, and $\Psi'$ be $\Psi$ with the commit key $\mathsf{rd}(K)$ for the weights and $\emptyset$ for the safeguard. With any option for logging, the same-weights call on $F, C, C_0, r, \Psi, \sigma$ returns $\mathsf W_\nu(C, C_0, r', \Psi', \sigma)$. -/
theorem verifierProgramComparesAsExplicit
    (files : AuxiliaryFiles) (n : ProtocolName) (build : ℕ) :
    let L := verifierProgram files n build
    let V := sameWeightsVerifier files n
    ∃ read : Bytes → IndexKey,
      (∀ C C₀ r shared part, V C C₀ r shared part →
        read (keyString {} shared.weights.key {}) = shared.weights.key) ∧
      ∀ keys file, L.IsSameWeightsCache keys file →
      ∀ logging C C₀ r shared part,
        L.sameWeights logging file C C₀ r shared part =
          V C C₀ { r with bits := 0 }
            { shared with weights.key := read keys, safeguard.key := {} }
            part := by
  with_reducible_and_instances exact @_root_.Bridge.verifierProgramComparesAsExplicit files n build

/-! **What the exit code of the Lean verifier program says.** Take the Lean verifier program for a published name at any build ("Lean verifier program on cache files" of STATEMENTS.html), with maps $\mathsf{req}$ and $\mathsf{line}$ (`VerifierProgram`). For a response $a$ of a prover, a client record $\rho$ (`KL.Entry.Own`) _asks for_ a request to prove $x$ (`ProofRequest`), with score $\mathsf{sc}(x)$, if $\mathsf{req}(\mathsf{line}(a, \rho))$ is $x$ with some slot proof.

A client record has a binary digit for each score number (`KL.Eval.Score.number`). If the binary digit of a client record $\rho$ for some number below $42$ is $1$, then $\rho$ asks for some request at some response. Let $\rho$ ask for $x$ at any response. Then the binary digit of $\rho$ for $\mathsf{sc}(x)$ is $1$, and $x$ has the output of $\rho$. If this isn't empty, $x$ has an underlying request (`ProofRequest.Carries`) with prompt, output and temperature of $\rho$, the number (`number`) of the first $32$ bytes of its seed, and some score.
Take a response $a$, lists $\vec\rho$ of records, $\vec q$ of requests by slot (`SlotRequest`) and $\vec v$ of decisions. Let $e$ be the exit code for $\vec\rho$, the input lines $\mathsf{line}(a, \rho)$ for $\rho \in \vec\rho$, $\vec q$ and $\vec v$, and let $m = |\vec\rho| + |\vec q|$. Then $e \in \{0, 1, 2\}$, and $e \ne 1$ if and only if $m \ne 0$ and $\vec v$ is the list of $m$ ones.
Let $e = 0$. Then $\vec q$ is empty. Let $\rho \in \vec\rho$ ask for $x$ at $a$. Then some underlying request of $x$ passes the score threshold (`PassesThreshold`), and $\rho$ isn't marked as cut short. If the termination note of $\rho$ is `finished`, then $7 \mid \mathsf{sc}(x)$ or $\mathsf{sc}(x) \ge 21$, which means sum level $0$ or end bit $1$ (`KL.Eval.Score.number`). Otherwise the note is neither empty nor `closed`, and $\rho$ has a bound on the length of the output that the output of $x$ reaches.
Let $e \ne 1$, let $\vec q$ be empty, and let each $\rho \in \vec\rho$ have the note `finished`, not be marked as cut short, and ask at $a$ for some $x$ with an output that isn't empty and $7 \mid \mathsf{sc}(x)$. Then $e = 0$.
The combined code of a list of exit codes is $1$ if and only if the list is empty or contains $1$. It is $0$ if and only if the list isn't empty and all its entries are $0$. -/
theorem exitCodeTellsPass
    (files : AuxiliaryFiles) (n : ProtocolName) (build : ℕ) :
    let L := verifierProgram files n build
    let Asks response (record : KL.Entry.Own) (x : ProofRequest) :=
      ∃ part, L.requestIn (L.lineOf response record) = some (x, part)
    (∀ record, (∀ score < 42, record.listed.testBit score →
        ∃ response x, Asks response record x) ∧
      ∀ response x, Asks response record x → record.listed.testBit x.score ∧
        x.output = record.reply ∧ (x.output ≠ [] → ∃ score, x.Carries
          ⟨record.prompt, record.reply, number (record.seed.toList.take 32),
            record.temperature, score⟩)) ∧
    (∀ response records bySlot answers,
      let code := L.exitCode records (records.map (L.lineOf response)) bySlot
        answers
      let calls := records.length + bySlot.length
      code ∈ [0, 1, 2] ∧
      (code ≠ 1 ↔ calls ≠ 0 ∧ answers = .replicate calls true) ∧
      (code = 0 → bySlot = [] ∧
        ∀ record ∈ records, ∀ x, Asks response record x →
        (∃ y, x.Carries y ∧ PassesThreshold y) ∧ record.cut = false ∧
        if record.ending = "finished" then 7 ∣ x.score ∨ 21 ≤ x.score
        else record.ending ∉ ["", "closed"] ∧
          ∃ limit ∈ record.limit, limit ≤ x.output.length) ∧
      (code ≠ 1 → bySlot = [] → (∀ record ∈ records,
        record.ending = "finished" ∧ record.cut = false ∧
          ∃ x, Asks response record x ∧ x.output ≠ [] ∧ 7 ∣ x.score) →
        code = 0)) ∧
    ∀ codes, (L.combinedCode codes = 1 ↔ codes = [] ∨ 1 ∈ codes) ∧
      (L.combinedCode codes = 0 ↔ codes ≠ [] ∧ ∀ c ∈ codes, c = 0) := by
  with_reducible_and_instances exact @_root_.Bridge.exitCodeTellsPass files n build

end Statements.Surface
