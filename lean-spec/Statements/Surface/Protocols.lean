-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Compiler
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Model classes.** A _model class_ is given by a parsed class definition $\hat s$ (`KL.Dsl.Spec`) and its _file contents_ $f$, a list of named class expressions (`KL.Dsl.Value`) that stand for its data files. Its resolved form $s$ is $\hat s$ with $f$ written out (`KL.Eval.resolve`), and is also called the model class. -/
structure ModelClass where
  definition : KL.Dsl.Spec
  contents : List (String × KL.Dsl.Value)
def ModelClass.spec (c : ModelClass) : KL.Dsl.Spec :=
  KL.Eval.resolve c.definition c.contents

/-! **The relation of a model class.** Let $s$ be a model class in resolved form (`ModelClass`). Its relation (`Relation`) has language models $M$ (`KL.Eval.LanguageModel`), constraint sets $B$ (`KL.Eval.ConstraintSet`) and requests with safeguard bits $(r, \beta)$ (`Request`). Its predicates are written $\mathsf{Mod}_s$, $\mathsf{Con}_s$, $\mathsf{Val}_s$ and $\mathsf{Holds}_s$.

- $M$ is a member of $s$, written $\mathsf{Mod}_s(M)$, as in `KL.Eval.IsMember`.
- $B$ is a member of $s$, written $\mathsf{Con}_s(B)$, if $s$ has exactly one constraint block $c$, and $B$ is a member of $c$ for $s$ (`KL.Eval.ConstraintSet.IsMember`).
- $(r, \beta)$ is valid for $M$ and $B$, written $\mathsf{Val}_s(M, B, (r, \beta))$, as in `KL.Eval.IsValid`. -/
abbrev classRelation (s : KL.Dsl.Spec) : Relation where
  Model := KL.Eval.LanguageModel
  Constraints := KL.Eval.ConstraintSet
  Request := Request
  IsModel := KL.Eval.IsMember s
  AreConstraints B := ∃ block, s.blocks = [block] ∧ B.IsMember s block
  IsValid M B r := KL.Eval.IsValid s M B r.toRequest r.bits

/-! **Explicit protocols.** An _explicit protocol_, or _protocol_, is a tuple $P = (s, \Pi, \mu, \mu', \mathsf{Provers})$ of

- a model class $s$ (`ModelClass`), which says what is proved,
- an IOP $\Pi$ (`HolographicIOP`),
- maps $\mu$ from its weights to models (`KL.Eval.LanguageModel`) and $\mu'$ from its safeguards to constraint sets (`KL.Eval.ConstraintSet`),
- a set $\mathsf{Provers}$ of honest provers for $\Pi$ (`HolographicIOP.Provers`), the _specified provers_. -/
structure ExplicitProtocol where
  modelClass : ModelClass
  iop : HolographicIOP
  model : iop.Weights → KL.Eval.LanguageModel
  constraints : iop.Safeguard → KL.Eval.ConstraintSet
  provers : Set iop.Provers
abbrev ExplicitProtocol.spec (P : ExplicitProtocol) : KL.Dsl.Spec :=
  P.modelClass.spec

/-! **The argument of a protocol and its provers.** Let $P = (s, \Pi, \mu, \mu', \mathsf{Provers})$ be a protocol (`ExplicitProtocol`), and $\mathsf{enc}_s$ the encoding of requests (`encode`). The _argument_ of $P$ is $\Pi$ compiled (`HolographicIOP.compile`) along $\mu$, $\mu'$ and $\mathsf{enc}_s$, for the relation of $s$ (`classRelation`). Honest provers $\Phi$ of $\Pi$ give the _argument prover_ $\operatorname{Prov}_\Pi(\Phi)$ (`HolographicIOP.Provers.compile`), which is _specified_ if $\Phi \in \mathsf{Provers}$. -/
def ExplicitProtocol.argument (P : ExplicitProtocol) :
    BatchArgument (classRelation P.spec) :=
  P.iop.compile P.model P.constraints (encode P.spec)
def ExplicitProtocol.argumentProver (P : ExplicitProtocol)
    (H : P.iop.Provers) : P.argument.Prover :=
  H.compile

/-! **Valid requests to prove.** Let $P = (s, \Pi, \mu, \mu', \mathsf{Provers})$ be a protocol (`ExplicitProtocol`), and $\mathsf{enc}_s$ the encoding of requests (`encode`). Let $(w, g)$ be secrets for $\Pi$ (`HolographicIOP`), $M = \mu(w)$ and $B = \mu'(g)$. A request to prove $r$ (`ProofRequest`) is _valid_ for $(w, g)$ if, for some request $\hat r$ with safeguard bits (`Request`),
$$\mathsf{enc}_s(\hat r) = r \ \wedge\ \mathsf{Val}_s(M, B, \hat r),$$
with the validity predicate $\mathsf{Val}_s$ of $s$ (`classRelation`). -/
def ExplicitProtocol.IsValid (P : ExplicitProtocol)
    (x : P.iop.Secrets) (r : ProofRequest) : Prop :=
  ∃ y, encode P.spec y = r ∧ (classRelation P.spec).IsValid
    (P.model x.weights) (P.constraints x.safeguard) y

/-! **Weights that represent a model.** Let $P$ be a protocol (`ExplicitProtocol`) with model class $s$, let $M'$ be the model of weights $w$, and $B_g$ the constraint set of a safeguard $g$. The weights $w$ _represent_ a model $M$ if the following holds.

- If $M$ isn't written in bf16 (bfloat16), then $M'$ and $M$ have the same written form (`KL.Eval.Network.written`).
- The model behaviors of $M$ and $M'$ are equivalent (`KL.Eval.Run.Equivalent`).
- In the relation of $s$ (`classRelation`), the display below holds. There $B$ ranges over constraint sets and $r$ over requests with safeguard bits, $\mathsf{Con}_s(B)$ says that $B$ is a member of $s$, and $\mathsf{Val}_s(M, B, r)$ that $r$ is valid for $M$ and $B$.

$$\begin{aligned} &\forall B:\ \mathsf{Con}_s(B) \implies \\ &\qquad \exists g\ \forall r:\ \mathsf{Val}_s(M, B, r) \Leftrightarrow \mathsf{Val}_s(M', B_g, r). \end{aligned}$$ -/
def ExplicitProtocol.Represents (P : ExplicitProtocol)
    (w : P.iop.Weights) (M : KL.Eval.LanguageModel) : Prop :=
  let s := P.spec
  let M' := P.model w
  let written : KL.Eval.LanguageModel → KL.Dsl.Model
    | .transformer N | .hybrid N | .general N | .bf16 N => N.written
  ((written M).scheme ≠ .bf16 → written M' = written M) ∧
  (KL.Eval.eval s M).Equivalent (KL.Eval.eval s M') ∧
  ∀ B, (classRelation s).AreConstraints B → ∃ g,
    (classRelation s).IsValid M B =
      (classRelation s).IsValid M' (P.constraints g)

/-! **Lists for which a batch layout has room.** Let $\Gamma$ be a batch shape (`BatchShape`) with $N_{\mathrm c}$ usable slots, $d$ slots and $L$ positions in a slot track, vocabulary size $v$, first token $f$ and $q$ question tokens, and $\operatorname{len}_\Gamma(L)$ its maximum sequence length (`BatchShape.longestIn`). Let $(x_i,y_i)_{i<m}$ be a list of $m\in\mathbb N$ prompts without scores and outputs, pair $i$ for slot $i$. Let $\tau_i$, the temperature, be the ninth entry of $x_i$, or $0$ if there is none, and $u_i$, the _token sequence_, the entries of $x_i$ after the ninth followed by $y_i$ (`ProofRequest`). Pair $i$ _fits_ if
$$\begin{gathered} \tau_i\le320,\quad |x_i|>9,\quad y_i\ne(),\quad |u_i|\le\operatorname{len}_\Gamma(L), \end{gathered}$$
each entry of $u_i$ is below $v$, and $u_i$ begins with $f$ unless $f=\bot$. A batch layout $p$ for $\Gamma$ (`BatchLayout`) _has room for_ the list if $m\le N_{\mathrm c}$ and for all $i<m$
$$\begin{cases}i\text{ fits}&\text{if }d=1,\\ i\text{ fits}\Rightarrow p\big(i+\lfloor(|u_i|+q-1)/32\rfloor\big)=i&\text{otherwise.}\end{cases}$$
So if $d\ne1$ and pair $i$ fits, a slot range begins at $i$ with positions for $u_i$ and the question tokens. For $d\ne1$, a pair that doesn't fit has no condition, and only takes its place in the list. -/
def _root_.Statements.BatchLayout.HasRoomFor {B : BatchShape}
    (p : BatchLayout B) (texts : List (List Token × List Token)) : Prop :=
  texts.length ≤ B.usableSlots ∧
  ∀ i prompt output, texts[i]? = some (prompt, output) →
    let temperature := prompt.getD 8 0
    let text := prompt.drop 9 ++ output
    let Fits := temperature ≤ 320 ∧ 9 < prompt.length ∧ output ≠ [] ∧
      text.length ≤ B.longestIn B.positions ∧
      (∀ token ∈ text, token < B.tokens) ∧
      ∀ token ∈ B.firstToken, text.head? = some token
    if B.track = 1 then Fits
    else Fits → p.start (i + (text.length + B.question - 1) / 32) = i

/-! **Batches that conform to batch shapes.** Let $P$ be a protocol (`ExplicitProtocol`) with IOP $\Pi$ and model class $s$. Let $V$ be the number of length variants, $\Gamma_h$ the batch shape of variant $h\in\mathbb N$ (`BatchShapes`), and $\ell_h$ its length bound (`BatchShapes.longest`). For a request to prove $r$ (`ProofRequest`) and $\ell\in\mathbb N$, write $\mathsf{WF}_\Pi(r)$ if its prompt and output are well formed for $\Pi$ (`HolographicIOP`), and $\mathsf{WF}_s(r,\ell)$ if it is well formed up to $\ell$ (`ProofRequest.WellFormed`). A pair of prompt and output is read as such an $r$ with score $0$ and no safeguard bit set. The batches of $P$ _conform to batch shapes_ $\Gamma_h$ if the following holds.

For all requests to prove $r$,
$$\mathsf{WF}_\Pi(r)\iff\exists\,h<V:\ \mathsf{WF}_s(r,\ell_h).$$
Let $p$ range over the batch layouts of $\Pi$, and let $i(p)$ be the position that $p$ gives in the list of indices. There is a map $p\mapsto q_p$ to batch layouts (`BatchLayout`) for $\Gamma_{i(p)}$ with the properties of this row and the next. For all $p$, $i(p)<V$, and the layout bytes of $p$ are the bytes of $q_p$ (`BatchLayout.bytes`). For each $h<V$ and batch layout $q$ for $\Gamma_h$, some $p$ has $i(p)=h$ and $q_p=q$.
Each $p$ has as many slots as $\Gamma_{i(p)}$. For all lists $u$ of pairs (`BatchLayout.HasRoomFor`),
$$\begin{array}{l}u\text{ can form a batch at }p\iff\\ \quad q_p\text{ has room for }u\ \wedge\ \forall r\in u:\ \mathsf{WF}_\Pi(r)\Rightarrow\mathsf{WF}_s(r,\ell_{i(p)}).\end{array}$$
Let $h<V$, and let $\Gamma_h$ have $N_{\mathrm c}$ usable slots and $d$ slots in a slot track. Then $N_{\mathrm c}>0$, and some batch layout for $\Gamma_h$ has room for all lists $(r_0,\dots,r_{m-1})$ of $m$ pairs with $m\le N_{\mathrm c}$ and
$$\begin{aligned} &\forall j<m:\ \big(d\mid j\Rightarrow\mathsf{WF}_s(r_j,\ell_h)\big) \\ &\qquad {}\wedge\big(d\nmid j\Rightarrow r_j\text{ has an empty output}\big). \end{aligned}$$ -/
def ExplicitProtocol.FormsBatches (protocol : ExplicitProtocol)
    (shapes : BatchShapes) : Prop :=
  let P := protocol.iop
  let s := protocol.spec
  let Fits prompt output := ProofRequest.WellFormed ⟨prompt, output, 0, 0⟩ s
  (∀ r : ProofRequest, P.WellFormed r.prompt r.output ↔
    ∃ i < shapes.variants, r.WellFormed s (shapes.longest i)) ∧
  (∃ place : ∀ p : P.BatchLayout, BatchLayout (shapes.shape (P.indexOf p)),
    (∀ i < shapes.variants, ∀ q : BatchLayout (shapes.shape i),
      ∃ p, P.indexOf p = i ∧ (place p).start = q.start) ∧
    (∀ p, P.indexOf p < shapes.variants ∧
      P.layoutBytes p = (place p).bytes) ∧
    ∀ p : P.BatchLayout, let i := P.indexOf p
      P.maxBatchSize p = (shapes.shape i).slots ∧
      ∀ texts, P.Admitted p texts ↔ (place p).HasRoomFor texts ∧
        ∀ prompt output, (prompt, output) ∈ texts →
          P.WellFormed prompt output →
          Fits prompt output (shapes.longest i)) ∧
  ∀ i < shapes.variants, let B := shapes.shape i
    0 < B.usableSlots ∧ ∃ q : BatchLayout B,
      ∀ texts : List (List Token × List Token), texts.length ≤ B.usableSlots →
      (∀ k prompt output, texts[k]? = some (prompt, output) →
        if B.track ∣ k then Fits prompt output (shapes.longest i)
        else output = []) →
      q.HasRoomFor texts

/-! **Explicit verifiers.** Take the number $i \in \mathbb{N}$ of a length variant, bytes $b$ for a batch layout or $\bot$, an index key $\mathsf{ik}$ (`IndexKey`), commitments $C$ to the weights and $C'$ to the safeguard (`Commitment`), a proof-string tuple $\Psi$ (`HolographicIOP.checkBatch`), a list $\vec r$ of requests to prove (`ProofRequest`), each with a slot proof (`HolographicIOP.checkSlot`), and a list $\vec q$ of requests by slot (`SlotRequest`). An _explicit verifier_ is a map from such inputs to two lists $v, v'$ of decisions, meant for the entries of $\vec r$ and of $\vec q$,
$$\big(i, b, \mathsf{ik}, C, C', \Psi, \vec r, \vec q\big) \mapsto (v, v') \in \{0, 1\}^* \times \{0, 1\}^*.$$ -/
abbrev ExplicitVerifier : Type :=
  (variant : ℕ) → (batchLayout : Option Bytes) → IndexKey →
    (C C' : Commitment) → SharedProof → List (ProofRequest × SlotProof) →
    List SlotRequest → List Bool × List Bool

/-! **Errors up to bounds on queries and steps.** Let $N \in \mathbb N \cup \{\infty\}$ and $e \in [0, \infty]$, and let $t, t', k \in \mathbb N$ be two query bounds and a number of proving steps (`StatefulProver.IsZeroKnowledge`). The error $e$ _up to $2^{64}$ queries and $N$ steps_ is the function $\zeta \colon \mathbb N^3 \to [0, \infty]$ with $\zeta(t, t', k) = e$ if $t + t' \le 2^{64}$ and $k \le N$, and $1$ otherwise. -/
def errorUpTo (steps : ℕ∞) (e : ℝ≥0∞) (t t' k : ℕ) : ℝ≥0∞ :=
  if t + t' ≤ 2 ^ 64 ∧ k ≤ steps then e else 1

end Statements.Surface
