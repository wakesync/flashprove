-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Code.Boxes
import Statements.SpecSources
import Statements.DecodingRules
import Statements.SampleSpecs
import Proofs.Bridge.Claims

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The secrets that can be committed are the members of the model class, up to equivalence.** Let $P$ be a published protocol with model class $s$, and let $w$ range over the weights and $g$ over the safeguards of its IOP. Let $M_w$ be the model of $w$ and $B_g$ the constraint set of $g$ (`ExplicitProtocol`). In the relation of $s$ (`classRelation`), $\mathsf{Mod}_s$ and $\mathsf{Con}_s$ say that a model and a constraint set are members of $s$. Requests have safeguard bits (`Request`).

$$\forall w:\ \mathsf{Mod}_s(M_w), \qquad \forall g:\ \mathsf{Con}_s(B_g).$$
Each model $M$ with $\mathsf{Mod}_s(M)$ is represented by some $w$ (`ExplicitProtocol.Represents`).
The IOP has secrets. For the rest, let $P$ not be restricted (`ProtocolName`), and fix $w, g$. Let $V$ be the set of requests valid for $M_w, B_g$, and $U$ the set of requests $r$ such that some key name of the argument (`ExplicitProtocol.argument`) supports $(r)$, the batch of $r$ alone. Let $\mathrm{score}(r)$ be the score of $r$, and $r[y, \beta]$ be $r$ with output $y$ and safeguard bits $\beta$. Then $U \cap V \ne \emptyset$, and for each $r \in V$ with sum level $0$ (`KL.Eval.Score`)
$$\begin{array}{l} \exists r' \in V\ \exists y:\ \mathrm{score}(r') = \mathrm{score}(r) \\ \quad \wedge\ \bigl(\exists \beta:\ r'[y, \beta] \in U\bigr)\ \wedge\ \bigl(\forall \beta:\ r'[y, \beta] \notin V\bigr). \end{array}$$ -/
theorem publishedSecretsAreMembers
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    let R := classRelation P.spec
    ((∀ w, R.IsModel (P.model w)) ∧ ∀ g, R.AreConstraints (P.constraints g)) ∧
    (∀ M, R.IsModel M → ∃ w, P.Represents w M) ∧
    Nonempty P.iop.Secrets ∧ ∀ w g, ¬ name.IsRestricted →
      let IsValid := R.IsValid (P.model w) (P.constraints g)
      (∃ key r, P.argument.Supports key [some r] ∧ IsValid r) ∧
      ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply,
        IsValid r' ∧ r'.score = r.score ∧
        (∃ key bits,
          P.argument.Supports key [some { r' with reply, bits }]) ∧
        ∀ bits, ¬ IsValid { r' with reply, bits } := by
  with_reducible_and_instances exact @_root_.Bridge.publishedSecretsAreMembers files name

/-! **Non-vacuity: one decoding rule, batches of the declared sizes, and valid and invalid requests at each length.** Let $P$ be a published protocol with model class $s$. Exactly one decoding rule $D$ (`KL.Eval.Scored`) is in the constraint blocks of $s$, and $D$ is standard (`IsStandard`). It lists the sum level $0$ and the outlier level $0$, and its greatest temperature is at least $256$. The batches of $P$ conform to batch shapes (`ExplicitProtocol.FormsBatches`) for which the next four rows hold. Let $r$ range over requests to prove (`ProofRequest`), with score $\mathrm{score}(r)$ and safeguard bits $\mathrm{bits}(r)$, and $r_0$ over requests (`KL.Eval.Request`), and write $r_0\lhd r$ if $r_0$ is an underlying request of $r$ (`ProofRequest.Carries`).
Let $\tau(r)$, the temperature, be the entry of the prompt after the eight digits of the seed, or $0$. The prompt of $r$ with its score in front is allowed at a batch layout $p$ (`HolographicIOP`) if and only if (`KL.Eval.Scored.Permits`, `KL.Eval.Score.number`)
$$\begin{aligned} &\exists r_0\text{ with temperature }\tau(r) \\ &\quad\text{and score number }\mathrm{score}(r):\ D\text{ permits }r_0. \end{aligned}$$
Take weights $w$ with model $M$ of behavior $R$ (`KL.Eval.eval`), and a safeguard $g$ with constraint set $B$. Let $\mathsf{enc}$ be the encoding for $s$ (`encode`), $\hat r$ range over requests with safeguard bits, $\mathsf{Val}_s(M,B,\hat r)$ say that $\hat r$ is valid (`classRelation`), and $\beta(r_0)$ be the bits that $B$ reveals for $R,r_0$ (`KL.Eval.ConstraintSet.revealed`). For validity of requests to prove (`ExplicitProtocol.IsValid`),
$$\begin{array}{l}\mathsf{enc}(\hat r)\text{ valid for }w,g\iff\mathsf{Val}_s(M,B,\hat r),\\ r\text{ valid for }w,g\iff r\text{ meets its score for }M\ \wedge\\ \quad\exists r_0\lhd r\text{ well formed}:\mathrm{bits}(r)=\mathrm{bits}(\mathsf{enc}(r_0,\beta(r_0))).\end{array}$$
Here $r_0$ is well formed for $R$, the start token of $s$ and the added tokens of $B$ (`ProofRequest.MeetsScore`, `KL.Eval.Request.WellFormed`).
Let a length variant $i$ have $c_i$ usable slots, slot tracks of $d_i$ slots (`BatchShape`) and length bound $\ell_i$ (`BatchShapes.longest`). For a safeguard $g$, let $\mathsf{add}(g)$ count the added tokens of its constraint set (`KL.Eval.ConstraintSet.addedTokens`). For $\ell,m\in\mathbb N$, write $\mathsf{Has}(i,\ell,m)$ if
$$md_i\le c_i\ \wedge\ \forall g:\ \max(\ell-\mathsf{add}(g),0)\in\{\ell_i,\ell_i+1\}.$$
Let $(\ell,m)$ range over the declared lengths with their batch sizes (`ProtocolName`). Then $\mathsf{Has}(i,\ell,m)$ holds for each $i$ at some $(\ell,m)$, and for each $(\ell,m)$ at some $i$.
Take a length variant $i$, secrets $w,g$, and a score $\mathsf{sc}$ (`KL.Eval.Score`) whose levels $D$ lists. Let $F$ be the set of $r$ that are well formed up to $\ell_i$ (`ProofRequest.WellFormed`) and have some $r_0\lhd r$ with score $\mathsf{sc}$ that $D$ permits. Some $r\in F$ is valid for $w,g$. If $\mathsf{sc}$ has sum level $0$, some $r\in F$ isn't valid with any safeguard bits. -/
theorem publishedRequestsFollowClaims
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    let s := P.spec
    ∃ D shapes, (IsStandard D ∧ some 0 ∈ D.sum_levels ∧
        some 0 ∈ D.outlier_levels ∧ 256 ≤ D.max_temperature) ∧
      P.FormsBatches shapes ∧
      (∀ D' : KL.Eval.Scored, D' = D ↔
        ∃ B ∈ s.blocks, ∃ label, (label, D'.written) ∈ B.items) ∧
      (∀ p (r : ProofRequest), P.iop.Allows p (r.score :: r.prompt) ↔
        ∃ x : KL.Eval.Request, x.score.number = some r.score ∧
          x.temperature = r.prompt.getD 8 0 ∧ D.Permits x) ∧
      (∀ w g, let (M, B) := (P.model w, P.constraints g)
        let R := KL.Eval.eval s M
        (∀ y, P.IsValid (w, g) (encode s y) ↔
          (classRelation s).IsValid M B y) ∧
        ∀ r, P.IsValid (w, g) r ↔ r.MeetsScore s M ∧ ∃ x, r.Carries x ∧
          x.WellFormed R s.start B.addedTokens ∧
          r.bits = (encode s { x with bits := B.revealed R x }).bits) ∧
      (let declared := name.claim.lengthsAndBatchSizes
      let Has i n k :=
        k * (shapes.shape i).track ≤ (shapes.shape i).usableSlots ∧
        ∀ g, n - (P.constraints g).addedTokens ∈
          [shapes.longest i, shapes.longest i + 1]
      (∀ i < shapes.variants, ∃ n k, (n, k) ∈ declared ∧ Has i n k) ∧
        ∀ n k, (n, k) ∈ declared → ∃ i < shapes.variants, Has i n k) ∧
      ∀ i < shapes.variants, ∀ secrets (score : KL.Eval.Score),
        score.sum_level ∈ D.sum_levels →
        score.outlier_level ∈ D.outlier_levels →
        let Fits (r : ProofRequest) := r.WellFormed s (shapes.longest i) ∧
          ∃ x, r.Carries x ∧ x.score = score ∧ D.Permits x
        (∃ r, Fits r ∧ P.IsValid secrets r) ∧ (score.sum_level = some 0 →
          ∃ r, Fits r ∧ ∀ bits, ¬ P.IsValid secrets { r with bits }) := by
  with_reducible_and_instances exact @_root_.Bridge.publishedRequestsFollowClaims files name

/-! **Each model class is that of source code and data files with given digests.** Take a class name with class digest $d$ (`ClassName`), and its model class ("The published model classes" of STATEMENTS.html) with class definition $\hat s$ and file contents $f$ (`ModelClass`).

For all auxiliary files (`AuxiliaryFiles`), each published protocol ("The published protocols" of STATEMENTS.html) whose name has this class name (`ProtocolName`) has this model class.
Let $\mathsf{print}$ be the printer ("The printer of class definitions (Lean)" of STATEMENTS.html), $\mathsf{dg}$ the file digest (`fileDigest`), $\hat s'$ range over class definitions, and $u_0$ be `spec 3 whole` with a line break. There is source code $u$, a string, with
$$\forall \hat s':\ \mathsf{print}(\hat s') = u \iff \hat s' = \hat s, \qquad \mathsf{dg}(u_0 \,\|\, u) = d.$$
There are a number $m$, data files $\phi_1, \dots, \phi_m$ and class expressions $x_1, \dots, x_m$, where $\phi_j$ encodes $x_j$ for each $j$ (`FileHolds`), such that $f$ is the concatenation over $j$ of $(\mathsf{dg}(\phi_j), x_j)$ and the constants entries of $\mathsf{dg}(\phi_j)$ and $x_j$ (`entries`).
Let $\alpha$ be a file reference with field path $\gamma$ (`namesAt`) in a field of a model block of $\hat s$ or of its model variants, and $f(\alpha)$ the class expression of the first entry of $f$ named $\alpha$. Then at least one of two cases holds: $\alpha$ has no slash and $f(\alpha)$ is a list or a constructor; or the block's field `constants` is a file reference $e$ and $\alpha$ is $e$, a slash and $\gamma$.
The tokenizer of a constraint block of $\hat s$ is the keyword `none`, or a file reference $\alpha$ such that $f(\alpha)$ is a string.
Take a model block of $\hat s$, at the model variant that $\hat s$ names, if any (`KL.Dsl.Model`). Its field `scales` is `private` if and only if its field `constants` has a file reference $e$ as a part such that $f(e)$ is a constructor with the string `private` as a part of a field. -/
theorem publishedClassesAreOfFiles (name : ClassName) :
    (∀ files (protocol : ProtocolName), protocol.claim.className = name →
      (publishedProtocols files protocol).modelClass = publishedClasses name) ∧
    let ⟨s, contents⟩ := publishedClasses name
    (∃ code ∈ classPrinter s, (∀ s', code ∈ classPrinter s' → s' = s) ∧
      fileDigest ("spec 3 whole\n" ++ code) = name.digest) ∧
    (let named file x := (fileDigest file, x) :: entries (fileDigest file) x
    ∃ files values, List.Forall₂ FileHolds files values ∧
      contents = (List.zipWith named files values).flatten) ∧
    (∀ m ∈ s.families, ∀ key x, (key, x) ∈ m.fields ++ m.variants.flatten →
      ∀ file path, (file, path) ∈ namesAt "" x →
        ('/' ∉ file.toList ∧
          contents.lookup file matches some (.list _) | some (.node ..)) ∨
        ∃ d, m.field "constants" = .atom (.file d) ∧
          file = d ++ "/" ++ path) ∧
    (∀ b ∈ s.blocks, b.tokenizer = .word "none" ∨ ∃ d file,
      b.tokenizer = .atom (.file d) ∧
        contents.lookup d = some (.atom (.text file))) ∧
    ∀ family ∈ s.families,
      let m := s.proves.elim family family.variant
      m.field "scales" = .secret ↔
        ∃ d, .atom (.file d) ∈ (m.field "constants").parts ∧
          ∃ label entries, contents.lookup d = some (.node label entries) ∧
            ∃ key x, (key, x) ∈ entries ∧
              .atom (.text "private") ∈ x.parts := by
  with_reducible_and_instances exact @_root_.Bridge.publishedClassesAreOfFiles name

/-! **One request is valid for a committed model of each model block.** Let $P$ be the published protocol `hidden`, `hiddenTo8K` or `hiddenTo128K` (`ProtocolName`), with model class $s$.

$s$ has at least two model blocks (`KL.Dsl.Model`).
Let $M_w$ be the model of weights $w$ and $B_g$ the constraint set of a safeguard $g$ (`ExplicitProtocol`), and let $\mathsf{Val}_s(M, B, r)$ say that a request $r$ with safeguard bits is valid for a model $M$ and a constraint set $B$ (`classRelation`). There are $g$, $r$ and a key name of the argument (`ExplicitProtocol.argument`) that supports $(r)$, the batch of $r$ alone, such that for each model block $m$ of $s$ (`KL.Eval.Network.Instantiates`)
$$\begin{array}{l} \exists w :\ M_w \text{ is an instance of } m \\ \quad \wedge\ \mathsf{Val}_s(M_w, B_g, r). \end{array}$$ -/
theorem publishedBlocksShareValidRequest (files : AuxiliaryFiles) :
    ∀ name ∈ [ProtocolName.hidden, .hiddenTo8K, .hiddenTo128K],
    let P := publishedProtocols files name
    let s := P.spec
    2 ≤ s.families.length ∧
    ∃ g key r, P.argument.Supports key [some r] ∧
      ∀ block ∈ s.families, ∃ w,
      (match P.model w with
        | .transformer N | .hybrid N | .general N | .bf16 N =>
          N.Instantiates block) ∧
      (classRelation s).IsValid (P.model w) (P.constraints g) r := by
  with_reducible_and_instances exact @_root_.Bridge.publishedBlocksShareValidRequest files

/-! **In bf16, one request is valid for a committed model with the sublayer types of each member.** Let $P$ be a published protocol that isn't restricted (`ProtocolName`), with model class $s$. There are a safeguard $g$ with constraint set $B_g$ (`ExplicitProtocol`), a request $r$ with safeguard bits, and a key name of the argument (`ExplicitProtocol.argument`) that supports $(r)$, the batch of $r$ alone, such that the following holds. For each member $M$ of $s$ in bf16 (`KL.Eval.IsMember`) there are weights whose model $M'$ is in bf16 and has three properties.

- The model behavior of $M'$ under $s$ (`KL.Eval.eval`) is equivalent (`KL.Eval.Run.Equivalent`) to that of $M$ with the output head set to $0$ (`KL.Eval.Bf16.Ends`).
- For all $i, j \in \mathbb N$, if layer $i$ of $M$ has a residual block at position $j$, then so has layer $i$ of $M'$, with a sublayer of the same type (`KL.Eval.Bf16.Sublayer`). Perceptrons and single-expert mixtures count as one type.
- $r$ is valid for $M'$ and $B_g$ (`classRelation`).

In integer arithmetic there is no such $M$, and these items are empty. -/
theorem publishedSublayerTypesShareValidRequest
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    let s := P.spec
    open KL.Eval in
    ¬ name.IsRestricted →
    ∃ g key r, P.argument.Supports key [some r] ∧
      ∀ N, IsMember s (.bf16 N) → ∃ w N', P.model w = .bf16 N' ∧
        (let ends : Bf16.Ends := N.ends
        let zero (_ _ : ℕ) := 0
        let head := mat ends.vocab ends.d_model zero
        (eval s (.bf16 N')).Equivalent
          (eval s (.bf16 { N with ends := { ends with head } }))) ∧
        (let block (N : Network Bf16.scheme) (i k : ℕ) : Option Bf16.Block :=
          N.layers[i]?.bind (·[k]?)
        let kind : Bf16.Sublayer → String
          | .attention _ => "attention" | .mamba2 _ => "mamba2"
          | .latentMoE _ => "latent" | .mlp _ | .moe _ => "gated"
        ∀ i k, ∀ b ∈ block N i k, ∃ b' ∈ block N' i k,
          kind b'.sublayer = kind b.sublayer) ∧
        (classRelation s).IsValid (.bf16 N') (P.constraints g) r := by
  with_reducible_and_instances exact @_root_.Bridge.publishedSublayerTypesShareValidRequest files name

/-! **The published model class in bf16 with private sublayer types has the members of a sample class.** The model class with the class name `hiddenBf16` (`ClassName`, "The published model classes" of STATEMENTS.html) has the same members (`KL.Eval.IsMember`) as the second sample class with private sizes (`Sample.llamaLike`). -/
theorem publishedClassIsTheSample :
    KL.Eval.IsMember (publishedClasses .hiddenBf16).spec =
      KL.Eval.IsMember Sample.mixed := by
  with_reducible_and_instances exact @_root_.Bridge.publishedClassIsTheSample

/-! **The IOP of a published protocol has fewer than 2^(2^133) values of the weights.** For any auxiliary files (`AuxiliaryFiles`), let $W$ be the set of weights of the IOP (`HolographicIOP`) of a published protocol. Then $W$ is finite and $|W| < 2^{2^{133}}$. -/
theorem publishedWeightsAreFew
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := (publishedProtocols files name).iop
    Finite P.Weights ∧ (Nat.card P.Weights).size ≤ 2 ^ 133 := by
  with_reducible_and_instances exact @_root_.Bridge.publishedWeightsAreFew files name

end Statements.Surface
