-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Schedule
import KL.Klv
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **A variable as an affine form.** A variable $v$ plus a number, which is $0$ unless given, is an affine form. -/
def Script.form (v : KL.Var) (n : ℕ := 0) : KL.Aff := ⟨n, [(1, v)]⟩

/-! **A number as an affine form.** A number is an affine form without variables. -/
def Script.fixed (n : ℕ) : KL.Aff := ⟨n, []⟩

/-! **The place of an assignment.** For variables $\mathbf v$, the affine form $\langle \mathbf v \rangle$ is $\sum_i n_i v_i$ with $n_i = \prod_{j > i} (\mathrm{top}(v_j) + 1)$. It numbers their assignments in lexicographic order (`flatIndex`). -/
def Script.place : List KL.Var → KL.Aff
  | [] => fixed 0
  | v :: vs => ⟨0, ((vs.map (·.top + 1)).prod, v) :: (place vs).ms⟩

/-! **Notation for the terms of a script.** In this subsection, terms (`KL.Term`) are expressions as the verifier description writes them, and two are the same only if they are written alike. We write $a(\mathbf v)$ for the factor that is array $a$ at the variables $\mathbf v$, and call it an _entry_. The same goes for affine forms as indices, and $a(\mathbf v)^x$ is the factor that is a power of array $a$. -/
def Script.entry (a : ℕ) (vs : List KL.Var) : KL.Factor :=
  (.leaf a, vs.map (form ·))

/-! **Equality as a factor.** We write $[x = y]_n$ for the agreement of two affine forms from bit $n$ on, and $[x = y]$ if $n = 0$. -/
def Script.agree (x y : KL.Aff) (n : ℕ := 0) : KL.Factor :=
  (.tie n, [x, y])

/-! **Coins as factors.** For a vector $k$ of coins, $\kappa_k(x)$ is its entry $x$, and $\kappa_k^n$ is the $n$-th power of its first coin. Here $\kappa_k$ alone means $\kappa_k^1$, and not the vector. The factor $\beta_{k,n}(x)$ has the value $\kappa_k$ if bit $n$ of $x$ is $1$, and $1 - \kappa_k$ otherwise (`factorValue`). -/
def Script.coin (k : ℕ × ℕ) (n : ℕ := 1) : KL.Factor := (.pow k n, [])

/-! **Operations on terms.** The _product_ of two terms multiplies their coefficients, and joins their bound variables and their factors, in order. -/
def Script.product (s t : KL.Term) : KL.Term :=
  ⟨s.coef * t.coef, s.bound ++ t.bound, s.fs ++ t.fs⟩

/-! **The negative of a term.** The _negative_ of a term has the opposite coefficient. -/
def Script.negative (t : KL.Term) : KL.Term := ⟨-t.coef, t.bound, t.fs⟩

/-! **Substitution.** To _substitute_ affine forms for the variables in factors, multiply out each index, without collecting equal variables. -/
def Script.substitute (s : KL.Var → KL.Aff) (factors : List KL.Factor) :
    List KL.Factor :=
  factors.map fun f => (f.1, f.2.map fun x =>
    ⟨x.c + (x.ms.map fun m => m.1 * (s m.2).c).sum,
      x.ms.flatMap fun m => (s m.2).ms.map fun n => (m.1 * n.1, n.2)⟩)

/-! **The arrays of terms.** The _arrays of_ terms are those that their factors name. -/
def Script.arraysIn (terms : List KL.Term) : List ℕ :=
  terms.flatMap fun t => t.fs.flatMap fun f =>
    match f.1 with | .leaf i | .power i => [i] | _ => []

/-! **Claims.** A _claim_ is a list of terms, with a list of _pending_ coins. It has the form of an equation (`Vanishes`) whose cube these coins form, except that tossed coins keep their values: informally, the terms add up to $0$ when each pending coin is summed over $0$ and $1$, as in a sumcheck. For a product $f$ of factors and terms $t_i$, the equation $f = \sum_i t_i$ is the claim with the terms $f, -t_1, -t_2, \dots$ and no pending coins. -/
def Script.equation (f : List KL.Factor) (terms : List KL.Term) :
    KL.Claim :=
  ⟨[], ⟨1, [], f⟩ :: terms.map negative⟩

/-! **Equal products.** In particular, both sides may be products of factors. -/
def Script.equal (f g : List KL.Factor) : KL.Claim :=
  equation f [⟨1, [], g⟩]

/-! **Rewriting a term.** A _rewrite_ replaces a term by a list of terms, and lists the variables, numbers and affine forms that it needs. Let $v$ be the term's last bound variable.
- `rename` gives $v$ another name.
- `split` puts $\langle v_1, v_2 \rangle$ for $v$ and binds both.
- `cut` makes two terms, which bind $v_1$ and $v_2$ in place of $v$, and put $v_1$ and $\mathrm{top}(v_1) + 1 + v_2$ for it.
- `single` unbinds $v$ and puts $0$ for it.
- `count` unbinds $v$, and multiplies the coefficient by $\mathrm{top}(v) + 1$.
- `copy` binds one more variable $w$, and has the factor $[x = w]$ and listed factors in place of the term's.
- `order` lists new bound variables and factors, and `back` a new term.
- `vanish` leaves no term.
The next six replace the first factor.

- `untie` drops it, `retie` makes it $[x = y]$, and `digits` makes it $[x_1 = y_1][x_2 = y_2]$.
- If it is an agreement from bit $n$ on, `high` makes it $[x_1 = y_1]_{n - m}$, and `low` makes it $[x_1 = y_1][x_2 = y_2]_n$.
- If it is $\beta_{k,n}(x)$, `bitOf` makes it $\beta_{k,n}(x_2)$ for $n < m$, and otherwise $\beta_{k,n-m}(x_1)$.
`bitAt` makes a first factor $\beta_{k,n}(x)$ into $\kappa_k$ if bit $n$ of the constant of $x$ is $1$, and otherwise into $1 - \kappa_k$, as two terms. It makes a first factor $\kappa_k(x)$ into $\kappa_k$.
`powers` joins the first two factors, which are powers of a coin or of an array, by adding the second exponent to the first. In all other cases no term is left. -/
def Script.rewritten (t : KL.Term) (rewrite : KL.Rw) : List KL.Term :=
  let v := t.bound.getLast?.getD ⟨0, 0⟩
  let put (vs : List KL.Var) (x : KL.Aff) : KL.Term :=
    ⟨t.coef, t.bound.dropLast ++ vs,
      substitute (Function.update (form ·) v x) t.fs⟩
  let first (f : List KL.Factor) (n : ℕ) : KL.Term :=
    ⟨t.coef, t.bound, f ++ t.fs.drop n⟩
  match rewrite, t.fs with
  | .rename name, _ => [put [⟨v.top, name⟩] (form ⟨v.top, name⟩)]
  | .split v₁ v₂, _ => [put [v₁, v₂] (place [v₁, v₂])]
  | .cut v₁ v₂, _ =>
      [put [v₁] (form v₁), put [v₂] (form v₂ (v₁.top + 1))]
  | .single, _ => [put [] (fixed 0)]
  | .count, _ => [⟨(v.top + 1) * t.coef, t.bound.dropLast, t.fs⟩]
  | .copy x w f, _ => [⟨t.coef, t.bound ++ [w], agree x (form w) :: f⟩]
  | .order bound f, _ => [⟨t.coef, bound, f⟩]
  | .back term _, _ => [term]
  | .vanish, _ => []
  | .untie, _ => [first [] 1]
  | .retie x y, _ => [first [agree x y] 1]
  | .digits _ x₁ x₂ y₁ y₂, _ => [first [agree x₁ y₁, agree x₂ y₂] 1]
  | .high m x₁ _ y₁ _, (.tie n, _) :: _ => [first [agree x₁ y₁ (n - m)] 1]
  | .low _ x₁ x₂ y₁ y₂, (.tie n, _) :: _ =>
      [first [agree x₁ y₁, agree x₂ y₂ n] 1]
  | .bitOf m x₁ x₂, (.bit k n, _) :: _ => [first
      [if n < m then (.bit k n, [x₂]) else (.bit k (n - m), [x₁])] 1]
  | .bitAt, (.bit k n, [x]) :: _ =>
      if x.c.testBit n then [first [coin k] 1]
      else [first [] 1, negative (first [coin k] 1)]
  | .bitAt, (.vec k, _) :: _ => [first [coin k] 1]
  | .powers, (.pow k m, _) :: (.pow _ n, _) :: _ =>
      [first [coin k (m + n)] 2]
  | .powers, (.power a, x :: index) :: (_, y :: _) :: _ =>
      [first [(.power a, ⟨x.c + y.c, x.ms ++ y.ms⟩ :: index)] 2]
  | _, _ => []

/-! **Changing a claim.** A _change_ makes one claim (`Script.equation`) from another. It lists the variables, coins and terms that it needs.
Four changes multiply every term, on the left (`Script.product`):

- `weigh` by $\sum_{\mathbf v} \kappa_k(\langle \mathbf v \rangle)$;
- `point` by $\sum_v \prod_n \beta_{k_n, n}(v)$;
- `times` by $\kappa_k$, or by $\kappa_k(x)$ if it lists an $x$;
- `scale` by a listed term.
`start` makes $k$ the last pending coin. It has a list with an item for each term, and drops any terms beyond the list. It multiplies each term on the left by $\kappa_k$, or by $\beta_{k,n}(x)$ if the item gives $n$ and $x$. In that case each factor $[x = y]_n$ of the term becomes $[x = y]_{n+1} \beta_{k,n}(y)$.
`round` is a round of a sumcheck. The first pending coin $k$ is no longer pending. For each listed exponent $n$ with a term $t$, the terms $-\kappa_k^n t$ and $\kappa_k t$ are appended, the second doubled if $n = 0$.
Two changes add terms in front.

- `pad` adds $\kappa_k^2 t$ and $-\kappa_k t$.
- `use` adds the terms of a listed claim, each multiplied by a listed term. Before that, $n$ is added to the names of their bound variables, and listed affine forms are substituted for some of their other variables.
`rw` takes out term $j$ and puts its rewrite (`Script.rewritten`) in front. `collect` takes out term $j$ and then term $j'$ of the rest, and puts the first in front with the sum of their coefficients, unless this is $0$. `both` makes two changes in turn. -/
def Script.changed (c : KL.Claim) : KL.Step → KL.Claim
  | .weigh vs k =>
      ⟨c.pending, c.terms.map (product ⟨1, vs, [(.vec k, [place vs])]⟩)⟩
  | .point v ks => ⟨c.pending, c.terms.map
      (product ⟨1, [v], ks.mapIdx fun n k => (.bit k n, [form v])⟩)⟩
  | .times k x => ⟨c.pending, c.terms.map
      (product ⟨1, [], [x.elim (coin k) fun x => (.vec k, [x])]⟩)⟩
  | .scale t => ⟨c.pending, c.terms.map (product t)⟩
  | .start k how => ⟨c.pending ++ [k], c.terms.zipWith (fun t listed =>
      listed.elim (product ⟨1, [], [coin k]⟩ t) fun (n, x) =>
        ⟨t.coef, t.bound, (.bit k n, [x]) :: t.fs.flatMap fun f =>
          let y := f.2.getD 1 x
          if f = agree x y n then [agree x y (n + 1), (.bit k n, [y])]
          else [f]⟩) how⟩
  | .round sent =>
      let k := c.pending.headD (0, 0)
      ⟨c.pending.tail, c.terms ++ sent.flatMap fun (n, t) =>
        [product ⟨-1, [], [coin k n]⟩ t,
          product ⟨if n = 0 then 2 else 1, [], [coin k]⟩ t]⟩
  | .pad k t => ⟨c.pending, product ⟨1, [], [coin k 2]⟩ t ::
      product ⟨-1, [], [coin k]⟩ t :: c.terms⟩
  | .use claim forms n around => ⟨c.pending, (claim.terms.map fun t =>
      let moved (v : KL.Var) : KL.Var := ⟨v.top, v.name + n⟩
      product around ⟨t.coef, t.bound.map moved, substitute (fun v =>
        if v ∈ t.bound then form (moved v)
        else (forms.lookup v).getD (form v)) t.fs⟩) ++ c.terms⟩
  | .rw j rewrite => ⟨c.pending,
      c.terms[j]?.elim [] (rewritten · rewrite) ++ c.terms.eraseIdx j⟩
  | .collect j j' =>
      let rest := c.terms.eraseIdx j
      let t := c.terms.getD j ⟨0, [], []⟩
      let sum := t.coef + (rest.getD j' ⟨0, [], []⟩).coef
      ⟨c.pending, if sum = 0 then rest.eraseIdx j'
        else ⟨sum, t.bound, t.fs⟩ :: rest.eraseIdx j'⟩
  | .both first second => changed (changed c first) second

/-! **Renumbering arrays.** A list of pairs gives the arrays of a claim _other numbers_: each that is the first of a pair becomes the second. -/
def Script.renumbered (numbers : List (ℕ × ℕ)) (c : KL.Claim) :
    KL.Claim :=
  let new (i : ℕ) := (numbers.lookup i).getD i
  ⟨c.pending, c.terms.map fun t => ⟨t.coef, t.bound, t.fs.map fun f =>
    (match f.1 with
      | .leaf i => .leaf (new i) | .power i => .power (new i) | h => h,
    f.2)⟩⟩

/-! **Columns after the skipped ones.** If a variable runs over the columns of a code that skips $s$ of them, then $s + v$ runs over the others, for a variable $v$ of the same name whose top is $s$ less. -/
def Script.pastSkipped (O : KL.Word) (column : KL.Var) : KL.Aff :=
  form ⟨column.top - O.code.skip, column.name⟩ O.code.skip

/-! **Rules with simple conclusions.** A script cites _rules_ of inference, each with its arguments. These are not the rules for tables (`rulesOf`). The validity check of verifier descriptions checks a rule's premises, but the verifier's equations depend only on the claims among its _conclusions_. This card and the next three give these claims. For a rule that none of them lists there are none.
Six rules conclude that two arrays are equal, $a(\mathbf v) = b(\mathbf v)$.
Five conclude that an array is $0$, $a(\mathbf v) = 0$. In `cleared`, listed affine forms stand for $\mathbf v$. In `zeroMember`, the first index starts after the columns that a listed code skips (`Script.pastSkipped`).
Six conclude that an array consists of bits, $a(\mathbf v)\, a(\mathbf v) = a(\mathbf v)$.
Three conclude that listed terms add up to $0$. `byNet` lists triples that end in such terms, and concludes this of each triple whose first part is absent.
`relog`, if its first argument is false, concludes $f g = f$ for listed factors $f$ and $g$.
Three cite a _law_, which lists its own conclusions. They may give some of its arrays other numbers. -/
def Script.simpleConclusions : KL.Rule → List KL.Claim
  | .nearExact a b _ _ v _ vs _ | .unique a b _ _ _ v _ vs _ _
  | .uniqueBy a b _ _ _ v _ vs _ =>
      [equal [entry a (v :: vs)] [entry b (v :: vs)]]
  | .valueExact b a _ v _ _ w =>
      [equal [entry a [v, w]] [entry b [v, w]]]
  | .root b a vs | .exact _ (.byUnder a _ b _ _ _ vs _) =>
      [equal [entry a vs] [entry b vs]]
  | .zeroMember a O _ v _ _ w =>
      [equation [(.leaf a, [pastSkipped O v, form w])] []]
  | .cross (.byPoint a _ v w) => [equation [entry a [v, w]] []]
  | .zeroBySum a vs _ => [equation [entry a vs] []]
  | .byPowers a _ v vs => [equation [entry a (v :: vs)] []]
  | .exact _ (.cleared a _ _ index _) => [equation [(.leaf a, index)] []]
  | .refBits { T := a, rows := vs, .. } v | .binaryBits a _ v vs
  | .bitsBySum a _ v vs _ _ _ | .cross (.wordBits a _ v vs)
  | .exact _ (.chartBits a { rows := vs, .. } _ v) =>
      [equal [entry a (v :: vs), entry a (v :: vs)] [entry a (v :: vs)]]
  | .withinBits a vs => [equal [entry a vs, entry a vs] [entry a vs]]
  | .cross (.apart terms ..) | .exact _ (.lower terms)
  | .third _ (.small terms _) => [⟨[], terms⟩]
  | .third _ (.byNet _ _ _ _ _ _ sums) =>
      sums.flatMap fun s => if s.1 = none then [⟨[], s.2.2⟩] else []
  | .third _ (.relog false f _ _ g ..) => [equal (f ++ g) f]
  | .law law numbers | .granted _ _ law numbers =>
      law.gives.claims.map (renumbered numbers)
  | .forcedIs _ _ _ _ numbers earlier _ law =>
      (law.gives.claims.map (renumbered earlier)).map (renumbered numbers)
  | _ => []

/-! **Rules on sums.** The following rules conclude that an entry is a sum or another entry.
`nearIs`: $y(o, \mathbf v) = \sum_p X(p, \mathbf v) K(p, o)$.
`settingAt`, `setting` and `strictly`: $C(d, \mathbf v) = \sum_p M(d, p)\, a(p, \mathbf v)$. Where a rule lists no array $M$, the factor $[d = p]$ stands for it. `strictly` gives $C$ and $M$ by their places in two lists of arrays, read as one.
`pickPower`: $y(q)^x = \sum_p M(q, p)\, a(p)^x$.
`bitsAt`: an entry of $C$ is an entry $f$ of $b$ with first index $i$, or is $\sum_p M(d, p) f$ if the rule lists $M$, $d$ and $p$.
`valueMember`: $g(v, w) = W(v, n + w)$, for $v$ after the skipped columns (`Script.pastSkipped`). `unlap` has $n = 0$.
`caseAt` lists an entry of $a$ and numbered terms. The entry is the sum of the terms with the number $n$, with $n$ substituted for $v$ on both sides. -/
def Script.sumConclusions (rule : KL.Rule) : List KL.Claim :=
  let picks (C : ℕ) (M : Option ℕ) (a : ℕ) (d p : KL.Var)
      (vs : List KL.Var) :=
    [equation [entry C (d :: vs)] [⟨1, [p],
      [M.elim (agree (form d) (form p)) (entry · [d, p]),
        entry a (p :: vs)]⟩]]
  match rule with
  | .nearIs X _ y K p o vs _ => [equation [entry y (o :: vs)]
      [⟨1, [p], [entry X (p :: vs), entry K [p, o]]⟩]]
  | .settingAt table M C d p .. => picks C M table.T d p table.rows
  | .setting table M C d p .. => picks C M table.T d p table.rows
  | .exact _ (.strictly a table arrays more M d p) =>
      let array (i : ℕ) := (arrays ++ more).getD i 0
      picks (array table.T) (M.map array) a d p table.rows
  | .pickPower M y a x q p => [equation [(.power y, [x, form q])]
      [⟨1, [p], [entry M [q, p], (.power a, [x, form p])]⟩]]
  | .bitsAt b _ _ index C index' i listed =>
      let f : KL.Factor := (.leaf b, form i :: index)
      [equation [(.leaf C, index')] [listed.elim ⟨1, [], [f]⟩
        fun (M, d, p) => ⟨1, [p], [entry M [d, p], f]⟩]]
  | .valueMember g W O n v _ _ w =>
      [equal [(.leaf g, [pastSkipped O v, form w])]
        [(.leaf W, [pastSkipped O v, form w n])]]
  | .unlap g _ W _ O _ _ v _ _ w _ =>
      [equal [(.leaf g, [pastSkipped O v, form w])]
        [(.leaf W, [pastSkipped O v, form w])]]
  | .third _ (.caseAt a index v terms n) =>
      let put := substitute (Function.update (form ·) v (fixed n))
      [equation (put [(.leaf a, index)]) ((terms.filter (·.1 = n)).map
        fun (_, t) => ⟨t.coef, t.bound, put t.fs⟩)]
  | _ => []

/-! **Rules on digits.** The following rules concern digits and carries. Write $B_n$ for the $n$ terms $2^i b(i, \mathbf v)$ with $i < n$.
`spell`: $a(\mathbf v) = B_n$. `spellAll` has $n = 128$.
`underIs`, if it lists an array $q$: $b$ consists of bits, and $a(\mathbf v) = B_{125} + q(0)\, b(125, \mathbf v) - 2^{125} b(125, \mathbf v)$.
`carried`: $a(j) + \sum_v [j = 1 + v]\, c(v) - 256 \sum_v [j = v]\, c(v) = 0$. -/
def Script.digitConclusions (rule : KL.Rule) : List KL.Claim :=
  let bit (b i : ℕ) (vs : List KL.Var) : KL.Factor :=
    (.leaf b, fixed i :: vs.map (form ·))
  let B (b n : ℕ) (vs : List KL.Var) : List KL.Term :=
    (List.range n).map fun i => ⟨2 ^ i, [], [bit b i vs]⟩
  match rule with
  | .spell b a vs n => [equation [entry a vs] (B b n vs)]
  | .spellAll b a vs => [equation [entry a vs] (B b 128 vs)]
  | .exact (some q) (.underIs b a _ _ j vs) =>
      [equal [entry b (j :: vs), entry b (j :: vs)] [entry b (j :: vs)],
        equation [entry a vs] (B b 125 vs ++
          [⟨1, [], [(.leaf q, [fixed 0]), bit b 125 vs]⟩,
            ⟨-2 ^ 125, [], [bit b 125 vs]⟩])]
  | .exact _ (.carried c a j v _) => [⟨[], [⟨1, [], [entry a [j]]⟩,
      ⟨1, [v], [agree (form j) (form v 1), entry c [v]]⟩,
      ⟨-256, [v], [agree (form j) (form v), entry c [v]]⟩]⟩]
  | _ => []

/-! **Rules on indicators.** The following rules concern arrays that are indicators. Let $f(p)$ be an entry that depends on a variable $p$, and let $p'$ be another variable. It has _at most one $1$_ if $f(p) f(p') = [p = p'] f(p)$, and has _sum $1$_ if $\sum_p f(p) - 1 = 0$.
`hot` and `labelled` conclude both of $M(d, p)$.

`fewOnes`, `hotOnce` and `wires` conclude the first of $M(p, \mathbf v)$, of $M(\mathbf v, p)$ and of $M(\langle r, p \rangle, b)$.

`hotSum` concludes the second of $M(\mathbf v, p)$.
`hotIs`: $M(\mathbf v, p)\, a(\mathbf v) = M(\mathbf v, p) N(p)$.

`hotAlike`: entries of two arrays with the last index $p$ are equal, when both are multiplied by the same listed factors.

`isHot`: an entry of $C$ is $M(\mathbf v, p)$.
`runs`: $f = [j = j'] f$ for $f = M(\langle j, i \rangle, \langle j', i' \rangle)$.
`lotIs` takes the numbers $S$, $J_2$, $A$, $g$, $Q$, $q_0$ and $w$ of a draw by digits (`KL.Lot`), arrays $M$ and $D$, an affine form $x$ and twelve variables. With $G = \lceil A / g \rceil$, the entry $M(G \langle s, j_1, j_2, k \rangle + x, \langle s', j_1', a, j_2' \rangle)$ is
$$\sum_{h, u, t, o} [s = s'][j_1 = j_1'][j_2 = j_2'][a = g x + o][u = \langle t, o \rangle]\, D(y, \langle h, u \rangle),$$
where $y = S (q_0 + Q k + J_2 w j_1 + w j_2) + s + S x$. -/
def Script.indicatorConclusions (rule : KL.Rule) : List KL.Claim :=
  let atMostOne (f : KL.Var → KL.Factor) (p p' : KL.Var) :=
    equal [f p, f p'] [agree (form p) (form p'), f p]
  let sumOne (f : KL.Factor) (p : KL.Var) : KL.Claim :=
    ⟨[], [⟨1, [p], [f]⟩, ⟨-1, [], []⟩]⟩
  match rule with
  | .hot M d p p' | .labelled M _ d p p' _ _ =>
      [atMostOne (entry M [d, ·]) p p', sumOne (entry M [d, p]) p]
  | .fewOnes M _ p p' vs => [atMostOne (fun p => entry M (p :: vs)) p p']
  | .third _ (.hotOnce M _ vs p p') =>
      [atMostOne (fun p => entry M (vs ++ [p])) p p']
  | .third _ (.wires M _ r p p' b) =>
      [atMostOne (fun p => (.leaf M, [place [r, p], form b])) p p']
  | .third _ (.hotSum M _ vs p) => [sumOne (entry M (vs ++ [p])) p]
  | .third _ (.hotIs M a vs p N _) => [equal
      [entry M (vs ++ [p]), entry a vs] [entry M (vs ++ [p]), entry N [p]]]
  | .third _ (.hotAlike M _ _ index M' _ _ index' f p) =>
      [equal (f ++ [(.leaf M, index ++ [form p])])
        (f ++ [(.leaf M', index' ++ [form p])])]
  | .third _ (.isHot C index M _ vs p _ _) =>
      [equal [(.leaf C, index)] [entry M (vs ++ [p])]]
  | .runs M j i j' i' =>
      let f : KL.Factor := (.leaf M, [place [j, i], place [j', i']])
      [equal [f] [agree (form j) (form j'), f]]
  | .lotIs { S, J2, A, g, Q, q0, w, .. } M D _ _
      s j₁ j₂ k s' j₁' a j₂' h u t o x =>
      let times (n : ℕ) (x : KL.Aff) : KL.Aff :=
        ⟨n * x.c, x.ms.map fun m => (n * m.1, m.2)⟩
      let plus (x y : KL.Aff) : KL.Aff := ⟨x.c + y.c, x.ms ++ y.ms⟩
      let row := plus (times (A ⌈/⌉ g) (place [s, j₁, j₂, k])) x
      let y := plus ⟨q0 * S,
        [(Q * S, k), (J2 * w * S, j₁), (w * S, j₂), (1, s)]⟩ (times S x)
      [equation [(.leaf M, [row, place [s', j₁', a, j₂']])]
        [⟨1, [h, u, t, o], [agree (form s) (form s'),
          agree (form j₁) (form j₁'), agree (form j₂) (form j₂'),
          agree (form a) (plus (times g x) (form o)),
          agree (form u) (place [t, o]), (.leaf D, [y, place [h, u]])]⟩]]
  | _ => []

/-! **Computable arrays.** The terms of a computed array (`computedArray`) name views of arrays, directly or as the second number of a vector of coins. They _read_ array $i$ if they name its view $k$, which has the number $8 i + k$, for some $k < 8$ other than $5$ and $6$.
Given a list of _shown_ arrays, the verifier _can compute_ an array of one of the seven kinds if no variable occurs twice among its parameters, and the arrays that its terms read or that it names itself are shown. The terms of an exponential must not name a view with $k = 3$. -/
def Script.Computable (shown : List ℕ) (array : KL.Ghost) : Bool :=
  let views (terms : List KL.Term) : List ℕ := arraysIn terms ++
    terms.flatMap fun t => t.fs.flatMap fun f =>
      match f.1 with | .vec k | .pow k _ | .bit k _ => [k.2] | _ => []
  let reads (terms : List KL.Term) : List ℕ :=
    ((views terms).filter (· % 8 ∉ [5, 6])).map (· / 8)
  match array with
  | .sum vs terms | .sumG vs terms | .digits vs terms .. =>
      vs.Nodup ∧ reads terms ⊆ shown
  | .exp vs terms =>
      vs.Nodup ∧ reads terms ⊆ shown ∧ ∀ i ∈ views terms, i % 8 ≠ 3
  | .residue i vs terms => vs.Nodup ∧ i :: reads terms ⊆ shown
  | .bits i _ => i ∈ shown
  | .inverse i j _ => i ∈ shown ∧ j ∈ shown
  | _ => false

/-! **The state of a script.** A _state_ consists of the arrays that are shown to the verifier, the claims that are _known_, and lists of _open_ claims, one for each _branch_. -/
structure Script.State where
  shown : List ℕ
  known : List KL.Claim
  branches : List (List KL.Claim)

/-! **The effect of a move.** A _script_ is a list of _moves_. Each changes the state as follows, and moves that aren't listed leave it as it is. The conclusions of a rule are those of the four cards on rules (`Script.simpleConclusions`).
The arrays of a toss, a prover message or a query become shown. So does a defined array if the arrays of its terms are shown, and a computed one if the verifier can compute it (`Script.Computable`).

After a query to oracle $f$ with the choice $M$, its array is known to satisfy $a(s, r) = \sum_p M(s, p) f(p, r)$. After a definition, its equation is known.
`learn` makes the conclusions of a rule known, and `prove` a listed claim. `invert` makes it known that the one entry of an array times listed factors is $1$. `forget` drops listed claims and those without terms from the known ones.
Five moves act on the open claims of branch $d$.

- `assert` puts listed claims in front, and `trust` in their place.
- `pay` drops those that are conclusions of a rule, are known, or have no terms.
- `claim` takes out claim $i$, and puts it in front after a change (`Script.changed`).
- `merge` takes out claim $i$ and then claim $j$ of the rest, and puts the first in front with the terms of the second appended.
`choose` leaves one branch. If it lists no arrays, this is the first. Otherwise it lists an array $b_d$ for each branch, and some common claims. The new branch has the claim $-1 + \sum_d b_d() = 0$, the common claims, and the other claims of each branch $d$, multiplied by $b_d()$. -/
def Script.State.after (z : Script.State) (move : KL.Move) :
    Script.State :=
  let conclusions (rule : KL.Rule) :=
    simpleConclusions rule ++ sumConclusions rule ++
      digitConclusions rule ++ indicatorConclusions rule
  let without (claims gone : List KL.Claim) :=
    claims.filter fun c => c ∉ gone ∧ c.terms ≠ []
  let inBranch (d : ℕ) (f : List KL.Claim → List KL.Claim) :=
    { z with branches := z.branches.modify d f }
  match move with
  | .draw _ _ arrays _ => { z with shown := arrays.map (·.1) ++ z.shown }
  | .send a _ => { z with shown := a :: z.shown }
  | .query a f M s p r => { z with
      shown := a :: z.shown
      known := z.known ++ [equation [entry a [s, r]]
        [⟨1, [p], [entry M [s, p], entry f [p, r]]⟩]] }
  | .define a vs terms => { z with
      shown := if arraysIn terms ⊆ z.shown then a :: z.shown else z.shown
      known := z.known ++ [equation [entry a vs] terms] }
  | .ghost (.is a array) => { z with
      shown := if Computable z.shown array then a :: z.shown else z.shown }
  | .learn rule => { z with known := conclusions rule ++ z.known }
  | .prove claim _ => { z with known := z.known ++ [claim] }
  | .invert a _ f =>
      { z with known := z.known ++ [equal (entry a [] :: f) []] }
  | .forget listed => { z with known := without z.known listed.claims }
  | .assert d listed _ => inBranch d (listed.claims ++ ·)
  | .trust d listed => inBranch d fun _ => listed.claims
  | .pay d rule => inBranch d (without · (conclusions rule ++ z.known))
  | .claim d i change => inBranch d fun claims =>
      changed (claims.getD i ⟨[], []⟩) change :: claims.eraseIdx i
  | .merge d i j _ => inBranch d fun claims =>
      let c := claims.getD i ⟨[], []⟩
      let rest := claims.eraseIdx i
      ⟨c.pending, c.terms ++ (rest.getD j ⟨[], []⟩).terms⟩ ::
        rest.eraseIdx j
  | .choose b common => { z with branches :=
      if b = [] then z.branches.take 1 else
        [⟨[], ⟨-1, [], []⟩ :: b.map fun a => ⟨1, [], [entry a []]⟩⟩ ::
          common ++ (b.zip z.branches).flatMap fun (a, claims) =>
            (claims.filter (· ∉ common)).map fun c =>
              ⟨c.pending, c.terms.map (product ⟨1, [], [entry a []]⟩)⟩] }
  | _ => z

/-! **The secret in a committed matrix.** Let a committed matrix have $t$ columns in front of its secret (`formatOf`). That _array $a$ is the secret in array $b$_ is the claim $a(c, r) = b(t + c, r)$. Here $c$ runs over the secret's columns, from $0$, and $r$ over all rows, the spare ones included. -/
def Script.secretIn (H : KL.Klv.Half) (a b : ℕ) : KL.Claim :=
  let c : KL.Var := ⟨H.code.len - H.tail - 1, 0⟩
  let r : KL.Var := ⟨H.rows - 1, 1⟩
  equal [entry a [c, r]] [(.leaf b, [form c H.tail, form r])]

/-! **The state at the start of a script.** At the start of a one-time proof, the arrays $0$, $2$ and $3$ and the proof's public arrays are shown (`CommitmentFormat.start`), and with an index also the arrays $2^{24}$, $2^{24} + 5$ and $2^{24} + 6$. It is known that array $5$ is the secret in array $4$. There is a branch for each version of the verifier description's rules for tables (`KL.Part`, `rulesOf`), and no claim is open. -/
def Script.start (H : KL.Klv.Half) (proof : KL.Part)
    (indexed := false) : Script.State :=
  let lent := if indexed then [2 ^ 24, 2 ^ 24 + 5, 2 ^ 24 + 6] else []
  ⟨[0, 2, 3] ++ lent ++ proof.data.map (·.1), [secretIn H 5 4],
    proof.rules.map fun _ => []⟩

/-! **The state at the start of a batch.** A batch starts in the same way, with the weights as the secret and with its own public arrays and branches. The arrays $9$ and $10$ are shown too (`Parameters.start`), and it is known that array $12$ is the safeguard's secret in array $11$. -/
def Script.batchStart (T : KL.Klv.Papers) : Script.State :=
  let z := start T.model T.part
  ⟨[9, 10] ++ z.shown, z.known ++ [secretIn T.guard 12 11], z.branches⟩

end Statements
