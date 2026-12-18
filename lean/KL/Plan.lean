-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Plan.lean: the honest side as data. A plan says how a branch's prover makes its messages and why the checks pass; a view says what is uniform and what follows from it. -/
import KL.Iop
import Face.IopCompileHides
set_option linter.unusedSectionVars false
namespace KL
open Finset Function

/-- The prover's own leaves at the start of a one-time proof: the two tails, and the copy's rows. -/
abbrev tail₀ := 8
abbrev tail₁ := 9
abbrev copyVal := 10

/-- The tail as the counts of shown points see it: all of it, or the skipped entries and the two of the pad that a sample takes. -/
def Code.reach (C : Code) (T : ℕ) : ℕ := if C.skip = 0 then T else C.skip + 2
/-- The columns that the answers of a word skip: those of the two kept words, in a one-time proof. -/
def Programs.skipAt (S : Programs) : Bool → ℕ | true => 0 | false => S.code.skip

/-- cnt rows, each with T entries of τ and then the load. -/
structure Block where
  (cnt T τ load : ℕ)
deriving DecidableEq, Repr
inductive How
  | witness (of : ℕ)
  | random (slot : ℕ) (shape : List ℕ)
  | body (params : List Var) (pend : List Name) (ts : List Term)
  | coefs (k : Name) (rest : List Name) (ts : List Term) (D : ℕ)
  | binary (a : ℕ) (shape : List ℕ) (w : ℕ)
  | count (pre : List ℕ) (parts : Parts) (V top : ℕ)
  | rows (len : ℕ) (blocks : List Block)
  | eval (x w : ℕ) (i s col : Var)
  | scalars (slot top : ℕ)
  | stack (entries : List (List Term))
  | join (vs : List Var) (parts : List (ℕ × Var))
  | words (slot : ℕ) (shape : List ℕ)
  | elems (slot top : ℕ)
  | ghost (g : Ghost)
  | low (params : List Var) (ts : List Term)
  | extCoefs (now : ℕ) (k : Name) (rest : List Name) (ts : List Term) (D : ℕ)
  | extCube (now : ℕ) (ks rest : List Name) (ts : List Term) (D : ℕ)
  | extStack (now : ℕ) (entries : List (List Term))
  | lateCoefs (q now : ℕ) (k : Name) (rest : List Name) (ts : List Term) (D : ℕ)
  | lateStack (q now : ℕ) (entries : List (List Term))
  | longs (slot top n : ℕ)
  | lateMasks (q slot top n : ℕ)
  | fairStack (q now m slot n : ℕ) (entries : List (ℕ × List Term × List Term))
  | fairFlag (q slot top n : ℕ)
  | folded (w len n : ℕ)
  | foldAt (w len z skip : ℕ)
  | pairs (slot top : ℕ)
  | thirdCoefs (now : ℕ) (k : Name) (rest : List Name) (ts : List Term) (D : ℕ)
  | thirdStack (now m : ℕ) (entries : List (ℕ × List Term × List Term))
deriving DecidableEq, Repr
/-- How the copy's answers at the points z are made. -/
def Programs.answering (S : Programs) (z : ℕ) : How := let i : Var := ⟨1, 2⟩; let s : Var := ⟨S.rows - 1, 1⟩; let k := S.code.skip; let c : Var := ⟨S.code.len - 1 - k, 0⟩
  if k = 0 then .eval z copyVal i s ⟨S.code.len - 1, 0⟩ else .body [i, s] [] [⟨1, [c], [(.leaf copyVal, [shift k c, var s]), (.power z, [shift k c, var i])]⟩]
/-- The values of w's rows at the points x, from column k on. -/
def pastTerm (k x w : ℕ) (i s c : Var) : List Factor := [(.leaf w, [shift k c, var s]), (.power x, [shift k c, var i])]
/-- Ways to a true claim over E. -/
inductive Back
  | made (id : ℕ)
  | round (o : Over) (sent : List (ℕ × Term)) (a : ℕ)
  | rounds (o : Over) (sent : List (List (ℕ × Term))) (g : List Term)
  | alike (f g : Factor) (v : ℕ)
  | pick (col M f : ℕ) (q i r : Var)
  | masks (m w : ℕ) (j h : Var)
  | fair (id flag : ℕ) (coins : List (ℕ × ℕ))
  | long (w : ℕ) (j h : Var)
  | pads (id : ℕ) (coins : List (ℕ × ℕ))
  | leaves (col f M v : ℕ) (c h q j a : Var)
  | answers (id v : ℕ) (as : List Aff) (c h i : Var)
  | lives (flag ok x : ℕ) (fs : List Factor) (now : ℕ) (coins : List (ℕ × ℕ))
/-- Ways to a true claim or debt. -/
inductive Why
  | rule (P : Props) (ps : List (ℕ × ℕ))
  | infer (r : Rule)
  | prove (c : Claim) (why : List Step)
  | twin (a b : ℕ) (vs : List Var)
  | swap (c : Claim) (like : List (ℕ × ℕ × List Var))
  | seal
  | back (b : Back)
  | trust (P : Props)
/-- A leaf is made; the next move runs by itself (a round names its coefficients), or fixes a leaf that was made; something is true, hoped, or no longer needed. -/
inductive Act
  | own (id : ℕ) (how : How)
  | next (keep : Bool) (coefs : ℕ)
  | know (mine : Bool) (why : Why)
  | hope (d : Debt)
  | drop (P : Props)
/-- The acts, and a client's mask. -/
structure Plan where
  acts : List Act
  maskParams : List Var
  maskBody : List Term
def Plan.randoms (plan : Plan) : List (ℕ × ℕ × List ℕ) := plan.acts.filterMap fun | .own id (.random slot shape) => some (id, slot, shape) | _ => none
/-- Both attempts seal the same mask. -/
def Plan.sameMask (a b : Plan) : Bool := a.maskParams = b.maskParams ∧ a.maskBody = b.maskBody ∧ ∀ i ∈ ids a.maskBody, a.randoms.lookup i = b.randoms.lookup i
def Plan.hopes (plan : Plan) : List Debt := plan.acts.filterMap fun | .hope d => some d | _ => none

/-- A leaf with a bound reads only the random slots under it. -/
structure Mind where
  z : State
  left : List Move
  made : List (ℕ × How)
  dep : List (ℕ × ℕ)
  facts : List Fact
  all : Props
  mine : Props
  /-- The draws so far, each with its round. -/
  draws : List (ℕ × List ℕ × List (ℕ × ℕ × Made)) := []

def offsets (blocks : List Block) : List (ℕ × Block) := blocks.mapIdx fun j b => (((blocks.take j).map (·.cnt)).sum, b)
/-- Mask j times u, and the rest. -/
def masked (m : ℕ) (e : ℕ × List Term × List Term) : List Term := e.2.1.map (Term.times (.leaf (8 * m), [num e.1]) 1) ++ e.2.2
def maskedG (m : ℕ) (e : ℕ × List Term × List Term) : List Term := e.2.1.map (Term.times (.leaf (8 * m + 2), [num e.1]) 1) ++ e.2.2
/-- All that the entries read. -/
def readG (m : ℕ) (es : List (ℕ × List Term × List Term)) : List Term := es.flatMap fun e => one (.leaf (8 * m + 2), [num e.1]) :: e.2.1 ++ e.2.2
def lateIds (q : ℕ) (ts : List Term) : List ℕ := q :: (Ghost.sum [] ts).ids
def How.reads : How → List ℕ
  | .folded w .. => [w] | .foldAt w _ z _ => [w, z] | .pairs .. => [] | .thirdCoefs now _ rest ts _ => Claim.reads now ⟨rest, ts⟩ | .thirdStack _ m es => (Ghost.sum [] (readG m es)).ids
  | .longs .. => [] | .lateMasks q .. | .fairFlag q .. => [q] | .fairStack q _ m _ _ es => lateIds q (es.flatMap fun e => e.2.1 ++ masked m e)
  | .witness _ | .random .. => [] | .body _ _ ts | .coefs _ _ ts _ => ids ts | .binary a .. => [a] | .count _ parts V _ => V :: parts.map (·.1)
  | .rows _ blocks => blocks.flatMap fun b => [b.τ, b.load] | .eval x w .. => [x, w] | .scalars .. => [] | .stack es => ids es.flatten | .join _ parts => parts.map (·.1)
  | .words .. | .elems .. => [] | .ghost g => g.ids | .low _ ts => under (ids ts) | .extCoefs now _ rest ts _ | .extCube now _ rest ts _ => Claim.reads now ⟨rest, ts⟩ | .extStack _ es => (Ghost.sum [] es.flatten).ids
  | .lateCoefs q now _ rest ts _ => q :: Claim.reads now ⟨rest, ts⟩ | .lateStack q _ es => q :: (Ghost.sum [] es.flatten).ids
/-- Read over E, it is a word. -/
def Head.low : Head → Bool | .leaf i | .power i => i % 8 ∈ [0, 1, 5, 7] | .tie _ => true | _ => false
def Head.degIn (k : Name) : Head → ℕ | .vec j | .bit j _ => if j = k then 1 else 0 | .pow j i => if j = k then i else 0 | _ => 0
def How.ok (now slots size : ℕ) : How → Bool
  | .random slot shape => slot < slots ∧ volume shape ≤ size
  | .body ps pend ts => closedIn now ps pend ts ∧ ps.Nodup ∧ pend.Nodup
  | .coefs k rest ts D => closedIn now [] (k :: rest) ts ∧ (k :: rest).Nodup ∧ Claim.deg k.1 ⟨rest, ts⟩ ≤ D ∧ ∀ t ∈ ts, ∀ f ∈ t.fs, f.1 ≠ .vec k
  | .rows len blocks => ∀ b ∈ blocks, 0 < b.cnt ∧ b.T < len
  | .eval _ _ i s col => [i, s, col].Nodup
  | .scalars slot top => slot + top < slots ∧ 0 < size
  | .stack es => closedIn now [] [] es.flatten
  | .words slot shape => slot < slots ∧ volume shape ≤ size ∧ size ≤ 2 ^ 64
  | .elems slot top => slot + top < slots ∧ extTop < size ∧ size ≤ 2 ^ 64
  | .low ps ts => closedIn 0 ps [] ts ∧ ∀ t ∈ ts, ∀ f ∈ t.fs, f.1.low
  | .pairs slot top => slot + top < slots ∧ 2 ≤ size ∧ size ≤ 2 ^ 64
  | .thirdStack now m es => closedIn now [] [] (es.map (maskedG m)).flatten
  | .extCoefs now k rest ts D | .lateCoefs _ now k rest ts D | .thirdCoefs now k rest ts D => closedIn now [] (k :: rest) ts ∧ (k :: rest).Nodup ∧ Claim.deg k.1 ⟨rest, ts⟩ ≤ D ∧ ∀ t ∈ ts, ∀ f ∈ t.fs, f.1 ≠ .vec k
  | .extCube now ks rest ts D => closedIn now [] (ks ++ rest) ts ∧ (ks ++ rest).Nodup ∧ D < 2 ^ 32 ∧ ∀ k ∈ ks, ∀ t ∈ ts, (t.fs.map (·.1.degIn k)).sum ≤ D ∧ ∀ f ∈ t.fs, f.1 ≠ .vec k
  | .longs slot top n | .lateMasks _ slot top n | .fairFlag _ slot top n => slot + top < slots ∧ n / 64 < size ∧ size ≤ 2 ^ 64
  | .fairStack _ now m _ _ es => closedIn now [] [] (es.map (masked m)).flatten
  | .extStack now es | .lateStack _ now es => closedIn now [] [] es.flatten
  | _ => true
/-- The shape outside which the leaf is 0. -/
def How.shape : How → Option (List ℕ)
  | .random _ shape => some shape | .body ps .. => some (tops ps) | .eval _ _ i s _ => some [i.top, s.top] | .stack es => some [es.length - 1]
  | .ghost g => some g.shape | .low ps _ => some (tops ps) | .extStack _ es => some [es.length - 1, extTop] | .lateStack _ _ es => some [es.length - 1]
  | .fairStack _ _ _ _ _ es => some [es.length - 1] | .folded _ _ n => some [n - 1, 15] | .foldAt .. => some [foldTop, extTop] | .thirdStack _ _ es => some [es.length - 1, 1] | _ => none
/-- The entries are words. -/
def How.short : How → Bool | .ghost (.sum ..) | .low .. | .extStack .. | .folded .. | .foldAt .. | .thirdStack .. | .ghost (.sumG ..) | .ghost (.exp ..) => true | _ => false
def How.facts (id : ℕ) : How → List Fact
  | .binary a shape w => [.isBinary id a shape w] | .count pre parts V top => [.isCount id pre parts V top] | .ghost g => [.is id g] | _ => []
def laid (id : ℕ) (vs : List Var) : ℕ → List (ℕ × Var) → List Claim
  | _, [] => []
  | off, q :: qs => equal (.leaf id, shift off q.2 :: vs.map var) [one (leaf q.1 (q.2 :: vs))] :: laid id vs (off + (q.2.top + 1)) qs
/-- What a new leaf meets by its making. -/
def How.claims (id : ℕ) : How → List Claim
  | .body ps pend ts => [⟨pend, ⟨1, [], leaf id ps :: ones pend⟩ :: ts.map Term.neg⟩]
  | .coefs k rest ts D => [⟨rest, ts ++ (List.range (D + 1)).map fun i => ⟨-1, [], coin k i :: (.leaf id, [num i]) :: ones rest⟩⟩]
  | .rows len blocks => (offsets blocks).flatMap fun q => let r : Var := ⟨q.2.cnt - 1, 1⟩
      equal (.leaf id, [shift q.2.T ⟨len - q.2.T - 1, 0⟩, shift q.1 r]) [one (leaf q.2.load [⟨len - q.2.T - 1, 0⟩, r])] ::
      if q.2.T = 0 then [] else [equal (.leaf id, [var ⟨q.2.T - 1, 0⟩, shift q.1 r]) [one (leaf q.2.τ [⟨q.2.T - 1, 0⟩, r])]]
  | .eval x w i s col => [evaluated id x w i s col]
  | .stack es => es.mapIdx fun n ts => equal (.leaf id, [num n]) ts
  | .join vs parts => laid id vs 0 parts
  | _ => []
def Move.news : Move → List ℕ
  | .draw _ _ made _ => made.map (·.1) | .send id _ | .commit id .. | .query id .. | .define id .. => [id]
  | .ghost f => (ghostLeaf f).toList.map (·.1) | _ => []

/-- The leaf that a move may take from the plan, with its shape if it is sent. -/
def Move.takes : Move → Option (ℕ × Option (List ℕ))
  | .send id shape => some (id, some shape) | .commit id n rows => some (id, some [n - 1, rows - 1]) | .define id .. => some (id, none)
  | .ghost f => (ghostLeaf f).map (·.1, none) | _ => none
def Step.uses : Step → List Claim | .use h .. => [h] | .both a b => a.uses ++ b.uses | _ => []
/-- The term is the coin times what doesn't have it. -/
def Term.rides (k : Name) (t : Term) : Bool := coin k ∈ t.fs ∧ k ∉ names [⟨t.coef, t.bound, t.fs.erase (coin k)⟩]
def Term.strip (n : ℕ) (t : Term) : Term := ⟨t.coef, t.bound, t.fs.take (t.fs.length - n)⟩
/-- A round is right if a holds the coefficients of the terms that don't ride, and what is sent adds up to them. -/
def roundRests (a : ℕ) (c : Claim) (sent : List (ℕ × Term)) : How → Option (List Claim)
  | .coefs k rest ts D => if c.pending = k :: rest ∧ c.terms.filter (!·.rides k) = ts ∧
        ∀ q ∈ sent, q.1 ≤ D ∧ q.1 ≠ 1 ∧ q.2.fs = (q.2.strip rest.length).fs ++ ones rest ∧ ∀ j ∈ rest, j ∉ names [q.2.strip rest.length]
      then some (((List.range (D + 1)).filter (· ≠ 1)).map fun e => ⟨[], ((sent.filter (·.1 = e)).map (·.2.strip rest.length)) ++ [one (.leaf a, [num e]) (-1)]⟩) else none
  | _ => none
/-- The coins to the digits of e, lowest first. -/
def powers (D : ℕ) : List Name → ℕ → List Factor | [], _ => [] | k :: ks, e => coin k (e % (D + 1)) :: powers D ks (e / (D + 1))
def How.overs (id : ℕ) : How → List Debt
  | .low ps ts => [sure (equal (leaf (8 * id + 1) ps) ts)]
  | .extCoefs now k rest ts D => ((coefs k rest ts D).claims (8 * id + 2)).map (sure · now)
  | .extCube now ks rest ts D => [sure ⟨rest, ts ++ (List.range ((D + 1) ^ ks.length)).map fun e => ⟨-1, [], (.leaf (8 * id + 2), [num e]) :: powers D ks e ++ ones rest⟩⟩ now]
  | .extStack now es => ((stack es).claims (8 * id + 2)).map (sure · now)
  | .lateCoefs q now k rest ts D => ((coefs k rest ts D).claims (8 * id)).map (.late q ⟨[], now, ·⟩)
  | .lateStack q now es => ((stack es).claims (8 * id)).map (.late q ⟨[], now, ·⟩)
  | .thirdCoefs now k rest ts D => ((coefs k rest ts D).claims (8 * id + 2)).map (Chain.inG · now)
  | _ => []
def longTerm (w : ℕ) (j h : Var) : Term := ⟨1, [h], [leaf (8 * w) [j, h], (.power 5, [(var h).scale 64])]⟩
/-- Coins of G, with the number of coins of each leaf. -/
def isCoinG (coins : List (ℕ × ℕ)) : Factor → Bool
  | (.vec (_, k), [⟨i, []⟩]) | (.leaf k, [⟨i, []⟩]) => ∃ c ∈ coins, k = 8 * c.1 + 2 ∧ i < c.2 | (.pow k _, _) | (.bit k _, _) => ∃ c ∈ coins, k.2 = 8 * c.1 + 2 ∧ 0 < c.2 | _ => false
def ofCoinsG (coins : List (ℕ × ℕ)) : List Term → Bool | [⟨c, [], fs⟩] => (c = 1 ∨ c = -1) ∧ fs.all (isCoinG coins) | _ => false
/-- The message w at the points v. -/
def foldTerm (w v : ℕ) (c h : Var) (args : List Aff) (k : ℕ := 0) : Term := ⟨1, [c, h], [(.leaf (8 * w + 1), [shift (k / 2) c, var h]), (.power v, ⟨k, (radix [c, h]).ms⟩ :: args)]⟩
def Back.apply {φ : Type} [Membership Fact φ] [∀ (s : φ) f, Decidable (f ∈ s)] (made : ℕ → Option How) (facts : φ) : Back → Option (Props × Props)
  | .made id => (made id).map fun how => ({}, ⟨[], how.overs id⟩)
  | .round o sent a => (made a).bind fun
    | .extCoefs now k rest ts D => (roundRests (8 * a + 2) o.c sent (.coefs k rest ts D)).bind fun l => ((Step.round sent).apply now [] [] o.c).bind fun c =>
        if now = o.now then some (⟨[], .over o :: l.map (sure · now)⟩, ⟨[], [.over { o with c }]⟩) else none
    | .lateCoefs q now k rest ts D => (roundRests (8 * a) o.c sent (.coefs k rest ts D)).bind fun l => ((Step.round sent).apply now [] [] o.c).bind fun c =>
        if now = o.now then some (⟨[], .late q o :: l.map (.late q ⟨[], now, ·⟩)⟩, ⟨[], [.late q { o with c }]⟩) else none
    | .thirdCoefs now k rest ts D => (roundRests (8 * a + 2) o.c sent (.coefs k rest ts D)).bind fun l => ((Step.round sent).apply now [] [] o.c).bind fun c =>
        if now = o.now then some (⟨[], .third false o :: l.map (Chain.inG · now)⟩, ⟨[], [.third false { o with c }]⟩) else none
    | _ => none
  | .rounds o sent g => let ks := o.c.pending.take sent.length; let top := g.map (Term.inside ⟨1, [], ones ks⟩)
      ((sent.map Step.round).foldlM (Step.apply o.now [] []) ⟨o.c.pending, top ++ o.c.terms⟩).bind fun c => let left := c.terms.drop g.length
        if o.c.pending = ks ++ c.pending ∧ o.c.pending.Nodup ∧ c.terms = top ++ left ∧ ∀ k ∈ names g, k ∉ ks then some (⟨[], [.over o, .over { o with c }]⟩, ⟨[], [.over { o with c := ⟨c.pending, left⟩ }]⟩) else none
  | .alike (.leaf a, as) (.leaf b, bs) v => if v ≤ 1 then some (⟨[equal (.leaf a, as) [one (.leaf b, bs)]], []⟩, ⟨[], [sure (equal (.leaf (8 * a + v), as) [one (.leaf (8 * b + v), bs)])]⟩) else none
  | .alike .. => none
  | .pick col M f q i r => if .oneHot M (q.top + 1) (i.top + 1) ∈ facts ∧ [q, i, r].Nodup
      then some (⟨[picked col (leaf M [q, i]) f q i [r]], []⟩, ⟨[], [sure (picked (8 * col + 1) (leaf (8 * M) [q, i]) (8 * f + 1) q i [r])]⟩) else none
  | .masks m w j h => (made m).bind fun
    | .lateMasks q slot top n => if made w = some (.longs slot top n) ∧ j.top = top ∧ h.top = n / 64 ∧ j ≠ h then some ({}, ⟨[], [.late q ⟨[], 0, equal (leaf (8 * m) [j]) [longTerm w j h]⟩]⟩) else none
    | _ => none
  | .long w j h => (made w).bind fun
    | .longs _ top n => if j.top = top ∧ h.top = n / 64 ∧ j ≠ h then some ({}, ⟨[], [.ranged ⟨[longTerm w j h], 0, 2 ^ n - 1, true⟩]⟩) else none
    | _ => none
  | .fair id flag coins => match made id, made flag with
    | some (.fairStack q now m slot n es), some (.fairFlag q' slot' top n') => if [q', slot', n'] = [q, slot, n] ∧ ∀ e ∈ es, e.1 ≤ top ∧ ofCoins coins e.2.1
        then some (⟨[], .within flag [] 1 1 :: coins.map fun c => .within c.1 [c.2] 2 (2 ^ 125 + 1)⟩, ⟨[], ((How.stack (es.map (masked m))).claims (8 * id)).map (.late q ⟨[], now, ·⟩)⟩) else none
    | _, _ => none
  | .lives flag ok x fs now coins => (made flag).bind fun
    | .fairFlag q .. => (livesBy facts q ok x fs now coins).map (Prod.map (.add ⟨[], [.within flag [] 1 1]⟩) id)
    | _ => none
  | .pads id coins => (made id).bind fun
    | .thirdStack now m es => if (∀ c ∈ coins, .unitG c.1 c.2 ∈ facts) ∧ ∀ e ∈ es, ofCoinsG coins e.2.1 then some ({}, ⟨[], ((How.stack (es.map (maskedG m))).claims (8 * id + 2)).map (Chain.inG · now)⟩) else none
    | _ => none
  | .leaves col f M v c h q j a => (made f).bind fun
    | .folded w len n => if .oneHot M (q.top + 1) (a.top + 1) ∈ facts ∧ [a.top + 1, j.top, 2 * (c.top + 1), h.top] = [n, 15, len, 1] ∧ n ≤ 2 ^ 31 ∧ [c, h, q, j, a].Nodup
        then some (⟨[picked col (leaf M [q, a]) f q a [j]], [sure (equal (leaf v [q, j]) [⟨1, [a], [leaf (8 * M) [q, a], (.power 5, [var j]), (.leaf 7, [num 1, shift (2 ^ 31) a])]⟩])]⟩,
          ⟨[], [sure (equal (leaf (8 * col + 1) [q, j]) [foldTerm w v c h [var q, var j]])]⟩) else none
    | _ => none
  | .answers id v as c h i => (made id).bind fun
    | .foldAt w len z k => let b : Var := ⟨c.top - k / 2, c.name⟩; if [i.top, k + 2 * (b.top + 1), h.top, k % 2] = [foldTop, len, 1, 0] ∧ b ≠ h ∧ ∀ a ∈ as, b ∉ a.vars ∧ h ∉ a.vars
        then some (⟨[], [sure (equal (.leaf v, as) [one (leaf (8 * z + 2) [i])])]⟩, ⟨[], [sure (equal (leaf (8 * id + 2) [i]) [foldTerm w v b h as k])]⟩) else none
    | _ => none
/-- The rule that leads from what is paid to what pays it. -/
def Rule.turned : Rule → Option Rule
  | .cross (.steps false o beside xs) => some (.cross (.steps true o beside xs))
  | .cross (.merge false o b k) => some (.cross (.merge true o b k))
  | .cross (.assume o given now) => some (.cross (.assume ⟨given, now, o.c⟩ o.given o.now))
  | .cross (.settled o) => some (.cross (.assume { o with now := o.now + 1 } o.given o.now))
  | .exact q (.shared (.steps false o beside xs)) => some (.exact q (.shared (.steps true o beside xs)))
  | .exact q (.shared (.merge false o b k)) => some (.exact q (.shared (.merge true o b k)))
  | .exact q (.shared (.assume o given now)) => some (.exact q (.shared (.assume ⟨given, now, o.c⟩ o.given o.now)))
  | .exact q (.settled o) => some (.exact q (.shared (.assume { o with now := o.now + 1 } o.given o.now)))
  | .exact q (.nought back ts) => some (.exact q (.nought (!back) ts))
  | .exact q (.gate back o live flags) => some (.exact q (.gate (!back) o live flags))
  | .third q (.shared (.steps false o beside xs)) => some (.third q (.shared (.steps true o beside xs)))
  | .third q (.shared (.merge false o b k)) => some (.third q (.shared (.merge true o b k)))
  | .third q (.shared (.assume o given now)) => some (.third q (.shared (.assume ⟨given, now, o.c⟩ o.given o.now)))
  | .third q (.settled o) => some (.third q (.shared (.assume { o with now := o.now + 1 } o.given o.now)))
  | _ => none

/-- What is looked up by a leaf's number. -/
structure Look where
  made : ℕ → Option How
  dep : ℕ → Option ℕ
  fixed : ℕ → Option (List ℕ)
  oracles : List ℕ
namespace Look
variable (h : Look)
def deps (is : List ℕ) : Option ℕ := (is.mapM h.dep).map most
def reach (f : Factor) : Option ℕ := match f, h.made (f.1.ids.headD 0) with
  | (.leaf _, [a]), some (.scalars slot _) => some (slot + a.most + 1)
  | _, _ => h.deps f.1.ids
def bound (ts : List Term) : Option ℕ := ((ts.flatMap (·.fs)).mapM h.reach).map most
def reachL (f : Factor) : Option ℕ := match f, h.made (f.1.ids.headD 0 / 8) with
  | (.leaf _, [a]), some (.lateMasks q slot ..) => (h.deps [q]).map (max (slot + a.most + 1))
  | _, _ => h.deps (under f.1.ids)
/-- The bound of terms modulo q, with these coins. -/
def boundL (q : ℕ) (ks : List Name) (ts : List Term) : Option ℕ := (h.deps (q :: under (ks.map (·.2)))).bind fun a => (((ts.flatMap (·.fs)).mapM h.reachL).map most).map (max a)
def reachG (f : Factor) : Option ℕ := match f, h.made (f.1.ids.headD 0 / 8) with
  | (.leaf i, [a]), some (.pairs slot _) => if i % 8 = 2 then some (slot + a.most + 1) else none
  | _, _ => h.deps (under (f.1.ids ++ f.1.names.map (·.2)))
def boundG (ts : List Term) : Option ℕ := ((ts.flatMap (·.fs)).mapM h.reachG).map most
def needs : How → Option ℕ
  | .pairs slot top => some (slot + top + 1) | .thirdStack _ m es => h.boundG (readG m es)
  | .longs slot top _ => some (slot + top + 1) | .lateMasks q slot top _ | .fairFlag q slot top _ => (h.deps [q]).map (max (slot + top + 1))
  | .lateCoefs q now _ _ ts _ => h.boundL q ((names ts).filter (·.1 < now)) ts | .lateStack q _ es => h.boundL q (names es.flatten) es.flatten
  | .fairStack q _ m slot _ es => let ts := es.flatMap fun e => e.2.1 ++ masked m e; (h.boundL q (names ts) ts).map (max (slot + most (es.map (·.1)) + 1))
  | .random slot _ => some (slot + 1) | .scalars slot top => some (slot + top + 1) | .body _ _ ts | .coefs _ _ ts _ => h.bound ts | .stack es => h.bound es.flatten
  | .words slot _ => some (slot + 1) | .elems slot top => some (slot + top + 1)
  | how => h.deps how.reads
def newDeps : Move → List (ℕ × ℕ)
  | .draw _ _ made _ => made.map (·.1, 0) | .query id f M .. => (h.deps [f, M]).toList.map (id, ·) | .define id _ body => (h.bound body).toList.map (id, ·)
  | .ghost f => ((ghostLeaf f).bind fun q => (h.deps q.2.2).map (q.1, ·)).toList | _ => []
end Look
noncomputable section
open FlashProve FlashProve.Compiler System
open scoped Classical
variable {p : ℕ} [Big p]
/-- Each cell holds a number and a word. -/
abbrev Tape (p slots size : ℕ) : Type := Fin slots → Fin size → ZMod p × HashCore.Bf
/-- The numbers of a slot; past them, by the rest of the index, its words. -/
def tapeLeaf {slots size : ℕ} (tape : Tape p slots size) (slot : ℕ) (shape : List ℕ) : List ℕ → ZMod p := clip shape fun l =>
  if h : slot < slots ∧ flat shape l < size then (tape ⟨slot, h.1⟩ ⟨flat shape l, h.2⟩).1
  else if h : slot < slots ∧ flat shape.tail l.tail < size then ((tape ⟨slot, h.1⟩ ⟨_, h.2⟩).2.toNat : ℕ) else 0
def wordsOf (seed : List ℕ → List ℕ → ZMod p) (shape l : List ℕ) : ZMod p := seed (2 ^ 64 :: shape) (2 ^ 64 :: l)
def coefsOf {F : Type} [CommRing F] (D : ℕ) (f : F → F) : ℕ → F := if h : ∃ a : ℕ → F, ∀ x, f x = ∑ i ∈ range (D + 1), a i * x ^ i then h.choose else 0
def cubeOf {F : Type} [CommRing F] (D : ℕ) (ks : List Name) (f : Coins F → F) : ℕ → F :=
  Classical.epsilon fun a => ∀ x, f x = ∑ e ∈ range ((D + 1) ^ ks.length), a e * prodF 0 x (powers D ks e) fun _ => 0
def stacked (len : ℕ) (σ : Leaves (ZMod p)) : List Block → List ℕ → ZMod p
  | [], _ => 0
  | b :: bs, l => if l.getD 1 0 < b.cnt then joined b.T len b.cnt (σ b.τ) (σ b.load) l else stacked len σ bs (l.set 1 (l.getD 1 0 - b.cnt))
def along (σ : Leaves (ZMod p)) : List (ℕ × Var) → List ℕ → ZMod p
  | [], _ => 0
  | q :: qs, l => if l.headD 0 ≤ q.2.top then σ q.1 l else along σ qs ((l.headD 0 - (q.2.top + 1)) :: l.tail)
def past {F : Type} [Zero F] (τ : Leaves F) (now : ℕ) : Coins F := fun k => if k.1 < now then coinsAt τ k else 0
def long (n : ℕ) (a : List ℕ → ZMod p) : ℕ := ∑ h ∈ range (n + 1), (a [h]).val % 2 ^ 64 * (2 ^ 64) ^ h
/-- A number of n bits from a slot's words. -/
def longOf (n : ℕ) (seed : List ℕ → List ℕ → ZMod p) : ℕ := long (n / 64) (wordsOf seed [n / 64]) % 2 ^ n
def lowOf (shape : List ℕ) (a : List ℕ → E) : List ℕ → ZMod p := clip shape fun l => ((a l).c0.toNat : ℕ)
/-- The message of a folded tree at v; coefficient 2 e + h is word [e, h]. -/
def foldE (w : List ℕ → ZMod p) (len : ℕ) : E → E := Fold.evK len fun c => .ofNat (w [c / 2, c % 2]).val
/-- The same from coefficient k on. -/
def foldFrom (k : ℕ) (w : List ℕ → ZMod p) (len : ℕ) : E → E := Fold.evK len (Fold.past k fun c => .ofNat (w [c / 2, c % 2]).val)
/-- An element of G from a slot's words. -/
def maskG (seed : List ℕ → List ℕ → ZMod p) : Gf := pairOf (wordsOf seed [1]) []
def writeAt (w : ℕ) (shape : List ℕ) (x : List ℕ → ZMod p) : Bytes := (box shape).flatMap fun l => littleEndian w (x l).val
def columnAt (w rows : ℕ) (f : List ℕ → ZMod p) (i : ℕ) : Bytes := writeAt w [rows - 1] fun l => f (i :: l)
open Bin in
def How.val (ω : Leaves (ZMod p)) (rand : ℕ → List ℕ → List ℕ → ZMod p) (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) : How → List ℕ → ZMod p
  | .witness i => ω i
  | .random slot shape => rand slot shape
  | .body ps pend ts => bodyVal σ ρ ps pend ts
  | .coefs k rest ts D => fun l => coefsOf D (fun x => cube rest (sumT σ (fun _ => 0) ts) (update ρ k fun _ => x)) (l.headD 0)
  | .binary a shape w => binaryF (σ a) shape w
  | .count pre parts V top => countsF σ pre parts (σ V) top
  | .rows len blocks => stacked len σ blocks
  | .eval x w i s col => encoded (i.top + 1) (col.top + 1) (s.top + 1) (σ x) (σ w)
  | .scalars slot top => clip [top] fun l => rand (slot + l.headD 0) [] []
  | .stack es => clip [es.length - 1] fun l => sumT σ (fun _ => 0) (es.getD (l.headD 0) []) ρ
  | .join _ parts => along σ parts
  | .words slot shape => wordsOf (rand slot) shape
  | .elems slot top => clip [top, extTop] fun l => wordsOf (rand (slot + l.headD 0)) [extTop] l.tail
  | .ghost g => g.val σ
  | .low ps ts => lowOf (tops ps) (bodyVal (view σ) 0 ps [] ts)
  | .extCoefs now k rest ts D => store [D, extTop] fun l => coefsOf D (fun x => cube rest (sumT (view σ) (fun _ => 0) ts) (update (past (view σ) now) k fun _ => x)) (l.headD 0)
  | .extCube now ks rest ts D => store [(D + 1) ^ ks.length - 1, extTop] fun l => cubeOf D ks (fun x => cube rest (sumT (view σ) (fun _ => 0) ts) fun k => if k ∈ ks then x k else past (view σ) now k) (l.headD 0)
  | .extStack _ es => store [es.length - 1, extTop] fun l => sumT (view σ) (fun _ => 0) (es.getD (l.headD 0) []) (coinsAt (view σ))
  | .longs slot top n => clip [top, n / 64] fun l => (longOf n (rand (slot + l.headD 0)) / (2 ^ 64) ^ l.getD 1 0 % 2 ^ 64 : ℕ)
  | .lateMasks q slot top n => clip [top] fun l => (longOf n (rand (slot + l.headD 0)) % oddPart (σ q [0]) : ℕ)
  | .fairStack q _ m slot n es => let k := oddPart (σ q [0]); let τ := residues σ k; clip [es.length - 1] fun l =>
      let e := es.getD (l.headD 0) (0, [], []); let N := longOf n (rand (slot + e.1))
      if N < k * (2 ^ n / k) ∧ IsUnit (sumT τ (fun _ => 0) e.2.1 (coinsAt τ)) then (sumT τ (fun _ => 0) (masked m e) (coinsAt τ)).val else (N % k : ℕ)
  | .fairFlag q slot top n => fun _ => if largePrime (oddPart (σ q [0])) ∧ ∀ j ≤ top, longOf n (rand (slot + j)) + 2 ^ 126 ≤ 2 ^ n then 1 else 0
  | .pairs slot top => storeG [top, 1] fun l => maskG (rand (slot + l.headD 0))
  | .thirdCoefs now k rest ts D => storeG [D, 1] fun l => coefsOf D (fun x => cube rest (sumT (viewG σ) (fun _ => 0) ts) (update (past (viewG σ) now) k fun _ => x)) (l.headD 0)
  | .thirdStack _ m es => let τ := viewG σ; storeG [es.length - 1, 1] fun l => let e := es.getD (l.headD 0) (0, [], []); let u := sumT τ (fun _ => 0) e.2.1 (coinsAt τ)
      if l.headD 0 < es.length then τ (8 * m + 2) [e.1] * (if u = 0 then 1 else u) + sumT τ (fun _ => 0) e.2.2 (coinsAt τ) else 0
  | .folded w len n => lowOf [n - 1, 15] fun l => foldE (σ w) len (.ofB (Fold.pt (l.headD 0) (l.getD 1 0)))
  | .foldAt w len z k => store [foldTop, extTop] fun l => foldFrom k (σ w) len (ext (σ z) [l.headD 0])
  | .lateCoefs q now k rest ts D => let τ := residues σ (oddPart (σ q [0]))
      fun l => (coefsOf D (fun x => cube rest (sumT τ (fun _ => 0) ts) (update (past τ now) k fun _ => x)) (l.headD 0)).val
  | .lateStack q _ es => let τ := residues σ (oddPart (σ q [0])); clip [es.length - 1] fun l => (sumT τ (fun _ => 0) (es.getD (l.headD 0) []) (coinsAt τ)).val
/-- One string gives a draw's leaves and coins. -/
def Drew (G : Ground p) (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) (q : ℕ × List ℕ × List (ℕ × ℕ × Made)) : Prop :=
  ∃ c, (∀ x ∈ q.2.2, σ x.1 = x.2.2.val G.gen (rawOf q.2.1 c x.2.1)) ∧ ∀ l, ρ (q.1, l) = coinsOf p (rawOf q.2.1 c) l
def Move.draws (now : ℕ) : Move → List (ℕ × List ℕ × List (ℕ × ℕ × Made)) | .draw _ counts made _ => [(now, counts, made)] | _ => []
/-- By steps, or else at all leaves and coins. -/
def entails (now : ℕ) (beside : List Claim) (c : Claim) (why : List Step) : Bool := reduces now beside c why ∨
  ∀ (p : ℕ) [Big p] (σ : Leaves (ZMod p)) ρ, (∀ b ∈ beside, b.Holds σ ρ now) → c.Holds σ ρ now
end
namespace Mind
variable (cfg : Config) (h : Mind)
def ids : List ℕ := h.z.ids ++ h.made.map (·.1)
abbrev look : Look := ⟨(h.made.lookup ·), (h.dep.lookup ·), (h.z.fixed.lookup ·), h.z.oracles⟩
def holds (mine : Bool) : Props := h.all.add (if mine then h.mine else {})
/-- P follows from the laws, from how the leaves were made, and from what is held. -/
def Grants (mine : Bool) (P : Props) : Prop := ∀ (p : ℕ) [Big p] (G : Ground p) data ω σ rand ρ, cfg.p = p → cfg.book.OneSetting G data → cfg.book.Based G σ data →
  (∀ k i, k.1 < h.z.now → ρ k i ≠ 0 ∧ ρ k i ≠ 1) → (∀ slot shape, clip shape (rand slot shape) = rand slot shape) → (∀ q ∈ h.made, σ q.1 = q.2.val ω rand σ ρ) →
  (∀ q ∈ h.draws, Drew G σ ρ q) → (∀ f ∈ h.facts, f.Says G σ ρ) → (h.holds mine).Holds G σ ρ h.z.now → P.Holds G σ ρ h.z.now
noncomputable instance (mine P) : Decidable (h.Grants cfg mine P) := Classical.dec _
noncomputable def derive (owed : Props) (plan : Plan) (mine : Bool) : Why → Option Props
  | .trust P => if h.Grants cfg mine P then some P else none
  | .rule P ps => if P.sub owed ∧ P.names = [] ∧ reidBy ps wts = wts ∧ ∀ i ∈ P.ids, if i ∈ wts :: cfg.book.base ++ cfg.own then reidBy ps i = i ∧ i ≠ mask
      else (reidBy ps i, .witness i) ∈ h.made then some (P.reid (reidBy ps)) else none
  | .infer r => (r.apply cfg.book h.facts).bind fun q => if q.1.sub (h.holds mine) then some q.2 else none
  | .prove c why => if reduces h.z.now (h.holds mine).claims c why then some ⟨[c], []⟩ else none
  | .twin a b vs => if (h.made.lookup a).any fun how => h.made.lookup b = some how ∧ (match how with | .witness _ => true | _ => false : Bool) then some ⟨[same a b vs], []⟩ else none
  | .swap c like => if c ∈ (h.holds mine).claims ∧ (∀ q ∈ like, q.2.2.Nodup ∧ same q.2.1 q.1 q.2.2 ∈ (h.holds mine).claims) ∧
        ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ j ∈ f.1.ids, ∀ q ∈ like.lookup j, f.1 = .leaf j ∧ inShape f.2 (tops q.2)
      then some ⟨[c.reid fun j => ((like.lookup j).map (·.1)).getD j], []⟩ else none
  | .seal => if mine ∧ mask ∈ cfg.own ∧ closedIn 0 plan.maskParams [] plan.maskBody ∧ h.z.fixed.lookup mask = some (tops plan.maskParams) ∧ ∀ i ∈ KL.ids plan.maskBody, i ≠ mask ∧
        (i ∈ cfg.book.base ++ cfg.own ∨ (h.made.lookup i).any fun | .random .. => true | _ => false)
      then some ⟨[equal (leaf mask plan.maskParams) plan.maskBody], []⟩ else none
  | .back b => (b.apply (h.made.lookup ·) h.facts).bind fun q => if q.1.sub (h.holds mine) then some q.2 else none
def first (z : State) (d : ℕ) : List Claim := (z.sides[d]?.bind (·.todo.claims.head?)).toList
/-- What a move gives, each with the claims on which it rests. -/
def gains (a : ℕ) (z : State) : Move → List (Props × Props)
  | .draw _ _ made _ => [({}, ⟨[], made.flatMap fun q => q.2.2.debts q.1⟩)]
  | .query id f M s i r => if .oneHot M (s.top + 1) (i.top + 1) ∈ h.facts then [({}, ⟨[picked id (leaf M [s, i]) f s i [r]], []⟩)] else []
  | .define id params body => [({}, ⟨[equal (leaf id params) body], []⟩)]
  | .claim d i x => ((h.z.sides[d]?.bind (pull i ·.todo.claims)).bind fun q =>
      (match x with | .round sent => (h.made.lookup a).bind (roundRests a q.1 sent) | _ => some x.uses).map fun l => (⟨q.1 :: l, []⟩, ⟨first z d, []⟩)).toList
  | .merge d i j _ => ((h.z.sides[d]?.bind (pull i ·.todo.claims)).bind fun q => (pull j q.2).map fun q' => (⟨[q.1, q'.1], []⟩, ⟨first z d, []⟩)).toList
  | .learn r => (r.apply cfg.book h.facts).toList
  | .pay _ r => (r.turned.bind (·.apply cfg.book h.facts)).toList
  | .prove c why => [(⟨why.flatMap Step.uses, []⟩, ⟨[c], []⟩)]
  | .choose b _ => (b.zip h.z.sides).flatMap fun q => q.2.todo.claims.flatMap fun c =>
      [c, zero (leaf q.1 [])].map fun x => (⟨[x], []⟩, ⟨[⟨c.pending, c.terms.map (Term.times (leaf q.1 []) 1)⟩], []⟩)
  | .invert id x fs => [(⟨[equal (leaf x []) [⟨1, [], fs⟩], equal (leaf id []) [one (.power x, [num (cfg.p - 2)])]], []⟩, ⟨[⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩], []⟩)]
  | _ => []
def gained (a : ℕ) (z : State) (m : Move) (mine : Bool) : Props := ((h.gains cfg a z m).filter (·.1.sub (h.holds mine))).foldr (·.2.add ·) {}
def _root_.KL.Move.facts : Move → List Fact | .draw _ _ made _ => .tossed made :: drawFacts made | .ghost f => [f] | .define id ps _ => [.shaped id (tops ps)] | .query id _ _ s _ r => [.shaped id [s.top, r.top]] | _ => []
noncomputable def step (owed : Props) (plan : Plan) (slots size : ℕ) : Act → Option Mind
  | .own id how => (h.look.needs how).bind fun d => if id ∉ h.ids ∧ how.ok h.z.now slots size then some { h with
      made := (id, how) :: h.made, dep := (id, d) :: h.dep, facts := how.facts id ++ h.facts, all := h.all.add ⟨how.claims id, []⟩ } else none
  | .next false a => h.left.head?.bind fun m => (KL.step cfg h.z m).bind fun z => if (∀ i ∈ m.news, i ∉ h.ids) ∧ ∀ q ∈ m.takes, q.2 = none then some { h with
      z, left := h.left.tail, dep := h.look.newDeps m ++ h.dep, facts := m.facts ++ h.facts, draws := m.draws h.z.now ++ h.draws
      all := (h.gained cfg a z m false).add h.all, mine := (h.gained cfg a z m true).add h.mine } else none
  | .next true _ => h.left.head?.bind fun m => (KL.step cfg h.z m).bind fun z => m.takes.bind fun q => (h.made.lookup q.1).bind fun how =>
      if if q.2 = none then q.1 ∉ z.shown else how.shape = q.2 ∧ (width q.1 = 16 ∨ how.short) then some { h with z, left := h.left.tail } else none
  | .know mine why => (h.derive cfg owed plan mine why).bind fun P => if P.ids ⊆ h.ids ∧ (¬mine → ∀ i ∈ P.ids, i ∉ cfg.own)
      then some (if mine then { h with mine := P.add h.mine } else { h with all := P.add h.all }) else none
  | .hope d => if d.ids ⊆ h.ids ∧ ∀ i ∈ d.ids, i ∉ cfg.own then some { h with all := h.all.add ⟨[], [d]⟩ } else none
  | .drop _ => some h
/-- Every check is known to pass. -/
def complete : Bool := h.left.isEmpty ∧ ∀ c ∈ h.z.checks, c ∈ (h.holds (!c.shared cfg)).claims
end Mind

/-! ## The view -/

/-- A uniform message or entry of one, or rows of a word whose values are those of uniform polynomials with T coefficients.
For a leaf of words: all rows of a binary root, with T + 2 coefficients, or with lo = 1 a folded tree with 16 T; or element n. A told message repeats a shown leaf; it takes a spare slot. -/
inductive Item | value (id : ℕ) | rows (f lo cnt T : ℕ) | entry (id n : ℕ) | residue (id i q n : ℕ) | pair (id n : ℕ) | told (id src spare : ℕ)
deriving DecidableEq, Repr
/-- A sweep takes each shown leaf that follows from its definition or its parts. A leaf that is made, shown or not, follows from what its making reads. -/
inductive Solve | sweep | check (c : Claim) (why : List Step) (ps : List Var) (lo : ℕ) | made (id : ℕ) (how : How)
/-- It reads leaves and coins alone. -/
def How.bare : How → Bool | .body .. | .coefs .. | .stack _ => true | _ => false
/-- The same for all branches. An answer (id, f, z) is the message of f's rows at the points z. -/
structure View where
  items : List Item
  answers : List (ℕ × ℕ × ℕ)
  solve : List Solve
  maskCheck : List Var × List Term
  /-- Why the checks give the mask. -/
  maskWhy : List Step
  /-- Words with so many points beyond two, binary roots beyond one. -/
  more : List (ℕ × ℕ) := []
  /-- A proof's own words whose answers skip so many columns; folded trees count in sixteens. -/
  skips : List (ℕ × ℕ) := []
def View.skip (view : View) (f : ℕ) : ℕ := if f ∈ [given, copy] then 0 else (view.skips.lookup f).getD 0
def View.extra (view : View) (f : ℕ) : ℕ := (view.more.lookup f).getD 0
/-- What an answer takes of the word's tails. -/
def View.weight (view : View) (f : ℕ) : ℕ := (if width f = 16 then 1 else extTop + 1) * view.extra f + 2
/-- The points at which a tail of T entries may show, a of them answered past k columns: the others fit in the k, the answers behind them. -/
def padRoom (k a T : ℕ) : ℕ := if k = 0 then T else if k + a ≤ T then k + a else 0
def View.reach (view : View) (f T : ℕ) : ℕ := padRoom (view.skip f) (view.weight f * (view.answers.filter (·.2.1 = f)).length) T

def drawn (ms : List Move) : List ℕ := ms.flatMap fun | .draw _ _ made _ => made.map (·.1) | _ => []
/-- The queries: the leaf, the word, the number of places. -/
def queried (ms : List Move) : List (ℕ × ℕ × ℕ) := ms.filterMap fun | .query id f _ s _ _ => some (id, f, s.top + 1) | _ => none
def asked (ms : List Move) (f : ℕ) : ℕ := (((queried ms).filter (·.2.1 = f)).map (·.2.2)).sum
/-- Leaves that are determined, wholly or where the last index (of words, the first) is in a range. The empty range from src + 2 to 1 marks a leaf that repeats src. -/
structure Known where
  whole : List ℕ
  parts : List (ℕ × ℕ × ℕ)
def Known.reads (K : Known) (ts : List Term) : Bool := ∀ t ∈ ts, ∀ f ∈ t.fs, ∀ i ∈ f.1.ids, i ∈ K.whole ∨
  (f.1 = .leaf i ∧ width i = 16) ∧ ∃ a ∈ f.2.getLast?, ∃ q ∈ K.parts, q.1 = i ∧ q.2.1 ≤ a.c ∧ a.most < q.2.2
def Known.fill (z : State) (K : Known) (id : ℕ) : Known :=
  if (∃ q ∈ K.parts, q.1 = id ∧ q.2.2 = 1 ∧ 2 ≤ q.2.1 ∧ q.2.1 - 2 ∈ K.whole) ∨ id ∈ z.shown ∧ (z.fixed.lookup id).any fun s => (if width id = 16 then s.getLast? else s.head?).any fun top => ∀ r ≤ top, ∃ q ∈ K.parts, q.1 = id ∧ q.2.1 ≤ r ∧ r < q.2.2 then { K with whole := id :: K.whole } else K
def Known.pass (z : State) (K : Known) : Move → Known
  | .define id _ body => if id ∈ z.shown ∧ K.reads body then { K with whole := id :: K.whole } else K
  | .send id _ | .query id .. => K.fill z id
  | .ghost (.is id g) => if id ∈ z.shown ∧ g.ids ⊆ K.whole then { K with whole := id :: K.whole } else K
  | _ => K
noncomputable def Known.step (cfg : Config) (ms : List Move) (z : State) (K : Known) : Solve → Option Known
  | .sweep => some (ms.foldl (Known.pass z) (K.fill z givenAns))
  | .check c why ps lo => match c.terms with
    | ⟨a, [], [(.leaf id, args)]⟩ :: rest => if (id ∈ z.shown ∧ c.pending = []) ∧ entails z.now (z.checks.filter (·.shared cfg)) c why ∧ (a = 1 ∨ a = -1) ∧ ps.Nodup ∧ K.reads rest then
        if args = ps.map var ∧ z.fixed.lookup id = some (tops ps) then some { K with whole := id :: K.whole } else ps.getLast?.bind fun v =>
        if args = ps.dropLast.map var ++ [shift lo v] ∧ (z.fixed.lookup id).any fun s => (s ≠ [] ∧ width id = 16) ∧ s.dropLast = tops ps.dropLast
        then some { K with parts := (id, lo, lo + v.top + 1) :: K.parts } else none else none
    | _ => none
  | .made id how => if how.bare ∧ how.reads ⊆ K.whole then some { K with whole := id :: K.whole } else none

/-- The rows of which a word is the code word, with their length. -/
def Look.rowsOf (S : Programs) (batch : Bool) (h : Look) (f : ℕ) : Option (ℕ × ℕ × List Block) :=
  if f = given then (if batch then none else some (givenVal, S.code.len, [⟨S.rows, S.tail, tail₀, wts⟩]))
  else if f = copy then (if batch then none else some (copyVal, S.code.len, [⟨S.rows, S.tail, tail₁, wts⟩]))
  else (h.made f).bind fun
    | .eval x w i s col => (h.made w).bind fun
      | .rows len blocks => if x = dom ∧ (f ∈ h.oracles ∧ width f = 16) ∧ h.fixed f = some [i.top, s.top] ∧ len = col.top + 1 ∧ (blocks.map (·.cnt)).sum = s.top + 1
          then some (w, len, blocks) else none
      | _ => none
    | _ => none
/-- The rows of a binary root. -/
def Look.rootOf (h : Look) (f : ℕ) : Option (ℕ × ℕ × Block) := (h.made f).bind fun
  | .low [i, r] [⟨1, [c], (.leaf u, a) :: fs⟩] => (h.made (u / 8)).bind fun
    | .rows len [b] => if (.leaf u, a) :: fs = [leaf (8 * (u / 8) + 1) [c, r], leaf 7 [c, i]] ∧ [c, i, r].Nodup ∧ h.fixed f = some [i.top, r.top] ∧ len = c.top + 1 ∧ b.cnt = r.top + 1
        then some (u / 8, len, b) else none
    | _ => none
  | _ => none
/-- The message of a folded tree, its length, and the tail's leaf and last pair, and the load. -/
def Look.foldOf (h : Look) (f : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) := (h.made f).bind fun
  | .folded w len n => (h.made w).bind fun
    | .join _ [a, b] => if h.fixed f = some [n - 1, 15] ∧ 2 * (a.2.top + 1) ≤ len then some (w, len, a.1, a.2.top, b.1) else none
    | _ => none
  | _ => none
def Look.reachE (h : Look) (f : Factor) : Option ℕ := match f, h.made (f.1.ids.headD 0 / 8) with
  | (.leaf i, [a]), some (.elems slot _) => if i % 8 = 2 then some (slot + a.most + 1) else none
  | _, _ => h.deps (under (f.1.ids ++ f.1.names.map (·.2)))
/-- An element that begins with a random one. -/
def Look.leadE (h : Look) : List Term → Option (ℕ × ℕ)
  | ⟨1, [], [(.leaf u, [⟨j, []⟩])]⟩ :: rest => (h.made (u / 8)).bind fun
    | .elems slot top => if u % 8 = 2 ∧ j ≤ top then (((rest.flatMap (·.fs)).mapM h.reachE).map most).map (slot + j, ·) else none
    | _ => none
  | _ => none
def Look.slotOf (h : Look) (x : ℕ) (shape : List ℕ) : Option ℕ := (h.made x).bind fun | .random slot s => if s = shape then some slot else none | _ => none
/-- A number that begins with a random one, alone or times r ^ 2 - r. -/
def Look.lead (h : Look) (ts : List Term) : Option (ℕ × ℕ) :=
  let at' (x j : ℕ) (rest : List Term) : Option (ℕ × ℕ) := (h.made x).bind fun | .scalars slot top => if j ≤ top then (h.bound rest).map (slot + j, ·) else none | _ => none
  match ts with
  | ⟨1, [], [(.leaf x, [⟨j, []⟩])]⟩ :: rest => at' x j rest
  | ⟨1, [], [(.pow k 2, []), (.leaf x, [⟨j, []⟩])]⟩ :: u :: rest => if u = ⟨-1, [], [coin k, (.leaf x, [num j])]⟩ then at' x j rest else none
  | _ => none
/-- The slot that covers an item, and the bound of the rest of it. -/
def Look.cover (S : Programs) (batch : Bool) (h : Look) : Item → Option (ℕ × ℕ)
  | .value id => (h.made id).bind fun how => if h.fixed id ≠ how.shape then none else match how with
    | .random slot _ => some (slot, 0)
    | .body [] [] ts => h.lead ts
    | .body ps [] (⟨1, [], [(.leaf x, args)]⟩ :: rest) => if args = ps.map var then (h.slotOf x (tops ps)).bind fun slot => (h.bound rest).map (slot, ·) else none
    | _ => none
  | .residue id i q n => (h.made id).bind fun
    | .fairStack q' _ m slot n' es => es[i]?.bind fun e => (h.made m).bind fun
      | .lateMasks q'' slot' top n'' => if [q', q'', n', n'', slot'] = [q, q, n, n, slot] ∧ e.1 ≤ top then (h.boundL q (names (e.2.1 ++ e.2.2)) (e.2.1 ++ e.2.2)).map (slot + e.1, ·) else none
      | _ => none
    | _ => none
  | .told id src spare => (h.made id).bind fun
    | .body ps [] ts => if ts = [one (leaf src ps)] ∧ h.fixed id = some (tops ps) then (h.slotOf spare []).map (·, 0) else none
    | _ => none
  | .pair id n => (h.made id).bind fun
    | .thirdStack _ m es => es[n]?.bind fun e => (h.made m).bind fun
      | .pairs slot top => if e.1 ≤ top then (h.boundG (e.2.1 ++ e.2.2)).map (slot + e.1, ·) else none
      | _ => none
    | _ => none
  | .entry id n => (h.made id).bind fun
    | .stack es => if width id = 16 then es[n]?.bind h.lead else none | .extStack _ es => if width id = 16 then none else es[n]?.bind h.leadE | _ => none
  | .rows f lo cnt T => if width f ≠ 16 then if lo = 1 then (h.foldOf f).bind fun q => (h.made q.2.2.1).bind fun
      | .words slot s => if s = [8 * T - 1, 1] ∧ q.2.2.2.1 + 1 = 8 * T ∧ cnt = 16 then (h.deps [q.2.2.2.2]).map (slot, ·) else none
      | _ => none
    else (h.rootOf f).bind fun q => (h.made q.2.2.τ).bind fun
      | .words slot s => if s = [T + 1, cnt - 1] ∧ q.2.2.cnt = cnt ∧ q.2.2.T = T + 2 ∧ T + 2 ≤ 2 ^ 32 ∧ q.2.1 ≤ 2 ^ 32 then (h.deps [q.2.2.load]).map (slot, ·) else none
      | _ => none
    else (h.rowsOf S batch f).bind fun q => ((offsets q.2.2).lookup lo).bind fun b =>
      if b.cnt = cnt ∧ b.T = T ∧ 0 < T then (h.slotOf b.τ [T - 1, cnt - 1]).bind fun slot => (h.deps [b.load]).map (slot, ·) else none
/-- The plan makes these leaves as the view says, or leaves them to their definition. -/
def Look.makes (h : Look) (ms : List Move) (view : View) : Bool := view.solve.all fun
  | .made id how => h.made id = some how ∨ h.made id = none ∧ ms.any fun | .define i ps ts => i = id ∧ how = .body ps [] ts | _ => false
  | _ => true
/-- The answers are the rows' values, and every item has a slot of its own, over all that the rest of it reads. -/
def Look.hides (S : Programs) (batch : Bool) (h : Look) (view : View) : Bool :=
  (∀ q ∈ view.answers, if width q.2.1 ≠ 16 then (h.foldOf q.2.1).any (fun r => h.made q.1 = some (.foldAt r.1 r.2.1 q.2.2 (16 * view.skip q.2.1))) ∨ (view.answers.filter (·.2.1 = q.2.1)).length ≤ 1 ∧ (h.rootOf q.2.1).any fun r => (h.made q.1).any fun
    | .ghost (.sum [s] [⟨1, [c], fs⟩]) => fs = [leaf (8 * r.1 + 1) [c, s], (.leaf (8 * q.2.2 + 4), [var c, num 0])] ∧ c ≠ s ∧ c.top + 1 = r.2.1 ∧ s.top + 1 = r.2.2.cnt ∧ view.extra q.2.1 = 0 ∧ view.skip q.2.1 = 0
    | .ghost (.sum [s] [⟨1, [j, u, c], fs⟩]) => let k := view.skip q.2.1
        fs = [(.tie 0, [var s, radix [j, u]]), (.leaf (8 * r.1 + 1), [shift k c, var u]), (.leaf (8 * q.2.2 + 4), [shift k c, var j])] ∧ [s, j, u, c].Nodup ∧
        [k + (c.top + 1), u.top + 1, j.top, s.top + 1] = [r.2.1, r.2.2.cnt, view.extra q.2.1, (j.top + 1) * (u.top + 1)] ∧ 2 ^ (view.weight q.2.1 + 1).size ∣ k
    | _ => false
    else (¬batch ∧ q = (givenAns, given, givenZ) ∧ view.weight given = 2) ∨ (¬batch ∧ q.2.1 = copy ∧ view.weight copy = 2 ∧ h.made q.1 = some (S.answering q.2.2)) ∨
      (q.2.1 ∈ [given, copy] → S.skipAt batch = 0) ∧ (h.rowsOf S batch q.2.1).any fun r => (h.made q.1).any fun
    | .eval x w i s col => (x = q.2.2 ∧ w = r.1 ∧ i.top + 1 = view.weight q.2.1 ∧ col.top + 1 = r.2.1 ∧ s.top + 1 = (r.2.2.map (·.cnt)).sum) ∧ view.skip q.2.1 = 0
    | .body [i, s] [] [⟨1, [c], fs⟩] => fs = pastTerm (view.skip q.2.1) q.2.2 r.1 i s c ∧ [c, i, s].Nodup ∧ i.top + 1 = view.weight q.2.1 ∧ view.skip q.2.1 + c.top + 1 = r.2.1 ∧ s.top + 1 = (r.2.2.map (·.cnt)).sum
    | _ => false) ∧
  (view.items.mapM (h.cover S batch)).any fun covers => (∀ a ∈ covers, a.2 ≤ a.1) ∧ (covers.map (·.1)).Nodup ∧ h.makes (if batch then S.online false else (S.offline false).moves) view
/-- The parts of leaves that an item shows. -/
def Item.parts (shows : List (ℕ × ℕ × ℕ)) : Item → List (ℕ × ℕ × ℕ)
  | .rows f lo cnt _ => (shows.filter (·.2.1 = f)).map fun q => if width f ≠ 16 then (q.1, 0, 2 ^ 64) else (q.1, lo, if width q.1 = 16 then lo + cnt else 0) | .entry id n => [(id, n, n + 1)]
  | .residue id n .. => if width id = 16 then [(id, n, n + 1)] else [] | .pair id n => if width id = 16 then [] else [(id, n, n + 1)] | .told id src _ => [(id, src + 2, 1)] | _ => []
/-- The checks give the mask. -/
noncomputable def View.masked (view : View) (cfg : Config) (z : State) (shape : List ℕ) : Bool :=
  entails z.now (z.checks.filter (!·.shared cfg)) ⟨[], one (leaf mask view.maskCheck.1) :: view.maskCheck.2⟩ view.maskWhy ∧
  mask ∉ ids view.maskCheck.2 ∧ view.maskCheck.1.Nodup ∧ tops view.maskCheck.1 = shape
def View.maskedBySteps (view : View) (cfg : Config) (z : State) (shape : List ℕ) : Bool :=
  reduces z.now (z.checks.filter (!·.shared cfg)) ⟨[], one (leaf mask view.maskCheck.1) :: view.maskCheck.2⟩ view.maskWhy ∧
  mask ∉ ids view.maskCheck.2 ∧ view.maskCheck.1.Nodup ∧ tops view.maskCheck.1 = shape
theorem entails_of {now beside c why} (h : reduces now beside c why) : entails now beside c why := by simp [entails, h]
theorem View.masked_of {view : View} {cfg z shape} (h : view.maskedBySteps cfg z shape) : view.masked cfg z shape := decide_eq_true ((of_decide_eq_true h).imp_left entails_of)

/-! ## Walks along a plan -/
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
def rawAt (tosses : Tosses) (now : ℕ) (counts : List ℕ) : Raw := rawOf counts ((List.range counts.sum).map fun i => digestBytes (tosses now i))
/-- The round, the drawn leaves and the coins. -/
structure Tossed (p : ℕ) where
  now : ℕ
  leaves : Leaves (ZMod p)
  coins : Coins (ZMod p)
def Tossed.step (G : Ground p) (tosses : Tosses) (a : Tossed p) : Move → Tossed p
  | .draw _ counts made _ => ⟨a.now + 1, make G (rawAt tosses a.now counts) made a.leaves, drawAt a.coins a.now (coinsOf p (rawAt tosses a.now counts))⟩
  | _ => a
def tossed (G : Ground p) (tosses : Tosses) (ms : List Move) : Tossed p := ms.foldl (Tossed.step G tosses) ⟨0, 0, 0⟩
/-- The leaf id shows the rows of the word f at so many points. -/
structure Showing (p : ℕ) where
  (id f count : ℕ)
  x : List ℕ → ZMod p
  /-- For a binary root: the points, how many are answered, and whether all words show. -/
  y : ℕ → E
  many : ℕ
  ans : Bool
  /-- For a folded tree: the outside points, and the leaves. -/
  four : ℕ → E
  place : ℕ → ℕ
  /-- The columns that the values leave out. -/
  skip : ℕ
/-- Answers of the two kept words skip k columns, those of the others as the view says. -/
def showings (G : Ground p) (pub : Leaves (ZMod p)) (view : View) (ms : List Move) (k : ℕ := 0) : List (Showing p) :=
  (view.answers.map fun q => ⟨q.1, q.2.1, view.weight q.2.1, pub q.2.2, fun a => Bin.ext (pub q.2.2) [min a (view.extra q.2.1)], view.extra q.2.1 + 1, true, fun a => Bin.ext (pub q.2.2) [a], 0,
    if q.2.1 ∈ [given, copy] then k else view.skip q.2.1⟩) ++
  ms.filterMap fun | .query id f M s i _ => some ⟨id, f, s.top + 1, fun l => domLeaf G [placeOf (pub M) (i.top + 1) (l.headD 0)],
      fun a => Bin.point (placeOf (pub M) (i.top + 1) a), 0, false, 0, placeOf (pub M) (i.top + 1), 0⟩ | _ => none
/-- The rows without their first k columns. -/
def beyond (k : ℕ) (w : List ℕ → ZMod p) : List ℕ → ZMod p := fun l => if k ≤ l.headD 0 then w l else 0
def rowE (w : List ℕ → ZMod p) (len r : ℕ) : E → E := Bin.enc (fun c => Bin.word (w [c, r]).val) len
def Showing.words (q : Showing p) (len cnt : ℕ) (w : List ℕ → ZMod p) : List ℕ → ZMod p :=
  if q.ans then Bin.store [q.many * cnt - 1, extTop] fun l => rowE (beyond q.skip w) len (l.headD 0 % cnt) (q.y (min (l.headD 0 / cnt) (q.count - 1))) else lowOf [q.count - 1, cnt - 1] fun l => rowE w len (l.getD 1 0) (q.y (l.headD 0))
def Showing.folds (q : Showing p) (len : ℕ) (w : List ℕ → ZMod p) : List ℕ → ZMod p :=
  if q.ans then Bin.store [foldTop, extTop] fun l => foldFrom (16 * q.skip) w len (q.four (l.headD 0)) else lowOf [q.count - 1, 15] fun l => foldE w len (.ofB (Fold.pt (q.place (l.headD 0)) (l.getD 1 0)))
def Showing.thin (q : Showing p) (lo cnt T : ℕ) (seed : List ℕ → List ℕ → ZMod p) : List ℕ → ZMod p :=
  if lo = 1 then q.folds (16 * T) (wordsOf seed [8 * T - 1, 1]) else q.words (T + 2) cnt (wordsOf seed [T + 1, cnt - 1])
/-- The leaves fit the seed of an item, which is read in a shape. -/
def Item.Fits (z : State) (all : List (Showing p)) (σ : Leaves (ZMod p)) (seed : List ℕ → List ℕ → ZMod p) : Item → Prop
  | .value id => σ id = seed ((z.fixed.lookup id).getD [])
  | .rows f lo cnt T => ∀ q ∈ all, q.f = f → if width f ≠ 16 then σ q.id = q.thin lo cnt T seed else
      ∀ l, ∀ r < cnt, σ q.id (l ++ [lo + r]) = encoded q.count T cnt q.x (beyond q.skip (seed [T - 1, cnt - 1])) (l ++ [r])
  | .entry id n => ∀ l, if width id = 16 then σ id (l ++ [n]) = seed [] l else σ id (n :: l) = wordsOf seed [extTop] l
  | .told id src _ => σ id = clip ((z.fixed.lookup id).getD []) (σ src)
  | .pair id n => ∀ l, σ id (n :: l) = storeG [1] (fun _ => maskG seed) l
  | .residue id i q n => ∀ l, σ id (l ++ [i]) = if l = [] then ((longOf n seed % oddPart (σ q [0]) : ℕ) : ZMod p) else 0
def thinRow (lo cnt T : ℕ) (seed : List ℕ → List ℕ → ZMod p) (r : ℕ) : E → E := if lo = 1 then foldE (wordsOf seed [8 * T - 1, 1]) (16 * T) else rowE (wordsOf seed [T + 1, cnt - 1]) (T + 2) r
def spotOf (lo place r : ℕ) : E := if lo = 1 then .ofB (Fold.pt place r) else Bin.point place
/-- The word at further places fits the seed too. -/
def Item.Spare (G : Ground p) (z : State) (extra : ℕ → Finset ℕ) (σ : Leaves (ZMod p)) (seed : List ℕ → List ℕ → ZMod p) : Item → Prop
  | .value _ | .entry .. | .residue .. | .pair .. | .told .. => True
  | .rows f lo cnt T => ∀ place ∈ extra f, ∀ a b, (f, [a, b]) ∈ z.fixed → place ≤ a → ∀ r < cnt,
      if width f ≠ 16 then σ f [place, r] = ((thinRow lo cnt T seed r (spotOf lo place r)).c0.toNat : ℕ) else
      σ f [place, lo + r] = evalF (fun c => seed [T - 1, cnt - 1] [c, r]) T (domLeaf G [place])
/-- The index whose counted place is r. -/
def slip (id : ℕ) (l : List ℕ) (r : ℕ) : List ℕ := if width id = 16 then l ++ [r] else r :: l
def PartAgrees (σ σ' : Leaves (ZMod p)) (q : ℕ × ℕ × ℕ) : Prop := (∀ l r, q.2.1 ≤ r → r < q.2.2 → σ q.1 (slip q.1 l r) = σ' q.1 (slip q.1 l r)) ∧
  (q.2.2 = 1 → 2 ≤ q.2.1 → σ (q.2.1 - 2) = σ' (q.2.1 - 2) → σ q.1 = σ' q.1)
def Known.Agree (K : Known) (σ σ' : Leaves (ZMod p)) : Prop :=
  (∀ i ∈ K.whole, σ i = σ' i) ∧ ∀ q ∈ K.parts, PartAgrees σ σ' q
variable {cfg : Config} {G : Ground p} {tosses : Tosses} {slots size : ℕ} {ω : Leaves (ZMod p)}
/-- The other seeds are uniform whatever the slot s holds. -/
def SeedsApart {n : ℕ} (seeds : Tape p slots size → Tape p n size) (j : Fin n) (s : Fin slots) : Prop :=
  ∀ a, (PMF.uniformOfFintype _).map (fun t => update (seeds (update t s a)) j (t s)) = PMF.uniformOfFintype _
def Lively (now : ℕ) (ρ : Coins (ZMod p)) : Prop := ∀ k : Name, k.1 < now → ρ k 0 ≠ 0 ∧ ρ k 0 ≠ 1
def Did (z : State) (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) (dr : List ℕ) : Move → Prop
  | .send id _ => id ∈ z.shown
  | .query id f M s i r => id ∈ z.shown ∧ M ∈ z.shown ∧ M ∈ dr ∧ (f, [i.top, r.top]) ∈ z.fixed ∧
      σ id = clip [s.top, r.top] fun l => σ f (placeOf (σ M) (i.top + 1) (l.headD 0) :: l.tail)
  | .define id ps body => id ∈ z.ids ∧ ids body ⊆ z.ids ∧ closedIn z.now ps [] body ∧ (id ∈ z.shown → σ id = bodyVal σ ρ ps [] body)
  | .ghost f => ∀ id g, f = .is id g → id ∈ z.ids ∧ g.ids ⊆ z.ids ∧ (id ∈ z.shown → σ id = g.val σ)
  | _ => True
section
variable {z₀ z : State} {done : List Move} {σ : Leaves (ZMod p)}
variable (cfg G tosses z₀ done z σ) in
structure Pub : Prop where
  run : run cfg done z₀ = some z
  now : z.now = (tossed G tosses done).now
  apart : z.ids.Nodup
  shown : z.shown ⊆ z.ids
  first : z₀.shown ⊆ z.shown ∧ z₀.fixed ⊆ z.fixed
  hot : ∀ M t n, .oneHot M t n ∈ z.sure → M ∈ drawn done
  draws : ∀ i ∈ drawn done, i ∈ z.ids ∧ σ i = (tossed G tosses done).leaves i
  did : ∀ m ∈ done, Did z σ (tossed G tosses done).coins (drawn done) m
  clipped : ∀ q ∈ z.fixed, q.1 ∈ z.shown → q.1 ∈ cfg.book.base ∨ clip q.2 (σ q.1) = σ q.1
end
def Same (t t' : Tape p slots size) (s : ℕ) : Prop := ∀ h : s < slots, t ⟨s, h⟩ = t' ⟨s, h⟩
variable {h : Mind} {σ₀ σ : Tape p slots size → Leaves (ZMod p)} {I : List ℕ} {S : Programs} {batch : Bool}
variable (ω h σ) in
def MadeOk (q : ℕ × How) : Prop := q.2.reads ⊆ h.ids ∧ ∃ now ρ, Lively now ρ ∧ q.2.ok now slots size ∧ ∀ t, σ t q.1 = q.2.val ω (tapeLeaf t) (σ t) ρ
variable (h σ) in
def DepOk (q : ℕ × ℕ) : Prop := q.1 ∈ h.ids ∧ ∀ t t', (∀ s < q.2, Same t t' s) → σ t q.1 = σ t' q.1
variable (ω h σ₀ σ I) in
structure Priv : Prop where
  first : ∀ i ∈ I, i ∈ h.ids ∧ ∀ t, σ t i = σ₀ t i
  made : ∀ q ∈ h.made, MadeOk ω h σ q
  dep : ∀ q ∈ h.dep, DepOk h σ q
variable (G tosses) in
/-- Leaves that read leaves and coins alone have their value at the coins so far. -/
def Timed (h : Mind) (done : List Move) (σ : Tape p slots size → Leaves (ZMod p)) : Prop :=
  ∀ q ∈ h.made, q.2.bare → ∃ now ≤ (tossed G tosses done).now, q.2.ok now slots size ∧ ∀ t, σ t q.1 = q.2.val 0 0 (σ t) (tossed G tosses done).coins
variable (G tosses) in
/-- So do definitions that ran by themselves. -/
def Ran (h : Mind) (done : List Move) (σ : Tape p slots size → Leaves (ZMod p)) : Prop :=
  ∀ id ps ts, .define id ps ts ∈ done → h.made.lookup id = none → ∀ t, σ t id = bodyVal (σ t) (tossed G tosses done).coins ps [] ts
variable (G h σ) in
def Coded (f : ℕ) (q : ℕ × ℕ × List Block) : Prop := (∀ b ∈ q.2.2, b.T < q.2.1) ∧ ∃ a, (f, [a, (q.2.2.map (·.cnt)).sum - 1]) ∈ h.z.fixed ∧
  ∀ t, σ t q.1 = stacked q.2.1 (σ t) q.2.2 ∧ σ t f = encoded (a + 1) q.2.1 (q.2.2.map (·.cnt)).sum (domLeaf G) (σ t q.1)
variable (G h σ S batch) in
/-- What the start gives. -/
structure Based : Prop where
  apart : h.z.ids.Nodup
  dom : ∀ t, σ t dom = domLeaf G
  given : ¬batch → Coded G h σ given (givenVal, S.code.len, [⟨S.rows, S.tail, tail₀, wts⟩])
  copy : ¬batch → Coded G h σ copy (copyVal, S.code.len, [⟨S.rows, S.tail, tail₁, wts⟩])
  ans : ¬batch → S.code.skip < S.code.len ∧ ∀ t, σ t givenAns = answersF S.code S.rows (σ t givenZ) (σ t givenVal)
/-- Seeds that all runs fit: uniform, also whatever the slots of the kept words hold. -/
structure Veiling (G : Ground p) (S : Programs) (batch : Bool) (z : State) (view : View) (all : List (Showing p)) (extra : Item → ℕ → Finset ℕ) (ρ : Coins (ZMod p))
    (σ₀ σ : Tape p slots size → Leaves (ZMod p)) (seeds : Tape p slots size → Tape p view.items.length size) (slot : Fin view.items.length → Fin slots) : Prop where
  even : (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _
  tails : ∀ j : Fin _, ∀ q ∈ [(given, tail₀), (copy, tail₁)], view.items[j] = .rows q.1 0 S.rows S.tail → ∀ t, σ₀ t q.2 = tapeLeaf t (slot j) [S.tail - 1, S.rows - 1]
  apart : ∀ j : Fin _, view.items[j] = .rows given 0 S.rows S.tail → SeedsApart seeds j (slot j)
  both : ∀ i j : Fin _, view.items[i] = .rows given 0 S.rows S.tail → view.items[j] = .rows copy 0 S.rows S.tail → ∀ a b,
    (PMF.uniformOfFintype _).map (fun t => update (update (seeds (update (update t (slot i) a) (slot j) b)) i (t (slot i))) j (t (slot j))) = PMF.uniformOfFintype _
  fits : ∀ t (j : ℕ) (item : Item), view.items[j]? = some item → item.Fits z all (σ t) (tapeLeaf (seeds t) j) ∧ item.Spare G z (extra item) (σ t) (tapeLeaf (seeds t) j)
  made : ∀ t id how, .made id how ∈ view.solve → how.bare → σ t id = how.val 0 0 (σ t) ρ
  copied : ¬batch → ∀ t, ∀ u ∈ all, u.f = copy → σ t u.id = encoded u.count S.code.len S.rows u.x (beyond u.skip (σ₀ t copyVal))
/-- The sizes of the kept words alone. -/
def Programs.keptSizes (S : Programs) : Programs := let none : Part := { data := [], own := [], tables := [], laws := [], rules := [] }
  { modulus := 0, code := S.code, rows := S.rows, tail := S.tail, slots := 0, classes := 0, maskShape := [], once := none, batch := none, certs := [], offline _ := ⟨[], 0, 0, 0⟩, link _ := ⟨[], 0, 0, 0⟩, online _ := [] }
/-- **Hiding by proof**: every walk from the mind h₀ to h has such seeds. -/
def Mind.Veils (h h₀ : Mind) (S : Programs) (batch : Bool) (cfg : Config) (view : View) (slots size : ℕ) (kept : List (Word × ℕ) := []) : Prop :=
  ∀ (p : ℕ) [Big p] (G : Ground p) ω (σ₀ σ : Tape p slots size → Leaves (ZMod p)) tosses pub (extra : Item → ℕ → Finset ℕ), cfg.p = p →
    (∀ q ∈ kept, ∀ t, σ₀ t q.1.f = encoded q.1.code.n q.1.code.len q.1.rows (domLeaf G) (σ₀ t q.2)) → Priv ω h σ₀ σ h₀.ids → Based G h σ S.keptSizes batch → (∀ t, Pub cfg G tosses h₀.z h.z h₀.left (σ t)) → Timed G tosses h h₀.left σ → Ran G tosses h h₀.left σ →
    (∀ t, ∀ i ∈ h₀.z.shown ++ drawn h₀.left, batch ∨ i ≠ givenAns → σ t i = pub i) →
    (∀ f lo cnt T, .rows f lo cnt T ∈ view.items → view.weight f * (view.answers.filter (·.2.1 = f)).length + asked h₀.left f + #(extra (.rows f lo cnt T) f) ≤ view.reach f T) →
    (∀ f lo cnt T, .rows f lo cnt T ∈ view.items → f ∈ [given, copy] → S.skipAt batch = 0 ∨ view.weight f * (view.answers.filter (·.2.1 = f)).length + S.skipAt batch ≤ T ∧
      asked h₀.left f + #(extra (.rows f lo cnt T) f) ≤ S.skipAt batch) →
    ∃ seeds slot, Veiling G S.keptSizes batch h.z view (showings G pub view h₀.left (S.skipAt batch)) extra (tossed G tosses h₀.left).coins σ₀ σ seeds slot
instance {h h₀ : Mind} {S batch cfg view slots size kept} : Decidable (h.Veils h₀ S batch cfg view slots size kept) := Classical.dec _
/-- Leaves that fit tosses, definitions and shared checks. -/
structure Passing (G : Ground p) (cfg : Config) (tosses : Tosses) (ms : List Move) (z : State) (view : View) (σ : Leaves (ZMod p)) : Prop where
  draws : ∀ i ∈ drawn ms, σ i = (tossed G tosses ms).leaves i
  clipped : ∀ q ∈ z.fixed, q.1 ∈ z.shown → q.1 ∈ cfg.book.base ∨ clip q.2 (σ q.1) = σ q.1
  defined : ∀ id params body, .define id params body ∈ ms → id ∈ z.shown → σ id = bodyVal σ (tossed G tosses ms).coins params [] body
  ghosts : ∀ id g, .ghost (.is id g) ∈ ms → id ∈ z.shown → σ id = g.val σ
  checks : ∀ c ∈ z.checks, c.shared cfg → c.Holds σ (tossed G tosses ms).coins z.now
  made : ∀ id how, .made id how ∈ view.solve → how.bare → σ id = how.val 0 0 σ (tossed G tosses ms).coins
  domain : σ dom = domLeaf G
/-- **By proof**: all that is shown follows. -/
def Known.Fixes (K : Known) (cfg : Config) (ms : List Move) (z : State) (view : View) : Prop := ∀ (p : ℕ) [Big p] (G : Ground p) tosses σ σ', cfg.p = p →
  K.Agree σ σ' → Passing G cfg tosses ms z view σ → Passing G cfg tosses ms z view σ' → ∀ i ∈ z.shown, σ i = σ' i
instance {K : Known} {cfg ms z view} : Decidable (K.Fixes cfg ms z view) := Classical.dec _
end

/-- Plans by attempt and branch, what the function promises of its witness beyond the rules, views of the first attempts, sizes of the tape, and how many places may show. -/
structure Plans where
  (offline online : Bool → List Plan)
  (promisedOnce promised : List Props)
  (viewOnce view : View)
  (slots size opens serves spare : ℕ)

/-- Plans also know that the index's tree holds the code word itself. -/
def Programs.told (S : Programs) (batch : Bool) : List Fact := (S.near batch).elim [] fun q => nilFact indexErrors (q.2.n - 1) (q.1 - 1) :: S.granted
namespace Plans
variable (S : Programs) (H : Plans) (batch : Bool)
def moves (second : Bool) : List Move := if batch then S.online second else (S.offline second).moves
def plan (second : Bool) (d : ℕ) : Plan := ((if batch then H.online else H.offline) second).getD d ⟨[], [], []⟩
def owed (d : ℕ) : Props := ((S.part batch).rules.getD d {}).add ((if batch then H.promised else H.promisedOnce).getD d {})
def start (second : Bool) : Mind :=
  let col : Var := ⟨S.code.len - 1, 0⟩; let r : Var := ⟨S.rows - 1, 1⟩; let rows (τ : ℕ) := How.rows S.code.len [⟨S.rows, S.tail, τ, wts⟩]
  let own := if batch then 0 else 1
  { z := S.start batch, left := moves S batch second, facts := S.told batch, mine := {}
    made := if batch then [] else [(tail₀, .random 0 [S.tail - 1, S.rows - 1]), (tail₁, .random 1 [S.tail - 1, S.rows - 1]), (copyVal, rows tail₁)]
    dep := ([dom, givenZ, wts] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base).map (·, 0) ++ [given, givenAns, givenVal].map (·, own) ++
      if batch then [] else [(tail₀, 1), (tail₁, 2), (copyVal, 2)]
    all := ⟨[S.past givenVal, evaluated given dom givenVal ⟨(S.codeAt batch).n - 1, 2⟩ r col, answered S.code.skip givenAns givenZ givenVal ⟨1, 2⟩ r col] ++
      if batch then [] else (rows tail₀).claims givenVal ++ (rows tail₁).claims copyVal, [.format]⟩ }
noncomputable def last (second : Bool) (d : ℕ) : Option Mind := let plan := H.plan batch second d
  plan.acts.foldlM (fun h a => h.step (S.cfg batch) (H.owed S batch d) plan H.slots H.size a) (start S batch second)
def viewOf : View := if batch then H.view else H.viewOnce
/-- What is shown follows from coins, items and, in a batch, the index and the copy's columns; no tail shows at more points than it has room for. -/
noncomputable def determined : Bool := let ms := moves S batch false; let z := S.last batch ms; let view := H.viewOf batch
  let first : Known := ⟨[dom, givenZ] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base ++ drawn ms ++ (if batch then givenAns :: ((queried ms).filter (·.2.1 = given)).map (·.1) else []) ++
      view.items.filterMap fun | .value id => some id | _ => none,
    view.items.flatMap (Item.parts (view.answers ++ queried ms))⟩
  ((view.solve.foldlM (Known.step (S.cfg batch) ms z) first).any (z.shown ⊆ ·.whole) ∨ first.Fixes (S.cfg batch) ms z view) ∧ (∀ q ∈ view.answers, q.2.2 ∈ givenZ :: drawn ms) ∧
  view.items.all fun
    | .rows f _ _ T => view.weight f * (view.answers.filter (·.2.1 = f)).length + asked ms f + (if f = given then H.spare else if f = copy then H.opens * H.serves else 0) ≤ view.reach f T
    | .residue _ _ q _ => q ∈ drawn ms | _ => true
/-- The answers of the two kept words fit in the pad, and their columns in the skipped entries. -/
def padded : Bool := let view := H.viewOnce
  S.code.skip = 0 ∨ view.items.all fun
    | .rows f _ _ T => f ∈ [given, copy] → view.weight f * (view.answers.filter (·.2.1 = f)).length + S.code.skip ≤ T ∧
        asked (S.offline false).moves f + (if f = given then H.spare else H.opens * H.serves) ≤ S.code.skip
    | _ => true
/-- **The kernel's yes to the honest side.** Second attempts hope for nothing. -/
noncomputable def accepts : Bool := 0 < S.tail ∧ 2 ≤ H.slots ∧ S.tail * S.rows ≤ H.size ∧ (∀ i ∈ [tail₀, tail₁, copyVal], i ∉ (S.start false).ids) ∧
  S.once.rules.length = S.batch.rules.length ∧ [.rows given 0 S.rows S.tail, .rows copy 0 S.rows S.tail] ⊆ H.viewOnce.items ∧
  ((givenAns, given, givenZ) ∈ H.viewOnce.answers ∧ H.padded S) ∧ asked (S.online false) given ≤ H.opens ∧
  H.view.masked (S.cfg true) (S.last true (S.online false)) S.maskShape ∧
  ∀ batch : Bool, determined S H batch ∧ ∀ d < S.batch.rules.length, ∀ second : Bool, (second → (H.plan batch second d).hopes = []) ∧ (H.plan batch false d).sameMask (H.plan batch second d) ∧
    (H.last S batch second d).any fun h => h.complete (S.cfg batch) ∧ (¬second → h.look.hides S batch (H.viewOf batch) ∨ h.Veils (start S batch false) S batch (S.cfg batch) (H.viewOf batch) H.slots H.size) ∧
      (¬batch → let t := S.offline second; h.made.lookup t.ans = some (S.answering t.z))
end Plans
end KL
