-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The programs for the claims on a client's reply and on its bits. Their inputs are the slot, the prompt's words, the output, the masks' bytes,
   and from register 4 on what the batch's program hands over. Their one output is the first value that passes. -/
import FV.Lower.Terms
import FV.Lower.Compile
import KL.Klv
namespace FV.Low
open KL (Claim Var)
open KL.Klv (Papers)

namespace Own

/-! ## What is handed over -/

/-- Registers of the batch's program, and what is known when they are the inputs from 4 on. -/
abbrev Handed := List Reg × Known
def handLeaf (k : Known) (s : Handed) (i : ℕ) : M Handed := do
  let leaf ← found k.leaves[i]? s!"own claims: no leaf {i}"
  match leaf with
  | .picks last top places => pure (s.1, s.2.set i (.picks last top places))
  | _ =>
    let q ← dense leaf
    pure (s.1 ++ [q.2], s.2.set i (.table q.1 (4 + s.1.length)))
def handDraw (k : Known) (s : Handed) (now : ℕ) : M Handed := do
  let q ← found k.draws[now]? s!"own claims: no draw {now}"
  pure (s.1 ++ [q.1], { s.2 with draws := s.2.draws.insert now (4 + s.1.length, q.2.1, default) })
/-- Adds what these terms read. -/
def hand (S : Papers) (k : Known) (s : Handed) (terms : List KL.Term) : M Handed := do
  let s ← ((KL.ids terms).eraseDups.filter fun i => i ∉ KL.mask :: S.own ∧ i ∉ s.2.leaves).foldlM (handLeaf k) s
  (((KL.names terms).map (·.1)).eraseDups.filter (· ∉ s.2.draws)).foldlM (handDraw k) s

/-- Adds the masks and the own leaves. -/
def owned (S : Papers) (k : Known) (leaf : String → List ℕ → M Leaf) : M Known := (KL.mask :: S.own).foldlM (init := k) fun k i =>
  k.set i <$> if i = KL.mask then pure (.raw 16 S.maskShape 3) else leaf (KL.Klv.key S i) ((S.part.own.lookup i).getD [])

/-- An instruction on the request that gives a leaf in its shape. -/
def ofRequest (shape : List ℕ) (code : ℕ) (words : List ℕ) : M Leaf := (fun r => .boxed shape (.table shape r)) <$> emit .client code [0, 1, 2] words

def spans (S : Papers) : ℕ := if S.spans = 0 then 1 else S.spans

def spotJob (width blocks : ℕ) (high low : Reg) : Job := let h : Var := ⟨blocks - 1, 0⟩; let l : Var := ⟨width - 1, 1⟩
  ⟨1, [h, l], [.of 0 [(width, h), (1, l)]], [.table high (.var h), ⟨.byte low width, [⟨0, []⟩, .var l]⟩]⟩

/-- The one-hot of the slot. Where slots are shared there are many, so its span is a byte, by which tables are looked up and not summed. -/
def spot (S : Papers) (n : ℕ) : M Leaf := let width := (spans S).gcd 256
  if 1 < width ∧ width ∣ n + 1 then do
    let block ← emit .client 7 [0, 1, 2] [width]
    let high ← emit .client 2 [block, 1, 2] [(n + 1) / width]
    let low ← emit .client 8 [0, 1, 2] []
    pure (.boxed [n] (.unlaid .F [n] [spotJob width ((n + 1) / width) high low]))
  else ofRequest [n] 2 [n + 1]

/-! ## The reply -/

theorem sum_blocks (n width : ℕ) (g : ℕ → Z) : ∑ v ∈ Finset.range (width * n), g v = ∑ h ∈ Finset.range n, ∑ l ∈ Finset.range width, g (width * h + l) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- D[t, width h + l], so that the vector over the tokens comes in two short factors. -/
def noise (rows blocks vocabulary spans width : ℕ) : Tensor where
  depth := width
  entry ν t h l := (Op.Noise.entry vocabulary spans ((ν 0).nat 0) (ν 1).nats (ν 2).nats t (width * h + l) : Z)
  times low := pure {
    rows, columns := blocks
    entry ν t h := ∑ l ∈ Finset.range width, (Op.Noise.entry vocabulary spans ((ν 0).nat 0) (ν 1).nats (ν 2).nats t (width * h + l) : Z) * (ν low).f l
    times lo hi high := emit .client 0 [0, 1, 2, high, low] (Op.Noise.words (hi + 1) (width * blocks) vocabulary spans width lo)
    times_ok _ _ _ _ := emit_ok.mono fun _ h _ lo hi => by
      rw [h, OpGroup.eval, Op.Client.eval, if_pos rfl, Op.Noise.eval_words]
      refine (((Val.f_table _ (Nat.lt_succ_of_le hi)).trans (if_neg lo.not_gt)).trans (sum_blocks ..)).trans (Finset.sum_congr rfl fun h _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl := Finset.mem_range.1 hl
      rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, mul_assoc]
      exact congrArg _ (mul_comm ..) }
  times_ok _ _ := .pure fun _ _ => rfl

def noiseJob (m : Tensor) (top blocks : ℕ) : Job := let t : Var := ⟨top, 0⟩; let h : Var := ⟨blocks - 1, 1⟩; let l : Var := ⟨m.depth - 1, 2⟩
  ⟨1, [t, h, l], [.var t, .of 0 [(m.depth, h), (1, l)]], [⟨.tensor m, [.var t, .var h, .var l]⟩]⟩

/-- Only a choice: the largest width up to 1024 at which the weights of D's columns part in all these terms. 1 always does. -/
def widthFor (S : Papers) (terms : List KL.Term) : ℕ :=
  let isD (f : KL.Factor) := f.1.ids.any fun i => i ∈ S.own ∧ KL.Klv.key S i = "D"
  let reads := terms.flatMap fun t => (t.fs.filter isD).map fun f => (t, f, Lin.ofAff (f.2.getD 1 (KL.num 0)))
  let parts (width : ℕ) := reads.all fun (t, f, column) =>
    let low : Lin := ⟨column.c % width, column.ms.filter (·.1 % width ≠ 0)⟩
    let columns := ((S.part.own.lookup (f.1.ids.headD 0)).getD []).getD 1 0 + 1
    width ∣ columns ∧ low.hi < width ∧ t.fs.all fun g => let vs := (if isD g then g.2.take 1 else g.2).flatMap (Lin.ofAff · |>.vars)
      vs.all (· ∉ low.vars) || !isD g && vs.all (· ∈ low.vars)
  ((reads.flatMap (·.2.2.ms.map (·.1.toNat))).filter fun width => width ≤ 1024 && parts width).foldl max 1

def rowKeys : List String := ["token", "next", "judged", "end", "closing"]
def clientLeaf (S : Papers) (width : ℕ) (key : String) (shape : List ℕ) : M Leaf :=
  if key = "reveal" ∨ key = "verdict" ∨ key = "" then pure (.unlaid .F shape []) else match shape with
  | [] => if key = "G" then ofRequest [] 4 [] else if key = "K" then ofRequest [] 5 [] else throw s!"own leaf {key}"
  | [n] =>
    if key = "number" then spot S n
    else if key ∈ rowKeys then ofRequest [n] 6 [n + 1, spans S, S.terms.question, S.terms.marked.toNat, rowKeys.idxOf key]
    else throw s!"own leaf {key}"
  | [n, m] =>
    if key = "D" ∧ S.terms.heats = 0 ∧ width ∣ m + 1 then
      pure (.boxed [n, m] (.unlaid .F [n, m] [noiseJob (noise (n + 1) ((m + 1) / width) S.terms.vocabulary (spans S) width) n ((m + 1) / width)]))
    else throw s!"own leaf {key}"
  | _ => throw s!"own leaf {key}"

/-- The words of Op.Client.Valid. -/
def limits (S : Papers) : List ℕ := let T := S.terms
  let rows := T.rows + (if T.question = 0 then 1 else 0) - T.question
  let most := T.prompted.elim rows (KL.Ends.promptRows T.rows - · - T.question)
  [S.classes, T.vocabulary, T.start.elim 0 (· + 1), if T.shut = 0 then most else min most (T.shut - T.added), spans S, rows,
    if S.spans = 0 then S.room[0]! else S.slots]
/-- The ways of seating requests that klv uses. -/
abbrev Seated (S : Papers) : Prop := (S.spans = 0 ↔ S.room ≠ #[]) ∧ (S.terms.prompted = none ∨ spans S = 1)

def client (S : Papers) (mine : List Claim) (k : Known) : M Reg := do
  need (Seated S) "own claims: this seating isn't supported"
  let k ← owned S k (clientLeaf S (widthFor S (mine.flatMap (·.terms))))
  let valid ← emit .client 3 [0, 1, 2] (limits S)
  let rs ← mine.mapM fun c => do
    let q ← residual k c
    need (q.2 ≤ 1) "an own claim has a free variable"
    pure q.1
  emit .client 1 (valid :: rs) [1]

/-! ## The bits -/

def openerLeaf (S : Papers) (key : String) (shape : List ℕ) : M Leaf :=
  if key = "reveal" then match shape with
    | [n] => spot S n
    | _ => throw "own leaf of the slot"
  else pure (.unlaid .F shape [])

/-- The term reads the verdict at v, from a table of all verdicts. -/
def tried (told : ℕ) (v : Var) (t : KL.Term) : KL.Term := { t with fs := t.fs.map fun f => if f.1 = .leaf told then (f.1, [KL.var v]) else f }

/-- The terms that have no factor which is 0 for the bits. -/
def forOpener (S : Papers) (terms : List KL.Term) : List KL.Term := terms.filter fun t =>
  ¬∃ i ∈ S.own, (i ≠ KL.mask ∧ i ≠ S.told ∧ KL.Klv.key S i ≠ "reveal") ∧ ∃ f ∈ t.fs, f.1 = .leaf i

/-- What the claim misses by, for each verdict. -/
def misses (S : Papers) (k : Known) (c : Claim) : M Reg := do
  let v : Var := ⟨S.verdicts - 1, (c.terms.flatMap (·.bound)).foldl (fun n u => max n (u.name + 1)) 0⟩
  need (∀ t ∈ c.terms, t.free = [] ∧ v ∉ t.bound ∧ ∀ f ∈ t.fs, f.1 ≠ .power S.told) "an own claim has a free variable, or a power of the verdict"
  let leaf ← define .F k [v] ((forOpener S c.terms).map (tried S.told v))
  let q ← dense leaf
  need (q.1 = [S.verdicts - 1]) "own claims: shape"
  pure q.2

def opener (S : Papers) (mine : List Claim) (k : Known) : M Reg := do
  need (S.told ∈ S.own ∧ S.told ≠ KL.mask ∧ 0 < S.verdicts ∧ S.verdicts ≤ 2 ^ 20) "own claims: the verdict's leaf"
  let k ← owned S k (openerLeaf S)
  let all ← const .F (List.range S.verdicts)
  let rs ← mine.mapM (misses S (k.set S.told (.table [S.verdicts - 1] all)))
  emit .client 1 rs [S.verdicts]

/-- The code for own.rs, which reads the first so many kept values. -/
def program (kept : ℕ) (m : M Reg) : M ByteArray := match (compile (4 + kept) ((fun r => ([r], ())) <$> m)).bind fun q => pack [⟨.replicate kept 0⟩, q.1] with
  | .ok code => pure code
  | .error e => throw s!"own claims: {e}"

/-- The claims that read an own leaf. -/
def mine (S : Papers) (checks : List Claim) : List Claim := checks.filter fun c => !decide (∀ i ∈ KL.ids c.terms, i ∉ KL.mask :: S.own)
end Own

/-- The registers of the batch's program that the two programs read, and their code. -/
structure OwnPrograms where
  (kept : List Reg) (client opener : ByteArray)

/-- checks are all the schedule's claims, and k is what is known at the end of its rounds. S.room is empty unless S.spans = 0. -/
def ownPrograms (S : Papers) (checks : List Claim) (k : Known) : M OwnPrograms := do
  let mine := Own.mine S checks
  let terms := mine.flatMap (·.terms)
  let first ← Own.hand S k ([], {}) (Own.forOpener S terms)
  let all ← Own.hand S k first terms
  need (first.1 <+: all.1) "own claims: order"
  let client ← Own.program all.1.length (Own.client S mine all.2)
  let opener ← Own.program first.1.length (Own.opener S mine first.2)
  pure ⟨all.1, client, opener⟩
end FV.Low
