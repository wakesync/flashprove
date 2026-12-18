-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RunAddr.lean: the compiler's writing with an address for each query: trees, chains, coins, searches, Strategy.run. forget gives the
compiler's own programs back.
-/
import Hide.Twin2.Addr
import Face.Hides

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler

variable {A Name α β γ : Type}

/-- The addresses of one proof: a leaf's digest, a part, a node over four leaves, a node (height from 1), the states, the coins and
other cells by toss, the tries of a proof of work. -/
inductive Ad
  | leaf (tree place : ℕ) | part (tree place index : ℕ) | four (tree index : ℕ) | node (tree height index : ℕ)
  | state (index : ℕ) | cell (toss index : ℕ) | try (work number : ℕ)
  deriving DecidableEq

instance : LawfulMonad (Addr A) := LawfulMonad.mk' _
  (id_map := fun x => Addr.bind_done x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => Addr.bind_assoc f g x)

theorem DOA.bind_done {α : Type} : ∀ p : DeterministicOracleAlgorithm α, p.bind .done = p
  | .done _ => rfl
  | .query x next => by
    have : ∀ d, (next d).bind .done = next d := fun d => DOA.bind_done (next d)
    simp only [DeterministicOracleAlgorithm.bind, this]

theorem DOA.bind_assoc {α β γ : Type} (k : α → DeterministicOracleAlgorithm β) (k' : β → DeterministicOracleAlgorithm γ) :
    ∀ p : DeterministicOracleAlgorithm α, (p.bind k).bind k' = p.bind fun r => (k r).bind k'
  | .done _ => rfl
  | .query x next => by
    have : ∀ d, ((next d).bind k).bind k' = _ := fun d => DOA.bind_assoc k k' (next d)
    simp only [DeterministicOracleAlgorithm.bind, this]

local instance : LawfulMonad DeterministicOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun x => DOA.bind_done x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => DOA.bind_assoc f g x)

theorem forget_bind (k : α → Addr A β) : ∀ p : Addr A α, (p >>= k).forget = p.forget >>= fun r => (k r).forget
  | .done _ => rfl
  | .query a x next => by
    have : ∀ d, ((next d).bind k).forget = _ := fun d => forget_bind k (next d)
    simp only [Addr.bind_eq, Addr.bind, Addr.forget, this]
    rfl

theorem forget_pure (r : α) : (pure r : Addr A α).forget = pure r := rfl

theorem forget_mapM {f : β → Addr A α} {g : β → DeterministicOracleAlgorithm α} (h : ∀ b, (f b).forget = g b) :
    ∀ l : List β, (l.mapM f).forget = l.mapM g
  | [] => rfl
  | b :: l => by
    simp only [List.mapM_cons, forget_bind, forget_pure, h, forget_mapM h l]

theorem forget_mapM_idx {f : β → ℕ → Addr A α} {g : β → DeterministicOracleAlgorithm α} (h : ∀ b n, (f b n).forget = g b) :
    ∀ (l : List β) (n : ℕ), ((l.zipIdx n).mapM fun b => f b.1 b.2).forget = l.mapM g
  | [], _ => rfl
  | b :: l, n => by
    simp only [List.zipIdx_cons, List.mapM_cons, forget_bind, forget_pure, h, forget_mapM_idx h l]

/-- The bits of an input. -/
def bits (x : Bytes) : BitString := x.flatMap fun byte => (List.range 8).map byte.toNat.testBit

def ask (a : A) (x : Bytes) : Addr A Bytes := .query a (bits x) fun d => .done (digestBytes d)

theorem forget_ask (a : A) (x : Bytes) : (ask a x).forget = FlashProve.Compiler.hash x := rfl

variable (i : Ad → A)

/-! ## Trees -/

def leafA (tree place : ℕ) (rule : LeafRule) (salt content : Bytes) : Addr A Bytes :=
  match rule with
  | .salted number padded =>
    let padding := if padded then List.replicate ((64 - content.length % 64) % 64) 0 else []
    ask (i (.leaf tree place)) (tagged 1 (content ++ padding ++ salt ++ littleEndian 4 place ++ littleEndian 2 (leafMark number place)))
  | .whole => ask (i (.leaf tree place)) content
  | .parts count => do
    let length := content.length / count
    let digests ← (List.range count).mapM fun k =>
      let part := (content.drop (length * k)).take length
      ask (i (.part tree place k)) (if part.length = 128 then part else tagged 16 part)
    ask (i (.leaf tree place)) (if count = 8 then digests.flatten else tagged 18 digests.flatten)

theorem forget_leafA (tree place : ℕ) (rule : LeafRule) (salt content : Bytes) :
    (leafA i tree place rule salt content).forget = rule.hash place salt content := by
  cases rule with
  | salted number padded => rfl
  | whole => rfl
  | parts count =>
    simp only [leafA, LeafRule.hash, forget_bind, forget_ask, forget_mapM fun k => forget_ask _ _]

def levelA (tree height : ℕ) : ℕ → List Bytes → Addr A (List Bytes)
  | k, left :: right :: rest => do pure ((← ask (i (.node tree height k)) (left ++ right)) :: (← levelA tree height (k + 1) rest))
  | _, rest => pure rest

theorem forget_levelA (tree height : ℕ) : ∀ (k : ℕ) (level : List Bytes), (levelA i tree height k level).forget = levelAbove level
  | _, [] => by simp only [levelA, levelAbove, forget_pure]
  | _, [_] => by simp only [levelA, levelAbove, forget_pure]
  | k, left :: right :: rest => by
    simp only [levelA, levelAbove, forget_bind, forget_ask, forget_pure, forget_levelA tree height (k + 1) rest]

def levelsA (tree : ℕ) : ℕ → ℕ → List Bytes → Addr A (List (List Bytes))
  | _, 0, level => pure [level]
  | up, height + 1, level => do pure (level :: (← levelsA tree (up + 1) height (← levelA i tree up 0 level)))

theorem forget_levelsA (tree : ℕ) : ∀ (height up : ℕ) (level : List Bytes), (levelsA i tree up height level).forget = levelsAbove height level
  | 0, _, _ => rfl
  | height + 1, up, level => by
    simp only [levelsA, levelsAbove, forget_bind, forget_pure, forget_levelA, forget_levelsA tree height]

def foursA (tree : ℕ) : ℕ → List Bytes → Addr A (List Bytes)
  | k, a :: b :: c :: d :: rest => do pure ((← ask (i (.four tree k)) (a ++ b ++ c ++ d)) :: (← foursA tree (k + 1) rest))
  | _, _ => pure []

theorem forget_foursA (tree : ℕ) : ∀ (k : ℕ) (level : List Bytes), (foursA i tree k level).forget = levelOfFours level
  | k, a :: b :: c :: d :: rest => by
    simp only [foursA, levelOfFours, forget_bind, forget_ask, forget_pure, forget_foursA tree (k + 1) rest]
  | _, [] | _, [_] | _, [_, _] | _, [_, _, _] => by simp only [foursA, levelOfFours, forget_pure]

def buildA (tree : ℕ) (shape : TreeShape) (leaf : Leaves) : Addr A Tree := do
  let digests ← (List.range shape.leaves).mapM fun place => leafA i tree place shape.rule (leaf place).1 (leaf place).2
  let contents (places : List ℕ) := places.flatMap fun place => (leaf place).1.take shape.rule.saltLength ++ (leaf place).2
  if shape.InFours then
    let fours ← foursA i tree 0 digests
    let levels ← levelsA i tree 1 (Nat.clog 2 fours.length) fours
    pure ⟨top levels, fun places =>
      contents places ++ ((besideInFours places).flatMap (digests.getD · (littleEndian 32 0)) ++ neighbours levels (foursAbove places))⟩
  else
    let levels ← levelsA i tree 1 (Nat.clog 2 digests.length) digests
    pure ⟨top levels, fun places => contents places ++ neighbours levels places⟩

theorem forget_buildA (tree : ℕ) (shape : TreeShape) (leaf : Leaves) : (buildA i tree shape leaf).forget = shape.build leaf := by
  simp only [buildA, TreeShape.build, forget_bind, forget_mapM fun place => forget_leafA i tree place _ _ _]
  congr 1
  funext digests
  split_ifs
  · simp only [forget_bind, forget_pure, forget_foursA, forget_levelsA, levels]
  · simp only [forget_bind, forget_pure, forget_levelsA, levels]

/-! ## The transcript -/

/-- The trees, states, tosses and proofs of work so far. -/
structure Ctr where
  (trees states tosses works : ℕ)

def chainA (k : ℕ) (state : Bytes) (label : String) (data : Bytes) : Addr A Transcript := do
  let label := label.toList.map fun letter => letter.toNat.toUInt8
  pure { state := ← ask (i (.state k)) (tagged 2 (state ++ littleEndian 4 label.length ++ label ++ data)) }

theorem forget_chainA (k : ℕ) (state : Bytes) (label : String) (data : Bytes) : (chainA i k state label data).forget = chain state label data := rfl

def flushA (t : Transcript) (c : Ctr) : Addr A (Transcript × Ctr) :=
  if t.pending = [] then pure (t, c) else do pure (← chainA i c.states t.state "m" t.pending, { c with states := c.states + 1 })

def absorbA (t : Transcript) (c : Ctr) (label : String) (data : Bytes) : Addr A (Transcript × Ctr) := do
  let (t, c) ← flushA i t c
  pure (← chainA i c.states t.state label data, { c with states := c.states + 1 })

def cellA (toss index : ℕ) (state : Bytes) : Cell → Addr A Bytes
  | .coin n => ask (i (.cell toss index)) (tagged 3 (state ++ littleEndian 8 n))
  | .place n => ask (i (.cell toss index)) (tagged 8 (state ++ littleEndian 8 n))
  | .bits stream n => ask (i (.cell toss index)) (tagged 12 (state ++ littleEndian 4 stream ++ littleEndian 8 n))

theorem forget_cellA (toss index : ℕ) (state : Bytes) (cell : Cell) : (cellA i toss index state cell).forget = cell.value state := by
  cases cell <;> rfl

def searchA (work bits : ℕ) (state : Bytes) : ℕ → ℕ → Addr A (Option ℕ)
  | 0, _ => pure none
  | tries + 1, first => do
    let test ← ask (i (.try work first)) (tagged 44 (state ++ littleEndian 8 first))
    if number test % 2 ^ bits = 0 then pure (some first) else searchA work bits state tries (first + 1)

theorem forget_searchA (work bits : ℕ) (state : Bytes) : ∀ tries first, (searchA i work bits state tries first).forget = search bits state tries first
  | 0, _ => rfl
  | tries + 1, first => by
    simp only [searchA, search, forget_bind, forget_ask]
    congr 1
    funext test
    split_ifs
    · rfl
    · exact forget_searchA work bits state tries (first + 1)

theorem forget_flushA (t : Transcript) (c : Ctr) (k : Transcript × Ctr → Addr A β) (k' : Transcript → DeterministicOracleAlgorithm β)
    (h : ∀ z, (k z).forget = k' z.1) : (flushA i t c >>= k).forget = t.flush >>= k' := by
  unfold flushA Transcript.flush
  split_ifs
  · rw [forget_bind, forget_pure, pure_bind, pure_bind, h]
  · simp only [forget_bind, forget_chainA, forget_pure, bind_assoc, pure_bind, h]

theorem forget_absorbA (t : Transcript) (c : Ctr) (label : String) (data : Bytes) (k : Transcript × Ctr → Addr A β)
    (k' : Transcript → DeterministicOracleAlgorithm β) (h : ∀ z, (k z).forget = k' z.1) :
    (absorbA i t c label data >>= k).forget = t.absorb label data >>= k' := by
  unfold absorbA Transcript.absorb
  rw [bind_assoc, bind_assoc]
  refine forget_flushA i t c _ _ fun z => ?_
  simp only [forget_bind, forget_chainA, forget_pure, bind_assoc, pure_bind, h]

/-! ## The run -/

variable [DecidableEq Name]

/-- Strategy.run with addresses. -/
def runA : Strategy Name α → Transcript → List (Name × Tree) → Bytes → Ctr → Addr A (Bytes × α)
  | .done result, _, _, file, _ => pure (file, result)
  | .message bytes next, t, trees, file, c => runA next { t with pending := t.pending ++ bytes } trees (file ++ bytes) c
  | .oracle name shape leaves next, t, trees, file, c => do
    let tree ← buildA i c.trees shape leaves
    let (t, c) ← absorbA i t c "root" tree.root
    runA next t ((name, tree) :: trees) (file ++ tree.root) { c with trees := c.trees + 1 }
  | .coins count next, t, trees, file, c => do
    let (t, c) ← flushA i t c
    let coins ← (List.range count).mapM fun j => cellA i c.tosses j t.state (Cell.coin (t.counter + j))
    runA (next coins) { t with counter := t.counter + count } trees file { c with tosses := c.tosses + 1 }
  | .draw cells next, t, trees, file, c => do
    let (t, c) ← flushA i t c
    let values ← (cells.zipIdx).mapM fun cell => cellA i c.tosses cell.2 t.state cell.1
    let (t, c) ← absorbA i t c "drawn" []
    runA (next values) t trees file { c with tosses := c.tosses + 1 }
  | .answer names places marked next, t, trees, file, c => do
    let openings := (names.filterMap (trees.lookup ·)).flatMap (·.opening places)
    let (t, c) ← if marked then absorbA i t c "open" [] else flushA i t c
    runA next t trees (file ++ openings) c
  | .work bits next, t, trees, file, c => do
    let (t, c) ← flushA i t c
    let found ← searchA i c.works bits t.state (2 ^ (bits + 9)) 0
    let nonce := littleEndian 8 (found.getD 0)
    let mark := if found = none ∧ file.length % 2 = 0 then [0] else []
    let (t, c) ← absorbA i t c "c" nonce
    runA (next found.isSome) t trees (file ++ nonce ++ mark) { c with works := c.works + 1 }

/-- **Without the addresses it is the compiler's run.** -/
theorem forget_runA : ∀ (s : Strategy Name α) (t : Transcript) (trees : List (Name × Tree)) (file : Bytes) (c : Ctr),
    (runA i s t trees file c).forget = s.run t trees file := by
  intro s
  induction s with
  | done result => intros; rfl
  | message bytes next ih => intro t trees file c; exact ih _ _ _ _
  | oracle name shape leaves next ih =>
    intro t trees file c
    simp only [runA, Strategy.run]
    rw [forget_bind, forget_buildA]
    congr 1
    funext tree
    exact forget_absorbA i _ _ _ _ _ _ fun z => ih _ _ _ _
  | coins count next ih =>
    intro t trees file c
    simp only [runA, Strategy.run]
    refine forget_flushA i _ _ _ _ fun z => ?_
    rw [forget_bind, forget_mapM fun j => forget_cellA i _ j _ _]
    congr 1
    funext coins
    exact ih _ _ _ _ _
  | draw cells next ih =>
    intro t trees file c
    simp only [runA, Strategy.run]
    refine forget_flushA i _ _ _ _ fun z => ?_
    rw [forget_bind, forget_mapM_idx (f := fun cell j => cellA i z.2.tosses j z.1.state cell) fun cell j => forget_cellA i _ j _ _]
    congr 1
    funext values
    exact forget_absorbA i _ _ _ _ _ _ fun z => ih _ _ _ _ _
  | answer names places marked next ih =>
    intro t trees file c
    simp only [runA, Strategy.run]
    cases marked
    · exact forget_flushA i _ _ _ _ fun z => ih _ _ _ _
    · exact forget_absorbA i _ _ _ _ _ _ fun z => ih _ _ _ _
  | work bits next ih =>
    intro t trees file c
    simp only [runA, Strategy.run]
    refine forget_flushA i _ _ _ _ fun z => ?_
    rw [forget_bind, forget_searchA]
    congr 1
    funext found
    exact forget_absorbA i _ _ _ _ _ _ fun z => ih _ _ _ _ _

end HashCore.Hide.Twin2
