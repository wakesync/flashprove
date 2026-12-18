-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/UnsaltedTable.lean: the law of a table of salts, and what the committers hold once the salts are drawn.
-/
import Face.Unsalted
import VerifiableInference.ManyProofs

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α β Secret Weights Safeguard Verdict : Type}

theorem drawn_bind (x : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) :
    lawOf (x >>= f) = (lawOf x).bind fun a => lawOf (f a) := by
  show (x.bind f).run _ = (x.run _).bind _
  induction x with
  | done r => exact (PMF.pure_bind r fun a => lawOf (f a)).symm
  | query i next ih => exact ih _
  | sample b next ih => exact (congrArg _ (funext ih)).trans (PMF.bind_bind _ _ _).symm

theorem drawn_pure (a : α) : lawOf (pure a) = PMF.pure a := rfl

theorem noQuery_bind {f : α → RandomizedOracleAlgorithm β} (rest : ∀ a, (f a).QueryBound 0) :
    ∀ x : RandomizedOracleAlgorithm α, x.QueryBound 0 → (x >>= f).QueryBound 0
  | .done r, _ => rest r
  | .query _ _, h => h.elim
  | .sample _ next, h => fun d => noQuery_bind rest (next d) (h d)

theorem length_of_drawBytes {length : ℕ} {salt : Bytes} (mem : salt ∈ (lawOf (drawBytes length)).support) : salt.length = length := by
  obtain ⟨value, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem
  simp [littleEndian]

/-- The law of a table over a list of indices. -/
def tableOver (length : ℕ × ℕ × ℕ → ℕ) : List (ℕ × ℕ × ℕ) → PMF Salts
  | [] => PMF.pure fun index => littleEndian (length index) 0
  | index :: rest => (tableOver length rest).bind fun table => (lawOf (drawBytes (length index))).map (Function.update table index)

/-- The law of the table of withSalts. -/
def saltLaw (trees leaves first : ℕ) : PMF Salts :=
  tableOver (fun index => if index.1 = 0 then first else 32) (List.range 8 ×ˢ List.range trees ×ˢ List.range leaves)

theorem foldrM_cons' (step : α → β → RandomizedOracleAlgorithm β) (start : β) (a : α) (l : List α) :
    (a :: l).foldrM step start = l.foldrM step start >>= step a := by
  simp only [List.foldrM, List.reverse_cons]
  generalize l.reverse = l
  induction l generalizing start with
  | nil =>
    show (step a start).bind .done = step a start
    induction step a start with
    | done r => rfl
    | query i next ih => exact congrArg _ (funext ih)
    | sample b next ih => exact congrArg _ (funext ih)
  | cons b l ih => exact (congrArg _ (funext ih)).trans (ManyProofsKit.bind_assoc _ _ _).symm

theorem drawn_withSalts (program : RandomizedOracleAlgorithm α) (trees leaves first : ℕ) :
    lawOf (withSalts program trees leaves first) = (lawOf program).bind fun a => (saltLaw trees leaves first).map (a, ·) := by
  unfold withSalts saltLaw
  generalize List.range 8 ×ˢ List.range trees ×ˢ List.range leaves = l
  rw [drawn_bind]
  refine congrArg _ (funext fun a => (drawn_bind _ _).trans (congrArg (PMF.map (a, ·)) ?_))
  induction l with
  | nil => rfl
  | cons index rest ih =>
    rw [foldrM_cons', drawn_bind, ih]
    exact congrArg _ (funext fun table => drawn_bind _ _)

theorem withSalts_noQuery {program : RandomizedOracleAlgorithm α} (h : program.QueryBound 0) (trees leaves first : ℕ) :
    (withSalts program trees leaves first).QueryBound 0 := by
  refine noQuery_bind (fun a => noQuery_bind (fun _ => by trivial) _ ?_) _ h
  generalize List.range 8 ×ˢ List.range trees ×ˢ List.range leaves = l
  induction l with
  | nil => trivial
  | cons index rest ih =>
    rw [foldrM_cons']
    exact noQuery_bind (fun _ => by exact fun _ => trivial) _ ih

theorem map_fst_withSalts (program : RandomizedOracleAlgorithm α) (trees leaves first : ℕ) :
    (lawOf (withSalts program trees leaves first)).map Prod.fst = lawOf program := by
  rw [drawn_withSalts, PMF.map_bind]
  refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_pure _)
  rw [PMF.map_comp]
  exact PMF.map_const _ _

theorem mem_withSalts {program : RandomizedOracleAlgorithm α} {trees leaves first : ℕ} {both : α × Salts} :
    both ∈ (lawOf (withSalts program trees leaves first)).support ↔
      both.1 ∈ (lawOf program).support ∧ both.2 ∈ (saltLaw trees leaves first).support := by
  rw [drawn_withSalts, PMF.mem_support_bind_iff]
  simp only [PMF.mem_support_map_iff]
  exact ⟨fun ⟨_, h, _, h', e⟩ => e ▸ ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨_, h, _, h', rfl⟩⟩

theorem length_tableOver {length index} : ∀ {l : List (ℕ × ℕ × ℕ)} {table}, table ∈ (tableOver length l).support →
    (table index).length = length index
  | [], table, mem => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem; simp [littleEndian]
  | head :: rest, table, mem => by
    obtain ⟨old, mem', mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    obtain ⟨salt, long, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
    by_cases same : index = head
    · rw [same, Function.update_self]; exact length_of_drawBytes long
    · rw [Function.update_of_ne same]; exact length_tableOver mem'

theorem mem_indices {trees leaves group tree place : ℕ} (g : group < 8) (t : tree < trees) (p : place < leaves) :
    (group, tree, place) ∈ List.range 8 ×ˢ List.range trees ×ˢ List.range leaves := by
  simp only [List.mem_product, List.mem_range]; exact ⟨g, t, p⟩

/-- Each entry of the table can be drawn again. -/
theorem tableOver_fresh {length index} : ∀ {l : List (ℕ × ℕ × ℕ)}, index ∈ l →
    tableOver length l = (tableOver length l).bind fun table => (lawOf (drawBytes (length index))).map (Function.update table index)
  | head :: rest, inside => by
    by_cases same : index = head
    · subst same
      rw [tableOver, PMF.bind_bind]
      refine congrArg _ (funext fun table => ?_)
      have twice (a : Bytes) : Function.update (Function.update table index a) index = Function.update table index :=
        funext fun b => Function.update_idem _ _ _
      rw [PMF.bind_map]
      simp only [Function.comp_def, twice, PMF.bind_const]
    · rw [tableOver]
      conv_lhs => rw [tableOver_fresh (length := length) ((List.mem_cons.1 inside).resolve_left same)]
      rw [PMF.bind_bind, PMF.bind_bind]
      refine congrArg _ (funext fun table => ?_)
      simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      rw [PMF.bind_comm]
      simp only [Function.update_comm same]

/-- What a committer holds once its salts are drawn. -/
def Held.salted (held : Held Name) (salts : Salts) : Held Name :=
  ⟨(held.anchor.1, held.anchor.2.1, held.anchor.2.1.salted held.anchor.2.2 (salts ⟨0, 0, ·⟩)),
    (held.sealed.1, held.sealed.2.1, fun place => (salts (0, 1, 0), (held.sealed.2.2 place).2)),
    fun copy => ((held.copy copy).1, (held.copy copy).2.1, (held.copy copy).2.1.salted (held.copy copy).2.2 (salts ⟨1, copy, ·⟩)),
    held.copies, held.attempts.salted salts⟩

variable {T : ServiceTypes} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}

theorem held_ifAny (salts : Salts) (string coins) : ∀ (old : Option (Committed Name Secret)) (provers : ∀ part, old = some part → part.Prover),
    ((old.map Committed.salted).pelim [] fun part mem => [(saltedIfAny salts old provers part mem).held string coins]) =
      (old.pelim [] fun part mem => [(provers part mem).held string coins]).map (·.salted salts)
  | none, _ => rfl
  | some _, _ => rfl

theorem held_ofUnsalted (honest : Honest protocol Secrets Tape Report) (trees leaves mode secrets string coins randomness) (salts : Salts) :
    (honest.ofUnsalted trees leaves).held mode secrets string coins (randomness, salts) =
      (honest.held mode secrets string coins randomness).zipIdx.map fun held => held.1.salted fun index => salts (4 * held.2 + index.1, index.2) := by
  refine (congrArg (_ :: ·) (held_ifAny _ _ _ _ _)).trans ?_
  unfold Honest.held Protocol.Committers.held
  generalize (honest.committers mode secrets randomness).safeguard = provers
  revert provers
  cases (protocol mode).safeguard <;> intro provers <;> simp <;> rfl

end FlashProve.Compiler
