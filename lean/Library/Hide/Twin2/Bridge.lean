-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Bridge.lean: from a program with addresses (Addr) to a file on fresh labels (Filed). The program at uniform labels, cut
off unless its log is clean (no address and no input twice, all addresses in S, no input known to the table or prescribed), with the log's entries laid on
the table, lies under the program's run on the table. Generic. It bounds no probability of the cut.
-/
import Hide.Twin2.Swap
import Hide.Twin2.Addr
import Hide.Twin2.DraftedI

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {A α β : Type}

/-! ## 1. A program with addresses on a table -/

theorem askL_table {T : Table} {x : BitString} {z : Digest × Table} (mem : z ∈ (HashCore.ZK.askL T x).support) : z.2 = Function.update T x (some z.1) := by
  unfold HashCore.ZK.askL at mem
  cases e : T x with
  | some d =>
    rw [e] at mem
    have q : z = (d, T) := (PMF.mem_support_pure_iff _ _).1 mem
    subst q
    exact (by rw [← e]; exact (Function.update_eq_self x T).symm)
  | none =>
    rw [e] at mem
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
    rfl

theorem onTable_forget : ∀ (p : Addr A α) (T : Table), onTable p.forget T = (lazyRun p T).map fun o => (o.1, after T o.2)
  | .done r, T => by
    simp only [lazyRun, PMF.pure_map, after]
    rfl
  | .query a x next, T => by
    show (T.answer x).bind (fun r => onTable (next r.1).forget r.2) = _
    simp only [lazyRun, PMF.map_bind, PMF.map_comp, AtStart.answer_eq, onTable_forget]
    refine bind_congr_support fun z mem => ?_
    refine congrArg (PMF.map · _) (funext fun o => Prod.ext rfl ?_)
    show after z.2 o.2 = after (Function.update T x (some z.1)) o.2
    rw [askL_table mem]

/-! ## 2. Prescribed values -/

/-- The program that makes no query at an input with a prescribed value. -/
def skipV (v : BitString → Option Digest) : Addr A α → Addr A α
  | .done r => .done r
  | .query a x next => match v x with
    | some d => skipV v (next d)
    | none => .query a x fun d => skipV v (next d)

theorem forget_skipV (v : BitString → Option Digest) : ∀ p : Addr A α, (skipV v p).forget = p.forget.withValues v
  | .done _ => rfl
  | .query a x next => by
    simp only [skipV, Addr.forget, DeterministicOracleAlgorithm.withValues]
    cases v x with
    | some d => exact forget_skipV v (next d)
    | none => exact congrArg (DeterministicOracleAlgorithm.query x) (funext fun d => forget_skipV v (next d))

theorem labRun_skipV (v : BitString → Option Digest) (ω : A → Digest) : ∀ p : Addr A α, (∀ e ∈ (labRun ω p).2, v e.2.1 = none) →
    labRun ω (skipV v p) = labRun ω p
  | .done _, _ => rfl
  | .query a x next, free => by
    have here : v x = none := free (a, x, ω a) List.mem_cons_self
    simp only [skipV, here, labRun]
    rw [labRun_skipV v ω (next (ω a)) fun e mem => free e (List.mem_cons_of_mem _ mem)]

/-- A table that holds a log's entries holds the program's answers, and the program's value there is its result at the labels. -/
theorem asked_of_log (v : BitString → Option Digest) (ω : A → Digest) (u : Table) : ∀ p : Addr A α,
    (∀ e ∈ (labRun ω p).2, v e.2.1 = none ∧ u e.2.1 = some e.2.2) →
    Asked u (p.forget.withValues v) ∧ (p.forget.withValues v).evaluate (asHash u) = (labRun ω p).1
  | .done _, _ => ⟨trivial, rfl⟩
  | .query a x next, holds => by
    obtain ⟨free, here⟩ := holds (a, x, ω a) List.mem_cons_self
    have rest := asked_of_log v ω u (next (ω a)) fun e mem => holds e (List.mem_cons_of_mem _ mem)
    simp only at free here
    simp only [Addr.forget, DeterministicOracleAlgorithm.withValues, free]
    refine ⟨⟨ω a, here, rest.1⟩, ?_⟩
    simp only [DeterministicOracleAlgorithm.evaluate, asHash, here, Option.getD_some]
    exact rest.2

/-! ## 3. Clean logs -/

/-- The entries of a log. -/
def logEntries (log : List (Entry A)) : Entries := log.map (·.2)

/-- No address twice, all in S; no input twice, none known to the table, none prescribed. -/
structure Clean (S : Finset A) (v : BitString → Option Digest) (T : Table) (log : List (Entry A)) : Prop where
  addresses : (log.map (·.1)).Nodup
  inside : ∀ e ∈ log, e.1 ∈ S
  fits : Fits (logEntries log) T
  free : ∀ e ∈ log, v e.2.1 = none

theorem good_of_fresh : ∀ (log : List (Entry A)) (J : A → Option BitString) (T : Table), (∀ e ∈ log, J e.1 = none) → (log.map (·.1)).Nodup →
    Fits (logEntries log) T → Good J T log
  | [], _, _, _, _, _ => trivial
  | (a, x, d) :: rest, J, T, new, addresses, fits => by
    rw [List.map_cons, List.nodup_cons] at addresses
    have inputs := fits.1
    simp only [logEntries, List.map_cons, List.nodup_cons, List.map_map] at inputs
    refine Or.inr ⟨new _ List.mem_cons_self, fits.2 (x, d) List.mem_cons_self, good_of_fresh rest _ _ (fun e mem => ?_) addresses.2 ⟨?_, fun e mem => ?_⟩⟩
    · have ne : e.1 ≠ a := fun q => addresses.1 (by
        show a ∈ rest.map (·.1)
        rw [← q]; exact List.mem_map_of_mem mem)
      rw [Function.update_of_ne ne]
      exact new e (List.mem_cons_of_mem _ mem)
    · simpa only [logEntries, List.map_map] using inputs.2
    · have ne : e.1 ≠ x := fun q => inputs.1 (by
        obtain ⟨e', mem', rfl⟩ := List.mem_map.1 mem
        rw [← q]; exact List.mem_map_of_mem mem')
      rw [Function.update_of_ne ne]
      exact fits.2 e (List.mem_cons_of_mem _ mem)

theorem after_eq_add : ∀ (log : List (Entry A)) (T : Table), Fits (logEntries log) T → after T log = add T (logEntries log)
  | [], _, _ => rfl
  | (a, x, d) :: rest, T, fits => by
    have inputs := fits.1
    simp only [logEntries, List.map_cons, List.nodup_cons, List.map_map] at inputs
    have here : T.program (x, d) = Function.update T x (some d) := by
      funext y
      by_cases c : y = x
      · subst c; simp [Table.program, fits.2 (y, d) List.mem_cons_self]
      · simp [Table.program, c]
    show after (Function.update T x (some d)) rest = add (T.program (x, d)) (logEntries rest)
    rw [here]
    refine after_eq_add rest _ ⟨by simpa only [logEntries, List.map_map] using inputs.2, fun e mem => ?_⟩
    have ne : e.1 ≠ x := fun q => inputs.1 (by
      obtain ⟨e', mem', rfl⟩ := List.mem_map.1 mem
      rw [← q]; exact List.mem_map_of_mem mem')
    rw [Function.update_of_ne ne]
    exact fits.2 e (List.mem_cons_of_mem _ mem)

/-! ## 4. The bridge -/

theorem map_some_le {Ω : Type} (q : PMF Ω) {G G' : Ω → Option β} (le : ∀ ω b, G ω = some b → G' ω = some b) (b : β) :
    (q.map G) (some b) ≤ (q.map G') (some b) := by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun ω => ?_
  by_cases e : some b = G ω
  · rw [if_pos e, if_pos (le ω b e.symm).symm]
  · rw [if_neg e]; exact bot_le

/-- **At uniform labels, cut off unless the log is clean, a program lies under its run on the table.** -/
theorem labelled_under (S : Finset A) (p : Addr A α) (v : BitString → Option Digest) (T : Table) :
    Under ((labLaw S).map fun ω => if Clean S v T (labRun ω p).2 then some ((labRun ω p).1, add T (logEntries (labRun ω p).2)) else none)
      (onTable (p.forget.withValues v) T) := by
  have inv : Inv (fun _ : A => none) T (fun _ => none) := ⟨fun _ _ e => (by cases e), fun _ _ => rfl⟩
  have under : Under (rendered S (fun _ => none) T (fun _ => none) (skipV v p)) (lazyRun (skipV v p) T) := rendered_under S _ inv
  rw [← forget_skipV, onTable_forget]
  intro b
  refine le_trans ?_ (under.map (fun o => (o.1, after T o.2)) b)
  rw [rendered, PMF.map_comp]
  refine map_some_le _ (fun ω b e => ?_) b
  have lay_eq : lay (fun _ : A => none) ω = ω := rfl
  by_cases clean : Clean S v T (labRun ω p).2
  · rw [if_pos clean] at e
    simp only [Function.comp, lay_eq, labRun_skipV v ω p clean.free]
    rw [if_pos ⟨good_of_fresh _ _ _ (fun _ _ => rfl) clean.addresses clean.fits, fun e mem => Or.inl (clean.inside e mem)⟩, Option.map_some,
      after_eq_add _ _ clean.fits]
    exact e
  · rw [if_neg clean] at e
    cases e

end FlashProve.Compiler.Twin2
