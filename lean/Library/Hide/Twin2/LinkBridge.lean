-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkBridge.lean: the bridge for a program of which some questions were asked before. At labels that are known at the old addresses and uniform at the own ones, cut
off unless the old questions are those that the table holds and the own log is clean, the program lies under its run on the table. Generic.
-/
import Hide.Twin2.Start
import Hide.Twin2.RenderFacts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {A α : Type} (own : A → Prop)

theorem good_of_joined : ∀ (log : List (Entry A)) (J : A → Option BitString) (T : Table), (∀ e ∈ log, ¬ own e.1 → J e.1 = some e.2.1) → (∀ e ∈ log, own e.1 → J e.1 = none) →
    ((log.filter fun e => own e.1).map (·.1)).Nodup → Fits (logEntries (log.filter fun e => own e.1)) T → Good J T log
  | [], _, _, _, _, _, _ => trivial
  | (a, x, d) :: rest, J, T, old, new, addresses, fits => by
    by_cases o : own a
    · rw [List.filter_cons_of_pos (by simpa using o)] at addresses fits
      rw [List.map_cons, List.nodup_cons] at addresses
      have inputs := fits.1
      simp only [logEntries, List.map_cons, List.nodup_cons, List.map_map] at inputs
      refine Or.inr ⟨new _ List.mem_cons_self o, fits.2 (x, d) List.mem_cons_self, good_of_joined rest _ _ (fun e mem no => ?_) (fun e mem yes => ?_) addresses.2 ⟨?_, fun e mem => ?_⟩⟩
      · rw [Function.update_of_ne fun q : e.1 = a => no (q ▸ o)]
        exact old e (List.mem_cons_of_mem _ mem) no
      · have ne : e.1 ≠ a := fun q => addresses.1 (by
          show a ∈ (rest.filter fun e => own e.1).map (·.1)
          rw [← q]; exact List.mem_map_of_mem (List.mem_filter.2 ⟨mem, by simpa using yes⟩))
        rw [Function.update_of_ne ne]
        exact new e (List.mem_cons_of_mem _ mem) yes
      · simpa only [logEntries, List.map_map] using inputs.2
      · have ne : e.1 ≠ x := fun q => inputs.1 (by
          obtain ⟨e', mem', rfl⟩ := List.mem_map.1 mem
          rw [← q]; exact List.mem_map_of_mem mem')
        rw [Function.update_of_ne ne]
        exact fits.2 e (List.mem_cons_of_mem _ mem)
    · rw [List.filter_cons_of_neg (by simpa using o)] at addresses fits
      exact Or.inl ⟨old _ List.mem_cons_self o, good_of_joined rest J T (fun e mem => old e (List.mem_cons_of_mem _ mem)) (fun e mem => new e (List.mem_cons_of_mem _ mem)) addresses fits⟩

theorem after_joined : ∀ (log : List (Entry A)) (T : Table), (∀ e ∈ log, ¬ own e.1 → T e.2.1 = some e.2.2) → Fits (logEntries (log.filter fun e => own e.1)) T →
    after T log = add T (logEntries (log.filter fun e => own e.1))
  | [], _, _, _ => rfl
  | (a, x, d) :: rest, T, old, fits => by
    by_cases o : own a
    · rw [List.filter_cons_of_pos (by simpa using o)] at fits ⊢
      have inputs := fits.1
      simp only [logEntries, List.map_cons, List.nodup_cons, List.map_map] at inputs
      have free : T x = none := fits.2 (x, d) List.mem_cons_self
      have here : T.program (x, d) = Function.update T x (some d) := by
        funext y
        by_cases c : y = x
        · subst c; simp [Table.program, free]
        · simp [Table.program, c]
      show after (Function.update T x (some d)) rest = add (T.program (x, d)) (logEntries _)
      rw [here]
      refine after_joined rest _ (fun e mem no => ?_) ⟨by simpa only [logEntries, List.map_map] using inputs.2, fun e mem => ?_⟩
      · have held := old e (List.mem_cons_of_mem _ mem) no
        rw [Function.update_of_ne fun q : e.2.1 = x => by rw [q, free] at held; cases held]
        exact held
      · have ne : e.1 ≠ x := fun q => inputs.1 (by
          obtain ⟨e', mem', rfl⟩ := List.mem_map.1 mem
          rw [← q]; exact List.mem_map_of_mem mem')
        rw [Function.update_of_ne ne]
        exact fits.2 e (List.mem_cons_of_mem _ mem)
    · rw [List.filter_cons_of_neg (by simpa using o)] at fits ⊢
      have held : T x = some d := old _ List.mem_cons_self o
      show after (Function.update T x (some d)) rest = _
      rw [← held, Function.update_eq_self]
      exact after_joined rest T (fun e mem => old e (List.mem_cons_of_mem _ mem)) fits

/-- The old questions are the known ones, none is prescribed, and the own log is clean. -/
structure CleanJoined (S : Finset A) (v : BitString → Option Digest) (T : Table) (J : A → Option BitString) (log : List (Entry A)) : Prop where
  old : ∀ e ∈ log, ¬ own e.1 → J e.1 = some e.2.1 ∧ v e.2.1 = none
  clean : Clean S v T (log.filter fun e => own e.1)

/-- **At joined labels, cut off unless the log is clean, a program lies under its run on the table.** -/
theorem joined_under (S : Finset A) (p : Addr A α) (v : BitString → Option Digest) (T : Table) (ω₀ : A → Digest) (J : A → Option BitString)
    (known : ∀ a x, J a = some x → ¬ own a ∧ T x = some (ω₀ a)) :
    Under ((labLaw S).map fun ω => if CleanJoined own S v T J (labRun (fun a => if own a then ω a else ω₀ a) p).2 then
        some ((labRun (fun a => if own a then ω a else ω₀ a) p).1, add T (logEntries ((labRun (fun a => if own a then ω a else ω₀ a) p).2.filter fun e => own e.1))) else none)
      (onTable (p.forget.withValues v) T) := by
  have inv : Inv J T (fun a => (J a).map fun _ => ω₀ a) := ⟨fun a x e => ⟨_, (known a x e).2, by rw [e]; rfl⟩, fun a e => by rw [e]; rfl⟩
  have under : Under (rendered S J T (fun a => (J a).map fun _ => ω₀ a) (skipV v p)) (lazyRun (skipV v p) T) := rendered_under S _ inv
  rw [← forget_skipV, onTable_forget]
  intro b
  refine le_trans ?_ (under.map (fun o => (o.1, after T o.2)) b)
  rw [rendered, PMF.map_comp]
  refine map_some_le _ (fun ω b e => ?_) b
  generalize hω' : (fun a => if own a then ω a else ω₀ a) = ω' at e
  by_cases clean : CleanJoined own S v T J (labRun ω' p).2
  swap
  · rw [if_neg clean] at e; cases e
  rw [if_pos clean] at e
  have new : ∀ a, own a → J a = none := fun a o => by
    cases q : J a with
    | none => rfl
    | some x => exact ((known a x q).1 o).elim
  have same : labRun (lay (fun a => (J a).map fun _ => ω₀ a) ω) p = labRun ω' p := labRun_congr p fun e mem => by
    by_cases o : own e.1
    · simp only [lay, new _ o, Option.map_none, Option.getD_none, ← hω', if_pos o]
    · simp only [lay, (clean.old e mem o).1, Option.map_some, Option.getD_some, ← hω', if_neg o]
  have free : ∀ e ∈ (labRun ω' p).2, v e.2.1 = none := fun e mem => by
    by_cases o : own e.1
    exacts [clean.clean.free e (List.mem_filter.2 ⟨mem, by simpa using o⟩), (clean.old e mem o).2]
  have skip : labRun (lay (fun a => (J a).map fun _ => ω₀ a) ω) (skipV v p) = labRun ω' p := by rw [labRun_skipV v _ p (same ▸ free), same]
  simp only [Function.comp, skip]
  have inside : Inside S (fun a => (J a).map fun _ => ω₀ a) (labRun ω' p).2 := fun e mem => by
    by_cases o : own e.1
    · exact Or.inl (clean.clean.inside e (List.mem_filter.2 ⟨mem, by simpa using o⟩))
    · exact Or.inr (by simp only [(clean.old e mem o).1, Option.map_some]; nofun)
  have held : ∀ e ∈ (labRun ω' p).2, ¬ own e.1 → T e.2.1 = some e.2.2 := fun e mem o => by
    rw [(known _ _ (clean.old e mem o).1).2, labRun_label ω' p e mem, ← hω']
    simp only [if_neg o]
  rw [if_pos ⟨good_of_joined own _ _ _ (fun e mem o => (clean.old e mem o).1) (fun e _ o => new _ o) clean.clean.addresses clean.clean.fits, inside⟩, Option.map_some,
    after_joined own _ _ held clean.clean.fits]
  exact e

end FlashProve.Compiler.Twin2
