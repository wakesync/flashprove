-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- All sets: the closed tests, and what follows for their descriptions. -/
import Direct.KinRooms
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Statements
variable {ι : Type}
/-- **Closed tests.** number counts commitments; the sets of a group run on one, with so many links. -/
structure Catalog (S : ι → Roster) (card : ι → Card) (number : ι → Bool → ℕ) (groups : List (List ι × ℕ)) : Prop where
  each : ∀ n, Says.digest (Dsl.tag ++ Dsl.commitmentText (S n).parameters.value).toUTF8.toList = (card n).mark ∧ ∀ g, ((S n).room 0).inputs.Sized g ((card n).sizes g)
  programs : ∀ n n' g, (card n).program g = (card n').program g → let x := ((S n).room 0).inputs; let y := ((S n').room 0).inputs; n = n' ∨ x.Same y g ∧ x.bare g ∧ y.bare g
  labels : ∀ n n', (∀ g, (card n).beside (card n') ((S n).room 0) ((S n').room 0) g ∧ ∀ j, ((S n).room 0).file g ≠ ((S n').room j).inputs.batchFile) ∧
    ∀ i j, ((S n).room i).inputs.batchFile = ((S n').room j).inputs.batchFile → (card n).seat = (card n').seat ∧ i.1 = j.1
  names : ∀ n n' g, number n g = number n' g → (card n).sizes g = (card n').sizes g ∧ ((S n).room 0).Names ((S n').room 0) g ∧
    (S n).spec.part (bif g then .constraints else .model) = (S n').spec.part (bif g then .constraints else .model)
  groups : ∀ q ∈ groups, q.1.length * (q.2 + 1) ≤ 2 ^ 16 ∧ q.2 ≤ 2 ^ 15 ∧ ∀ n ∈ q.1, (∀ g, (q.1.map fun m => ((S m).places g).2.1 + q.2 * ((S m).places g).2.2).sum ≤ ((S n).places g).1) ∧
    ∀ m ∈ q.1, number n false = number m false ∧ (card n).sizes true = (card m).sizes true
namespace Catalog
variable {S : ι → Roster} {card number groups files} (h : Catalog S card number groups) (b : ∀ n, (S n).Built files)
include h
/-- Some of the sets. -/
theorem some (p : ι → Prop) {part : List (List (Subtype p) × ℕ)} (m : ∀ q ∈ part, (q.1.map (·.1), q.2) ∈ groups) : Catalog (fun n : Subtype p => S n) (card ·) (number ·) part :=
  ⟨(h.each ·), fun n n' g e => (h.programs n n' g e).imp_left Subtype.ext, (h.labels · ·), (h.names · ·),
    fun q u => by simpa only [List.forall_mem_map, List.map_map, List.length_map, Function.comp_def] using h.groups _ (m q u)⟩
theorem kin (quiet : ∀ n, (b n).suite.Quiet) (rules : ∀ n n' g, (card n).rule g = (card n').rule g → (b n).rule g = (b n').rule g)
    (seats : ∀ n n' i j, (card n).seat = (card n').seat ∧ i.1 = j.1 → (b n).variant files i = (b n').variant files j) : Proofs.Closed.Kindred (b · |>.closed) :=
  Suite.kindred_of (s := (b · |>.suite)) card _ (fun n => ⟨quiet n, (b n).laid⟩) h.each (fun n n' g => or_iff_not_imp_left.2 fun u => ⟨fun e => ((h.programs n n' g e).resolve_left u).imp_right (by simp [Roster.Built.rule]), rules n n' g⟩)
    fun n n' => (h.labels n n').imp_right fun k i j => seats _ _ _ _ ∘ k i j
theorem named {n n' g} (e : (card n).sizes g = (card n').sizes g) : type_of% ((b n).laid.1.names (g := g) (b n').laid.1 ⟨(h.each _).2 g, e ▸ (h.each _).2 g⟩) :=
  (b n).laid.1.names (b n').laid.1 ⟨(h.each _).2 g, e ▸ (h.each _).2 g⟩
theorem forms (n n' g) (e : number n g = number n' g) : let c := (b n).closed; let c' := (b n').closed
    commitmentForm (c.V.contents 0).schedules g = commitmentForm (c'.V.contents 0).schedules g ∧ writtenForm (c.V.contents 0) g = writtenForm (c'.V.contents 0) g ∧
      c.spec.part (bif g then .constraints else .model) = c'.spec.part (bif g then .constraints else .model) :=
  have ⟨x, y, z⟩ := h.names n n' g e; have k := ((h.named b x).2 y).2; ⟨k.1, k.2, z⟩
theorem together {last links} (n : Fin (last + 1) → ι) (m : (List.ofFn n, links) ∈ groups) : (∀ i, number (n i) false = number (n 0) false) ∧
    Klp.Rooms.beside (List.ofFn fun i => ((b (n i)).closed.line, links)) ∧
    (∀ i j, let form k := let F := (b (n k)).closed.V.contents 0; (writtenForm F false, partTitle F false ((b (n k)).closed.statement 0)); form i = form j) ∧
    ∀ i, (b (n i)).closed.separated.iop.weights.label = (b (n 0)).closed.separated.iop.weights.label := by
  obtain ⟨x, y, z⟩ := h.groups _ m; simp only [List.forall_mem_ofFn_iff, List.length_ofFn, List.map_ofFn, List.sum_ofFn] at x z
  have k i j := h.names _ _ _ ((z i).2 j).1; have l i j := h.named b (k i j).1
  refine ⟨fun i => ((z i).2 0).1, Suite.beside (s := fun i => (b (n i)).suite) (fun i => (b (n i)).numbered) _
    (fun i j => ⟨Bool.rec (l i j).1 (h.named b ((z i).2 j).2).1, ((l i j).2 (k i j).2.1).1⟩) ⟨x, y, (z · |>.1)⟩, fun i j => ?_, fun i => ?_⟩
  · exact congrArg₂ Prod.mk ((l i j).2 (k i j).2.1).2.2 (by rw [partTitle, partTitle, if_neg nofun, if_neg nofun]; exact (Prod.mk.inj (k i j).2.1.texts).1)
  · rw [Suite.separated_label, Suite.separated_label]; exact ((l i 0).2 (k i 0).2.1).1
end Catalog
end Readable
