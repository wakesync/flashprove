-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Marks
import Sets.Fastest.Root
import Sets.Fastest256K.Root
import Sets.Fastest8K.Root
import Sets.Fastest8KClassifier.Root
import Sets.Fastest8KPacked.Root
import Sets.FastestClassifier.Root
import Sets.FastestPacked.Root
import Sets.FastestQuiet.Root
import Proofs.Family.Entrant

/-! The sets on the weights in integers. -/
noncomputable section
namespace Sets.Fastest
open KL Readable
set_option maxRecDepth 100000
def clan : Fin 8 → Family := ![Fastest.family, FastestPacked.family, FastestQuiet.family, FastestClassifier.family, Fastest8K.family, Fastest8KPacked.family, Fastest8KClassifier.family, Fastest256K.family]
def seat (n : Fin 8) : Ticket := ⟨n, 0, [0, 0, 2, 1, 0, 0, 1, 0].get n, [0, 0, 0, 1, 0, 0, 1, 0].get n⟩
variable (n n' : Fin 8)
def stands (g : Bool) : Fin 8 := if (seat n).programs g = 0 then 0 else 3
theorem reads (g) : (seat n).programs g = (seat n').programs g → (clan n).reads g = (clan n').reads g := fun e => by
  have k n : (clan n).reads g = (clan (stands n g)).reads g := by clear e; fin_cases n <;> cases g <;> kern
  rw [k n, k n', stands, e, stands]
theorem first : let F := clan n; let r := F.room; let p := F.parameters.value; (((r 0).root = some rooted ∧ (r 0).parts rooted) ∧ (r 0).Shares (at' 0) ∧
    (∀ i, (r i).root = (r 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (r i).inputs.choices a = (r 0).inputs.choices a) ∧ Dsl.Inputs.whole ⟨F.spec.toSpec, p, F.entry 0, [], F.spec.contents⟩ (r 0).text) ∧
    p.field "commitment" = parameters.field "commitment" ∧ (Dsl.atKey p (F.entry 0)).fields.lookup "commitment" = some (parameters.field "commitment") := by
  have k := made (clan n).parameters.value (by fin_cases n <;> repeat constructor)
  refine ⟨?_, k.1, k.2 _ (((clan n).entries _).2 ⟨0, rfl⟩)⟩; fin_cases n
  · exact ⟨Fastest.named, Fastest.shares, fun _ => Fastest.roots _, Fastest.wholes 0 (by decide)⟩
  · exact ⟨FastestPacked.named, FastestPacked.shares, fun _ => FastestPacked.roots _, FastestPacked.wholes 0 (by decide)⟩
  · exact ⟨FastestQuiet.named, FastestQuiet.shares, fun _ => FastestQuiet.roots _, FastestQuiet.wholes 0 (by decide)⟩
  · exact ⟨FastestClassifier.named, FastestClassifier.shares, fun _ => FastestClassifier.roots _, FastestClassifier.wholes 0 (by decide)⟩
  · exact ⟨Fastest8K.named, Fastest8K.shares, fun _ => Fastest8K.roots _, Fastest8K.wholes 0 (by decide)⟩
  · exact ⟨Fastest8KPacked.named, Fastest8KPacked.shares, fun _ => Fastest8KPacked.roots _, Fastest8KPacked.wholes 0 (by decide)⟩
  · exact ⟨Fastest8KClassifier.named, Fastest8KClassifier.shares, fun _ => Fastest8KClassifier.roots _, Fastest8KClassifier.wholes 0 (by decide)⟩
  · exact ⟨Fastest256K.named, Fastest256K.shares, fun _ => Fastest256K.roots _, Fastest256K.wholes 4 (by decide)⟩
theorem fitted (g) : ((clan n).room 0).inputs.Sized g (sizes g) := by
  have k {x y : Inputs} {s} (a : x.Same y g) (b : (y.once g).map (·.1.sizes) = .ok s) : x.Sized g s := fun q m => by
    cases e : y.once g <;> rw [e] at b <;> cases b; rw [a q m _ (congrArg Except.toOption e)]
  refine k (Family.same _ _ (reads n (stands n g) g (by clear k; revert n g; decide))).1 ?_; rw [stands]; by_cases c : (seat n).programs g = 0
  · rw [if_pos c]; exact (at_eq 0).1 ▸ sized.1 g
  · rw [if_neg c]; cases g; exacts [absurd rfl c, (FastestClassifier.at_eq 0).1 ▸ sized.2]
def entrant : Entrant := (clan n).entrant (seat n) ⟨mark, sizes, rooted, 18990⟩ ⟨by rw [Dsl.commitmentText, (first n).2.1]; exact marked, fitted n⟩ (first n).1.1.1 (first n).1.2.2.1
theorem chosen : let x := ((clan n).room 0).inputs; (∀ a ∈ ["ranges", "link", "twin", "root", "root-link"], x.choices a = (at' 0).inputs.choices a) ∧ x.modelFile = (at' 0).inputs.modelFile := by
  fin_cases n <;> (simp only [List.forall_mem_cons]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, nofun⟩, rfl⟩)
theorem kin : (entrant n).Kin (entrant n') := by
  obtain ⟨⟨-, a, -, b⟩, -, c⟩ := first n; obtain ⟨⟨-, a', -, b'⟩, -, c'⟩ := first n'
  have r g (e : (seat n).number g = (seat n').number g) := reads n n' g (by clear * - e; revert n n' g; decide)
  have same g e := Family.same _ _ (r g e); have m {x} (u : x ∈ ["root", "root-link"]) := List.mem_append_right ["ranges", "link", "twin"] u
  refine ⟨⟨rfl, let ⟨x, y, z⟩ := a.same; let ⟨x', y', z'⟩ := a'.same; ⟨x.trans x'.symm, y.trans y'.symm, fun C => (z C).trans (z' C).symm⟩, fun x u => ((chosen n).1 x (m u)).trans ((chosen n').1 x (m u)).symm⟩,
    ⟨(same false rfl).1, Family.bare .., Family.bare ..⟩, fun g e => ?_, fun e => ?_⟩
  · have t := Roster.texts (S := (clan n).toRoster) (S' := (clan n').toRoster) g (List.forall_mem_cons.2 ⟨⟨b, c⟩, List.forall_mem_singleton.2 ⟨b', c'⟩⟩) <| by
      clear * - e; cases g; · fin_cases n <;> fin_cases n' <;> exact ⟨rfl, rfl, rfl, nofun⟩
      fin_cases n <;> fin_cases n' <;> cases e <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    obtain ⟨-, u, v⟩ := same g e
    exact ⟨⟨t.1, v fun _ => a.drawn.trans a'.drawn.symm⟩, fun x y _ => @u x y _ _, t.2⟩
  · refine (clan n).guarded (clan n') (r true e) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Bridge.drawing_inj (a.drawn.trans a'.drawn.symm)).1 ?_))) <;>
      clear * - e <;> fin_cases n <;> fin_cases n' <;> cases e <;> rfl
end Sets.Fastest
