-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointMoves.lean: services and simulators on common masters follow a permutation of IDs. -/
import KL.JointTurn
import KL.JointCourt
import KL.JointTame
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star Kits Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {I : Interface} {A B X Report Tail : Type} {σ : Digest → Digest} {h h' : Hash}
theorem moved {α β γ : Type} {a a' : RA α} {φ} (e : a'.run h' = (a.run h).map φ) {u : α → β} {v : α → γ} {ψ} (k : ∀ x, v (φ x) = ψ (u x)) : (a'.bind fun x => .done (v x)).run h' = ((a.bind fun x => .done (u x)).run h).map ψ := by
  rw [Ride.run_map, Ride.run_map, e, PMF.map_comp, PMF.map_comp]; exact congrArg (PMF.map · _) (funext k)
theorem drawn {α β γ : Type} {a : RA α} (quiet : a.QueryBound 0) {u : α → RA β} {v : α → RA γ} {ψ} (k : ∀ x, (v x).run h' = ((u x).run h).map ψ) : (a.bind v).run h' = ((a.bind u).run h).map ψ := by
  rw [Ride.run_bind, Ride.run_bind, run_quiet h' h _ quiet, PMF.map_bind]; exact congrArg _ (funext k)
theorem stepped {α : Type} {d d' : DeterministicOracleAlgorithm α} {φ : α → α} (e : d'.evaluate h' = φ (d.evaluate h)) : d'.asExperimentStep.run h' = (d.asExperimentStep.run h).map φ := by rw [run_step, run_step, e, PMF.pure_map]
theorem sure {α β : Type} {a : α} {b : β} {ψ : α → β} (e : b = ψ a) : (RandomizedOracleAlgorithm.done b).run h' = ((RandomizedOracleAlgorithm.done a).run h).map ψ := e ▸ (PMF.pure_map ..).symm
/-- Follows, for programs. -/
structure Moves (h h' : Hash) (P : Program I A B) (f : I.BatchFile → I.BatchFile) (g : I.Part → I.Part) (m : P.State → P.State) : Prop where
  laid : ∀ s, P.laid (m s) = P.laid s
  batch : ∀ s u l a, (P.batch (m s) u l a).run h' = ((P.batch s u l a).run h).map (Prod.map f (Prod.map id m))
  part : ∀ s t a b, (P.part (m s) t a b).run h' = ((P.part s t a b).run h).map (Prod.map (Option.map g) m)
  seals : ∀ s, (∀ y, P.laid s y ≠ none → Seal y) → (∀ u l a, ∀ z ∈ ((P.batch s u l a).run h).support, ∀ y, P.laid z.2.2 y ≠ none → Seal y) ∧ ∀ t a b, ∀ z ∈ ((P.part s t a b).run h).support, ∀ y, P.laid z.2 y ≠ none → Seal y
abbrev bare (s : Service I) : Program I Unit Unit := ⟨s.State, fun _ _ => none, s.start, fun σ u l _ => s.batch σ u l, fun σ t a _ => s.part σ t a⟩
namespace Moves
variable {f : I.BatchFile → I.BatchFile} {g : I.Part → I.Part}
theorem of {s : Service I} {m} (a : ∀ x u l, (s.batch (m x) u l).run h' = ((s.batch x u l).run h).map (Prod.map f (Prod.map id m))) (b : ∀ x t a, (s.part (m x) t a).run h' = ((s.part x t a).run h).map (Prod.map (Option.map g) m)) : Moves h h' (bare s) f g m :=
  ⟨fun _ => rfl, fun _ _ _ _ => a .., fun _ _ _ _ => b .., fun _ _ => ⟨fun _ _ _ _ _ _ u => absurd rfl u, fun _ _ _ _ _ _ u => absurd rfl u⟩⟩
theorem plain {s : Service I} {m} (k : Moves h h' (bare s) f g m) : Follows h h' (plainly s) f g m :=
  ⟨fun _ => rfl, fun _ _ => moved (k.batch _ _ _ ()) fun _ => rfl, fun _ _ _ => k.part _ _ _ (), fun _ _ => ⟨fun _ _ _ _ u => absurd rfl u, fun _ _ _ _ _ u => absurd rfl u⟩⟩
theorem layer {P : Program I A B} {m} (k : Moves h h' P f g m) (told) : Follows h h' (P.layer told) f g (fun s => (m s.1, s.2)) := by
  refine ⟨fun _ => k.laid _, fun _ _ => moved (k.batch ..) fun _ => rfl, fun s t _ => ?_, fun s u => ⟨fun _ _ v => let ⟨z, w, e⟩ := mem_map_run v; e ▸ (k.seals _ u).1 _ _ _ z w, fun t _ y => ?_⟩⟩ <;> simp only [Program.layer] <;> cases s.2[t]?
  exacts [sure rfl, moved (k.part ..) fun _ => rfl, fun v => (PMF.mem_support_pure_iff ..).1 v ▸ u, fun v => let ⟨z, w, e⟩ := mem_map_run v; e ▸ (k.seals _ u).2 _ _ _ z w]
variable {n : ℕ} {M : Fin n → Type}
theorem all {P : ∀ i, Program (I.moded (M i)) A B} {m : ∀ i, (P i).State → (P i).State} (k : ∀ i, Moves h h' (P i) f g (m i)) : Moves h h' (Program.all P) f g (fun s => (fun i => m i (s.1 i), s.2)) := by
  have up (s : ∀ i, (P i).State) i z : update (fun j => m j (s j)) i (m i z) = fun j => m j (update s i z j) := funext fun j => (apply_update ..).symm
  have both (s : (Program.all P).State) : (∀ y, (Program.all P).laid s y ≠ none → Seal y) ↔ ∀ i y, (P i).laid (s.1 i) y ≠ none → Seal y :=
    ⟨fun u i y v => u y fun e => v (List.findSome?_eq_none_iff.1 e i (List.mem_finRange i)), fun u y v => let ⟨i, w⟩ := not_forall.1 fun e => v (List.findSome?_eq_none_iff.2 fun i _ => e i); u i y w⟩
  refine ⟨fun s => congrArg firstOf (funext fun i => (k i).laid _), fun s _ _ _ => moved ((k _).batch ..) fun z => congrArg (fun u => (_, _, u, _)) (up ..), fun s t _ _ => ?_, fun s u => ⟨fun _ _ _ _ v => ?_, fun t _ _ z v => (both _).2 ?_⟩⟩
  · simp only [Program.all]; cases s.2[t]?; exacts [sure rfl, moved ((k _).part ..) fun z => congrArg (fun u => (_, u, _)) (up ..)]
  · obtain ⟨z, w, rfl⟩ := mem_map_run v
    exact (both _).2 fun i => keep (Q := fun i s => ∀ y, (P i).laid s y ≠ none → Seal y) ((both s).1 u i) fun u => ((k _).seals _ u).1 _ _ _ z w
  replace u := (both s).1 u
  simp only [Program.all] at v; revert v; cases s.2[t]? <;> intro v; · cases (PMF.mem_support_pure_iff ..).1 v; exact u
  obtain ⟨z, w, rfl⟩ := mem_map_run v
  exact fun i => keep (Q := fun i s => ∀ y, (P i).laid s y ≠ none → Seal y) (u i) fun u => ((k _).seals _ u).2 _ _ _ z w
theorem together {s : ∀ i, Service (I.moded (M i))} {m : ∀ i, (s i).State → (s i).State} (k : ∀ i, Moves h h' (bare (s i)) f g (m i)) : Moves h h' (bare (Service.all s)) f g (fun s => (fun i => m i (s.1 i), s.2)) :=
  .of (fun _ _ _ => (all k).batch _ _ _ ()) fun _ _ _ => (all k).part _ _ _ ()
end Moves

/-! ## One service, one copy -/
/-- Both commitments are plain and begin no batch. -/
def Made {W G V : Type} (P : Protocol W G V) (c : P.Committers) : Prop := (Plain P.model ∧ Other P.model ∧ ∀ s a b d, (c.model.attempts s a b d).2.EvenLeaves) ∧
  ∃ Q, ∃ has : P.safeguard = some Q, Plain Q ∧ Other Q ∧ ∀ s a b d, ((c.safeguard Q has).attempts s a b d).2.EvenLeaves
def Laid {W G V : Type} {P : Protocol W G V} (q : P.Prover) : Prop := P.label = "batch" ∧ q.copy = 1 ∧ q.free.length = 32 ∧ ∀ s a b c, (q.attempts s a b c).2.EvenLeaves ∧ (q.attempts s a b c).1.length = 2
def Shaped (N : Node Report) : Prop := (N.honest.sample.QueryBound 0 ∧ N.later.draw.QueryBound 0 ∧ ∀ m, (N.honest.seededTape m).QueryBound 0) ∧ ∀ m x r, (Made _ (N.honest.committers m x r) ∧ ∀ t l, Laid (N.honest.strategy m x r t l)) ∧
  ∀ j y, let side := N.honest.afterLink N.later j y; Made _ (side.committers m x r) ∧ ∀ t l, Laid (side.strategy m x r t l)
def movedNode (σ : Digest → Digest) {N : Node Report} {x} (s : (N.service x).State) : (N.service x).State := (s.1, s.2.1, s.2.2.1, s.2.2.2.map (movedPart σ))
def movedKept (σ : Digest → Digest) (y : Life.Kept) : Life.Kept := (y.1, movedRelease σ y.2.1, movedRelease σ y.2.2)
def movedLife (σ : Digest → Digest) {L : Life Report Tail} {y} (s : (L.program y).State) : (L.program y).State :=
  (movedKept σ s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.map (Prod.map (fun d => { d with files := movedFiles σ d.files }) id))
namespace Turned
variable (t : Turned σ h h')
include t
section
variable {W G V : Type} {P : Protocol W G V} {c : P.Committers} (made : Made P c)
include made
theorem both : (P.release c).evaluate h' = Prod.map (movedRelease σ) (movedRelease σ) ((P.release c).evaluate h) := by
  obtain ⟨a, Q, has, b⟩ := made
  rw [release_at has, release_at has, t.string, t.release a.1 a.2.1 _ (a.2.2 _), t.release b.1 b.2.1 _ (b.2.2 _)]; rfl
theorem prove {q : P.Prover} (laid : Laid q) : (P.prove c q fun _ => zeros).evaluate h' = Prod.map (movedFiles σ) id ∘ (P.prove c q fun _ => zeros).evaluate h := by
  have ⟨a, Q, has, b⟩ := made
  rw [prove_on has _ _ ⟨a.1.2.2.2, b.1.2.2.2, a.1.2.2.1, laid.2.1⟩, prove_on has _ _ ⟨a.1.2.2.2, b.1.2.2.2, a.1.2.2.1, laid.2.1⟩, t.both made, t.string, t.proveOn laid.1 laid.2.2]
end
theorem published {T : ServiceTypes} {G V Z} {Tape} {P : T.Mode → Protocol T.Weights G V} (side : Strategies P Z Tape) (m x r) (made : Made _ (side.committers m x r)) : (side.release m x r).evaluate h' = movedOwn σ ((side.release m x r).evaluate h) := by
  simp only [Strategies.release, evaluate_bind, evaluate_pure, t.both made, movedOwn, Prod.map, List.map_map]; rfl
variable {N : Node Report} (shaped : Shaped N) (x : N.Secrets)
include shaped
theorem node : Moves h h' (bare (N.service x)) (movedBatch (Report := Report) σ) (movedPart σ) (movedNode σ) := by
  refine .of (fun s u l => ?_) fun ⟨a, c, r, d⟩ j _ => ?_; swap
  · simp only [Node.service, LinkingService.within, movedNode]; cases batchAt a j; exacts [sure rfl, sure (congrArg (·, _) List.getElem?_map)]
  rw [turn_eq, turn_eq]; simp only [turnAt, movedNode]
  split; swap; · exact sure rfl
  obtain _ | u := u; · exact drawn shaped.1.2.1 fun y => moved (stepped (t.published _ _ _ _ ((shaped.2 ..).2 _ y).1)) fun _ => rfl
  refine moved (φ := Prod.map (Prod.map (movedFiles σ) id) (Prod.map id (movedPart σ))) (drawn (shaped.1.2.2 u) fun y => moved (stepped (φ := (Prod.map (movedFiles σ) id ∘ ·)) ?_) fun _ => rfl) fun z => congrArg (fun v => (_, _, _, _, _, v)) (List.map_append (l₂ := [z.2.2])).symm
  cases s.2.1; exacts [t.prove (shaped.2 ..).1.1 ((shaped.2 ..).1.2 ..), t.prove ((shaped.2 ..).2 ..).1 (((shaped.2 ..).2 ..).2 ..)]
theorem outset (w) : (outset N x w).run h' = ((outset N x w).run h).map fun y => (σ y.1, y.2.1.map (movedFiles σ), movedNode σ y.2.2) := drawn shaped.1.1 fun _ => moved (stepped (t.published _ _ _ _ (shaped.2 ..).1.1)) fun _ => rfl
theorem sides (r) : let a := (N.sides x r).evaluate h; let b := (N.sides x r).evaluate h'; b.1 = a.1 ∧ ∀ c, Twin σ (a.2 c) (b.2 c) := by
  obtain ⟨a, Q, has, b⟩ := (shaped.2 N.honest.first x r).1.1
  simp only [Node.sides, evaluate_bind, evaluate_pure, release_at has, t.string, true_and, Bool.forall_bool]
  exact ⟨t.side a.1 a.2.1 _ (a.2.2 _), t.side b.1 b.2.1 _ (b.2.2 _)⟩
omit shaped
variable [Fintype Tail] [Nonempty Tail] {L : Life Report Tail} {bounds sizes moves once asks} (good : L.Good bounds sizes moves once asks)
include good
theorem begin (other : ∀ c, Other (L.part c)) (x μ) : (L.begin x μ).run h' = ((L.begin x μ).run h).map (Prod.map id (movedKept σ)) := drawn (Life.quiet good).1 fun r => moved (stepped (φ := movedKept σ) (by
  have one c x u o s z := t.release (P := (filled (L.part c)).salted) (q := (L.prover c x u o s).salted z) (good.plain.2.2.2 c).1 (other c) s
    fun _ z second => (Aside.salted (fun _ => []) (Aside.salted _ (((good.neat c x u o s).choose_spec.2 z).2 second).2.1).1).2
  simp only [Life.made, evaluate_bind, evaluate_pure, t.string, one]; rfl)) fun _ => rfl
theorem life (laid : ∀ m x r t l, Laid (L.honest.strategy m x r t l)) : Moves h h' (L.program L.any) (movedBatch (Report := Report) σ) (movedPart σ) (movedLife σ) := by
  have more (T : VerifiableInference.Table) (l : List (Bytes × Digest)) (u : ∀ y, T y ≠ none → Seal y) (v : ∀ x ∈ l, Seal (HashCore.bitsOfBytes x.1)) : ∀ y, programAll T l y ≠ none → Seal y := fun y c => (program_some _ _ y c).elim (u y) fun n => let ⟨x, n, e⟩ := List.mem_map.1 n; e ▸ v x n
  refine ⟨fun _ => rfl, fun s u l a => ?_, fun ⟨_, _, a, r, d⟩ j _ b => moved (φ := Prod.map (Option.map (movedPart σ)) fun s => (movedLife σ (y := L.any) (L.any.2, s)).2) (moved (φ := Prod.map (Prod.map (Option.map (movedPart σ)) fun s => (movedLife σ (y := L.any) (L.any.2, default, s)).2.2) id) ?_ fun _ => rfl) fun _ => rfl,
    fun s u => ⟨fun m r a z v => ?_, fun j _ b z v => ?_⟩⟩
  · obtain _ | u := u; · exact sure rfl
    obtain _ | a := a; · exact sure rfl
    show RandomizedOracleAlgorithm.run _ (ite (L.node.budget.Allows s.2.2.1 (some u)) _ _) = (RandomizedOracleAlgorithm.run _ (ite (L.node.budget.Allows s.2.2.1 (some u)) _ _)).map _
    split; swap; · exact sure rfl
    exact moved (a := L.draft s.1 s.2.2.2.1.2 u) (φ := fun d => { d with files := movedFiles σ d.files }) (drawn ((Life.quiet good).2 _) fun y => drawn (Twin2.drawList_quiet ..) fun _ => moved (stepped (t.writeOn (laid u L.bare.blank s.2.2.2.1.2 y []).1 (laid ..).2.2 ..)) fun _ => rfl)
      fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Eq.symm List.map_append))))))
  · simp only [Node.bitCheck, movedLife, List.getElem?_map]
    split; swap; · exact sure rfl
    rename_i i _ _
    obtain _ | ⟨z, _ | _⟩ := d[i]?; exacts [sure rfl, drawn (ManyProofsKit.qb_bind (Twin2.drawList_quiet ..) fun _ => qb_done (Twin2.drawList_quiet ..) _) fun _ => sure (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Eq.symm List.map_set)))) rfl), sure rfl]
  · obtain _ | m := m; · cases (PMF.mem_support_pure_iff ..).1 v; exact u
    obtain _ | a := a; · cases (PMF.mem_support_pure_iff ..).1 v; exact u
    change _ ∈ (RandomizedOracleAlgorithm.run h (ite _ _ _)).support at v; split at v; swap; · cases (PMF.mem_support_pure_iff ..).1 v; exact u
    obtain ⟨draft, -, rfl⟩ := mem_map_run v
    exact more _ _ u fun x m => let ⟨s, _, u⟩ := List.mem_flatMap.1 m; (fitted_few L.node ..).2 x u
  obtain ⟨_, w, rfl⟩ := mem_map_run v; obtain ⟨z, w', rfl⟩ := mem_map_run w
  exact more _ _ u (bitCheck_few (A := L.node) (fun m => (good.small.slots m).2) _ _ _ h z w').2
end Turned
end FlashProve.Compiler.Joint
