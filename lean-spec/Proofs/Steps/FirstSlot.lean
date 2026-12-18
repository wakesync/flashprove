-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.OnceSlots

/-! The implementation's theorem on bit checks of the first slots, for a service without renewals. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Steps
open FlashProve FlashProve.Compiler FlashProve.Compiler.OwnSlot VerifiableInference Prob Later Star Function
variable {T : ServiceTypes} {G V Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape) (k : ℕ) (table : VerifiableInference.Table) {most : ℕ} (small : ∀ mode, (protocol mode).slots ≤ most)

noncomputable def firstSimulator : ServiceSimulator (proofsOnly T.Mode (List ProofFiles) Report) (List Bool × List ℕ) (List Report) :=
  { honest.simulator table with part := (Drafter.simulator (verdictOf := honest.verdictOf) { honest.drafter with bitChecked outcome := min k (protocol outcome.1).slots } 0).part }

theorem part_unlinked {Mode P O : Type} {f : Report → Option V} (D : Drafter Mode P O V Report f) {C : Type} (link after) (c : Option C) (L r a i reports) :
    (D.simulator 0).part (L, r, a) i () reports = (((D.linking link after).toDrafter.simulator 0).part (L, (c, r), a) i () reports).map fun x => (x.1, x.2.1, x.2.2.1.2, x.2.2.2) := by
  simp only [Drafter.simulator]
  rcases a[i]? with _ | ⟨d, _ | files⟩
  all_goals simp only [bind, pure, PMF.map_bind, PMF.pure_map]
  rfl

include small later in
theorem part_first {z L L' r a} (u : Agree z L L') (i reports) : let cut := Prod.map id (Option.map (List.take k)); let n (d : Draft (Σ mode, (protocol mode).Outcome)) := (protocol d.outcome.1).slots
    Over ((honest.simulator table).part (L, r, a) i () reports) (((firstSimulator honest k table).part (L', r, a.map cut) i () (reports.take k)).bind fun b =>
      (draws (List.replicate ((a.map cut)[i]?.elim 0 fun d => if d.2.isNone then n d.1 - min k (n d.1) else 0) (lawOf (drawBytes 32)))).map (b, ·)) fun x y =>
      x.1.map (firstSlots k) = y.1.1 ∧ y.1.2.2 = (x.2.2.1, x.2.2.2.map cut) ∧ Agree (z ++ y.2) x.2.1 y.1.2.1 ∧ y.2.length + x.2.2.2.countP (·.2.isNone) * most ≤ a.countP (·.2.isNone) * most := by
  intro cut n
  have e₁ : (honest.simulator table).part (L, r, a) i () reports = ((honest.linkingSimulator later fun _ => none).part (L, (none, r), a) i () reports).map
      fun x => (x.1, x.2.1, x.2.2.1.2, x.2.2.2) := part_unlinked honest.drafter _ _ none ..
  have e₂ : (firstSimulator honest k table).part (L', r, a.map cut) i () (reports.take k) = ((honest.firstSlotsSimulator later (fun _ => none) k).part (L', (none, r), a.map cut) i () (reports.take k)).map
      fun x => (x.1, x.2.1, x.2.2.1.2, x.2.2.2) := by
    simp only [firstSimulator, Honest.firstSlotsSimulator, Drafter.simulator]
    rcases (a.map cut)[i]? with _ | ⟨d, _ | files⟩
    · erw [PMF.pure_map]; rfl
    · erw [PMF.map_bind]; refine congrArg (PMF.bind _) (funext fun _ => ?_); erw [PMF.pure_map]; rfl
    · erw [PMF.pure_map]; rfl
  rw [e₁, e₂]
  refine .of ((part_over honest later (fun _ => none) k small (r := (none, r)) (a := a) u i reports).map
    (g := fun y => ((y.1.1, y.1.2.1, y.1.2.2.1.2, y.1.2.2.2), y.2)) fun x y w => ?_) rfl ((PMF.bind_map ..).trans (.symm ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))))
  exact ⟨w.1, congrArg (fun s => (s.1.2, s.2)) w.2.1, w.2.2⟩

noncomputable def shutFirst (leak count all) (room : count * most ≤ all) : Shut (cutWorld (I := proofsOnly T.Mode (List ProofFiles) Report) (firstSlots k) ((honest.simulator table).world leak count))
    ((firstSimulator honest k table).world (trimmedLeak (·.take k) leak) count) (lawOf (drawBytes 32)) Hit count all where
  Ahead n z σ τ := τ.1.2 = (σ.1.2.1, σ.1.2.2.map (Prod.map id (Option.map (·.take k)))) ∧ τ.2 = σ.2.map (·.take k) ∧ Agree z σ.1.1 τ.1.1 ∧
    z.length + (σ.1.2.2.countP (·.2.isNone) + n) * most ≤ all
  few _ _ _ _ r := le_self_add.trans r.2.2.2
  start := .map (R := fun a b => a = b ∧ a.2.2.2.2 = []) (.both fun _ => .pure ⟨rfl, rfl⟩) <| by
    rintro ⟨_, _, _, _, _⟩ _ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by simpa using room⟩
  draw := rfl
  query n z σ τ y r u := .of ((r.2.2.1.answer u).map fun _ _ e => by exact ⟨e.1, r.1, r.2.1, e.2, r.2.2.2⟩) (PMF.map_comp ..) (PMF.map_comp ..)
  batch := by
    rintro ⟨⟨L', _, _⟩, _⟩ ⟨move, members⟩
    refine ⟨0, ?_⟩
    rintro n z ⟨⟨L, r, a⟩, kept⟩ ⟨⟨⟩, ⟨⟩, u, v⟩
    refine undrawn ?_; simp only [List.append_nil]
    refine .of (.both fun ⟨now, told⟩ => Over.bind (R := fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ y.2.2.2 = (x.2.2.2.1, x.2.2.2.2.map (Prod.map id (Option.map (·.take k)))) ∧
      Agree z x.2.2.1 y.2.2.1 ∧ x.2.2.2.2.countP (·.2.isNone) ≤ a.countP (·.2.isNone) + 1) ?_ ?_) rfl (PMF.bind_map ..)
    · refine (u.blind (a := honest.drafter.draft r _) (asks_unasked _)).bind ?_
      rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
      exact .pure (by exact ⟨rfl, rfl, by simp, w.both _, by simp⟩)
    · rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, w, x⟩
      exact .pure ⟨rfl, rfl, by simp, w, le_trans (by dsimp only at x ⊢; gcongr _ + ?_ * _; omega) v⟩
  part := by
    rintro ⟨⟨L', r, b⟩, kept'⟩ i _
    refine ⟨kept'[i]?.elim 0 fun _ => b[i]?.elim 0 fun d => if d.2.isNone then (protocol d.1.outcome.1).slots - min k (protocol d.1.outcome.1).slots else 0, ?_⟩
    rintro n z ⟨⟨L, _, a⟩, kept⟩ ⟨⟨⟩, ⟨⟩, u, v⟩
    simp only [cutWorld, ServiceSimulator.world, List.getElem?_map (l := kept)]
    rcases kept[i]? with _ | told
    · simp only [Option.map, Option.elim, bind, pure, PMF.pure_map, PMF.pure_bind, List.replicate_zero, draws]
      exact .pure ⟨rfl, rfl, rfl, by simpa using u, by simpa using v⟩
    simp only [Option.map, Option.elim, bind, pure, PMF.bind_map, PMF.map_comp, comp_def]
    refine .of ((part_first honest later k table small u i told).map (g := fun y => ((y.1.1, y.1.2, kept.map (·.take k)), y.2)) fun x y w => ?_) rfl (by simp only [PMF.map_bind, PMF.map_comp]; rfl)
    exact ⟨w.1, w.2.1, rfl, w.2.2.1, by have := w.2.2.2; simp only [List.length_append, add_mul] at v ⊢; omega⟩

include small later in
omit table in
theorem first_hides {n s leak limits ε} (zk : Sealed.FromTables n (honest.simulator ·) s leak limits ε) :
    Sealed.FromTables n (firstSimulator honest k) (s.trimming (firstSlots k)) (trimmedLeak (·.take k) leak) limits (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := fun l le run => by
  let table : VerifiableInference.Table := (l.lookup ·)
  refine ⟨(Extending.triangle _ _ _).trans (add_le_add ?_ (near (shutFirst honest later k table small leak _ _ (Nat.mul_le_mul_right _ run.few)) hit_rare _ run.bounded)), ?_⟩
  · rw [show (s.trimming (firstSlots k)).world = cutWorld (firstSlots k) s.world from rfl, cut_experiment, cut_experiment]
    exact near_mapAt _ (zk l le (cutRun _ run)).1
  let each := Twin2.consistentAt honest.drafter table (fun mode => (protocol mode).slots) (protocol honest.first).slots
  exact Consistent.log (X := firstSimulator honest k table) ⟨(·.1), each.again, each.learns, each.query, each.batch,
    (Twin2.consistentCore (verdictOf := honest.verdictOf) { honest.drafter with bitChecked outcome := min k (protocol outcome.1).slots } 0).part⟩ ..

end Proofs.Steps
