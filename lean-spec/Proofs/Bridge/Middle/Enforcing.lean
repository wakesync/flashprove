-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Earlier.Page.PublishedGamesSlots
import Statements.Surface.Enforcing
import Proofs.Bridge.Middle.Batches
/-! Provers that enforce a bound or open slots, on the earlier record of proof strings. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
def HolographicIOP.checkWithoutMessages₁ (P : HolographicIOP)
    (C C' : Commitment) (x : SlotRequest) (proof : P.Proof₁) :
    Check Unit := do
  let (slotsRoot, second, result, _) ← P.checkBatch₁ C C' proof
  let opened ← P.readOpening proof.layout slotsRoot second result x.opening
  guard (opened = (x.slot, x.bits))

def HolographicIOP.OpenedPass₁ (P : HolographicIOP)
    (secrets : P.Secrets) (hash : Hash) (keys : P.Keys)
    (published : Statements.Publication)
    (steps : List ((DisclosedStep P × List (ℕ × ℕ)) ×
      Statements.StepAnswer × List Bytes)) : Prop :=
  P.DisclosedPass₁ secrets hash keys published
    (steps.map (Prod.map Prod.fst Prod.fst)) ∧
  ∀ p disclosed opened strings parts openings,
    ((.prove p disclosed, opened), (strings, parts), openings) ∈ steps →
    opened.length = openings.length ∧
    ∀ slot bits opening, ((slot, bits), opening) ∈ opened.zip openings →
      (P.checkWithoutMessages₁ published.commitment
        published.strings.safeguardCommitment ⟨slot, bits, opening⟩
        ⟨p, keys.verifierKey p, strings⟩).Passes hash

def HolographicIOP.boundEnforcingProver₁ (P : HolographicIOP)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : P.Provers) (bound : ProofBound) (steps : ℕ) :
    StatefulProver P.Keys Statements.Publication
      (BatchInstruction P) (Option (Statements.StepAnswer × Bytes)) :=
  let Z := P.batchProver₁ IsValid H ⟨1, 1⟩
  let batchOf (named : ℕ → List ProofRequest) :
      Option (P.BatchLayout × ℕ) → List ProofRequest
    | some (_, number) => named number
    | none => []
  let undisclosed : P.BatchLayout × ℕ → P.BatchLayout × List (ℕ × ProofRequest)
    | (p, _) => (p, [])
  { Secrets := P.Secrets × (ℕ → List ProofRequest)
    Witness := Unit
    State := (ℕ → List ProofRequest) × H.Memory₁ ×
      List (Option (Option P.BatchLayout × Statements.StepAnswer))
    start
      | keys, (x, named) => do
        let (published, memory) ← Z.start keys x
        pure (published, named, memory, [])
    prove
      | keys, (named, memory, log), .inl step, _ =>
        let layout := step.map Prod.fst
        if bound.Admits (log.reduceOption.map Prod.fst) layout then do
          let unread : ProofRequest := ⟨[], [], 0, 0⟩  -- only slots are read
          let withAllSlots p :=
            (p, (List.range (P.maxBatchSize p)).map (·, unread))
          let ((strings, parts), memory) ← Z.prove keys memory
            (layout.map withAllSlots) (batchOf named step)
          let envelopes : Bytes × Bytes → DeterministicAlgorithm Bytes
            | (_, opening) => do
              pure ((opening.drop 4).take 64 ++ (← hash (tagged 24
                ((opening.drop 68).take (32 + layout.elim 0 P.maskLength)))))
          let salted ← withWorkFallback (parts.mapM envelopes)
          pure (some ((strings, []), salted.flatten),
            named, memory, log ++ [some (layout, strings, parts)])
        else pure (none, named, memory, log ++ [none])
      | _, (named, memory, log), .inr (i, _, slot, _), _ =>
        match log[i]?.join with
        | some (_, strings, parts) =>
          pure (some ((strings, parts[slot]?.toList), []), named, memory, log)
        | none => pure (none, named, memory, log)
    Admits
      | (x, named), earlier, instruction, _ =>
        let done := earlier.filterMap Sum.getLeft?
        match instruction with
        | .inl step => done.length < steps ∧
          Z.Admits x [] (step.map undisclosed)
            (batchOf named step)
        | .inr (i, p, slot, r) =>
          ∃ number, done[i]? = some (some (p, number)) ∧
            Z.Admits x [] (.prove p [(slot, r)]) (named number) }

def HolographicIOP.InstructionsPass₁ (P : HolographicIOP)
    (bound : ProofBound) (secrets : P.Secrets) (hash : Hash)
    (keys : P.Keys) (published : Statements.Publication)
    (instructions : List (BatchInstruction P × Option (Statements.StepAnswer × Bytes))) :
    Prop :=
  let steps := leftEntries instructions
  let stringsOf : Statements.StepAnswer × Bytes → ProofStrings
    | ((strings, _), _) => strings
  (let answered : Option (P.BatchLayout × ℕ) × Option (Statements.StepAnswer × Bytes) →
      Bool
    | (_, answer) => answer.isSome
  ∀ i step answer, steps[i]? = some (step, answer) →
    (answer.isSome ↔ bound.Admits
      (((steps.take i).filter answered).map Prod.fst) step)) ∧
  (∀ i disclosed answer, (.inr (i, disclosed), answer) ∈ instructions →
    ∃ step earlier, steps[i]? = some (step, earlier) ∧
      earlier.map stringsOf = answer.map stringsOf) ∧
  let asStep : BatchInstruction P × Option (Statements.StepAnswer × Bytes) →
      Option (DisclosedStep P × Statements.StepAnswer)
    | (_, none) => none
    | (.inl none, some (a, _)) => some (.renew, a)
    | (.inl (some (p, _)), some (a, _)) => some (.prove p [], a)
    | (.inr (_, p, slot, r), some (a, _)) => some (.prove p [(slot, r)], a)
  { P with Allows _ _ := True }.DisclosedPass₁ secrets hash keys published
    (instructions.filterMap asStep)

def HolographicIOP.slotOpeningProver₁ (P : HolographicIOP)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (bitsAt : P.BatchLayout → P.Secrets →
      List (List Token × List Token) → (slot : ℕ) → ℕ)
    (H : P.Provers) (bound : ProofBound) (steps : ℕ) :
    StatefulProver P.Keys Statements.Publication
      (BatchInstruction P ⊕ ℕ × P.BatchLayout × ℕ × ℕ)
      (Option (Statements.StepAnswer × Bytes)) :=
  let Z := P.boundEnforcingProver₁ IsValid H bound steps
  let message (r : ProofRequest) := (r.score :: r.prompt, r.output)
  { Z with
    prove
      | keys, state, .inl instruction, u => Z.prove keys state instruction u
      | keys, state, .inr (i, p, slot, bits), u => do
        let (answer, state) ←
          Z.prove keys state (.inr (i, p, slot, ⟨[], [], 0, bits⟩)) u
        let openingOnly : Bytes × Bytes → Bytes × Bytes
          | (_, opening) => ([], opening)
        let withoutClient : Statements.StepAnswer × Bytes → Statements.StepAnswer × Bytes
          | ((strings, parts), rest) =>
            ((strings, parts.map openingOnly), rest)
        pure (answer.map withoutClient, state)
    Admits
      | (x, named), earlier, y, u =>
        let instructions := earlier.filterMap Sum.getLeft?
        match y with
        | .inl instruction => Z.Admits (x, named) instructions instruction u
        | .inr (i, p, slot, bits) => ∃ number,
          (instructions.filterMap Sum.getLeft?)[i]? =
            some (some (p, number)) ∧
          Z.Admits (x, named) [] (.inl (some (p, number))) u ∧
          slot < P.maxBatchSize p ∧
          bits = bitsAt p x ((named number).map message) slot }


section
variable {K A A' X Y Y' C C' : Type}
def Sim.openingSlots {Z : StatefulProver K A X (Divided C (Bytes × Bytes))} {Z' : StatefulProver K A' X (Divided C' (Bytes × Bytes))} (c : Sim Z Z') (g : C' → C) (f : C → C')
    (fg : ∀ x, f (g x) = x) (e : c.gY = Prod.map g id) (r d) : Sim (Z.openingSlots r d) (Z'.openingSlots (r ∘ c.w) d) :=
  { c with
    gY := Prod.map (Prod.map g id) id, fY := Prod.map (Prod.map f id) id, hY := fun ((_, _), _) => by simp only [Prod.map_apply, fg, id]
    prove := fun k st (step, opened) u => by
      simp only [StatefulProver.openingSlots, map_bind, map_pure]; erw [c.prove, bind_map_left, e]; rfl
    admits := fun x l (step, opened) u => and_congr_left' (c.admits ..) }
def Sim.restrictedTo {Z : StatefulProver K A X Y} {Z' : StatefulProver K A' X Y'} (c : Sim Z Z') {Q Q'} (e : ∀ x l y u, Q (c.s x) l y (c.w u) ↔ Q' x l y u) : Sim (Z.restrictedTo Q) (Z'.restrictedTo Q') :=
  { c with admits := fun x l y u => and_congr (c.admits ..) (e ..) }
theorem void_eq {α} (a : RandomizedAlgorithm α) : discard a = a >>= fun _ => pure () := rfl
/-- Bounds go back where each state of Z asks as some state of Z'. -/
theorem Sim.bound_back {Z : StatefulProver K A X Y} {Z' : StatefulProver K A' X Y'} (c : Sim Z Z') (τ : Z.State → Z'.State) (like : ∀ k st x u, discard (Z.prove k st x (c.w u)) = discard (Z'.prove k (τ st) x u))
    {a b} : Z'.QueryBound a b → Z.QueryBound a b := c.bound_old fun k st x u => ⟨τ st, by
  obtain ⟨u, rfl⟩ := c.w.surjective u; rw [like, c.prove, void_eq, void_eq, bind_map_left]⟩
end
variable {P : HolographicIOP}
theorem without_new (C C' x) (π : P.Proof₁) : P.checkWithoutMessages₁ C C' x π = P.checkWithoutMessages C C' x π.new := rfl
attribute [local irreducible] decides HolographicIOP.DisclosedPass HolographicIOP.DisclosedPass₁ in
theorem openedPass_old {x hash keys published steps} : P.OpenedPass₁ x hash keys (Publication.old published) (steps.map (Prod.map id (Prod.map StepAnswer.old id))) ↔ P.OpenedPass x hash keys published steps := by
  obtain ⟨⟨C, C'⟩, first⟩ := published
  unfold HolographicIOP.OpenedPass₁ HolographicIOP.OpenedPass
  simp only [without_new]
  refine and_congr (by rw [← disclosedPass_old, List.map_map, List.map_map]; rfl) ⟨fun k p d o D s parts os m => k p d o (s.old D) parts os (List.mem_map.2 ⟨_, m, rfl⟩), fun k p d o s parts os m => ?_⟩
  obtain ⟨⟨⟨y, o'⟩, ⟨⟨D, s'⟩, parts'⟩, os'⟩, m', e⟩ := List.mem_map.1 m
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : y = .prove p d ∧ o' = o ∧ s'.old D = s ∧ parts' = parts ∧ os' = os := by simpa only [Prod.map_apply, id, Prod.mk.injEq, StepAnswer.old, and_assoc] using e
  exact k _ _ _ _ _ _ _ m'
abbrev Answer.old : Option (StepAnswer × Bytes) → Option (Statements.StepAnswer × Bytes) := Option.map (Prod.map StepAnswer.old id)
abbrev Answer.new : Option (Statements.StepAnswer × Bytes) → Option (StepAnswer × Bytes) := Option.map (Prod.map StepAnswer.new id)
theorem left_mapped {α β γ δ : Type} (f : γ → δ) (l : List ((α ⊕ β) × γ)) : leftEntries (l.map (Prod.map id f)) = (leftEntries l).map (Prod.map id f) := by
  induction l with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_ | _, _⟩ <;> simp only [List.map_cons, Prod.map_apply, id, leftEntries, ih]
theorem strings_same {a b : Option (StepAnswer × Bytes)} : (Answer.old a).map (·.1.1) = (Answer.old b).map (·.1.1) ↔ a.map (·.1.1) = b.map (·.1.1) := by
  rcases a with _ | ⟨⟨⟨_, ⟨_, _, _⟩⟩, _⟩, _⟩ <;> rcases b with _ | ⟨⟨⟨_, ⟨_, _, _⟩⟩, _⟩, _⟩ <;> simp [StepAnswer.old]; tauto
theorem instructionsPass_old {b x hash keys published l} : P.InstructionsPass₁ b x hash keys (Publication.old published) (l.map (Prod.map id Answer.old)) ↔ P.InstructionsPass b x hash keys published l := by
  unfold HolographicIOP.InstructionsPass₁ HolographicIOP.InstructionsPass
  dsimp only; rw [left_mapped]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [List.getElem?_map, Option.map_eq_some_iff, ← List.map_take, List.filter_map, List.map_map]
    constructor
    · intro k i step a m
      simpa [Function.comp_def] using k i step _ ⟨_, m, rfl⟩
    · rintro k i step _ ⟨⟨_, a⟩, m, ⟨⟩⟩
      simpa [Function.comp_def] using k i _ a m
  · simp only [List.getElem?_map, Option.map_eq_some_iff]
    refine ⟨fun k i d a m => ?_, fun k i d a m => ?_⟩
    · obtain ⟨_, _, ⟨⟨_, e⟩, u, ⟨⟩⟩, v⟩ := k i d _ (List.mem_map.2 ⟨_, m, rfl⟩); exact ⟨_, e, u, strings_same.1 v⟩
    · obtain ⟨⟨_, a'⟩, m', e⟩ := List.mem_map.1 m
      cases e; obtain ⟨_, e, u, v⟩ := k _ _ _ m'; exact ⟨_, _, ⟨_, u, rfl⟩, strings_same.2 v⟩
  · refine .trans (iff_of_eq ?_) (disclosedPass_old (P := { P with Allows := fun _ _ => True }))
    congr 1
    rw [List.filterMap_map, List.map_filterMap]; congr 1
    funext ⟨y, a⟩
    rcases y with (_ | ⟨_, _⟩) | ⟨_, _, _, _⟩ <;> rcases a with _ | ⟨_, _⟩ <;> rfl
section
variable (IsValid) (H : P.Provers) (b : ProofBound) (t : ℕ)
abbrev logged {α β γ : Type} (f : β → γ) : List (Option (α × β)) → List (Option (α × γ)) := List.map (Option.map (Prod.map id f))
theorem logged_first {α β γ : Type} (f : β → γ) (l : List (Option (α × β))) : (logged f l).reduceOption.map Prod.fst = l.reduceOption.map Prod.fst := by
  rw [List.reduceOption_map, List.map_map]; rfl
def enforcing_sim : Sim (P.boundEnforcingProver₁ IsValid H b t) (P.boundEnforcingProver IsValid H b t) where
  gP := Publication.old; fP := Publication.new; gY := Answer.old; fY := Answer.new
  hP _ := rfl; hY := fun | none => rfl | some _ => rfl
  s := .refl _; w := .refl _
  σ x := (x.1, HolographicIOP.Provers.Memory.old x.2.1, logged StepAnswer.old x.2.2)
  start := fun k (x, named) => by
    show H.start₁ x id >>= _ = _ <$> (H.start x id >>= _)
    rw [start_old]; erw [bind_map_left, map_bind]; rfl
  prove := fun k (named, memory, log) y u => by
    unfold HolographicIOP.boundEnforcingProver₁ HolographicIOP.boundEnforcingProver
    rcases y with step | ⟨i, _, slot, _⟩
    · dsimp only; rw [logged_first]; split
      · erw [(batchProver_sim IsValid H ⟨1, 1⟩).prove k memory, bind_map_left, map_bind]
        refine bind_congr fun ((_, _), _) => ?_
        rw [map_bind]; exact bind_congr fun _ => congrArg pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (List.map_append (l₂ := [some (_, _, _)])).symm)))
      · exact congrArg pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (List.map_append (l₂ := [none])).symm)))
    · dsimp only; rw [List.getElem?_map]
      rcases log[i]? with _ | _ | ⟨_, _, _⟩ <;> rfl
  admits := fun (_, _) _ y _ => by rcases y with _ | ⟨_, _, _, _⟩ <;> rfl
abbrev forget (x : (P.boundEnforcingProver₁ IsValid H b t).State) : (P.boundEnforcingProver IsValid H b t).State :=
  (x.1, (⟨x.2.1.1, x.2.1.2.1.1, x.2.1.2.1.2, x.2.1.2.2.1, x.2.1.2.2.2.1⟩, x.2.1.2.2.2.2.new), logged StepAnswer.new x.2.2)
theorem enforcing_like (k st y u) : discard ((P.boundEnforcingProver₁ IsValid H b t).prove k st y u) = discard ((P.boundEnforcingProver IsValid H b t).prove k (forget IsValid H b t st) y u) := by
  obtain ⟨named, ⟨x, ⟨ρ, salts⟩, ρ', outputs, published⟩, log⟩ := st
  unfold HolographicIOP.boundEnforcingProver₁ HolographicIOP.boundEnforcingProver
  rcases y with step | ⟨i, _, slot, _⟩
  · dsimp only; rw [logged_first]; split; swap; · rfl
    rcases step with _ | ⟨_, _⟩ <;> simp only [HolographicIOP.batchProver₁, HolographicIOP.batchProver, HolographicIOP.Provers.renew, HolographicIOP.Provers.prove, HolographicIOP.Provers.commitOutputs, Proofs.Keys.ruled_bind, ruled_pure, void_eq, Option.map_none, Option.map_some, bind_assoc, pure_bind] <;> rfl
  · dsimp only; rw [List.getElem?_map]
    rcases log[i]? with _ | _ | ⟨_, _, _⟩ <;> rfl
def opening_sim (β) : Sim (P.slotOpeningProver₁ IsValid β H b t) (P.slotOpeningProver IsValid β H b t) :=
  { enforcing_sim IsValid H b t with
    prove := fun k st y u => by
      rcases y with y | ⟨i, p, slot, bits⟩; · exact (enforcing_sim IsValid H b t).prove k st y u
      unfold HolographicIOP.slotOpeningProver₁ HolographicIOP.slotOpeningProver; dsimp only
      erw [(enforcing_sim IsValid H b t).prove k st _ u, bind_map_left, map_bind]
      exact bind_congr fun | (none, _) => rfl | (some _, _) => rfl
    admits := fun (_, _) _ y _ => by
      rcases y with (_ | ⟨_, _, _, _⟩) | ⟨_, _, _, _⟩ <;> rfl }
theorem opening_like (β k st y u) : discard ((P.slotOpeningProver₁ IsValid β H b t).prove k st y u) = discard ((P.slotOpeningProver IsValid β H b t).prove k (forget IsValid H b t st) y u) := by
  rcases y with y | ⟨i, p, slot, bits⟩; · exact enforcing_like ..
  have := enforcing_like IsValid H b t k st (.inr (i, p, slot, ⟨[], [], 0, bits⟩)) u
  unfold HolographicIOP.slotOpeningProver₁ HolographicIOP.slotOpeningProver
  simp only [void_eq, bind_assoc, pure_bind] at this ⊢; exact this
def slots_sim : Sim ((P.batchProver₁ IsValid H b).openingSlots id DisclosedStep.disclosing) ((P.batchProver IsValid H b).openingSlots id DisclosedStep.disclosing) :=
  (batchProver_sim IsValid H b).openingSlots (fun x => x.2.old x.1) (fun x => (x.safeguardCommitment, x.new)) (fun _ => rfl) rfl id _
end
end Statements.Surface
