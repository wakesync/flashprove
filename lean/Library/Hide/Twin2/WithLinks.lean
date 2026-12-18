-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/WithLinks.lean: one wrapper for all worlds with links. World.withLinks adds to any world, in any monad, the turns of Face/ServiceLinks: a link, a batch,
or a refusal beyond the budget; parts are asked by turn. The real world of a linking service and the ideal world of a linking simulator are such wrappings, and
«lies under, step by step» goes through the wrapper, given the link's step. No protocol here; nothing is bounded.
-/
import Face.ServiceLinks
import Hide.Twin2.ViewBridge

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference
variable {I : Interface} {LinkFile : Type} {m : Type → Type} [Monad m]

/-- **A world with links.** -/
def World.withLinks (W : World m I) (link : W.State → ℕ → m (LinkFile × W.State)) (budget : LinkBudget) : World m (I.withLinks LinkFile) where
  State := List Served × W.State
  start := do
    let started ← W.start
    pure (started.1, started.2.1, [], started.2.2)
  draw := W.draw
  query s input := do
    let answered ← W.query s.2 input
    pure (answered.1, s.1, answered.2)
  batch s b :=
    if budget.Allows s.1 b.mode then match b.mode with
      | none => do
        let made ← link s.2 (s.1.count .link + 1)
        pure ((none, some (.inr made.1), b.corrupted.map (·, none)), s.1 ++ [.link], made.2)
      | some mode => do
        let made ← W.batch s.2 ⟨mode, b.members⟩
        pure ((some mode, some (.inl made.1.2.1), made.1.2.2.map fun own => (own.1, some own.2)), s.1 ++ [.batch], made.2)
    else pure ((b.mode, none, b.corrupted.map (·, none)), s.1 ++ [.refused], s.2)
  part s turn ask := (batchAt s.1 turn).elim (pure (none, s)) fun batch => do
    let made ← W.part s.2 batch ask
    pure (made.1, s.1, made.2)

/-- The batches that a scheduler with links may pick: links, and batches that are met. -/
def okWithLinks {Mode : Type} (ok : Batch Mode → Prop) (b : Batch (Option Mode)) : Prop := ∀ mode ∈ b.mode, ok ⟨mode, b.members⟩

end VerifiableInference

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {I : Interface} {LinkFile AtBatch AtPart : Type}

/-! ## 1. Tools -/

section tools
variable {A B C D : Type}

theorem run_then (x : OptionT PMF A) (f : A → B) : (x >>= fun a => pure (f a)).run = x.run.map (Option.map f) := by
  rw [bind_pure_comp, map_run]; rfl

theorem pmf_then (x : PMF A) (f : A → B) : (x >>= fun a => pure (f a)) = x.map f := PMF.bind_pure_comp f x

theorem maps_eq (p : PMF (Option A)) {f : A → C} {g : C → D} {ψ : A → B} {k : B → D} (e : ∀ a, g (f a) = k (ψ a)) :
    (p.map (Option.map f)).map (Option.map g) = (p.map (Option.map ψ)).map (Option.map k) := by
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · p) (funext fun o => ?_)
  cases o with
  | none => rfl
  | some a => exact congrArg some (e a)

theorem maps_one (p : PMF (Option A)) (f : A → B) (g : B → C) : (p.map (Option.map f)).map (Option.map g) = p.map (Option.map (g ∘ f)) := by
  rw [PMF.map_comp]
  refine congrArg (PMF.map · p) (funext fun o => ?_)
  cases o <;> rfl

theorem under_step {p : PMF (Option A)} {q : PMF B} {ψ : A → B} (h : Under (p.map (Option.map ψ)) q) (f : A → C) (g : C → D) (k : B → D)
    (e : ∀ a, g (f a) = k (ψ a)) : Under ((p.map (Option.map f)).map (Option.map g)) (q.map k) := by
  rw [maps_eq p e]; exact h.map k

theorem underA_step {p : PMF (Option A)} {q : PMF (Option B)} {ψ : A → B} (h : UnderA (p.map (Option.map ψ)) q) (f : A → C) (g : C → D) (k : B → D)
    (e : ∀ a, g (f a) = k (ψ a)) : UnderA ((p.map (Option.map f)).map (Option.map g)) (q.map (Option.map k)) := by
  rw [maps_eq p e]; exact UnderA.map h k

theorem link_range {budget : LinkBudget} {turns : List Served} {Mode : Type} (h : budget.Allows turns (none : Option Mode)) :
    1 ≤ turns.count .link + 1 ∧ turns.count .link + 1 ≤ budget.links := ⟨by omega, h⟩

end tools

section forms
variable {m : Type → Type} [Monad m] (W : World m I) (link : W.State → ℕ → m (LinkFile × W.State)) (budget : LinkBudget) (s : List Served × W.State)
  (members : List (ClientRequest × Bool))

theorem withLinks_link (h : budget.Allows s.1 (none : Option I.Mode)) : (W.withLinks link budget).batch s ⟨none, members⟩ =
    link s.2 (s.1.count .link + 1) >>= fun made =>
      pure ((none, some (.inr made.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [.link], made.2) := if_pos h

theorem withLinks_batch {mode : I.Mode} (h : budget.Allows s.1 (some mode)) : (W.withLinks link budget).batch s ⟨some mode, members⟩ =
    W.batch s.2 ⟨mode, members⟩ >>= fun made =>
      pure ((some mode, some (.inl made.1.2.1), made.1.2.2.map fun own => (own.1, some own.2)), s.1 ++ [.batch], made.2) := if_pos h

theorem withLinks_refused {move : Option I.Mode} (h : ¬ budget.Allows s.1 move) : (W.withLinks link budget).batch s ⟨move, members⟩ =
    pure ((move, none, (Batch.corrupted (⟨move, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [.refused], s.2) := if_neg h

theorem withLinks_part_none {turn : ℕ} (h : batchAt s.1 turn = none) (ask : I.Ask) : (W.withLinks link budget).part s turn ask = pure (none, s) := by
  show (batchAt s.1 turn).elim _ _ = _
  rw [h]; rfl

theorem withLinks_part {turn batch : ℕ} (h : batchAt s.1 turn = some batch) (ask : I.Ask) : (W.withLinks link budget).part s turn ask =
    W.part s.2 batch ask >>= fun made => pure (made.1, s.1, made.2) := by
  show (batchAt s.1 turn).elim _ _ = _
  rw [h]; rfl

end forms

section formsRun
variable (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) (s : List Served × W.State)
  (members : List (ClientRequest × Bool))

theorem run_link (h : budget.Allows s.1 (none : Option I.Mode)) : ((W.withLinks link budget).batch s ⟨none, members⟩).run =
    (link s.2 (s.1.count .link + 1)).run.map (Option.map fun made =>
      ((none, some (.inr made.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [.link], made.2)) :=
  (congrArg OptionT.run (withLinks_link W link budget s members h)).trans (run_then _ _)

theorem run_batch {mode : I.Mode} (h : budget.Allows s.1 (some mode)) : ((W.withLinks link budget).batch s ⟨some mode, members⟩).run =
    (W.batch s.2 ⟨mode, members⟩).run.map (Option.map fun made =>
      ((some mode, some (.inl made.1.2.1), made.1.2.2.map fun own => (own.1, some own.2)), s.1 ++ [.batch], made.2)) :=
  (congrArg OptionT.run (withLinks_batch W link budget s members h)).trans (run_then _ _)

theorem run_part {turn batch : ℕ} (h : batchAt s.1 turn = some batch) (ask : I.Ask) : ((W.withLinks link budget).part s turn ask).run =
    (W.part s.2 batch ask).run.map (Option.map fun made => (made.1, s.1, made.2)) :=
  (congrArg OptionT.run (withLinks_part W link budget s h ask)).trans (run_then _ _)

end formsRun

section formsLaw
variable (W : World PMF I) (link : W.State → ℕ → PMF (LinkFile × W.State)) (budget : LinkBudget) (s : List Served × W.State) (members : List (ClientRequest × Bool))

theorem law_link (h : budget.Allows s.1 (none : Option I.Mode)) : (W.withLinks link budget).batch s ⟨none, members⟩ =
    (link s.2 (s.1.count .link + 1)).map fun made =>
      ((none, some (.inr made.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [.link], made.2) :=
  (withLinks_link W link budget s members h).trans (pmf_then _ _)

theorem law_batch {mode : I.Mode} (h : budget.Allows s.1 (some mode)) : (W.withLinks link budget).batch s ⟨some mode, members⟩ =
    (W.batch s.2 ⟨mode, members⟩).map fun made =>
      ((some mode, some (.inl made.1.2.1), made.1.2.2.map fun own => (own.1, some own.2)), s.1 ++ [.batch], made.2) :=
  (withLinks_batch W link budget s members h).trans (pmf_then _ _)

theorem law_part {turn batch : ℕ} (h : batchAt s.1 turn = some batch) (ask : I.Ask) : (W.withLinks link budget).part s turn ask =
    (W.part s.2 batch ask).map fun made => (made.1, s.1, made.2) :=
  (withLinks_part W link budget s h ask).trans (pmf_then _ _)

end formsLaw

/-! ## 2. Service and simulator -/

theorem lawfulRandomized : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun {_} x => by
    show x.bind .done = x
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun {_ _ _} x f g => by
    show (x.bind f).bind g = x.bind fun a => (f a).bind g
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))

theorem corrupted_eq (members : List (ClientRequest × Bool)) : (members.zipIdx.filter (·.1.2)).map (·.1) = members.filter (·.2) := by
  have : ∀ (l : List (ClientRequest × Bool)) (n : ℕ), ((l.zipIdx n).filter (·.1.2)).map (·.1) = l.filter (·.2) := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons a l ih => intro n; rw [List.zipIdx_cons, List.filter_cons, List.filter_cons]; cases a.2 <;> simp [ih]
  exact this members 0

/-- **The real world of a linking service** is the wrapping of its world. -/
theorem service_withLinks (service : LinkingService I LinkFile) (budget : LinkBudget) (scheduler adversary n) :
    (service.within budget).world.experiment scheduler adversary n = (service.toService.world.withLinks service.link budget).experiment scheduler adversary n := by
  haveI := lawfulRandomized
  have steps := steps_image (W' := (service.within budget).world) (W := service.toService.world.withLinks service.link budget) id rfl
    (fun s x => rfl)
    (fun s b => by
      obtain ⟨turns, state⟩ := s
      obtain ⟨move, members⟩ := b
      have shown : (members.zipIdx.filter (·.1.2)).map (fun member => (member.1.1, (none : Option I.Package))) =
          (Batch.corrupted (⟨move, members⟩ : Batch (Option I.Mode))).map (·, none) := by
        have := corrupted_eq members
        simp only [Batch.corrupted, ← this, List.map_map]
        rfl
      by_cases allowed : budget.Allows turns move
      · cases move with
        | none =>
          refine Eq.trans ?_ (withLinks_link service.toService.world service.link budget (turns, state) members allowed).symm
          simp only [Service.world, LinkingService.within, allowed, if_true, map_bind, bind_assoc, pure_bind, map_pure, id, shown]
          rfl
        | some mode =>
          refine Eq.trans ?_ (withLinks_batch service.toService.world service.link budget (turns, state) members allowed).symm
          simp only [Service.world, LinkingService.within, allowed, if_true, map_bind, bind_assoc, pure_bind, map_pure, id, List.map_map]
          rfl
      · refine Eq.trans ?_ (withLinks_refused service.toService.world service.link budget (turns, state) members allowed).symm
        simp only [Service.world, LinkingService.within, allowed, if_false, map_bind, bind_assoc, pure_bind, map_pure, id, shown]
        rfl)
    (fun s n a => by
      obtain ⟨turns, state⟩ := s
      show _ <$> (batchAt turns n).elim _ _ = (batchAt turns n).elim _ _
      cases batchAt turns n with
      | none => rfl
      | some batch => exact id_map (service.part state batch a >>= fun made => pure (made.1, turns, made.2))) scheduler
  simp only [World.experiment, steps]
  rfl

/-- An image of worlds of laws, under an invariant. -/
theorem steps_image_inv {W' W : World PMF I} (φ : W'.State → W.State) (Inv : W'.State → Prop) (draw : W'.draw = W.draw)
    (query : ∀ s, Inv s → ∀ x, (W'.query s x).map (fun r => (r.1, φ r.2)) = W.query (φ s) x) (queried : ∀ s, Inv s → ∀ x, ∀ r ∈ (W'.query s x).support, Inv r.2)
    (batch : ∀ s, Inv s → ∀ b, (W'.batch s b).map (fun r => (r.1, φ r.2)) = W.batch (φ s) b) (batched : ∀ s, Inv s → ∀ b, ∀ r ∈ (W'.batch s b).support, Inv r.2)
    (part : ∀ s, Inv s → ∀ n a, (W'.part s n a).map (fun r => (r.1, φ r.2)) = W.part (φ s) n a) (parted : ∀ s, Inv s → ∀ n a, ∀ r ∈ (W'.part s n a).support, Inv r.2)
    (scheduler) (adversary : Adversary I) : ∀ n view s, Inv s → W'.steps scheduler adversary n view s = W.steps scheduler adversary n view (φ s) := by
  induction adversary with
  | stop => exact fun _ _ _ _ => rfl
  | query x next ih =>
    intro n view s h
    unfold World.steps
    show (W'.query s x).bind _ = (W.query (φ s) x).bind _
    rw [← query s h x, PMF.bind_map]
    exact VerifiableInference.bind_congr_support fun r hr => ih _ _ _ _ (queried s h x r hr)
  | sample b next ih =>
    intro n view s h
    unfold World.steps
    show (W'.draw b).bind _ = (W.draw b).bind _
    rw [draw]
    exact congrArg _ (funext fun d => ih _ _ _ _ h)
  | askPart i a next ih =>
    intro n view s h
    unfold World.steps
    show (W'.part s i a).bind _ = (W.part (φ s) i a).bind _
    rw [← part s h i a, PMF.bind_map]
    exact VerifiableInference.bind_congr_support fun r hr => ih _ _ _ _ (parted s h i a r hr)
  | nextBatch next ih =>
    intro n view s h
    cases n with
    | zero => rfl
    | succ n =>
      unfold World.steps
      cases scheduler view with
      | none => rfl
      | some b =>
        show (W'.batch s b).bind _ = (W.batch (φ s) b).bind _
        rw [← batch s h b, PMF.bind_map]
        exact VerifiableInference.bind_congr_support fun r hr => ih _ _ _ _ (batched s h b r hr)

/-- What was leaked for the bit checks, by served batch, from the list by turn. -/
def servedOf (turns : List Served) (laters : List (Option AtPart)) : List AtPart := (turns.zip laters).filterMap fun x => if x.1 = .batch then x.2 else none

/-- One entry a turn, and a value at each served batch. -/
def Aligned (turns : List Served) (laters : List (Option AtPart)) : Prop := turns.length = laters.length ∧ ∀ x ∈ turns.zip laters, x.1 = .batch → x.2.isSome

theorem servedOf_snoc {turns : List Served} {laters : List (Option AtPart)} (h : turns.length = laters.length) (turn : Served) (later : Option AtPart) :
    servedOf (turns ++ [turn]) (laters ++ [later]) = servedOf turns laters ++ (if turn = .batch then later else none).toList := by
  unfold servedOf
  rw [List.zip_append h, List.filterMap_append]
  congr 1

theorem Aligned.snoc {turns : List Served} {laters : List (Option AtPart)} (h : Aligned turns laters) {turn : Served} {later : Option AtPart}
    (new : turn = .batch → later.isSome) : Aligned (turns ++ [turn]) (laters ++ [later]) := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [List.zip_append h.1] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 x hx
  · obtain rfl : x = (turn, later) := by simpa using hx
    exact new

theorem servedOf_get : ∀ (turns : List Served) (laters : List (Option AtPart)) (turn : ℕ), Aligned turns laters → turns[turn]? = some .batch →
    ∃ x, laters[turn]? = some (some x) ∧ (servedOf turns laters)[(turns.take turn).count .batch]? = some x
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, a, _ => by simpa using a.1
  | t :: turns, l :: laters, 0, a, h => by
    obtain rfl : t = .batch := by simpa using h
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp (a.2 (.batch, l) (by simp) rfl)
    exact ⟨x, rfl, by simp [servedOf]⟩
  | t :: turns, l :: laters, turn + 1, a, h => by
    obtain ⟨x, e, e'⟩ := servedOf_get turns laters turn ⟨by simpa using a.1, fun y hy => a.2 y (by simp [hy])⟩ (by simpa using h)
    refine ⟨x, by simpa using e, ?_⟩
    by_cases c : t = .batch
    · subst c
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp (a.2 (.batch, l) (by simp) rfl)
      simpa [servedOf] using e'
    · simpa [servedOf, c, List.count_cons] using e'

theorem zipIdx_const {A B : Type} (c : B) : ∀ (l : List A) (n : ℕ), ((l.zipIdx n).map fun member => (member.1, c)) = l.map (·, c)
  | [], _ => rfl
  | a :: l, n => by rw [List.zipIdx_cons, List.map_cons, List.map_cons, zipIdx_const c l]

section ideal
variable (simulator : LinkingSimulator I LinkFile AtBatch AtPart) (budget : LinkBudget) (leak : Batch I.Mode → PMF (AtBatch × AtPart)) (count : ℕ)
  (turns : List Served) (state : simulator.State) (laters : List (Option AtPart)) (members : List (ClientRequest × Bool))

theorem idealL_link (h : budget.Allows turns (none : Option I.Mode)) :
    ((simulator.within budget).world (leakWithLinks leak) count).batch ((turns, state), laters) ⟨none, members⟩ =
      (simulator.link state (turns.count .link + 1)).map fun made =>
        ((none, some (.inr made.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), (turns ++ [.link], made.2), laters ++ [none]) := by
  show (PMF.pure _).bind _ = _
  rw [PMF.pure_bind]
  show (if budget.Allows turns (none : Option I.Mode) then _ else _ : PMF _).bind _ = _
  rw [if_pos h]
  show ((simulator.link state (turns.count .link + 1)).bind _).bind _ = _
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun made => ?_)
  show (PMF.pure _).bind _ = PMF.pure _
  rw [PMF.pure_bind, ← zipIdx_const none _ 0]
  rfl

theorem idealL_batch {mode : I.Mode} (h : budget.Allows turns (some mode)) :
    ((simulator.within budget).world (leakWithLinks leak) count).batch ((turns, state), laters) ⟨some mode, members⟩ =
      (leak ⟨mode, members⟩).bind fun told => (simulator.batch state mode (Batch.corrupted ⟨mode, members⟩) told.1).map fun made =>
        ((some mode, some (.inl made.1), (Batch.corrupted (⟨mode, members⟩ : Batch I.Mode)).zipIdx.map fun member => (member.1, some (made.2.1 member.2))),
          (turns ++ [.batch], made.2.2), laters ++ [some told.2]) := by
  show ((leak ⟨mode, members⟩).map (Prod.map some some)).bind _ = _
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun told => ?_)
  show (if budget.Allows turns (some mode) then _ else _ : PMF _).bind _ = _
  rw [if_pos h]
  show ((simulator.batch state mode (Batch.corrupted ⟨mode, members⟩) told.1).bind _).bind _ = _
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun made => ?_)
  show (PMF.pure _).bind _ = PMF.pure _
  rw [PMF.pure_bind]
  rfl

theorem idealL_refused {move : Option I.Mode} (h : ¬ budget.Allows turns move) :
    ((simulator.within budget).world (leakWithLinks leak) count).batch ((turns, state), laters) ⟨move, members⟩ =
      (leakWithLinks leak ⟨move, members⟩).map fun told =>
        ((move, none, (Batch.corrupted (⟨move, members⟩ : Batch (Option I.Mode))).map (·, none)), (turns ++ [.refused], state), laters ++ [told.2]) := by
  refine congrArg (PMF.bind _) (funext fun told => ?_)
  show (if budget.Allows turns move then _ else _ : PMF _).bind _ = PMF.pure _
  rw [if_neg h]
  show (PMF.pure _).bind _ = PMF.pure _
  rw [PMF.pure_bind, ← zipIdx_const none _ 0]
  rfl

theorem idealL_part_none {turn : ℕ} (h : batchAt turns turn = none) (ask : I.Ask) :
    ((simulator.within budget).world (leakWithLinks leak) count).part ((turns, state), laters) turn ask = PMF.pure (none, (turns, state), laters) := by
  unfold ServiceSimulator.world
  dsimp only
  cases laters[turn]? with
  | none => rfl
  | some later =>
    dsimp only [LinkingSimulator.within]
    rw [h]
    exact PMF.pure_map _ _

theorem idealL_part {turn batch : ℕ} {leaked : AtPart} (h : batchAt turns turn = some batch) (e : laters[turn]? = some (some leaked)) (ask : I.Ask) :
    ((simulator.within budget).world (leakWithLinks leak) count).part ((turns, state), laters) turn ask =
      (simulator.part state batch ask leaked).map fun made => (made.1, (turns, made.2), laters) := by
  unfold ServiceSimulator.world
  dsimp only
  rw [e]
  dsimp only [LinkingSimulator.within]
  rw [h]
  exact PMF.map_comp _ _ _

end ideal

theorem batchAt_some {turns : List Served} {turn batch : ℕ} (h : batchAt turns turn = some batch) :
    turns[turn]? = some .batch ∧ (turns.take turn).count .batch = batch := by
  unfold batchAt at h
  split at h
  · next c => exact ⟨c, Option.some.inj h⟩
  · cases h

/-- **The ideal world of a linking simulator** is the wrapping of its ideal world; the leak of a refused turn is drawn and never read. -/
theorem simulator_withLinks (simulator : LinkingSimulator I LinkFile AtBatch AtPart) (budget : LinkBudget) (leak : Batch I.Mode → PMF (AtBatch × AtPart))
    (count : ℕ) (scheduler adversary n) :
    ((simulator.within budget).world (leakWithLinks leak) count).experiment scheduler adversary n =
      ((simulator.toServiceSimulator.world leak count).withLinks (fun s number => (simulator.link s.1 number).map fun made => (made.1, made.2, s.2)) budget).experiment
        scheduler adversary n := by
  let W : World PMF I := simulator.toServiceSimulator.world leak count
  let L : W.State → ℕ → PMF (LinkFile × W.State) := fun s number => (simulator.link s.1 number).map fun made => (made.1, made.2, s.2)
  have steps := steps_image_inv (W' := (simulator.within budget).world (leakWithLinks leak) count) (W := W.withLinks L budget)
    (fun s => (s.1.1, s.1.2, servedOf s.1.1 s.2)) (fun s => Aligned s.1.1 s.2) rfl
    (fun s _ x => by
      refine Eq.trans ?_ (pmf_then _ _).symm
      show (((simulator.query s.1.2 x).map _).map _).map _ = ((simulator.query s.1.2 x).map _).map _
      simp only [PMF.map_comp]
      rfl)
    (fun s h x r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact h)
    (fun s h b => by
      obtain ⟨⟨turns, state⟩, laters⟩ := s
      obtain ⟨move, members⟩ := b
      by_cases allowed : budget.Allows turns move
      · cases move with
        | none =>
          refine Eq.trans (congrArg (PMF.map _) (idealL_link simulator budget leak count turns state laters members allowed))
            (Eq.trans ?_ (law_link W L budget (turns, (state, servedOf turns laters)) members allowed).symm)
          show _ = PMF.map _ ((simulator.link state (turns.count .link + 1)).map _)
          refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
          refine congrArg (PMF.map · _) (funext fun made => ?_)
          show (_, _, _, servedOf (turns ++ [.link]) (laters ++ [none])) = _
          rw [servedOf_snoc h.1]
          simp
          rfl
        | some mode =>
          refine Eq.trans (congrArg (PMF.map _) (idealL_batch simulator budget leak count turns state laters members allowed))
            (Eq.trans ?_ (law_batch W L budget (turns, (state, servedOf turns laters)) members allowed).symm)
          show _ = PMF.map _ ((leak ⟨mode, members⟩).bind _)
          refine (PMF.map_bind _ _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
          refine congrArg (PMF.bind _) (funext fun told => ?_)
          show _ = PMF.map _ ((simulator.batch state mode (Batch.corrupted ⟨mode, members⟩) told.1).map fun made =>
            ((mode, made.1, (Batch.corrupted (⟨mode, members⟩ : Batch I.Mode)).zipIdx.map fun member => (member.1, made.2.1 member.2)), made.2.2, servedOf turns laters ++ [told.2]))
          refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
          refine congrArg (PMF.map · _) (funext fun made => ?_)
          show (_, _, _, servedOf (turns ++ [.batch]) (laters ++ [some told.2])) = _
          rw [servedOf_snoc h.1]
          simp [List.map_map, Function.comp_def]
          rfl
      · refine Eq.trans (congrArg (PMF.map _) (idealL_refused simulator budget leak count turns state laters members allowed))
          (Eq.trans ?_ (withLinks_refused W L budget (turns, (state, servedOf turns laters)) members allowed).symm)
        refine (PMF.map_comp _ _ _).trans ?_
        refine Eq.trans (congrArg (PMF.map · _) (funext fun told => ?_)) (PMF.map_const _ _)
        show (_, _, _, servedOf (turns ++ [.refused]) (laters ++ [told.2])) = _
        rw [servedOf_snoc h.1]
        simp [Function.const]
        rfl)
    (fun s h b r hr => by
      obtain ⟨⟨turns, state⟩, laters⟩ := s
      obtain ⟨move, members⟩ := b
      by_cases allowed : budget.Allows turns move
      · cases move with
        | none =>
          rw [idealL_link simulator budget leak count turns state laters members allowed] at hr
          obtain ⟨made, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
          exact h.snoc nofun
        | some mode =>
          rw [idealL_batch simulator budget leak count turns state laters members allowed] at hr
          obtain ⟨told, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
          obtain ⟨made, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
          exact h.snoc fun _ => rfl
      · rw [idealL_refused simulator budget leak count turns state laters members allowed] at hr
        obtain ⟨told, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        exact h.snoc nofun)
    (fun s h n a => by
      obtain ⟨⟨turns, state⟩, laters⟩ := s
      cases e : batchAt turns n with
      | none =>
        refine Eq.trans (congrArg (PMF.map _) (idealL_part_none simulator budget leak count turns state laters e a))
          (Eq.trans (PMF.pure_map _ _) (withLinks_part_none W L budget (turns, (state, servedOf turns laters)) e a).symm)
      | some batch =>
        obtain ⟨x, e1, e2⟩ := servedOf_get turns laters n h (batchAt_some e).1
        rw [(batchAt_some e).2] at e2
        refine Eq.trans (congrArg (PMF.map _) (idealL_part simulator budget leak count turns state laters e e1 a))
          (Eq.trans ?_ (law_part W L budget (turns, (state, servedOf turns laters)) e a).symm)
        have right : W.part (state, servedOf turns laters) batch a = (simulator.part state batch a x).map fun made => (made.1, made.2, servedOf turns laters) := by
          unfold W ServiceSimulator.world
          dsimp only
          rw [e2]
        show _ = PMF.map _ (W.part (state, servedOf turns laters) batch a)
        rw [right]
        refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
        rfl)
    (fun s h n a r hr => by
      obtain ⟨⟨turns, state⟩, laters⟩ := s
      cases e : batchAt turns n with
      | none =>
        rw [idealL_part_none simulator budget leak count turns state laters e a] at hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
        exact h
      | some batch =>
        obtain ⟨x, e1, -⟩ := servedOf_get turns laters n h (batchAt_some e).1
        rw [idealL_part simulator budget leak count turns state laters e e1 a] at hr
        obtain ⟨made, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        exact h) scheduler
  show ((simulator.start count).map _ |>.map _).bind _ = (((simulator.start count).map _).bind _).bind _
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine congrArg _ (funext fun started => ?_)
  refine (steps _ _ _ _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩).trans ?_
  show _ = (PMF.pure _).bind _
  rw [PMF.pure_bind]
  rfl

/-- **Under goes through the wrapper.** -/
theorem WorldUnder.withLinks {below : World (OptionT PMF) I} {above : World PMF I} {φ inv ok} (h : WorldUnder below above φ inv ok)
    {link : below.State → ℕ → OptionT PMF (LinkFile × below.State)} {link' : above.State → ℕ → PMF (LinkFile × above.State)} (budget : LinkBudget)
    (under : ∀ s, inv s → ∀ number, 1 ≤ number → number ≤ budget.links → Under ((link s number).run.map (Option.map fun x => (x.1, φ x.2))) (link' (φ s) number))
    (linked : ∀ s, inv s → ∀ number x, 1 ≤ number → number ≤ budget.links → (link s number).run (some x) ≠ 0 → inv x.2) :
    WorldUnder (below.withLinks link budget) (above.withLinks link' budget) (fun s => (s.1, φ s.2)) (fun s => inv s.2) (okWithLinks ok) where
  start := by
    show Under ((below.start >>= fun a => pure _).run.map _) (above.start >>= fun a => pure _)
    rw [run_then, pmf_then]
    exact under_step h.start _ _ _ fun _ => rfl
  started x hx := by
    have hx : (below.start >>= fun a => pure (a.1, a.2.1, ([] : List Served), a.2.2)).run (some x) ≠ 0 := hx
    rw [run_then] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    exact h.started y hy
  draw := h.draw
  query s hs input := by
    show Under ((below.query s.2 input >>= fun a => pure _).run.map _) (above.query (φ s.2) input >>= fun a => pure _)
    rw [run_then, pmf_then]
    exact under_step (h.query s.2 hs input) _ _ _ fun _ => rfl
  queried s hs input x hx := by
    have hx : (below.query s.2 input >>= fun a => pure (a.1, s.1, a.2)).run (some x) ≠ 0 := hx
    rw [run_then] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    exact h.queried s.2 hs input y hy
  batch s hs b hb := by
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows s.1 move
    · cases move with
      | none =>
        rw [run_link below link budget s members allowed, law_link above link' budget (s.1, φ s.2) members allowed]
        exact under_step (under s.2 hs _ (link_range allowed).1 (link_range allowed).2) _ _ _ fun _ => rfl
      | some mode =>
        rw [run_batch below link budget s members allowed, law_batch above link' budget (s.1, φ s.2) members allowed]
        exact under_step (h.batch s.2 hs _ (hb mode rfl)) _ _ _ fun _ => rfl
    · rw [withLinks_refused below link budget s members allowed, withLinks_refused above link' budget (s.1, φ s.2) members allowed]
      show Under ((PMF.pure (some _)).map _) (PMF.pure _)
      rw [PMF.pure_map]; exact Under.pure _
  batched s hs b hb x hx := by
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows s.1 move
    · cases move with
      | none =>
        rw [run_link below link budget s members allowed] at hx
        obtain ⟨y, hy, rfl⟩ := map_support hx
        exact linked s.2 hs _ y (link_range allowed).1 (link_range allowed).2 hy
      | some mode =>
        rw [run_batch below link budget s members allowed] at hx
        obtain ⟨y, hy, rfl⟩ := map_support hx
        exact h.batched s.2 hs _ (hb mode rfl) y hy
    · rw [withLinks_refused below link budget s members allowed] at hx
      obtain rfl := Option.some.inj (pure_mass hx)
      exact hs
  part s hs n ask := by
    cases e : batchAt s.1 n with
    | none =>
      rw [withLinks_part_none below link budget s e, withLinks_part_none above link' budget (s.1, φ s.2) e]
      show Under ((PMF.pure (some _)).map _) (PMF.pure _)
      rw [PMF.pure_map]; exact Under.pure _
    | some batch =>
      rw [run_part below link budget s e, law_part above link' budget (s.1, φ s.2) e]
      exact under_step (h.part s.2 hs batch ask) _ _ _ fun _ => rfl
  parted s hs n ask x hx := by
    cases e : batchAt s.1 n with
    | none =>
      rw [withLinks_part_none below link budget s e] at hx
      obtain rfl := Option.some.inj (pure_mass hx)
      exact hs
    | some batch =>
      rw [run_part below link budget s e] at hx
      obtain ⟨y, hy, rfl⟩ := map_support hx
      exact h.parted s.2 hs batch ask y hy

/-- The same under a world that may abort. -/
theorem WorldUnderA.withLinks {below above : World (OptionT PMF) I} {φ inv ok} (h : WorldUnderA below above φ inv ok)
    {link : below.State → ℕ → OptionT PMF (LinkFile × below.State)} {link' : above.State → ℕ → OptionT PMF (LinkFile × above.State)} (budget : LinkBudget)
    (under : ∀ s, inv s → ∀ number, 1 ≤ number → number ≤ budget.links → UnderA ((link s number).run.map (Option.map fun x => (x.1, φ x.2))) (link' (φ s) number).run)
    (linked : ∀ s, inv s → ∀ number x, 1 ≤ number → number ≤ budget.links → (link s number).run (some x) ≠ 0 → inv x.2) :
    WorldUnderA (below.withLinks link budget) (above.withLinks link' budget) (fun s => (s.1, φ s.2)) (fun s => inv s.2) (okWithLinks ok) where
  start := by
    show UnderA ((below.start >>= fun a => pure _).run.map _) (above.start >>= fun a => pure _).run
    rw [run_then, run_then]
    exact underA_step h.start _ _ _ fun _ => rfl
  started x hx := by
    have hx : (below.start >>= fun a => pure (a.1, a.2.1, ([] : List Served), a.2.2)).run (some x) ≠ 0 := hx
    rw [run_then] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    exact h.started y hy
  draw := h.draw
  query s hs input := by
    show UnderA ((below.query s.2 input >>= fun a => pure _).run.map _) (above.query (φ s.2) input >>= fun a => pure _).run
    rw [run_then, run_then]
    exact underA_step (h.query s.2 hs input) _ _ _ fun _ => rfl
  queried s hs input x hx := by
    have hx : (below.query s.2 input >>= fun a => pure (a.1, s.1, a.2)).run (some x) ≠ 0 := hx
    rw [run_then] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    exact h.queried s.2 hs input y hy
  batch s hs b hb := by
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows s.1 move
    · cases move with
      | none =>
        rw [run_link below link budget s members allowed, run_link above link' budget (s.1, φ s.2) members allowed]
        exact underA_step (under s.2 hs _ (link_range allowed).1 (link_range allowed).2) _ _ _ fun _ => rfl
      | some mode =>
        rw [run_batch below link budget s members allowed, run_batch above link' budget (s.1, φ s.2) members allowed]
        exact underA_step (h.batch s.2 hs _ (hb mode rfl)) _ _ _ fun _ => rfl
    · rw [withLinks_refused below link budget s members allowed, withLinks_refused above link' budget (s.1, φ s.2) members allowed]
      show UnderA ((PMF.pure (some _)).map _) (PMF.pure (some _))
      rw [PMF.pure_map]; exact UnderA.refl _
  batched s hs b hb x hx := by
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows s.1 move
    · cases move with
      | none =>
        rw [run_link below link budget s members allowed] at hx
        obtain ⟨y, hy, rfl⟩ := map_support hx
        exact linked s.2 hs _ y (link_range allowed).1 (link_range allowed).2 hy
      | some mode =>
        rw [run_batch below link budget s members allowed] at hx
        obtain ⟨y, hy, rfl⟩ := map_support hx
        exact h.batched s.2 hs _ (hb mode rfl) y hy
    · rw [withLinks_refused below link budget s members allowed] at hx
      obtain rfl := Option.some.inj (pure_mass hx)
      exact hs
  part s hs n ask := by
    cases e : batchAt s.1 n with
    | none =>
      rw [withLinks_part_none below link budget s e, withLinks_part_none above link' budget (s.1, φ s.2) e]
      show UnderA ((PMF.pure (some _)).map _) (PMF.pure (some _))
      rw [PMF.pure_map]; exact UnderA.refl _
    | some batch =>
      rw [run_part below link budget s e, run_part above link' budget (s.1, φ s.2) e]
      exact underA_step (h.part s.2 hs batch ask) _ _ _ fun _ => rfl
  parted s hs n ask x hx := by
    cases e : batchAt s.1 n with
    | none =>
      rw [withLinks_part_none below link budget s e] at hx
      obtain rfl := Option.some.inj (pure_mass hx)
      exact hs
    | some batch =>
      rw [run_part below link budget s e] at hx
      obtain ⟨y, hy, rfl⟩ := map_support hx
      exact h.parted s.2 hs batch ask y hy

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-- A link in the drafted worlds: a law on the table that gives the files and what is kept from now on. -/
def linkOn {Kept : Type} (link : Kept → ℕ → Table → PMF ((LinkFile × Kept) × Table)) (s : DraftedState Kept Outcome Report) (number : ℕ) :
    PMF (LinkFile × DraftedState Kept Outcome Report) :=
  (link s.1.2.1 number s.1.1).map fun made => (made.1.1, (made.2, made.1.2, s.1.2.2), s.2)

/-- A link in world I: a file. -/
def linkI (programmed : BitString → Prop) {Kept : Type} (link : Kept → ℕ → FileLaw (LinkFile × Kept)) (s : StateI Kept Outcome Report) (number : ℕ) :
    OptionT PMF (LinkFile × StateI Kept Outcome Report) :=
  OptionT.mk <| (fileI programmed s.table s.hidden (link s.kept number)).map <| Option.map fun made =>
    (made.1.1, ⟨made.2.1, made.2.2, made.1.2, s.drafts, s.reports⟩)

/-- What ties the links of a maker of files to those of a maker on tables. -/
structure LinkUnder {below : MakerI Mode Published Outcome Report} {above : MakerA Mode Published Outcome Report} {table : Table} {ok : Batch Mode → Prop}
    (h : MakerUnder below above table ok) (link : below.Kept → ℕ → FileLaw (LinkFile × below.Kept))
    (link' : above.Kept → ℕ → Table → PMF ((LinkFile × above.Kept) × Table)) (links : ℕ) : Prop where
  under : ∀ k t number, 1 ≤ number → number ≤ links → h.holds k t →
    Under ((fileU t (link k number)).map (Option.map fun r => ((r.1.1, h.kept r.1.2), r.2))) (link' (h.kept k) number t)
  linked : ∀ k t number r, 1 ≤ number → number ≤ links → h.holds k t → fileU t (link k number) (some r) ≠ 0 → h.holds r.1.2 r.2

/-- **World I with links lies under the drafted world with links.** -/
theorem draftedI_withLinks {drafter : Drafter Mode Published Outcome Verdict Report verdictOf} {programmed : BitString → Prop}
    {below : MakerI Mode Published Outcome Report} {above : MakerA Mode Published Outcome Report} {table : Table} {ok : Batch Mode → Prop}
    (h : MakerUnder below above table ok) (programs : Programs programmed drafter) (slotsOf : Mode → ℕ) (slots : ℕ)
    {link : below.Kept → ℕ → FileLaw (LinkFile × below.Kept)} {link' : above.Kept → ℕ → Table → PMF ((LinkFile × above.Kept) × Table)} (budget : LinkBudget)
    (links : LinkUnder h link link' budget.links) :
    WorldUnderA ((draftedI drafter programmed below table slotsOf slots).withLinks (linkI programmed link) budget)
      ((draftedA drafter above table slotsOf slots).withLinks (fun s number => OptionT.mk ((linkOn link' s number).map some)) budget)
      (fun s => (s.1, h.state s.2)) (fun s => h.holds s.2.kept s.2.full ∧ ∀ e ∈ s.2.hidden, ¬ programmed e.1) (okWithLinks ok) := by
  refine WorldUnderA.withLinks (draftedI_underA h programs slotsOf slots) budget (fun s hs number one le => ?_) fun s hs number x one le hx => ?_
  · have u := UnderA.under (UnderA.map (fileI_under programmed s.table s.hidden (link s.kept number)) fun r => ((r.1.1, h.kept r.1.2), r.2))
      (links.under s.kept s.full number one le hs.1)
    rw [maps_one] at u
    have v := lift_step u (fun made => (made.1.1, (⟨made.2.1, made.2.2, made.1.2, s.drafts, s.reports⟩ : StateI below.Kept Outcome Report)))
      (fun x => (x.1, h.state x.2)) (fun made => (made.1.1, (made.2, made.1.2, (h.state s).1.2.2), (h.state s).2)) fun _ => rfl
    refine UnderA.trans v (le_of_eq_underA ?_)
    exact (PMF.map_comp _ _ _).symm
  · obtain ⟨made, hm, rfl⟩ := map_support hx
    exact ⟨links.linked s.kept s.full number _ one le hs.1 (UnderA.mass (fileI_under programmed s.table s.hidden (link s.kept number)) (map_mass _ hm)),
      (fileI_grows hm hs.2).2⟩

end FlashProve.Compiler.Twin2
