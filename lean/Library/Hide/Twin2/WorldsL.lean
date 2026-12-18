-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Copyright (c) 2026 James Waters; Copyright (c) 2026 Emile; Apache-2.0) for a part.
Hide/Twin2/WorldsL.lean: Worlds and Loose with links. The one-time proofs of all lives are drawn ahead; a link's turn shows its own, a batch reads those of the current life.
The honest views lie under one world J but for an overload in each life.
-/
import Hide.Twin2.FamilyL
import Hide.Twin2.WithLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report LinkFile : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The simulator's law of batches, by life. -/
structure Lives (bounds : HidingBounds) where
  places : ℕ → T.Mode → Tosses → ℕ → Finset ℕ
  few : ∀ life mode tosses i, (places life mode tosses i).card ≤ bounds.opens
  shared : ℕ → ∀ mode, Tosses → ℕ → List (Bytes × Bytes) → List (ℕ → Bytes) → PMF (Shared (protocol mode))

/-- The public steps, with links. The coins are by life; a link is given its one-time proofs without anchors and copies. -/
structure FrameL (LinkFile : Type) where
  Ahead : Type
  AheadOf : T.Mode → Type
  State : Type
  law : PMF Ahead
  lawAt : ∀ mode, PMF (AheadOf mode)
  coins : Ahead → ℕ → ℕ → SetupCoins
  tosses : ∀ mode, AheadOf mode → Tosses
  start : Ahead → Object honest → PMF (Commitment × List ProofFiles × State)
  query : State → BitString → PMF (Digest × State)
  batch : State → (b : Batch T.Mode) → AheadOf b.mode → View (protocol := protocol) (Report := Report) b.mode → PMF (Shown (Files (T := T) (Report := Report)) × State)
  part : State → ℕ → Unit → PMF (Option (Files (T := T) (Report := Report)).Part × State)
  link : Ahead → State → ℕ → Object honest → PMF (LinkFile × State)

variable {honest} {bounds : HidingBounds} (V : Lives (protocol := protocol) bounds) (F : FrameL honest LinkFile) (told : Batch T.Mode → PMF (BatchLeak Report)) (budget : LinkBudget) (free : ℕ → Prop)

def Lives.at (life : ℕ) (o : Object honest) (b : Batch T.Mode) (tosses : Tosses) (copy : ℕ) : PMF (View (protocol := protocol) (Report := Report) b.mode) :=
  let given := handed (V.places life b.mode tosses) copy o
  (V.shared life b.mode tosses copy given.1 given.2).bind fun shared => (told b).map fun told => (copy, shared, told)

def Lives.online (life : ℕ) (o : Object honest) (b : Batch T.Mode) (tosses : Tosses) : PMF (View (protocol := protocol) (Report := Report) b.mode) :=
  (PMF.uniformOfFintype (Fin ((protocol honest.first).model.copies - 1 + 1))).bind fun copy => V.at told life o b tosses (copy.val + 1)

theorem Lives.at_fst {life} {o : Object honest} {b tosses copy v} (ne : V.at told life o b tosses copy v ≠ 0) : v.1 = copy := by
  obtain ⟨_, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 ne
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  rfl

theorem Lives.online_reads {life} {o o' : Object honest} {b tosses v} (same : handed (V.places life b.mode tosses) v.1 o = handed (V.places life b.mode tosses) v.1 o') :
    V.online told life o b tosses v = V.online told life o' b tosses v := by
  simp only [Lives.online, PMF.bind_apply]
  refine tsum_congr fun copy => congrArg _ ?_
  by_cases e : v.1 = copy.val + 1
  · rw [Lives.at, Lives.at, ← e, same]
  · rw [by_contra fun ne => e (V.at_fst told (o := o) ne), by_contra fun ne => e (V.at_fst told (o := o') ne)]

/-! ## 1. The worlds -/

section
variable {X : Type} (law : F.Ahead → PMF (Option X)) (family : F.Ahead → X → Family honest)
  (seen : F.Ahead → X → ℕ → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode)))

/-- The honest views, without links; the state holds the life. -/
@[reducible] def FrameL.base : World (OptionT PMF) (Files (T := T) (Report := Report)) where
  State := (F.Ahead × X) × ℕ × F.State
  start := OptionT.mk (F.law.bind fun ahead => obind (law ahead) fun x =>
    (F.start ahead (cutAt (fun _ _ => ∅) (family ahead x 0))).map fun y => some (y.1, y.2.1, (ahead, x), 0, y.2.2))
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query s x := OptionT.mk ((F.query s.2.2 x).map fun z => some (z.1, s.1, s.2.1, z.2))
  batch s b := OptionT.mk ((F.lawAt b.mode).bind fun own => obind (seen s.1.1 s.1.2 s.2.1 b (F.tosses _ own)) fun v =>
    (F.batch s.2.2 b own v).map fun z => some (z.1, s.1, s.2.1, z.2))
  part s n ask := OptionT.mk ((F.part s.2.2 n ask).map fun z => some (z.1, s.1, s.2.1, z.2))

def FrameL.linkStep (s : (F.Ahead × X) × ℕ × F.State) (number : ℕ) : OptionT PMF (LinkFile × (F.Ahead × X) × ℕ × F.State) :=
  OptionT.mk ((F.link s.1.1 s.2.2 number (cutAt (fun _ _ => ∅) (family s.1.1 s.1.2 number))).map fun z => some (z.1, s.1, number, z.2))

/-- **The honest views with links.** -/
@[reducible] def FrameL.plain := (F.base law family seen).withLinks (F.linkStep family) budget

end

/-- The views of the simulator's law over a family, with the logs by life, aborting at overload in a life that isn't free. -/
@[reducible] def FrameL.readBase (ahead : F.Ahead) (o : Family honest) : World (OptionT PMF) (Files (T := T) (Report := Report)) where
  State := ℕ × F.State × (ℕ → Log)
  start := OptionT.mk ((F.start ahead (cutAt (fun _ _ => ∅) (o 0))).map fun y => some (y.1, y.2.1, 0, y.2.2, fun _ => []))
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query s x := OptionT.mk ((F.query s.2.1 x).map fun z => some (z.1, s.1, z.2, s.2.2))
  batch s b := OptionT.mk ((F.lawAt b.mode).bind fun own => (V.online told s.1 (o s.1) b (F.tosses _ own)).bind fun v =>
    let log := s.2.2 s.1 ++ [(v.1, V.places s.1 b.mode (F.tosses _ own))]
    if free s.1 ∨ Served bounds log then (F.batch s.2.1 b own v).map fun z => some (z.1, s.1, z.2, Function.update s.2.2 s.1 log) else PMF.pure none)
  part s n ask := OptionT.mk ((F.part s.2.1 n ask).map fun z => some (z.1, s.1, z.2, s.2.2))

def FrameL.readLink (ahead : F.Ahead) (o : Family honest) (s : ℕ × F.State × (ℕ → Log)) (number : ℕ) : OptionT PMF (LinkFile × ℕ × F.State × (ℕ → Log)) :=
  OptionT.mk ((F.link ahead s.2.1 number (cutAt (fun _ _ => ∅) (o number))).map fun z => some (z.1, number, z.2, s.2.2))

@[reducible] def FrameL.read (ahead : F.Ahead) : Reader (Family honest) ((Files (T := T) (Report := Report)).withLinks LinkFile) (List VerifiableInference.Served × ℕ × F.State × (ℕ → Log)) where
  start o := ((F.readBase V told free ahead o).withLinks (F.readLink ahead o) budget).start
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query o := ((F.readBase V told free ahead o).withLinks (F.readLink ahead o) budget).query
  batch o := ((F.readBase V told free ahead o).withLinks (F.readLink ahead o) budget).batch
  part o := ((F.readBase V told free ahead o).withLinks (F.readLink ahead o) budget).part

/-! ## 2. What a run reads -/

theorem Reads.after {O σ σ' α β : Type} {Same : σ → O → O → Prop} {Within : σ → Prop} {s : σ} {step : O → OptionT PMF (α × σ)} (h : Reads Same Within s step)
    (π : σ' → σ) (f : α × σ → β × σ') (keeps : ∀ x, π (f x).2 = x.2) {s' : σ'} (e : π s' = s) :
    Reads (fun t => Same (π t)) (fun t => Within (π t)) s' fun o => step o >>= fun x => Pure.pure (f x) := by
  refine ⟨fun y o o' same => ?_, fun o y ne => ?_⟩
  · simp only [run_bind, obind_some]
    refine tsum_congr fun x => ?_
    by_cases is : y = f x
    · rw [h.1 x o o' (by rwa [is, keeps] at same)]
    · rw [show (Pure.pure (f x) : OptionT PMF _).run (some y) = 0 from PMF.pure_apply_of_ne _ _ fun q => is (Option.some.inj q), mul_zero, mul_zero]
  · rw [run_bind, obind_some, Ne, ENNReal.tsum_eq_zero, not_forall] at ne
    obtain ⟨x, ne⟩ := ne
    obtain rfl : y = f x := by_contra fun is => right_ne_zero_of_mul ne (PMF.pure_apply_of_ne _ _ fun q => is (Option.some.inj q))
    simpa only [keeps, e] using h.2 o x (left_ne_zero_of_mul ne)

theorem Reads.const {O σ α : Type} {Same : σ → O → O → Prop} {Within : σ → Prop} {s s' : σ} (a : α) (within : Within s') (same : ∀ o o', Same s' o o' → Same s o o') :
    Reads Same Within s fun _ : O => (Pure.pure (a, s') : OptionT PMF (α × σ)) :=
  ⟨fun _ _ _ _ => rfl, fun _ x ne => by
    obtain rfl : x = (a, s') := by_contra fun other => ne (PMF.pure_apply_of_ne _ _ fun e => other (Option.some.inj e))
    exact ⟨within, same⟩⟩

variable (places : (ℕ → ℕ → ℕ → Finset ℕ) → ℕ → ℕ → ℕ → Finset ℕ) (more : ∀ read life i copy, read life i copy ⊆ places read life i copy)
  (mono : ∀ read read', (∀ life i copy, read life i copy ⊆ read' life i copy) → ∀ life i copy, places read life i copy ⊆ places read' life i copy)

include more mono in
theorem read_localL (ahead : F.Ahead) : (F.read V told budget free ahead).Local
    (fun s o o' => ∀ life, cutAt (places (fun life => readBy (s.2.2.2 life)) life) (o life) = cutAt (places (fun life => readBy (s.2.2.2 life)) life) (o' life))
    (fun s => ∀ life, ¬ free life → Budget bounds (s.2.2.2 life)) fun _ => True := by
  let Same (s : ℕ × F.State × (ℕ → Log)) (o o' : Family honest) : Prop :=
    ∀ life, cutAt (places (fun life => readBy (s.2.2 life)) life) (o life) = cutAt (places (fun life => readBy (s.2.2 life)) life) (o' life)
  let Within (s : ℕ × F.State × (ℕ → Log)) : Prop := ∀ life, ¬ free life → Budget bounds (s.2.2 life)
  have bare {s o o'} (same : Same s o o') (life) : cutAt (fun _ _ => ∅) (o life) = cutAt (fun _ _ => ∅) (o' life) := cutAt_mono (fun _ _ => Finset.empty_subset _) (same life)
  have still {α : Type} (s : ℕ × F.State × (ℕ → Log)) (w : Within s) (life : ℕ) (p : Family honest → PMF (α × F.State)) (reads : ∀ o o', Same s o o' → p o = p o') :
      Reads Same Within s fun o => (OptionT.mk ((p o).map fun z => some (z.1, life, z.2, s.2.2)) : OptionT PMF _) :=
    ⟨fun x o o' same => by
      by_cases e : x.2.2.2 = s.2.2
      · exact congrArg (fun q : PMF _ => (q.map fun z : α × F.State => some (z.1, life, z.2, s.2.2)) (some x)) (reads o o' (by simpa only [Same, e] using same))
      · have zero (a) : ((p a).map fun z : α × F.State => some (z.1, life, z.2, s.2.2)) (some x) = 0 := by_contra fun ne => by
          obtain ⟨z, rfl⟩ := map_some_apply (p a) (fun z : α × F.State => (z.1, life, z.2, s.2.2)) ne
          exact e rfl
        exact (zero o).trans (zero o').symm, fun a x ne => by
      obtain ⟨z, rfl⟩ := map_some_apply (p a) (fun z : α × F.State => (z.1, life, z.2, s.2.2)) ne
      exact ⟨w, fun _ _ h => h⟩⟩
  have batch (s) (w : Within s) (b : Batch T.Mode) : Reads Same Within s fun o => (F.readBase V told free ahead o).batch s b := by
    refine ⟨fun x o o' same => ?_, fun o x ne => ?_⟩
    · show PMF.bind _ _ _ = PMF.bind _ _ _
      simp only [PMF.bind_apply]
      refine tsum_congr fun own => congrArg _ (tsum_congr fun v => ?_)
      split_ifs with served
      · by_cases zero : ((F.batch s.2.1 b own v).map fun z => some (z.1, s.1, z.2, Function.update s.2.2 s.1 (s.2.2 s.1 ++ [(v.1, V.places s.1 b.mode (F.tosses _ own))]))) (some x) = 0
        · simp only [zero, mul_zero]
        · obtain ⟨z, rfl⟩ := map_some_apply _ (fun z : _ × F.State => (z.1, s.1, z.2, Function.update s.2.2 s.1 (s.2.2 s.1 ++ [(v.1, V.places s.1 b.mode (F.tosses _ own))]))) zero
          rw [V.online_reads told (handed_eq (fun i => subset_trans ?_ (more _ _ _ _)) (same s.1))]
          simp [readBy_snoc]
      · simp
    · obtain ⟨own, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 ne
      obtain ⟨v, drawn, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
      dsimp only at mem
      split_ifs at mem with served
      · obtain ⟨z, rfl⟩ := map_some_apply _ (fun z : _ × F.State => (z.1, s.1, z.2, Function.update s.2.2 s.1 (s.2.2 s.1 ++ [(v.1, V.places s.1 b.mode (F.tosses _ own))]))) mem
        refine ⟨fun life bound => ?_, fun _ _ same life => cutAt_mono (mono _ _ (fun life i copy => ?_) life) (same life)⟩
        · by_cases e : life = s.1
          · subst e
            simp only [Function.update_self]
            refine ⟨fun entry inside => ?_, served.resolve_left bound⟩
            rcases List.mem_append.1 inside with old | new
            · exact (w _ bound).1 entry old
            · obtain rfl := List.mem_singleton.1 new
              obtain ⟨copy, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 drawn
              exact ⟨by rw [V.at_fst told mem]; omega, V.few _ _ _⟩
          · simpa only [Function.update_of_ne e] using w life bound
        · by_cases e : life = s.1
          · subst e; simp [readBy_snoc]
          · simp [e]
      · simp at mem
  refine ⟨fun x o o' same => ?_, fun o x ne => ?_, fun s w x => ?_, fun s w b _ => ?_, fun s w n ask => ?_⟩
  · exact congrArg (fun c => ((OptionT.mk ((F.start ahead c).map fun y => some (y.1, y.2.1, 0, y.2.2, fun _ => [])) : OptionT PMF _) >>= fun started =>
      pure (started.1, started.2.1, ([] : List VerifiableInference.Served), started.2.2)).run (some x)) (bare (s := x.2.2.2) same 0)
  · erw [run_bind, obind_some, Ne, ENNReal.tsum_eq_zero, not_forall] at ne
    obtain ⟨y, ne⟩ := ne
    obtain ⟨z, rfl⟩ := map_some_apply _ (fun y : Commitment × List ProofFiles × F.State => (y.1, y.2.1, 0, y.2.2, fun _ : ℕ => ([] : Log))) (left_ne_zero_of_mul ne)
    obtain rfl := by_contra fun is : ¬ x = _ => right_ne_zero_of_mul ne (PMF.pure_apply_of_ne _ _ fun q => is (Option.some.inj q))
    exact fun _ _ => ⟨nofun, fun _ => Nat.zero_le _⟩
  · exact (still s.2 w s.2.1 (fun _ => F.query s.2.2.1 x) fun _ _ _ => rfl).after Prod.snd (fun a => (a.1, s.1, a.2)) (fun _ => rfl) rfl
  · obtain ⟨mode, members⟩ := b
    simp only [FrameL.read, World.withLinks]
    split_ifs
    · cases mode with
      | none => exact (still s.2 w _ (fun o => F.link ahead s.2.2.1 (s.1.count .link + 1) (cutAt (fun _ _ => ∅) (o (s.1.count .link + 1)))) fun _ _ same => by rw [bare same]).after Prod.snd _ (fun _ => rfl) rfl
      | some mode => exact (batch s.2 w ⟨mode, members⟩).after Prod.snd _ (fun _ => rfl) rfl
    · exact Reads.const _ w fun _ _ h => h
  · simp only [FrameL.read, World.withLinks]
    cases batchAt s.1 n with
    | none => exact Reads.const _ w fun _ _ h => h
    | some i => exact (still s.2 w s.2.1 (fun _ => F.part s.2.2.1 i ask) fun _ _ _ => rfl).after Prod.snd (fun a => (a.1, s.1, a.2)) (fun _ => rfl) rfl

/-! ## 3. Overload in each life -/

theorem massA_then {α β : Type} (x : OptionT PMF α) (f : α → β) (g : β → ℝ≥0∞) : massA (x >>= fun a => Pure.pure (f a)).run g = massA x.run fun a => g (f a) := by
  rw [run_bind, massA_obind]
  exact congrArg _ (funext fun a => massA_pure _ _)

theorem pure_le {α β : Type} {a : α} {b : β} {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {y : ℝ≥0∞} (h : f a ≤ g b + y) :
    massA (Pure.pure a : OptionT PMF α).run f ≤ massA (Pure.pure b : OptionT PMF β).run g + y := (massA_pure a f).trans_le (h.trans (add_le_add_left (massA_pure b g).ge _))

theorem then_le {α β α' β' : Type} {x : OptionT PMF α} {x' : OptionT PMF α'} {f : α → β} {f' : α' → β'} {g : β → ℝ≥0∞} {g' : β' → ℝ≥0∞} {y : ℝ≥0∞}
    (h : massA x.run (fun a => g (f a)) ≤ massA x'.run (fun a => g' (f' a)) + y) :
    massA (x >>= fun a => Pure.pure (f a)).run g ≤ massA (x' >>= fun a => Pure.pure (f' a)).run g' + y := by rwa [massA_then, massA_then]

/-- The batches since the last link. -/
def used (turns : List VerifiableInference.Served) : ℕ := (turns.reverse.takeWhile (· ≠ .link)).count .batch

/-- What overload may still cost. -/
def still (m serves most : ℕ) (n : ℕ) (turns : List VerifiableInference.Served) (log : Log) : ℝ≥0∞ :=
  (if free (turns.count .link) then 0 else crowd serves (min n (budget.batches - used turns)) (countsIn m log)) + (budget.links - turns.count .link : ℕ) * crowd (m := m) serves (min most budget.batches) fun _ => 0

variable {X : Type} {law : F.Ahead → PMF (Option X)} {family : F.Ahead → X → Family honest}
  {seen : F.Ahead → X → ℕ → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode))}
  {ok : Batch T.Mode → Prop} {scheduler : ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile) → Option (Batch (Option T.Mode))}
  (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b)
include fits

theorem plain_stepsL {ahead x} {most : ℕ} (under : ∀ life ≤ budget.links, ∀ b, ok b → ∀ tosses, Under (seen ahead x life b tosses) (V.online told life (family ahead x life) b tosses))
    {f : ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile) → F.Ahead × X → F.State → ℝ≥0∞} (one : ∀ v a s, f v a s ≤ 1) (adversary : Adversary ((Files (T := T) (Report := Report)).withLinks LinkFile)) :
    ∀ n view turns life s (log : ℕ → Log), n ≤ most → life = turns.count .link → life ≤ budget.links → (∀ later, life < later → log later = []) → Ranged ((protocol honest.first).model.copies - 1) (log life) →
      massA (traced (F.plain budget law family seen) scheduler adversary n view (turns, (ahead, x), life, s)).run (fun y => f y.1 y.2.2.1 y.2.2.2.2) ≤
        massA (traced ((F.read V told budget free ahead).at (family ahead x)) scheduler adversary n view (turns, life, s, log)).run (fun y => f y.1 (ahead, x) y.2.2.2.1) +
          still budget free ((protocol honest.first).model.copies - 1) bounds.serves most n turns (log life) := by
  have step {A : Type} (p : PMF A) {l r : A → ℝ≥0∞} {y : ℝ≥0∞} (h : ∀ a, l a ≤ r a + y) : avg p l ≤ avg p r + y := (avg_mono p fun a _ => h a).trans_eq (avg_add_const p r y)
  induction adversary with
  | stop => exact fun _ view _ _ _ _ _ _ _ _ _ => pure_le le_self_add
  | query q next ih =>
    intro n view turns life s log few e le later r
    simp only [traced, run_bind, massA_obind]
    refine then_le ?_
    exact sure_le (F.query s q) _ (fun z => (z.1, life, z.2, log)) fun z => ih _ n _ turns life z.2 log few e le later r
  | sample b next ih =>
    intro n view turns life s log few e le later r
    simp only [traced, run_bind, massA_obind]
    exact sure_le _ id id fun z => ih _ n _ turns life s log few e le later r
  | askPart i a next ih =>
    intro n view turns life s log few e le later r
    simp only [traced, run_bind, massA_obind, World.withLinks]
    cases batchAt turns i with
    | none => exact pure_le (ih _ n _ turns life s log few e le later r)
    | some j =>
      refine then_le ?_
      exact sure_le (F.part s j a) _ (fun z => (z.1, life, z.2, log)) fun z => ih _ n _ turns life z.2 log few e le later r
  | nextBatch next ih =>
    intro n view turns life s log few e le later r
    cases n with
    | zero => exact pure_le le_self_add
    | succ n =>
      simp only [traced]
      cases chosen : scheduler view with
      | none => exact pure_le le_self_add
      | some b =>
        have okb := fits view b chosen
        obtain ⟨mode, members⟩ := b
        simp only [Option.elim, run_bind, massA_obind]
        conv_lhs => arg 1; simp only [World.withLinks]
        conv_rhs => arg 1; arg 1; simp only [World.withLinks]
        split_ifs with allowed
        swap
        · refine pure_le ?_
          refine le_trans (ih _ n _ (turns ++ [.refused]) life s log (by omega) (by simp [e]) le later r) (add_le_add_right ?_ _)
          simp only [still, used, List.reverse_append, List.reverse_singleton, List.singleton_append, List.count_append]
          simp only [List.count_singleton, beq_iff_eq, reduceCtorEq, if_false, Nat.add_zero]
          refine add_le_add_left ?_ _
          split_ifs
          exacts [le_rfl, crowd_mono _ (by simp)]
        cases mode with
        | none =>
          have room : turns.count .link < budget.links := allowed
          refine then_le ?_
          refine sure_le (F.link ahead s (turns.count .link + 1) _) _ (fun z => (z.1, turns.count .link + 1, z.2, log)) fun z => ?_
          have empty : log (turns.count .link + 1) = [] := later _ (by omega)
          refine le_trans (ih _ n _ (turns ++ [.link]) (turns.count .link + 1) z.2 log (by omega) (by simp) room (fun l lt => later l (by omega)) (by rw [empty]; exact fun _ m => nomatch m))
            (add_le_add_right ?_ _)
          rw [empty, still, still, show budget.links - turns.count .link = budget.links - (turns ++ [VerifiableInference.Served.link]).count .link + 1 by simp; omega,
            Nat.cast_succ, add_mul, one_mul, add_comm]
          refine le_add_left (add_le_add_right ?_ _)
          split_ifs
          exacts [zero_le, crowd_mono _ (by omega)]
        | some mode =>
          have room : used turns < budget.batches := allowed
          have okb := okb mode rfl
          refine then_le ?_
          refine ((massA_bind _ _ _).trans_le (step _ fun own => ?_)).trans_eq (congrArg (· + _) (massA_bind _ _ _).symm)
          rw [massA_obind, massA_bind]
          let bound (v : View (protocol := protocol) (Report := Report) mode) : ℝ≥0∞ :=
            still budget free ((protocol honest.first).model.copies - 1) bounds.serves most n (turns ++ [.batch]) (log life ++ [(v.1, V.places life mode (F.tosses _ own))])
          have total : avg (V.online told life (family ahead x life) ⟨mode, members⟩ (F.tosses _ own)) bound ≤
              still budget free ((protocol honest.first).model.copies - 1) bounds.serves most (n + 1) turns (log life) := by
            have u : used (turns ++ [.batch]) = used turns + 1 := by simp [used]
            simp only [bound, still, u, avg_add_const, List.count_append, List.count_singleton, beq_iff_eq, reduceCtorEq, if_false, Nat.add_zero]
            refine add_le_add_left ?_ _
            split_ifs
            · exact (avg_const _ _).le
            rw [show min (n + 1) (budget.batches - used turns) = min n (budget.batches - (used turns + 1)) + 1 by omega]
            refine (avg_bind _ _ _).trans_le (avg_mono _ (g := fun c => crowd bounds.serves _ (oneMore (countsIn _ (log life)) c)) fun c _ => avg_le _ fun v mem => ?_)
            simp only [V.at_fst told mem, countsIn_snoc, le_refl]
          refine le_trans ?_ (add_le_add_right total _)
          rw [massA, avg, avg, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun v => ?_
          by_cases zero : seen ahead x life ⟨mode, members⟩ (F.tosses _ own) (some v) = 0
          · simp [zero]
          rw [← mul_add]
          refine mul_le_mul' (under life le _ okb _ v) ?_
          obtain ⟨c, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 fun e => zero (le_antisymm (e ▸ under life le _ okb _ v) zero_le)
          have ranged : Ranged ((protocol honest.first).model.copies - 1) (log life ++ [(v.1, V.places life mode (F.tosses _ own))]) := fun entry inside => by
            rcases List.mem_append.1 inside with old | new
            · exact r entry old
            · exact ⟨c, by rw [List.mem_singleton.1 new]; exact V.at_fst told mem⟩
          dsimp only
          split_ifs with served
          · refine sure_le (F.batch s ⟨mode, members⟩ own v) _ _ fun z => ?_
            have := fun view => ih ((some mode, some (.inl z.1.2.1), z.1.2.2.map fun own => (own.1, some own.2))) n view (turns ++ [.batch]) life z.2
              (Function.update log life (log life ++ [(v.1, V.places life mode (F.tosses _ own))])) (by omega) (by simp [e]) le
              (fun l lt => by rw [Function.update_of_ne (by omega)]; exact later l lt) (by rwa [Function.update_self])
            rw [Function.update_self] at this
            exact this _
          · refine (massA_le_one _ fun _ => massA_le_one _ fun _ => one _ _ _).trans (le_trans ?_ (le_self_add.trans le_add_self))
            rw [if_neg (by simpa [e] using (not_or.1 served).1)]
            exact (crowd_of_crowded _ (crowded_of_not_served ranged (not_or.1 served).2)).ge

/-- **The honest views with links lie under one law J but for an overload in each life.** q is the law of the family without secrets. -/
theorem plain_slackL (places : F.Ahead → (ℕ → ℕ → ℕ → Finset ℕ) → ℕ → ℕ → ℕ → Finset ℕ) (more : ∀ ahead read life i copy, read life i copy ⊆ places ahead read life i copy)
    (mono : ∀ ahead read read', (∀ life i copy, read life i copy ⊆ read' life i copy) → ∀ life i copy, places ahead read life i copy ⊆ places ahead read' life i copy) (q : F.Ahead → PMF (Family honest)) {object : F.Ahead → PMF (Option (Family honest))} (image : ∀ ahead, object ahead = (law ahead).map (Option.map (family ahead)))
    (exchange : ∀ ahead (read : ℕ → ℕ → ℕ → Finset ℕ), (∀ life i copy, (read life i copy).card ≤ if copy = 0 then 0 else bounds.opens * bounds.serves) → ∀ g : Family honest → ℝ≥0∞,
      (∀ o o', (∀ life, cutAt (places ahead read life) (o life) = cutAt (places ahead read life) (o' life)) → g o = g o') → ∑' o, object ahead (some o) * g o ≤ ∑' o, q ahead o * g o)
    (under : ∀ ahead x, law ahead (some x) ≠ 0 → ∀ life ≤ budget.links, ∀ b, ok b → ∀ tosses, Under (seen ahead x life b tosses) (V.online told life (family ahead x life) b tosses))
    (adversary) {n most : ℕ} (few : n ≤ most) (event : Set (ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile))) :
    (∑' a, event.indicator (fun a => ((F.plain budget law family seen).experiment scheduler adversary n).run (some a)) a) ≤
      eventProbability ((F.law.bind fun ahead => (q ahead).bind fun o => (((F.read V told budget (fun _ => False) ahead).at o).experiment scheduler adversary n).run).map
        (·.getD { commitment := default, published := [] })) event +
      (budget.links + 1 : ℕ) * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches) := by
  let f (v : ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile)) : ℝ≥0∞ := if v ∈ event then 1 else 0
  have left : (∑' a, event.indicator (fun a => ((F.plain budget law family seen).experiment scheduler adversary n).run (some a)) a) =
      massA ((F.plain budget law family seen).experiment scheduler adversary n).run f := tsum_congr fun a => by by_cases h : a ∈ event <;> simp [Set.indicator, f, h]
  have some_le {α : Type} (p : PMF (Option α)) (g : Option α → ℝ≥0∞) : massA p (fun a => g (some a)) ≤ avg p g :=
    ENNReal.tsum_comp_le_tsum_of_injective (Option.some_injective α) fun o => p o * g o
  rw [left, event_eq_avg, avg_map, avg_bind, ← avg_add_const, ← tracedExperiment_fst, ← bind_pure_comp, massA_then, tracedExperiment, run_bind, massA_obind]
  refine (massA_then _ _ _).trans_le ((massA_bind _ _ _).trans_le (avg_mono _ fun ahead _ => ?_))
  have swap := (read_localL V F told budget (fun _ => False) (places ahead) (more ahead) (mono ahead) ahead).exchange (p := object ahead) (q := q ahead) (fun s w => exchange ahead _ fun life i copy => by
    refine (readBy_card _ (fun e mem => ((w life id).1 e mem).2) i copy).trans ?_
    split_ifs with zero
    · rw [List.countP_eq_zero.2 fun entry mem => by simpa [zero] using ((w life id).1 entry mem).1]
      exact le_rfl
    · exact Nat.mul_le_mul_left _ ((w life id).2 copy)) (scheduler := scheduler) (fun _ _ _ => trivial) adversary n
  refine le_trans ?_ (add_le_add_left ((ENNReal.tsum_le_tsum fun v => mul_le_mul_left (swap v) (f v)).trans (some_le _ fun o => if o.getD _ ∈ event then 1 else 0)) _)
  refine le_trans ?_ (add_le_add_left (massA_obind _ _ _).ge _)
  rw [massA_obind, image]
  have mapped {α β : Type} (p : PMF (Option α)) (g : α → β) (k : β → ℝ≥0∞) : massA (p.map (Option.map g)) k = massA p fun a => k (g a) := by
    have : p.map (Option.map g) = obind p fun a => PMF.pure (some (g a)) := congrArg (PMF.bind p) (funext fun o => by cases o <;> rfl)
    rw [this, massA_obind]
    exact congrArg _ (funext fun a => massA_pure _ _)
  rw [mapped]
  refine le_trans (ENNReal.tsum_le_tsum (g := fun x => law ahead (some x) * (massA (((F.read V told budget (fun _ => False) ahead).at (family ahead x)).experiment scheduler adversary n).run f +
    (budget.links + 1 : ℕ) * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches))) fun x => ?_) ?_
  · by_cases zero : law ahead (some x) = 0
    · simp [zero]
    refine mul_le_mul_right ?_ _
    rw [← tracedExperiment_fst, ← bind_pure_comp, massA_then, tracedExperiment, run_bind, massA_obind]
    refine le_trans ?_ (add_le_add_left (massA_then _ _ _).ge _)
    refine sure_le (F.start ahead _) _ (fun y => (y.1, y.2.1, 0, y.2.2, fun _ => [])) fun y => ?_
    refine (plain_stepsL V F told budget (fun _ => False) fits (under ahead x zero) (f := fun v _ _ => f v) (fun v _ _ => by simp only [f]; split_ifs <;> simp) _ n _ [] 0 y.2.2 (fun _ => []) few rfl (Nat.zero_le _)
      (fun _ _ => rfl) nofun).trans (add_le_add_right ?_ _)
    rw [still, if_neg id, ← crowd_zero, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add le_rfl (crowd_mono _ (by simp [used]; omega))
  · simp only [mul_add, ENNReal.tsum_add]
    refine add_le_add_right ?_ _
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (le_self_add.trans (tsum_some _).le)

end FlashProve.Compiler.Twin
