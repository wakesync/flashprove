-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointChosen.lean: one of many services, chosen at the start; turns that name another are refused. -/
import KL.JointCourt
import KL.JointSwap
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Prob Function Counted Star Kits
open Ride hiding run_map
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {X Report A B : Type} {Mode Files : X → Type}
def gate (x : X) (m : Σ x, Mode x) : Option (Mode x) := if e : m.1 = x then some (e ▸ m.2) else none
theorem gate_eq {x} {m : Σ x, Mode x} {u} (e : gate x m = some u) : m = ⟨x, u⟩ := by obtain ⟨_, m⟩ := m; unfold gate at e; split at e <;> cases e; subst x; rfl
/-- The chosen one, which turns were its own, and its state. -/
abbrev Seat (σ : X → Type) : Type := Σ x, List Bool × σ x
section
variable {σ : X → Type} (y : Seat σ)
def Seat.turn (m : Σ x, Mode x) (go : ∀ x, σ x → Mode x → RA ((ownFace Unit Unit Report).BatchFile × (ℕ → (ownFace Unit Unit Report).Package) × σ x)) : RA ((ownFace Unit Unit Report).BatchFile × (ℕ → (ownFace Unit Unit Report).Package) × Seat σ) :=
  (gate y.1 m).elim (.done (none, fun _ => none, ⟨y.1, y.2.1 ++ [false], y.2.2⟩)) fun u => (go _ y.2.2 u).bind fun z => .done (z.1, z.2.1, ⟨y.1, y.2.1 ++ [true], z.2.2⟩)
def Seat.ask {α : Type} (t : ℕ) (go : ∀ x, σ x → ℕ → RA (Option α × σ x)) : RA (Option α × Seat σ) :=
  (placed y.2.1 t).elim (.done (none, y)) fun i => (go _ y.2.2 i).bind fun z => .done (z.1, ⟨y.1, y.2.1, z.2⟩)
def seated (σ : X → Type) (x : X) (a : RA (Commitment × Files x × σ x)) : RA (Commitment × (Σ x, Files x) × Seat σ) := a.bind fun y => .done (y.1, ⟨x, y.2.1⟩, ⟨x, [], y.2.2⟩)
end
variable (s : ∀ x, Service (ownFace (Mode x) (Files x) Report)) (P : ∀ x, Program (ownFace (Mode x) (Files x) Report) A B)
local notation "J" => ownFace (Sigma Mode) (Sigma Files) Report
def chosen (start : RA (Commitment × Sigma Files × Seat fun x => (s x).State)) : Service J := ⟨_, start, fun σ m l => σ.turn m fun x y u => (s x).batch y u l, fun σ t a => σ.ask t fun x y i => (s x).part y i a⟩
def chosenProgram (start : RA (Commitment × Sigma Files × Seat fun x => (P x).State)) : Program J A B := ⟨_, fun y => (P _).laid y.2.2, start,
  fun σ m l a => σ.turn m fun x y u => (P x).batch y u l a, fun σ t a b => σ.ask t fun x y i => (P x).part y i a b⟩
/-- What a view shows of the chosen one. -/
def within (x : X) (files : Files x) (v : ServiceView J) : ServiceView (ownFace (Mode x) (Files x) Report) :=
  { commitment := v.commitment, published := files, batches := v.batches.filterMap fun b => (gate x b.1).map (·, b.2), parts := v.parts.filterMap fun a => (placed (v.batches.map fun b => (gate x b.1).isSome) a.1).map (·, a.2) }
variable {s P} {b q p : ℕ} {admits : ∀ x, Mode x → List ClientRequest → Prop}
theorem chosen_below {told : ∀ x, Batch (Mode x) → A × B} {x ε} (near : Below (s x).world ((P x).world (told x)) ⟨admits x, b, q, p⟩ ε) : Below (chosen s (seated _ x (s x).start)).world
    (Program.world (chosenProgram P (seated _ x (P x).start)) fun y => told y.mode.1 ⟨y.mode.2, y.members⟩) ⟨fun m => admits m.1 m.2, b, q, p⟩ ε := by
  let w : Wrap (ownFace (Mode x) (Files x) Report) (Σ x, Mode x) (Σ x, Files x) := ⟨List Bool, none, fun _ y _ => .done (⟨x, y⟩, []), fun _ => [], fun _ _ => none, fun _ m => (gate x m).elim (.inr (none, none)) .inl, fun l m => l ++ [(gate x m).isSome], placed⟩
  have mid := Wrap.near (w := w) (c := plainly (s x)) (cost := 0) (admits' := fun m => admits m.1 m.2) (seen := fun l _ => l.count true) (fun l m _ => by simp only [w]; cases gate x m <;> simp)
    (fun _ _ _ _ _ e => by obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m) near.near (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun _ m _ _ e k => by
      simp only [w] at e; revert e; cases u : gate x m <;> rintro ⟨⟩; rwa [gate_eq u] at k⟩
  refine Eq.mp (congrArg _ ((zero_add _).trans (add_zero _))) (Below.trans (Below.trans (.of_along fun h => ?_) mid) (.of_along fun h => ?_))
  · refine ⟨fun _ _ _ σ σ' => σ = ⟨x, σ'⟩, ⟨fun _ => rfl, by rintro _ _ _ _ _ _ rfl; exact .pure ⟨rfl, rfl⟩, ?_, ?_⟩, fun _ _ => .of (Ride.run_bind ..) (Ride.run_bind ..) (.both fun _ _ => .pure ⟨rfl, rfl, rfl⟩)⟩
    · rintro _ _ _ _ σ y - rfl
      simp only [World.at, Layer.world, Wrap.on, w, plainly, Service.world, chosen, Seat.turn, Option.elim_some, bind, pure]
      cases gate x y.mode
      · exact .pure ⟨Prod.ext rfl (Prod.ext rfl (by rw [corrupted_eq y fun _ => ()]; simp)), rfl⟩
      simp only [Option.elim_some, Sum.elim_inl, Ride.run_map, PMF.map_comp]; exact .maps fun _ _ => ⟨rfl, rfl⟩
    rintro _ _ _ _ σ t a rfl
    simp only [World.at, Layer.world, Wrap.on, w, plainly, Service.world, chosen, Seat.ask, Option.elim_some]
    cases placed σ.1 t; · exact .pure ⟨rfl, rfl⟩
    simp only [Option.elim_some, Ride.run_map]; exact .maps fun _ _ => ⟨rfl, rfl⟩
  refine ⟨fun _ _ _ σ σ' => σ'.1 = ⟨x, σ.1, σ.2.1⟩ ∧ σ'.2.length = σ.1.length ∧ σ.2.2.length = σ.1.count true ∧ ∀ t, ∀ i ∈ placed σ.1 t, σ.2.2[i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ ⟨_, l⟩ z ⟨rfl, r⟩
    simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, rfl, r⟩
  · rintro _ _ _ ⟨σ : List Bool, s, l⟩ ⟨_, l'⟩ ⟨m, members⟩ - ⟨rfl, u, v, k⟩
    have step (p : Bool) (a) : let l₁ := if p then l ++ [a] else l; (l' ++ [a]).length = (σ ++ [p]).length ∧ l₁.length = (σ ++ [p]).count true ∧ ∀ t, ∀ i ∈ placed (σ ++ [p]) t, l₁[i]? = (l' ++ [a])[t]? := by
      dsimp only at u v k ⊢
      refine ⟨by simp [u], by cases p <;> simp [v], fun t i m => ?_⟩
      obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
      by_cases lt : t < σ.length
      · rw [List.getElem?_append_left lt] at c
        rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← k t _ (if_pos c)]
        split; exacts [List.getElem?_append_left (v ▸ count_less c), rfl]
      obtain rfl : t = σ.length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
      obtain rfl : p = true := by simpa using c
      rw [List.take_left' rfl, ← v, ← u]; simp
    simp only [World.at, Layer.world, Wrap.on, w, Program.layer, chosenProgram, Seat.turn, Option.elim_some]
    cases e : gate x m
    · exact .pure ⟨Prod.ext rfl (Prod.ext rfl (List.ext_getElem (by simp) (by simp))), rfl, step false _⟩
    cases gate_eq e
    simp only [Option.elim_some, Sum.elim_inl, Ride.run_map, PMF.map_comp]
    exact .maps fun z _ => ⟨rfl, rfl, step true _⟩
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ t a ⟨rfl, u, v, k⟩
    have k' : ∀ i ∈ placed σ t, l[i]? = l'[t]? := k t
    simp only [World.at, Layer.world, Wrap.on, w, Program.layer, chosenProgram, Seat.ask, Option.elim_some]
    revert k'; cases placed σ t <;> intro k'
    · cases l'[t]? <;> exact .pure ⟨rfl, rfl, u, v, k⟩
    simp only [Option.elim_some, k' _ rfl]
    cases l'[t]?; · exact .pure ⟨rfl, rfl, u, v, k⟩
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl, u, v, k⟩
  exact .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩)
/-- After holds_together. -/
theorem chosen_holds {x Q} (k : HoldsInEveryRun (s x) ⟨admits x, b, q, p⟩ Q) : HoldsInEveryRun (chosen s (seated _ x (s x).start)) ⟨fun m => admits m.1 m.2, b, q, p⟩
    fun h v => ∃ files, v.published = ⟨x, files⟩ ∧ Q h (within x files v) := fun run h view m => by
  obtain ⟨_, u₀, m⟩ := mem_bind m; obtain ⟨a, u, rfl⟩ := mem_map_run u₀
  refine ⟨a.2.1, published_eq _ _ _ _ m, ?_⟩
  let I := J; let log (v : ServiceView I) := v.batches.map fun b => (gate x b.1).isSome
  have steps (D : Adversary I) : ∀ n (v : ServiceView I) σ q' p', D.Bounded q' p' v.batches.length → (∀ a ∈ v.parts, a.1 < v.batches.length) →
      ∀ w ∈ (((chosen s (seated _ x (s x).start)).world.steps run.scheduler D n v ⟨x, log v, σ⟩).run h).support, ∃ (D' : Adversary _) (l : List (Batch (Mode x))),
      l.length ≤ n ∧ (∀ y ∈ l, admits x y.mode (y.members.map (·.1))) ∧ D'.Bounded q p' ((log v).count true) ∧ ∀ old : List (Batch (Mode x)), old.length = (within x a.2.1 v).batches.length →
        within x a.2.1 w ∈ (((s x).world.steps (fun y => (old ++ l)[y.batches.length]?) D' l.length (within x a.2.1 v) σ).run h).support := by
    induction D with
    | «stop» => rintro _ _ _ _ _ _ _ _ m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨.stop, [], Nat.zero_le _, nofun, trivial, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
    | query y next ih => exact fun n v σ _ _ c d w m => ih _ n { v with queryLog := v.queryLog ++ [(y, h y)] } σ _ _ (c.2 _) d w m
    | sample y next ih => exact fun n v σ _ _ c d w m => let ⟨j, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih j n { v with randomSamples := v.randomSamples ++ [j.val] } σ _ _ (c _) d w m
    | nextBatch next ih =>
      rintro (_ | n) v σ _ _ c d w m; swap; rw [World.steps] at m; split at m
      on_goal 2 =>
        rename_i y e; obtain ⟨mode, members⟩ := y
        obtain ⟨_, u, m⟩ := mem_bind m; obtain ⟨y, u₁, rfl⟩ := mem_map_run u
        let z : Shown I := (mode, y.1, (members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, y.2.1 member.2))
        have ih σ' := ih z n { v with batches := v.batches ++ [z] } σ' _ _ (by simpa using c z) (fun a m => by have := d a m; simp; omega) w
        have parts : within x a.2.1 { v with batches := v.batches ++ [z] } = { within x a.2.1 v with batches := (within x a.2.1 v).batches ++ ((gate x mode).map (·, z.2)).toList } := by
          simp only [within, List.filterMap_append, List.map_append]
          congr 1
          exact List.filterMap_congr fun a m => by rw [placed, placed, List.getElem?_append_left (by simpa using d a m), List.take_append_of_le_length (by simpa using (d a m).le)]
        simp only [parts, log, List.map_append, List.map_singleton, show z.1 = mode from rfl] at ih
        simp only [chosen, Seat.turn, Option.elim_some] at u₁
        revert ih u₁; cases c : gate x mode <;> intro u₁ ih
        · cases (PMF.mem_support_pure_iff ..).1 u₁
          obtain ⟨D', l, few, ok, bounded, mem⟩ := ih σ m
          exact ⟨D', l, few.trans (Nat.le_succ _), ok, by simpa using bounded, by simpa using mem⟩
        rename_i mode
        obtain ⟨y, u₂, rfl⟩ := mem_map_run u₁; cases gate_eq c
        obtain ⟨D', l, few, ok, bounded, mem⟩ := ih y.2.2 m
        refine ⟨.nextBatch fun _ => D', ⟨mode, members⟩ :: l, Nat.succ_le_succ few, List.forall_mem_cons.2 ⟨run.fits v _ e, ok⟩, fun _ => by simpa using bounded, fun old len => ?_⟩
        have := mem (old ++ [⟨mode, members⟩]) (by simp [len])
        rw [List.length_cons, World.steps, ← len]
        simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, List.append_assoc, List.singleton_append] at this ⊢
        exact into_bind (into_bind u₂ ((PMF.mem_support_pure_iff ..).2 rfl)) this
      all_goals cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨.stop, [], Nat.zero_le _, nofun, trivial, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
    | askPart t ask next ih =>
      intro n v σ _ _ c d w m
      obtain ⟨y, u, m⟩ := mem_bind m
      have ih σ' := ih y.1 n { v with parts := v.parts ++ [(t, ask, y.1)] } σ' _ _ (c.2.2 _) (List.forall_mem_append.2 ⟨d, List.forall_mem_singleton.2 c.2.1⟩) w
      simp only [Service.world, chosen, Seat.ask, Option.elim_some, log] at u
      simp only [within, List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at ih
      revert ih u; cases e : placed _ t <;> intro u ih
      · cases (PMF.mem_support_pure_iff ..).1 u
        obtain ⟨D', l, few, ok, bounded, mem⟩ := ih σ m
        exact ⟨D', l, few, ok, bounded.mono le_rfl (Nat.sub_le ..), by simpa [within] using mem⟩
      obtain ⟨y, u₁, rfl⟩ := mem_map_run u
      obtain ⟨D', l, few, ok, bounded, mem⟩ := ih y.2 m
      exact ⟨.askPart _ ask fun _ => D', l, few, ok, ⟨c.1, by obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m, fun _ => bounded⟩, fun old len => into_bind u₁ (mem old len)⟩
  obtain ⟨D, l, few, ok, bounded, mem⟩ := steps _ _ { commitment := a.1, published := ⟨x, a.2.1⟩ } _ _ _ (run.bounded ..) nofun view m
  exact k ⟨fun y => l[y.batches.length]?, fun _ _ => D, l.length, fun _ x m => ok x (List.mem_of_getElem? m), fun _ _ => bounded, few.trans run.few⟩ h _ (into_bind u (mem [] rfl))
section
variable {h h' : Hash} {σ : Digest → Digest}
local notation "f" => movedBatch σ
local notation "g" => movedPart σ
theorem chosen_follows {m : ∀ x, _ → _} (k : ∀ x, Follows h h' (plainly (s x)) f g (m x)) (a) : Follows h h' (plainly (chosen s a)) f g fun y => ⟨y.1, y.2.1, m _ y.2.2⟩ := by
  refine ⟨fun _ => rfl, fun y ⟨u, l⟩ => ?_, fun y t a => ?_, fun _ _ => ⟨fun _ _ _ _ => (absurd rfl ·), fun _ _ _ _ _ => (absurd rfl ·)⟩⟩ <;> simp only [plainly, Service.world, chosen, Seat.turn, Seat.ask, bind, pure]
  · obtain _ | v := gate y.1 u; · exact Eq.symm (PMF.pure_map ..)
    have := congrArg (PMF.map fun z => ((u, z.1.2), (⟨y.1, y.2.1 ++ [true], z.2⟩ : Seat fun x => (s x).State))) ((k y.1).batch y.2.2 ⟨v, l⟩)
    simp only [plainly, Service.world, bind, pure, Option.elim_some, Ride.run_map, PMF.map_comp] at this ⊢; exact this
  obtain _ | i := placed y.2.1 t; · exact Eq.symm (PMF.pure_map ..)
  have := congrArg (PMF.map fun z => (z.1, (⟨y.1, y.2.1, z.2⟩ : Seat fun x => (s x).State))) ((k y.1).part y.2.2 i a)
  simp only [plainly, Option.elim_some, Ride.run_map, PMF.map_comp] at this ⊢; exact this
theorem program_follows {told : ∀ x, Batch (Mode x) → A × B} {m : ∀ x, _ → _} (k : ∀ x, Follows h h' ((P x).layer (told x)) f g (Prod.map (m x) id)) (a) :
    Follows h h' ((chosenProgram P a).layer fun y => told y.mode.1 ⟨y.mode.2, y.members⟩) f g fun y => (⟨y.1.1, y.1.2.1, m _ y.1.2.2⟩, y.2) := by
  have at' i (c : B) : (List.replicate (i + 1) c)[i]? = some c := by simp
  refine ⟨fun y => (k _).laid (y.1.2.2, []), fun ⟨y, o⟩ ⟨u, l⟩ => ?_, fun ⟨y, o⟩ t a => ?_, fun ⟨y, o⟩ shut => ⟨fun ⟨u, l⟩ => ?_, fun t a => ?_⟩⟩ <;> simp only [Program.layer, chosenProgram, Seat.turn, Seat.ask]
  · cases e : gate y.1 u; · exact Eq.symm (PMF.pure_map ..)
    rename_i v; cases gate_eq e
    have := congrArg (PMF.map fun z => ((Sigma.mk y.1 z.1.1, z.1.2), (⟨y.1, y.2.1 ++ [true], z.2.1⟩ : Seat fun x => (P x).State), z.2.2)) ((k y.1).batch (y.2.2, o) ⟨v, l⟩)
    simp only [Program.layer, Option.elim_some, Ride.run_map, PMF.map_comp] at this ⊢; exact this
  · obtain _ | c := o[t]?; · exact Eq.symm (PMF.pure_map ..)
    obtain _ | i := placed y.2.1 t; · exact Eq.symm (PMF.pure_map ..)
    have := congrArg (PMF.map fun z => (z.1, (⟨y.1, y.2.1, z.2.1⟩ : Seat fun x => (P x).State), o)) ((k y.1).part (y.2.2, List.replicate (i + 1) c) i a)
    simp only [Program.layer, Prod.map_snd, id, at', Option.elim_some, Ride.run_map, PMF.map_comp] at this ⊢; exact this
  · cases e : gate y.1 u <;> intro z w; · cases (PMF.mem_support_pure_iff ..).1 w; exact shut
    cases gate_eq e
    obtain ⟨_, v, rfl⟩ := mem_map_run w; obtain ⟨z, v', rfl⟩ := mem_map_run v
    exact ((k y.1).seals (y.2.2, o) shut).1 ⟨_, l⟩ _ (into_bind v' ((PMF.mem_support_pure_iff ..).2 rfl))
  obtain _ | c := o[t]?; · intro z w; cases (PMF.mem_support_pure_iff ..).1 w; exact shut
  obtain _ | i := placed y.2.1 t <;> intro z w; · cases (PMF.mem_support_pure_iff ..).1 w; exact shut
  obtain ⟨_, v, rfl⟩ := mem_map_run w; obtain ⟨z, v', rfl⟩ := mem_map_run v
  exact ((k y.1).seals (y.2.2, List.replicate (i + 1) c) shut).2 i a (z.1, z.2, _) (by simp only [Program.layer, at', Option.elim_some]; exact into_bind v' ((PMF.mem_support_pure_iff ..).2 rfl))
end
/-- A draw, the IDs that it gives, and the start of the one that they pick. -/
def picking {Ω D : Type} (σ : X → Type) (draw : RA Ω) (ids : Ω → DeterministicOracleAlgorithm D) (pick : D → X) (a : ∀ x, Ω → RA (Commitment × Files x × σ x)) : RA (Commitment × Sigma Files × Seat σ) :=
  draw.bind fun ω => (ids ω).asExperimentStep.bind fun d => seated σ (pick d) (a _ ω)
theorem picked_holds {Ω D : Type} {draw : RA Ω} {ids} {pick : D → X} {a : ∀ x, _} {read : ∀ x, Files x → D} {Q : ∀ x, _} (k : ∀ x, HoldsInEveryRun (s x) ⟨admits x, b, q, p⟩ (Q x)) (start : ∀ x h, (s x).start.run h = (draw.bind (a x)).run h)
    (shows : ∀ h x, ∀ ω ∈ (draw.run h).support, ∀ y ∈ ((a x ω).run h).support, read x y.2.1 = (ids ω).evaluate h) : HoldsInEveryRun (chosen s (picking _ draw ids pick a)) ⟨fun m => admits m.1 m.2, b, q, p⟩
    fun h v => v.published.1 = pick (read _ v.published.2) ∧ Q _ h (within _ v.published.2 v) := fun run h v m => by
  obtain ⟨_, u, m⟩ := mem_bind m; obtain ⟨ω, d, u'⟩ := mem_bind u
  erw [Ride.run_bind, run_step, PMF.pure_bind] at u'; obtain ⟨y, w, rfl⟩ := mem_map_run u'
  obtain ⟨files, e, yes⟩ := chosen_holds (k _) run h v (into_bind (into_bind (start .. ▸ into_bind d w) ((PMF.mem_support_pure_iff ..).2 rfl))
    (Eq.mp (congrArg (fun x : RA _ => v ∈ (x.run h).support) (steps_start (chosen s (seated _ _ (s _).start)).world ..)) m))
  exact ⟨by rw [published_eq _ _ _ _ m]; exact congrArg pick (shows h _ ω d y w).symm, by rw [e]; exact yes⟩
/-- **Picked by its own IDs.** -/
theorem picked_below {k Ω} {Mode Files : (Fin k → Digest) → Type} {s : ∀ x, Service (ownFace (Mode x) (Files x) Report)} {P : ∀ x, Program (ownFace (Mode x) (Files x) Report) A B} {admits : ∀ x, Mode x → _} {told : ∀ x, Batch (Mode x) → A × B}
    {draw : RA Ω} (quiet : draw.QueryBound 0) {ids ids' : Ω → DeterministicOracleAlgorithm (Fin k → Digest)} {a a' : ∀ x, Ω → _} {files : ∀ x, (Digest → Digest) → Files x → Files x} {read : ∀ x, Files x → _} {pick e} (fixed : ∀ d, ¬Injective d → pick d = e)
    (start : ∀ x h, (s x).start.run h = (draw.bind (a x)).run h ∧ (P x).start.run h = (draw.bind (a' x)).run h)
    (moves : ∀ σ h h', Turned σ h h' → (∀ ω, (ids ω).evaluate h' = σ ∘ (ids ω).evaluate h ∧ (ids' ω).evaluate h' = σ ∘ (ids' ω).evaluate h) ∧ ∀ x,
      (∃ m, Follows h h' (plainly (s x)) (movedBatch σ) (movedPart σ) m ∧ ∀ ω ∈ (lawOf draw).support, (a x ω).run h' = ((a x ω).run h).map fun y => (y.1, files x σ y.2.1, m y.2.2)) ∧
      ∃ m, Follows h h' ((P x).layer (told x)) (movedBatch σ) (movedPart σ) (Prod.map m id) ∧ ∀ ω ∈ (lawOf draw).support, (a' x ω).run h' = ((a' x ω).run h).map fun y => (y.1, files x σ y.2.1, m y.2.2))
    (shows : ∀ h x, ∀ ω ∈ (lawOf draw).support, (∀ y ∈ ((a x ω).run h).support, read x y.2.1 = (ids ω).evaluate h) ∧ ∀ y ∈ ((a' x ω).run h).support, read x y.2.1 = (ids' ω).evaluate h ∧ ∀ z, (P x).laid y.2.2 z = none)
    {ε} (near : ∀ x, Below (s x).world ((P x).world (told x)) ⟨admits x, b, q, p⟩ ε) : Below (chosen s (picking _ draw ids pick a)).world
      ((chosenProgram P (picking _ draw ids' pick a')).world fun y => told y.mode.1 ⟨y.mode.2, y.members⟩) ⟨fun m => admits m.1 m.2, b, q, p⟩ (2 * ε) := fun run E => by
  let c := plainly (chosen s (picking _ draw ids pick a)); let c' := (chosenProgram P (picking _ draw ids' pick a')).layer fun y => told y.mode.1 ⟨y.mode.2, y.members⟩
  let u x ω : RA (_ × _ × c'.State) := (seated _ x (a' x ω)).bind fun y => .done (y.1, y.2.1, y.2.2, [])
  have := swap_le (I := ownFace (Sigma Mode) (Sigma Files) Report) (ids := ids) (ids' := ids') (draw := draw) (f := (movedBatch ·)) (g := (movedPart ·)) (files := fun σ y => ⟨y.1, files _ σ y.2⟩) (read := fun y => read y.1 y.2) run (c := fun _ => c) (c' := fun _ => c') (a := fun x ω => seated _ x (a x ω)) (a' := u)
    ⟨fun σ h h' ω t => ((moves σ h h' t).1 ω).1, fun σ h h' x t => by
      choose m v w using fun x => ((moves σ h h' t).2 x).1
      exact ⟨_, chosen_follows v _, fun ω d => by erw [Ride.run_map, Ride.run_map, w x ω d, PMF.map_comp, PMF.map_comp]; rfl⟩, fun h x ω d y m => let ⟨z, v, e⟩ := mem_map_run m; e ▸ ⟨(shows h x ω d).1 z v, fun _ => rfl⟩⟩
    ⟨fun σ h h' ω t => ((moves σ h h' t).1 ω).2, fun σ h h' x t => by
      choose m v w using fun x => ((moves σ h h' t).2 x).2
      exact ⟨_, program_follows v _, fun ω d => by simp only [u, seated, Ride.run_map, w x ω d, PMF.map_comp]; rfl⟩, fun h x ω d y m => by
      obtain ⟨_, v, rfl⟩ := mem_map_run m; obtain ⟨z, v', rfl⟩ := mem_map_run v; exact (shows h x ω d).2 z v'⟩ quiet fixed (fun x => Eq.mp (congrArg _ ((zero_add _).trans (add_zero _)))
      (((same_start c (fun h => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..).symm).trans (by erw [Ride.run_map, Ride.run_map, (start x h).1])) _).trans (chosen_below (near x))).trans (same_start c' (fun h => by simp only [u, Program.begin, chosenProgram, seated, ← Ride.assoc, Ride.run_map, ← (start x h).2]; erw [Ride.run_map, Ride.run_map]; rfl) _))) E
  have out {I : Interface} (c : Star.Layer I) (ids : Ω → RA (Fin k → Digest)) (a : Ω → _ → _) sched D n : (c.world (draw.bind fun ω => (ids ω).bind (a ω))).experiment sched D n = draw.bind fun ω => (ids ω).bind fun d => (c.world (a ω d)).experiment sched D n :=
    (Ride.assoc ..).trans (congrArg _ (funext fun ω => (Ride.assoc ..).trans (congrArg _ (funext fun d => congrArg _ (funext fun _ => steps_start (c.world (a ω d)) ..)))))
  simp only [← out] at this
  refine this.trans_eq (congrArg (fun y => VerifiableInference.Prob ((c'.world y).experiment _ _ _) E + _) ?_)
  simp only [u, Program.begin, chosenProgram, picking, Ride.assoc]; rfl
end FlashProve.Compiler.Joint
