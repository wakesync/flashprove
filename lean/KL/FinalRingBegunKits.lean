-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingBegunKits.lean: masters, kits, roots, twins and bonds that are each made at their first use. -/
import KL.FinalRingBegunGame
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
/-- It is made now if it wasn't, and kept. -/
def lazily {k} {α : Fin k → Type} (made : ∀ i, Option (α i)) (i) (make : RA (α i)) : RA (α i × ∀ i, Option (α i)) := ((made i).elim make .done).bind fun a => .done (a, update made i (some a))
variable {n : ℕ} (I : Interface) (M : Fin n → Type)
/-- Kits on two masters each, roots, and ties that are each made from a kit's first state and a root. -/
structure Spokes where
  (masters roots ties : ℕ)
  (Master Posted Tie : Type)
  master : Fin masters → RA Master
  masterOf : Fin n → Bool → Fin masters
  kit : ∀ i, Service (I.moded (M i))
  outset : ∀ i, (Bool → Master) → RA (Commitment × I.Published × (kit i).State)
  Root : Fin roots → Type
  root : ∀ j, RA (Root j)
  posted : ∀ j, Root j → Posted
  kitOf : Fin ties → Fin n
  rootOf : Fin ties → Fin roots
  tie : ∀ e, (kit (kitOf e)).State → Root (rootOf e) → RA Tie
  route : (Σ i, M i) → List ClientRequest → Σ i, M i
variable {I M}
namespace Spokes
variable (S : Spokes I M)
abbrev face : Interface := KL.naming ((I.all M).also ((Fin S.roots → S.Posted) × (Fin S.ties → S.Tie)))
abbrev First (i : Fin n) : Type := Commitment × I.Published × (S.kit i).State
abbrev Begun : Type := (Fin S.masters → Option S.Master) × ∀ i, Option (S.First i)
/-- A kit begins with its masters. -/
def begin (made : S.Begun) (i) : RA (S.First i × S.Begun) := let j := S.masterOf i
  (lazily made.1 (j false) (S.master (j false))).bind fun a => (lazily a.2 (j true) (S.master (j true))).bind fun b => (lazily made.2 i (S.outset i (bif · then b.1 else a.1))).bind fun y => .done (y.1, b.2, y.2)
/-- Nothing is made at the start. The state holds what was made, each kit's state after its last turn, and the kit of each turn. -/
def core : Service { S.face with Published := Unit } where
  State := S.Begun × ((∀ j, Option (S.Root j)) × (Fin S.ties → Option S.Tie)) × (∀ i, Option (S.kit i).State) × List (Fin n)
  start := .done (default, (), (fun _ => none, fun _ => none), (fun _ => none, fun _ => none), fun _ => none, [])
  batch := fun (made, tied, now, who) asked requests => let mode := S.route asked requests
    (S.begin made mode.1).bind fun y => ((S.kit _).batch ((now _).getD y.1.2.2) mode.2 requests).bind fun z => .done ((mode, z.1), z.2.1, y.2, tied, update now _ (some z.2.2), who ++ [mode.1])
  part := fun (made, tied, now, who) batch ask => let no := .done (none, made, tied, now, who)
    who[batch]?.elim no fun i => (now i).elim no fun state => ((S.kit i).part state ((who.take batch).count i) ask).bind fun z => .done (z.1, made, tied, update now i (some z.2), who)
abbrev Files : Type := Commitment × I.Published ⊕ S.Posted × S.Tie
/-- A kit's first files, or a tie with its root. -/
def make : S.core.State → Fin n ⊕ Fin S.ties → RA (S.Files × S.core.State)
  | (made, rest), .inl i => (S.begin made i).bind fun y => .done (.inl (y.1.1, y.1.2.1), y.2, rest)
  | (made, tied, rest), .inr e => (S.begin made (S.kitOf e)).bind fun y => (lazily tied.1 (S.rootOf e) (S.root _)).bind fun b => (lazily tied.2 e (S.tie e y.1.2.2 b.1)).bind fun t => .done (.inr (S.posted _ b.1, t.1), y.2, (b.2, t.2), rest)
def see (published : S.face.Published) (_ : List S.face.BatchFile) : Fin n ⊕ Fin S.ties → S.Files := Sum.elim (fun i => .inl (published.1 i)) fun e => .inr (published.2.1 (S.rootOf e), published.2.2 e)
variable [Inhabited I.Package] [Nonempty S.Files]
/-- **The service.** -/
def service : Service (S.face.coming (Fin n ⊕ Fin S.ties) S.Files) := .coming S.core S.make
/-- The same with all first files at the start. -/
def ahead (more : (∀ i, (S.kit i).State) → RA ((Fin S.roots → S.Posted) × (Fin S.ties → S.Tie))) : Service S.face :=
  KL.routed (I := (I.all M).also _) S.route ((Kits.together (each S.master) S.kit fun i drawn => S.outset i (drawn ∘ S.masterOf i)).also fun state => more state.1)
variable {h : Hash} {β : Type}
theorem under {α : Type} {p : PMF α} {f g : α → PMF β} (e : ∀ a, f a = g a) : p.bind f = p.bind g := congrArg _ (funext e)
def fill {k} {α : Fin k → Type} (h : Hash) (made : ∀ i, Option (α i)) (g : ∀ i, RA (α i)) := (each fun i => (made i).elim (g i) .done).run h
theorem lazily_fill {k} {α : Fin k → Type} (made : ∀ i, Option (α i)) (g : ∀ i, RA (α i)) (i) (G : α i → _ → PMF β) :
    ((fill h made g).bind fun f => G (f i) f) = ((lazily made i (g i)).run h).bind fun y => (fill h y.2 g).bind (G y.1) := by
  let f j := (made j).elim (g j) .done
  have one a : fill h (update made i (some a)) g = ((each f).run h).map (update · i a) := (Star.each_first (g := f) i fun j ne => by rw [update_of_ne ne]).trans (by rw [update_self]; exact PMF.pure_bind ..)
  rw [lazily, Ride.run_map, PMF.bind_map, fill, Star.each_first (g := f) i fun _ _ => rfl]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def, one, update_self]; rfl
variable (h) in
def kits (made : S.Begun) := (fill h made.1 S.master).bind fun drawn => fill h made.2 fun i => S.outset i (drawn ∘ S.masterOf i)
variable (h) in
def files (tied : (∀ j, Option (S.Root j)) × (Fin S.ties → Option S.Tie)) (state : ∀ i, (S.kit i).State) := (fill h tied.1 S.root).bind fun b => (fill h tied.2 fun e => S.tie e (state _) (b _)).map fun t => (fun j => S.posted j (b j), t)
theorem begin_kits (made i) (G : _ → _ → PMF β) : ((S.kits h made).bind fun y => G (y i) y) = ((S.begin made i).run h).bind fun z => (S.kits h z.2).bind (G z.1) := by
  let K (a b : S.Master) (drawn : Fin S.masters → S.Master) := ((lazily made.2 i (S.outset i (bif · then b else a))).run h).bind fun z => (fill h z.2 fun i => S.outset i (drawn ∘ S.masterOf i)).bind (G z.1)
  have k drawn : ((fill h made.2 fun i => S.outset i (drawn ∘ S.masterOf i)).bind fun y => G (y i) y) = K (drawn (S.masterOf i false)) (drawn (S.masterOf i true)) drawn := by
    have e : (bif · then drawn (S.masterOf i true) else drawn (S.masterOf i false)) = drawn ∘ S.masterOf i := funext fun c => by cases c <;> rfl
    simp only [K, e]; exact lazily_fill _ (fun i => S.outset i (drawn ∘ S.masterOf i)) i G
  rw [kits, PMF.bind_bind, begin, Ride.run_bind, PMF.bind_bind]
  refine (under k).trans ((lazily_fill made.1 S.master (S.masterOf i false) fun a drawn => K a (drawn (S.masterOf i true)) drawn).trans (under fun a => (lazily_fill a.2 S.master (S.masterOf i true) (K a.1)).trans ?_))
  rw [Ride.run_bind, PMF.bind_bind]; refine under fun b => (PMF.bind_comm ..).trans ?_
  rw [Ride.run_map, PMF.bind_map]; exact under fun y => Eq.symm (PMF.bind_bind ..)
theorem tie_files (tied state e) (G : _ → _ → PMF β) : ((S.files h tied state).bind fun f => G (f.1 (S.rootOf e), f.2 e) f) = ((lazily tied.1 (S.rootOf e) (S.root _)).run h).bind fun b =>
    ((lazily tied.2 e (S.tie e (state _) b.1)).run h).bind fun t => (S.files h (b.2, t.2) state).bind (G (S.posted _ b.1, t.1)) := by
  simp only [files, PMF.bind_bind, PMF.bind_map, comp_def]
  let K a (b : ∀ j, S.Root j) := ((lazily tied.2 e (S.tie e (state _) a)).run h).bind fun t => (fill h t.2 fun e => S.tie e (state _) (b _)).bind fun f => G (S.posted _ a, t.1) (fun j => S.posted j (b j), f)
  refine Eq.trans (under fun b => ?_) ((lazily_fill _ _ _ K).trans (under fun b => PMF.bind_comm ..))
  exact lazily_fill _ (fun e => S.tie e (state _) (b _)) e fun t f => G (S.posted _ (b _), t) (fun j => S.posted j (b j), f)
variable {more : (∀ i, (S.kit i).State) → RA _} (same : ∀ h state, (more state).run h = S.files h (fun _ => none, fun _ => none) state)
include same
def fills (h) : Coming.Fills S.see h (S.ahead more) S.core S.make where
  rest := fun (made, tied, now, who) => (S.kits h made).bind fun y => (S.files h tied fun i => (y i).2.2).map fun f => ((fun i => ((y i).1, (y i).2.1), f), fun i => (now i).getD (y i).2.2, who)
  ok σ _ := ∀ i ∈ σ.2.2.2, (σ.2.2.1 i).isSome
  start G := by
    simp only [ahead, KL.routed, Service.also, Kits.together, core, Ride.assoc, Ride.run_bind h _ (each _), kits, PMF.bind_bind, PMF.bind_map]
    refine Eq.trans ?_ (PMF.pure_bind ..).symm
    refine under fun μ => under fun y => ?_
    exact (congrArg (PMF.bind · _) ((Ride.run_map ..).trans (congrArg _ (same ..)))).trans (PMF.bind_map ..)
  batch := by
    rintro ⟨made, tied, now, who⟩ _ - m l G
    simp only [ahead, KL.routed, Service.also, Kits.together, Service.all, core, Ride.assoc, PMF.bind_bind, PMF.bind_map, comp_def]
    let i := (S.route m l).1; let turn (a : S.First i) := ((S.kit i).batch ((now i).getD a.2.2) (S.route m l).2 l).run h
    let K (z : _ × _ × (S.kit i).State) (y : ∀ i, S.First i) := (S.files h tied fun i => (y i).2.2).bind fun f => G (S.route m l, z.1) z.2.1 ((fun i => ((y i).1, (y i).2.1), f), fun j => (update now i (some z.2.2) j).getD (y j).2.2, who ++ [i])
    refine (congrArg _ (funext fun y => ?_)).trans ((S.begin_kits made i fun a y => (turn a).bind (K · y)).trans (Eq.symm ((congrArg (PMF.bind · _) (Ride.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun a => ?_))))))
    · refine Eq.trans (congrArg _ (funext fun f => (congrArg (PMF.bind · _) (Ride.run_map ..)).trans (PMF.bind_map ..))) ((PMF.bind_comm ..).trans (congrArg _ (funext fun z => congrArg _ (funext fun f => ?_))))
      exact congrArg (fun u => G _ _ (_, u, _)) (funext fun j => by by_cases c : j = i; exacts [by subst c; simp [i], by simp [c, i]])
    · exact (congrArg (PMF.bind · _) (Ride.run_map ..)).trans ((PMF.bind_map ..).trans (Eq.symm (PMF.bind_comm ..)))
  made := by
    rintro ⟨made, tied, now, who⟩ _ - (i | e) G <;> simp only [make, see, Sum.elim_inl, Sum.elim_inr, Ride.run_map, PMF.bind_bind, PMF.bind_map, comp_def]
    · exact S.begin_kits made i fun a y => (S.files h tied fun i => (y i).2.2).bind fun f => G (.inl (a.1, a.2.1)) ((fun i => ((y i).1, (y i).2.1), f), fun i => (now i).getD (y i).2.2, who)
    let K (a : S.First (S.kitOf e)) (y : ∀ i, S.First i) := ((lazily tied.1 (S.rootOf e) (S.root _)).run h).bind fun b => ((lazily tied.2 e (S.tie e a.2.2 b.1)).run h).bind fun t =>
      (S.files h (b.2, t.2) fun i => (y i).2.2).bind fun f => G (.inr (S.posted _ b.1, t.1)) ((fun i => ((y i).1, (y i).2.1), f), fun i => (now i).getD (y i).2.2, who)
    refine Eq.trans (under fun y => ?_) ((S.begin_kits made _ K).trans ?_)
    · exact S.tie_files tied (fun i => (y i).2.2) e fun t f => G (.inr t) ((fun i => ((y i).1, (y i).2.1), f), fun i => (now i).getD (y i).2.2, who)
    rw [Ride.run_bind, PMF.bind_bind]; refine under fun a => (PMF.bind_comm ..).trans ?_
    rw [Ride.run_bind, PMF.bind_bind]; refine under fun b => (PMF.bind_comm ..).trans ?_
    rw [Ride.run_map, PMF.bind_map]; exact under fun t => Eq.symm ((PMF.bind_bind ..).trans (under fun y => PMF.bind_map ..))
  part := by
    rintro ⟨made, tied, now, who⟩ _ r t a G
    simp only [ahead, KL.routed, Service.also, Kits.together, Service.all, core, PMF.bind_bind, PMF.bind_map, comp_def]
    cases e : who[t]? with
    | none => exact (congrArg _ (funext fun y => congrArg _ (funext fun f => PMF.pure_bind ..))).trans (Eq.symm (PMF.pure_bind ..))
    | some i =>
      obtain ⟨τ, u⟩ := Option.isSome_iff_exists.1 (r i (List.mem_of_getElem? e))
      simp only [Option.elim_some, show now i = _ from u, Option.getD_some, Ride.run_map, PMF.bind_map, comp_def]
      refine (congrArg _ (funext fun y => PMF.bind_comm ..)).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun z => congrArg _ (funext fun y => congrArg _ (funext fun f => ?_)))))
      exact congrArg (fun u => G _ (_, u, _)) (funext fun j => by by_cases c : j = i; exacts [by subst c; simp, by simp [c]])
  started _ m := by cases (PMF.mem_support_pure_iff ..).1 m; nofun
  kept := by
    rintro ⟨made, tied, now, who⟩ _ r
    have more i τ j (c : j ∈ who ++ [i]) : (update now i (some τ) j).isSome := by
      by_cases x : j = i; exacts [by subst x; simp, by simpa [x] using r j (by simpa [x] using c)]
    refine ⟨fun m l _ u => ?_, fun | .inl i, _, u => ?_ | .inr e, _, u => ?_, fun t a _ u => ?_⟩
    · obtain ⟨_, -, u⟩ := Ride.mem_bind u; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run u; exact more _ _
    · obtain ⟨_, -, rfl⟩ := Ride.mem_map_run u; exact r
    · obtain ⟨_, -, u⟩ := Ride.mem_bind u; obtain ⟨_, -, u⟩ := Ride.mem_bind u; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run u; exact r
    simp only [core] at u
    revert u; obtain _ | i := who[t]?; swap; simp only [Option.elim_some]; cases now i
    on_goal 2 => intro u; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run u; exact fun j c => more _ _ j (List.mem_append_left _ c)
    all_goals intro u; cases (PMF.mem_support_pure_iff ..).1 u; exact r
omit same
theorem parts_ask {a} (quiet : ∀ j, (S.master j).QueryBound 0) (kit : ∀ i, (∀ ν, (S.outset i ν).QueryBound a) ∧ ∀ σ, (∀ m l, ((S.kit i).batch σ m l).QueryBound a) ∧ ∀ t x, ((S.kit i).part σ t x).QueryBound 0) :
    (∀ {k} {α : Fin k → Type} {made : ∀ i, Option (α i)} {i g q}, RandomizedOracleAlgorithm.QueryBound g q → (lazily made i g).QueryBound q) ∧ (∀ made i, (S.begin made i).QueryBound a) ∧
    ∀ σ, (∀ m l, (S.core.batch σ m l).QueryBound (a + a)) ∧ ∀ t x, (S.core.part σ t x).QueryBound 0 := by
  have one {k} {α : Fin k → Type} {made : ∀ i, Option (α i)} {i g q} (u : RandomizedOracleAlgorithm.QueryBound g q) : (lazily made i g).QueryBound q := qb_done (by cases made i; exacts [u, trivial]) _
  have first made i : (S.begin made i).QueryBound a := QueryBound.mono' _ (by omega) (ManyProofsKit.qb_bind (one (quiet _)) fun _ => ManyProofsKit.qb_bind (one (quiet _)) fun _ => qb_done (one ((kit i).1 _)) _)
  refine ⟨one, first, fun ⟨made, tied, now, who⟩ => ⟨fun m l => ManyProofsKit.qb_bind (first ..) fun _ => qb_done (((kit _).2 _).1 ..) _, fun t x => ?_⟩⟩
  simp only [core]; obtain _ | i := who[t]?; · trivial
  simp only [Option.elim_some]; cases now i; exacts [trivial, qb_done (((kit _).2 _).2 ..) _]
theorem asks {a b c} (quiet : ∀ j, (S.master j).QueryBound 0) (kit : ∀ i, (∀ ν, (S.outset i ν).QueryBound a) ∧ ∀ σ, (∀ m l, ((S.kit i).batch σ m l).QueryBound a) ∧ ∀ t x, ((S.kit i).part σ t x).QueryBound 0)
    (root : ∀ j, (S.root j).QueryBound b) (tie : ∀ e σ y, (S.tie e σ y).QueryBound c) : S.service.AsksAtMost 0 (a + (a + b + c)) 0 := by
  have less {α : Type} {g : RA α} {p q} (u : g.QueryBound p) (le : p ≤ q) : g.QueryBound q := QueryBound.mono' _ le u
  obtain ⟨one, first, turns⟩ := S.parts_ask quiet kit
  exact Coming.asks (fun σ => fun | .inl i => less (qb_done (first ..) _) (by omega) | .inr e => less (ManyProofsKit.qb_bind (first ..) fun _ => ManyProofsKit.qb_bind (one (root _)) fun _ => qb_done (one (tie ..)) _) (by omega))
    (fun σ => ⟨fun m l => less ((turns _).1 ..) (by omega), (turns _).2⟩) trivial
end Spokes
end VerifiableInference
