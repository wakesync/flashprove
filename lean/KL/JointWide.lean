-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointWide.lean: a copy with more modes, which open both words at given lists, meets the same premises. After KL/StarWide. -/
import KL.Joint
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.Life
open VerifiableInference Ride Counted Star
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {Report Tail : Type} (A : Life Report Tail) (lists : Bool → List (List ℕ))
def head (a b : Bytes × Bytes) : Bytes := spelt ((a, b), hollows ((Node.asked lists).map fun x => ((A.part x.1).copy.2, x.2)))
def shows (a b : Bytes × Bytes) : Strategy ℕ (Unit × Bool) := telling (A.head lists a b) (showing ((Node.asked lists).map fun x => ((A.part x.1).copy.1, x.2)))
variable (all : ℕ → Bool → List (List ℕ)) (extra : ℕ)
abbrev Reel : A.T.Mode ⊕ ℕ → Type | .inl m => A.Tape m | .inr _ => Unit
abbrev batchOf : A.T.Mode ⊕ ℕ → Protocol A.T.Weights A.Safeguard A.Verdict | .inl m => A.Q m | .inr _ => oneSlot (A.Q A.bare.first)
abbrev roundsOf : ∀ m, List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds ℕ (A.batchOf m).Outcome | .inl m => A.rounds m | .inr _ => fun _ _ _ _ => .reject
def wideBare : Honest (T := Ride.types A.T ℕ) (fun m => on (A.batchOf m) (A.roundsOf m) A.pieces A.model A.guard) A.Secrets A.Reel Report where
  committers | .inl m, x, r => A.bare.committers m x r | .inr _, x, r => ⟨(A.bare.committers A.bare.first x r).model, (A.bare.committers A.bare.first x r).safeguard⟩
  strategy | .inl m, x, r, t, texts => A.bare.strategy m x r t texts | .inr j, _, _, _, _ => ⟨1, zeros, blankSeat default, fun _ a b _ => ([0, 0], A.shows (all j) a b)⟩
  slot {m} := match m with | .inl _ => A.bare.slot | .inr _ => fun _ i => i
  seededTape | .inl m => A.bare.seededTape m | .inr _ => .done ()
  sample := A.bare.sample
  first := .inl A.bare.first
  relation x | .inl m => A.bare.relation x m | .inr _ => fun _ _ => False
  reports x | .inl m => A.bare.reports x m | .inr _ => fun _ _ => []
  verdictOf := A.bare.verdictOf
  Valid := A.bare.Valid
  blank := A.bare.blank
  masks | .inl m => A.bare.masks m | .inr _ => fun _ _ _ _ => none
  verdictMasks | .inl m => A.bare.verdictMasks m | .inr _ => fun _ _ _ => []
def wideTold (x : A.Secrets) : VerifiableInference.Batch (A.T.Mode ⊕ ℕ) → BatchLeak Report | ⟨.inl m, members⟩ => A.told x ⟨m, members⟩ | ⟨.inr _, _⟩ => (([], []), [])
/-- **The copy with more modes and batches.** -/
abbrev wide : Life Report Tail := { A with T := Ride.types A.T ℕ, Tape := A.Reel, Q := A.batchOf, rounds := A.roundsOf, bare := A.wideBare all, told := A.wideTold, admits := widerAdmits A.admits, batches := A.batches + extra }
theorem look_two {a : Bool → ℕ} (ne : a true ≠ a false) {X : Type} (u v : X) (c) : [(a false, u), (a true, v)].lookup (a c) = some (bif c then v else u) := by
  cases c <;> simp [List.lookup_cons, beq_false_of_ne ne]
theorem aside_showing : ∀ l, Aside (showing l) | [] => trivial | _ :: l => aside_showing l
variable [Fintype Tail] [Nonempty Tail] {A all extra} {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks)
/-- More places a batch, fewer batches. -/
def Good.eased {wide serves} (more : bounds.opens ≤ wide) (room : wide * serves ≤ bounds.opens * bounds.serves) (few : A.batches ≤ serves) : A.Good { bounds with opens := wide, serves } sizes moves once asks :=
  { good with
    hides := good.hides.eased ⟨more, room, le_rfl, le_rfl, le_rfl⟩
    plain := ⟨good.plain.1, good.plain.2.1, few, good.plain.2.2.2⟩
    beside x t s z places u v := good.beside x t s z places u fun c => (v c).trans room }
variable (inner : ∀ j c, ∀ place ∈ (all j c).flatten, place < (A.part c).copy.2.leaves) (few : ∀ j c, (all j c).flatten.toFinset.card ≤ bounds.opens)
include good
theorem parts : (A.model.copy = (A.part false).copy ∧ A.model.copies = 1) ∧ A.guard.copy = (A.part true).copy ∧ A.guard.copies = 1 := by
  have e := List.cons.inj (good.same A.bare.first A.bare.blank [] (fun _ => ⟨default, default, default⟩) (fun _ => Classical.arbitrary _) A.any.1.1)
  have k {u v : Held ℕ} (e : KL.markHeld u = KL.markHeld v) : ((u.copy 1).1, (u.copy 1).2.1) = ((v.copy 1).1, (v.copy 1).2.1) ∧ u.copies = v.copies := ⟨(congrArg (fun y : Held ℕ => ((y.copy 1).1, (y.copy 1).2.1)) e :), (congrArg (·.copies) e :)⟩
  exact ⟨(k e.1).imp_right (·.trans (good.plain.2.2.2 false).1.2.2.2), (k (List.cons.inj e.2).1).imp_right (·.trans (good.plain.2.2.2 true).1.2.2.2)⟩
include inner
theorem played (j x s members coins r t) : let b : Before (Ride.types A.T ℕ) A.Secrets := ⟨x, s, ⟨.inr j, members⟩, coins, r⟩; let H := A.wideBare all; let lists := all j
    let seen := (H.offline (.inr j) x s coins r).zipIdx.map fun (one, i) => one.at fun _ => (lists (i == 1)).flatten.toFinset; let d := seen.map (·.data 1)
    (H.attempt b t).2.Regular ((H.copies b t).map fun o => (o.1, o.2.1)) 0 ∧ ∀ τ, H.play b t τ = ⟨.message (A.head lists (d.getD 0 default) (d.getD 1 default)) :: .answer [] [] false [] ::
      (Node.asked lists).map fun z => .answer [(A.part z.1).copy.1] z.2 false [z.2.map ((seen.map (·.table 1)).getD z.1.toNat default)], ((), true), []⟩ := by
  obtain ⟨⟨a, a'⟩, b, b'⟩ := parts good
  have two : (A.wideBare all).held (.inr j) x s coins r = _ := held_two (honest := A.bare) A.guard rfl x s coins r
  have look {X : Type} (u v : X) c : [(A.model.copy.1, u), (A.guard.copy.1, v)].lookup (A.part c).copy.1 = some (bif c then v else u) := a ▸ b ▸ look_two (a := fun c => (A.part c).copy.1) good.plain.1 u v c
  have shape c : (A.part c).copy.2 = bif c then A.guard.copy.2 else A.model.copy.2 := by rw [a, b]; cases c <;> rfl
  simp only [Honest.play, Honest.attempt, Honest.attempts, Honest.copies, Honest.offline, two]
  refine ⟨⟨nofun, ?_⟩, fun τ => (showing_play ..).trans ?_⟩
  · simp only [ite_self, Bool.false_eq_true, if_false]
    exact (showing_facts _ _).2.2.2.1 (List.forall_mem_map.2 fun z m => ⟨_, look _ _ _, fun p v => shape _ ▸ inner j _ p (List.mem_flatten.2 ⟨_, (Node.mem_asked _).1 m, v⟩)⟩)
  refine congrArg (fun l => Play.mk (_ :: _ :: l) _ _) (List.map_map.trans (List.map_congr_left fun ⟨c, l⟩ m => congrArg (Move.answer _ _ _) ?_))
  erw [look]
  refine congrArg ([·]) (List.map_congr_left fun p v => ?_)
  have w := List.mem_flatten.2 ⟨_, (Node.mem_asked _).1 m, v⟩; have lt := shape _ ▸ inner j _ p w
  cases c
  exacts [((if_pos (List.mem_toFinset.2 w)).trans (if_pos ⟨a'.ge, lt⟩)).symm, ((if_pos (List.mem_toFinset.2 w)).trans (if_pos ⟨b'.ge, lt⟩)).symm]
include few
def wideHides : (A.wideBare all).Hides (fun x b => PMF.pure (A.wideTold x b)) (widerAdmits A.admits) bounds :=
  have empty {j x s members coins r} (run : (A.wideBare all).Runs ⟨x, s, ⟨.inr j, members⟩, coins, r⟩ (widerAdmits A.admits)) : members = [] := run.1.elim (fun h => List.map_eq_nil_iff.1 h.2) And.right
  have single : (PMF.uniformOfFintype (Fin (A.model.copies - 1 + 1))).map (·.val + 1) = PMF.pure 1 :=
    (congrArg (PMF.map · _) (funext fun j => by have := j.2; have := (parts good).1.2; show _ = 1; omega)).trans (PMF.map_const _ 1)
  let h := good.hides
  { h with
    places | .inl m => h.places m | .inr j => fun _ _ i => (all j (i == 1)).flatten.toFinset
    online | .inl m => h.online m | .inr j => fun _ _ _ d tables => PMF.pure (zeros, [0, 0], .message (A.head (all j) (d.getD 0 default) (d.getD 1 default)) :: .answer [] [] false [] ::
      (Node.asked (all j)).map fun z => .answer [(A.part z.1).copy.1] z.2 false [z.2.map (tables.getD z.1.toNat default)], ())
    batch
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.batch ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr j, members⟩, coins, r⟩, τ, run => by
      obtain rfl := empty run
      intro shown
      erw [single]
      simp only [bind, pure, PMF.pure_bind]
      exact Node.sure fun t => by simp only [Honest.view, (played good inner j x s [] coins r t).2]; rfl
    few | .inl m => h.few m | .inr _ => fun _ _ _ => few _ _
    masks
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.masks ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr j, members⟩, coins, r⟩, τ, run => by
      obtain rfl := empty run
      exact fun _ _ _ _ => ⟨nofun, fun _ _ _ => rfl⟩
    abortOnline
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run => h.abortOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ run
    | ⟨_, _, ⟨.inr _, _⟩, _, _⟩, _ => (le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (showing_facts [] _).2.2.1)).trans zero_le
    leavesOnline
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.leavesOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr j, members⟩, coins, r⟩, τ, run => KL.unguessable_none fun t _ => by rw [(played good inner j x s members coins r t).2]; rfl }
def wideGood {many} (long : ∀ j, (Node.asked (all j)).length ≤ many) (room : A.batches + extra ≤ bounds.serves) (some : 1 ≤ asks) : (A.wide all extra).Good bounds (Node.more sizes many) moves once asks :=
  have up {α : Type} {a : Attempts ℕ α} {o} (h : a.Small o sizes) : a.Small o (Node.more sizes many) :=
    ⟨h.1, h.2.1, fun τ => ⟨(h.2.2 τ).1.trans (Nat.le_add_right ..), (h.2.2 τ).2.1.trans (Nat.le_add_right ..), (h.2.2 τ).2.2⟩⟩
  have runs {lists} (a b t trees file) : Few ((A.shows lists a b).run t trees file) 1 Any := few_telling (fun t u v w => Counted.mono ((showing_facts [] _).2.2.2.2 t u v w) (fun _ _ => trivial) le_rfl) ..
  have write {s : Strategy ℕ (Unit × Bool)} (k : ∀ t trees file, Few (s.run t trees file) 1 Any) (label o trees) : (Attempts.write (fun _ => ([0, 0], s)) false label o trees).asExperimentStep.QueryBound (sizes.batch + 2) :=
    FewAlg.queryBound (Q := Any) (step (m := DA) (a := 2) (P := Any) (step (few_chain ..) (fun _ _ => step (k ..) (fun _ _ => done trivial) le_rfl) one_le_two) (fun _ _ => by rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial) (Nat.le_add_left ..))
  { good with
    hides := wideHides good inner few
    small :=
      { draws := ⟨good.small.draws.1, fun | .inl m => good.small.draws.2 m | .inr _ => trivial⟩
        oneRelease := fun | .inl m => good.small.oneRelease m | .inr _ => fun _ _ => rfl
        slots := fun | .inl m => good.small.slots m | .inr _ => ⟨Nat.one_pos, (good.small.slots A.bare.first).1.trans_le (good.small.slots _).2⟩
        offline := fun x s c k r m => ⟨(good.small.offline x s c k r m).1, fun h e => ((good.small.offline x s c k r m).2 h e).imp_left up⟩
        online := fun
          | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run, t, e => (good.small.online ⟨x, s, ⟨m, members⟩, coins, r⟩ run t e).imp up fun h a b => qb_mono _ (h a b) (Nat.le_add_right ..)
          | ⟨x, s, ⟨.inr j, members⟩, coins, r⟩, run, t, _ => by
            obtain ⟨a, b⟩ := played good inner j x s members coins r t
            refine ⟨⟨rfl, a, fun τ => ?_⟩, write (runs _ _) _⟩
            intro play; rw [show play = _ from b τ]
            refine ⟨by simp only [Node.more, List.length_cons, List.length_map]; have := long j; omega, ?_, Nat.zero_le _⟩
            simp only [Compiler.states]; erw [states_answers fun z : Bool × List ℕ => ([(A.part z.1).copy.1], z.2, _)]
            exact (Bool.toNat_le _).trans (Nat.le_add_left ..) }
    within := ⟨good.within.two, good.within.offline, fun
      | .inl m => good.within.online m
      | .inr _ => fun _ _ _ _ => ⟨one_le_two.trans good.within.two.1, [], ⟨Nat.zero_le _, nofun⟩, fun _ _ _ => (showing_facts [] _).2.1⟩⟩
    same := fun | .inl m => good.same m | .inr _ => good.same A.bare.first
    blind t o := ⟨fun | .inl m => (good.blind t o).1 m | .inr _ => fun _ => rfl, (good.blind t o).2⟩
    plain := ⟨good.plain.1, good.plain.2.1, room, good.plain.2.2.2⟩
    turn := fun
      | .inl m => good.turn m
      | .inr _ => fun _ _ _ _ => ⟨rfl, fun _ _ _ _ => ⟨aside_showing _, fun _ _ _ => few_le (runs ..) some⟩⟩ }
end FlashProve.Compiler.Kits.Life
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star
attribute [-simp] evaluate_hash
theorem neighbours_of {a b : List (List Bytes)} (alike : Level a b) : ∀ l, (∀ p ∈ l, neighbours a [p] = neighbours b [p]) → neighbours a l = neighbours b l := by
  induction alike with
  | nil => exact fun _ _ => rfl
  | @cons x y a b e rest ih =>
    intro l k
    cases rest with
    | nil => rfl
    | cons e' rest' =>
      simp only [neighbours] at k ⊢
      replace k p m := List.append_inj' (k p m) (neighbours_alike (.cons e' rest') _)
      rw [← e.2.2] at k ⊢
      refine congrArg₂ _ (List.flatMap_congr fun q m => ?_) (ih _ fun q m => let ⟨p, u, v⟩ := List.mem_map.1 (List.mem_eraseDups.1 m); v ▸ (k p u).2)
      obtain ⟨u, v⟩ := List.mem_filter.1 m; obtain ⟨p, w, rfl⟩ := List.mem_map.1 u
      have := (k p w).1; have v := of_decide_eq_true v
      rwa [List.map_singleton, List.filter_cons_of_pos (by exact decide_eq_true ⟨v.1, fun c => v.2 ((List.mem_singleton.1 c).symm ▸ w)⟩), List.filter_nil, List.flatMap_singleton, List.flatMap_singleton] at this
def Fitted (shape : TreeShape) (l : List ℕ) (t : Tree) : Prop := ∃ h leaves, (∀ p ∈ l, (leaves p).1.length = 32 ∧ (leaves p).2.length = shape.leafLength) ∧ t = (shape.build leaves).evaluate h
/-- The opening at a list, from those at its places. -/
def gathered (shape : TreeShape) (one : ℕ → Bytes) (l : List ℕ) : Bytes := (Classical.epsilon fun t => Fitted shape l t ∧ ∀ p ∈ l, t.opening [p] = one p).opening l
theorem gathered_eq {shape : TreeShape} (plain : ¬shape.InFours) {one l t} (fit : Fitted shape l t) (k : ∀ p ∈ l, t.opening [p] = one p) : gathered shape one l = t.opening l := by
  obtain ⟨⟨h', v, a, e⟩, b⟩ := Classical.epsilon_spec (p := fun t => Fitted shape l t ∧ ∀ p ∈ l, t.opening [p] = one p) ⟨t, fit, k⟩
  obtain ⟨h, u, c, rfl⟩ := fit
  rw [gathered, e]; rw [e] at b
  replace b p m := (b p m).trans (k p m).symm
  simp only [TreeShape.build, plain, if_false, evaluate_bind, evaluate_pure, List.flatMap_singleton] at b ⊢
  replace b p m := List.append_inj (b p m) (by simp only [List.length_append, List.length_take, a p m, c p m])
  refine congrArg₂ _ (List.flatMap_congr fun p m => (b p m).1) (neighbours_of ?_ _ fun p m => (b p m).2)
  unfold levels; convert levelsAbove_alike h' h _ _ _ ?_ ?_ ?_ using 3 <;> simp [All32, length_leafHash]
end FlashProve.Compiler.Joint
