-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardAhead.lean: the copies of the weights may be made ahead of all turns. After KL/KeysAhead. -/
import KL.YardRow
import KL.FinalRingBegunKits
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {Own : Y.Site → Type} {X : Type} {h : Hash}
variable (Y) in
abbrev Print : Type := (Y.model.store false).Made
variable (Y) in
/-- The number of copies of the weights. -/
abbrev size : ℕ := Y.firsts none - 1 + 1 + Y.links none
variable (x : ∀ g, (Y.guard g).Root)
/-- The safeguard's copy and the string, beside this copy of the weights. -/
def besides (i : Y.Site) (link : Bool) (ν : Master Tail) (a : Y.Print) : RA (Y.keys i).Kept :=
  ((Y.guard (Y.ward i)).make Y.trees Y.leaves link (x _) ν).bind fun b => (drawString (Y.pieces i)).asExperimentStep.bind fun s => .done (s, a, fun _ => b)
abbrev Out (Own : Y.Site → Type) (X : Type) : Type := Y.face.BatchFile × (ℕ → Y.face.Package) × Y.Ground Own × X
def Ground.joining (σ : Y.Ground Own) (i) (ν : Master Tail) (y : (Y.keys i).Kept) (own : Own i) : Y.Ground Own :=
  ⟨σ.first, update σ.late (Y.ward i) (some ν), σ.joined ++ [i], update σ.site i (some ([], y, own)), σ.who ++ [none], σ.links, update σ.copy i σ.joined.length, σ.upon ++ [0]⟩
def Ground.linking (σ : Y.Ground Own) (i) (turns : List Served) (y : (Y.keys i).Kept) (own : Own i) : Y.Ground Own :=
  { σ with site := update σ.site i (some (turns ++ [.link], y, own)), who := σ.who ++ [none], links := σ.links + 1, copy := update σ.copy i (Y.firsts none + σ.links), upon := σ.upon ++ [0] }
def Ground.serving (σ : Y.Ground Own) (i) (turns : List Served) (y : (Y.keys i).Kept) (own : Own i) (number : ℕ) : Y.Ground Own :=
  { σ with site := update σ.site i (some (turns ++ [.batch], y, own)), who := σ.who ++ [some (i, number)], upon := σ.upon ++ [σ.copy i] }
def Ground.refusing (σ : Y.Ground Own) (i) (turns : List Served) (y : (Y.keys i).Kept) (own : Own i) : Y.Ground Own := { σ with site := update σ.site i (some (turns ++ [.refused], y, own)), who := σ.who ++ [none], upon := σ.upon ++ [0] }
def Ground.passing (σ : Y.Ground Own) : Y.Ground Own := { σ with who := σ.who ++ [none], upon := σ.upon ++ [0] }
/-- As turn, with the copies of the weights from mk, by kind and number. -/
def Ground.turnWith (σ : Y.Ground Own) (mk : Bool → ℕ → RA Y.Print) (none' : ∀ i, Own i) (count : ∀ i, Own i → ℕ) (u : X)
    (serve : ∀ i, (Y.keys i).Kept → Own i → (Y.desk i).Mode → RA ((Y.keys i).face.BatchFile × (ℕ → (Y.keys i).face.Package) × Own i × X)) : Y.face.Mode → RA (Out Own X)
  | .inr i => if Y.Fits (σ.joined ++ [i]) then ((σ.late (Y.ward i)).elim (master Tail ((Y.guard (Y.ward i)).part false).anchor.2.leaves) .done).bind fun ν => ((mk false σ.joined.length).bind (besides x i false ν)).bind fun y =>
      .done (.inr (some (y.2.1.2.commitment, files Y y)), fun _ => none, σ.joining i ν y (none' i), u)
    else .done (.inr none, fun _ => none, σ.passing, u)
  | .inl ⟨i, move⟩ => match σ.site i, σ.late (Y.ward i) with
    | some (turns, y, own), some ν => if (Y.budget i).Allows turns move then match move with
        | none => ((mk true (Y.firsts none + σ.links)).bind (besides x i true ν)).bind fun y' => .done (.inl (some (.inr (files Y y'))), fun _ => none, σ.linking i turns y' own, u)
        | some m => (serve i y own m).bind fun z => .done (.inl (some (.inl z.1)), fun j => some (z.2.1 j), σ.serving i turns y z.2.2.1 (count i own), z.2.2.2)
      else .done (.inl none, fun _ => none, σ.refusing i turns y own, u)
    | _, _ => .done (.inl none, fun _ => none, σ.passing, u)
theorem turn_eq (σ : Y.Ground Own) (z none' count) (u : X) (serve move) : σ.turn (z, x) none' count u serve move = σ.turnWith x (fun link _ => Y.model.make Y.trees Y.leaves link z σ.first) none' count u serve move := by
  obtain ⟨_, _⟩ | _ := move <;> rfl
def Ground.linksOf (σ : Y.Ground Own) (i : Y.Site) : ℕ := ((σ.site i).map (·.1.count .link)).getD 0
/-- The counts are within the room. -/
def Ground.Sane (σ : Y.Ground Own) : Prop := (σ.joined.Nodup ∧ σ.joined.length ≤ Y.firsts none ∧ (σ.joined.map (Y.budget · |>.links)).sum ≤ Y.links none) ∧
  (∀ i, ((σ.site i).isSome ↔ i ∈ σ.joined) ∧ σ.linksOf i ≤ (Y.budget i).links) ∧ σ.links = (σ.joined.map σ.linksOf).sum
def Ground.used (σ : Y.Ground Own) (e : ℕ) : Prop := e < σ.joined.length ∨ Y.firsts none ≤ e ∧ e < Y.firsts none + σ.links
namespace Ground.Sane
variable {σ : Y.Ground Own} (k : σ.Sane)
include k
theorem same {Own' : Y.Site → Type} {σ' : Y.Ground Own'} (a : σ'.joined = σ.joined) (b : σ'.links = σ.links) (c : ∀ i, (σ'.site i).map (·.1.count .link) = (σ.site i).map (·.1.count .link)) : σ'.Sane := by
  have e : σ'.linksOf = σ.linksOf := funext fun i => congrArg (·.getD 0) (c i)
  refine ⟨a ▸ k.1, fun i => ⟨?_, e ▸ (k.2.1 i).2⟩, by rw [a, b, e]; exact k.2.2⟩
  rw [a, ← (k.2.1 i).1, ← Option.isSome_map (f := fun s : _ × _ × Own' i => s.1.count .link), c, Option.isSome_map]
theorem kept {i turns y own} (e : σ.site i = some (turns, y, own)) {s} (n : s ≠ Served.link) (y' own') (j) : (update σ.site i (some (turns ++ [s], y', own')) j).map (·.1.count .link) = (σ.site j).map (·.1.count .link) := by
  by_cases c : j = i; exacts [by subst c; simp [e, n], by rw [update_of_ne c]]
theorem joins {i} (fits : Y.Fits (σ.joined ++ [i])) (ν y own) : (σ.joining i ν y own).Sane ∧ σ.joined.length < Y.firsts none ∧ i ∉ σ.joined := by
  have room := fits.2.1 none; simp only [Option.not_mem_none, false_imp_iff, implies_true, decide_true, List.filter_true] at room
  have new : i ∉ σ.joined := fun m => (List.nodup_append.1 fits.1).2.2 i m i (.head _) rfl
  have old j (m : j ∈ σ.joined) : (σ.joining i ν y own).linksOf j = σ.linksOf j := by simp only [linksOf, joining, update_of_ne (show j ≠ i by rintro rfl; exact new m)]
  refine ⟨⟨⟨fits.1, room⟩, fun j => ?_, ?_⟩, by have := room.1; simp at this; omega, new⟩
  · by_cases c : j = i; exacts [by subst c; simp [joining, linksOf], by simpa [joining, linksOf, c] using k.2.1 j]
  show σ.links = ((σ.joined ++ [i]).map _).sum
  rw [List.map_append, List.sum_append, List.map_congr_left old, ← k.2.2]; simp [linksOf, joining]
theorem links {i turns y own} (e : σ.site i = some (turns, y, own)) (a : turns.count .link < (Y.budget i).links) (y') : (σ.linking i turns y' own).Sane ∧ σ.links < Y.links none := by
  have mem : i ∈ σ.joined := (k.2.1 i).1.1 (by rw [e]; rfl)
  have now j : (σ.linking i turns y' own).linksOf j = σ.linksOf j + if j = i then 1 else 0 := by by_cases c : j = i; exacts [by subst c; simp [linksOf, linking, e], by simp [linksOf, linking, c]]
  have sum : (σ.joined.map (σ.linking i turns y' own).linksOf).sum = σ.links + 1 := by
    simp only [funext now, List.sum_map_add, ← k.2.2]; congr 1
    refine Eq.trans ?_ (List.count_eq_one_of_mem k.1.1 mem); generalize σ.joined = l; induction l with | nil => rfl | cons j l ih => by_cases c : j = i <;> simp [c, ih, add_comm]
  have le j : (σ.linking i turns y' own).linksOf j ≤ (Y.budget j).links := by
    rw [now]; split; exacts [by subst j; simp only [linksOf, e, Option.map, Option.getD]; omega, (k.2.1 j).2]
  refine ⟨⟨k.1, fun j => ⟨?_, le j⟩, sum.symm⟩, lt_of_lt_of_le (sum ▸ Nat.lt_succ_self _) ((List.sum_le_sum fun j _ => le j).trans k.1.2.2)⟩
  by_cases c : j = i; exacts [by subst c; simpa [linking] using mem, by simpa [linking, c] using (k.2.1 j).1]
end Ground.Sane
/-- A world of turns on a ground: the service or the simulator's program. -/
structure Deck (Y : Yard V Report Tail) where
  Own : Y.Site → Type
  (X S : Type)
  ground : S → Y.Ground Own
  none' : ∀ i, Own i
  count : ∀ i, Own i → ℕ
  more : S → X
  serve : S → Batch Y.face.Mode → ∀ i, (Y.keys i).Kept → Own i → (Y.desk i).Mode → RA ((Y.keys i).face.BatchFile × (ℕ → (Y.keys i).face.Package) × Own i × X)
  finish : S → Batch Y.face.Mode → Out Own X → VerifiableInference.Shown Y.face × S
  finished : ∀ s b z, ground (finish s b z).2 = z.2.2.1
  laid : S → VerifiableInference.Table
  part : S → ℕ → Unit → RA (Option Y.face.Part × S)
  stays : ∀ h s t a, ∀ y ∈ ((part s t a).run h).support, let σ := ground s; let σ' := ground y.2; σ'.first = σ.first ∧ σ'.joined = σ.joined ∧ σ'.links = σ.links ∧ ∀ i, (σ'.site i).map (·.1.count .link) = (σ.site i).map (·.1.count .link)
  begin : Master Tail → S
  begun : ∀ μ, ground (begin μ) = ⟨μ, fun _ => none, [], fun _ => none, [], 0, fun _ => 0, []⟩
namespace Deck
variable (D : Deck Y)
def layer (mk : D.S → Bool → ℕ → RA Y.Print) : Star.Layer Y.face := ⟨D.S, D.laid, fun s b => ((D.ground s).turnWith x (mk s) D.none' D.count (D.more s) (D.serve s b) b.mode).bind fun z => .done (D.finish s b z), D.part⟩
abbrev lazy (z : Y.model.Root) := D.layer x fun s link _ => Y.model.make Y.trees Y.leaves link z (D.ground s).first
abbrev eager (v : ℕ → Y.Print) := D.layer x fun _ _ e => .done (v e)
end Deck
variable (z : Y.model.Root) (μ : Master Tail) (any : Y.Print)
def gen (e : Fin Y.size) : RA Y.Print := Y.model.make Y.trees Y.leaves (Y.firsts none - 1 < e.1) z μ
def wide (T : Fin Y.size → Y.Print) (e : ℕ) : Y.Print := if lt : e < Y.size then T ⟨e, lt⟩ else any
def Ground.made (σ : Y.Ground Own) (T : Fin Y.size → Y.Print) (e : Fin Y.size) : Option Y.Print := if σ.used e then some (T e) else none
theorem fresh {β : Type} {σ : Y.Ground Own} (T) (e : Fin Y.size) (new : ¬σ.used e) (F : Y.Print → (Fin Y.size → Y.Print) → PMF β) :
    ((Spokes.fill h (σ.made T) (gen z μ)).bind fun U => F (wide any U e) U) = ((gen z μ e).run h).bind fun a => (Spokes.fill h (update (σ.made T) e (some a)) (gen z μ)).bind (F a) := by
  simp only [wide, dif_pos e.2]
  rw [Spokes.lazily_fill (α := fun _ => Y.Print) _ _ e F, lazily, Ride.run_map, PMF.bind_map, Ground.made, if_neg new]; rfl
theorem turn_ahead (room : 0 < Y.firsts none) {β : Type} {σ : Y.Ground Own} (k : σ.Sane) (first : σ.first = μ) (T none' count) (u : X) (serve move) (L : Out Own X → PMF β) (G : (Fin Y.size → Y.Print) → Out Own X → PMF β)
    (next : ∀ (o : Out Own X) T, o.2.2.1.Sane → o.2.2.1.first = μ → L o = (Spokes.fill h (o.2.2.1.made T) (gen z μ)).bind (G · o)) :
    ((σ.turnWith x (fun link _ => Y.model.make Y.trees Y.leaves link z σ.first) none' count u serve move).run h).bind L =
      (Spokes.fill h (σ.made T) (gen z μ)).bind fun U => ((σ.turnWith x (fun _ e => .done (wide any U e)) none' count u serve move).run h).bind (G U) := by
  have still {α : Type} (p : PMF α) (o : α → Out Own X) (same : ∀ a, (o a).2.2.1.Sane ∧ (o a).2.2.1.first = σ.first ∧ (o a).2.2.1.used = σ.used) :
      (p.bind fun a => L (o a)) = (Spokes.fill h (σ.made T) (gen z μ)).bind fun U => p.bind fun a => G U (o a) := by
    rw [PMF.bind_comm]; refine congrArg _ (funext fun a => (next _ T (same a).1 ((same a).2.1.trans first)).trans ?_)
    unfold Ground.made; rw [(same a).2.2]
  have sure (o : Out Own X) (same : o.2.2.1.Sane ∧ o.2.2.1.first = σ.first ∧ o.2.2.1.used = σ.used) : ((.done o : RA _).run h).bind L = (Spokes.fill h (σ.made T) (gen z μ)).bind fun U => ((.done o : RA _).run h).bind (G U) :=
    by simpa only [RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_const] using still (.pure ()) (fun _ => o) fun _ => same
  have new {α : Type} (e : Fin Y.size) (free : ¬σ.used e) (p : Y.Print → PMF α) (o : α → Out Own X) (same : ∀ a, (o a).2.2.1.Sane ∧ (o a).2.2.1.first = σ.first ∧ ∀ j : Fin Y.size, (o a).2.2.1.used j ↔ j = e ∨ σ.used j) :
      (((gen z μ e).run h).bind fun a => (p a).bind fun b => L (o b)) = (Spokes.fill h (σ.made T) (gen z μ)).bind fun U => (p (wide any U e)).bind fun b => G U (o b) := by
    rw [fresh z μ any T e free fun a U => (p a).bind fun b => G U (o b)]
    refine congrArg _ (funext fun a => Eq.trans (congrArg _ (funext fun b => (next _ (update T e a) (same b).1 ((same b).2.1.trans first)).trans (congrArg (PMF.bind · _) (congrArg (Spokes.fill h · _) (funext fun j => ?_))))) (PMF.bind_comm ..))
    by_cases c : j = e; exacts [by subst c; simp [Ground.made, (same b).2.2], by simp [Ground.made, (same b).2.2, c]]
  have pass : σ.passing.Sane ∧ σ.passing.first = σ.first ∧ σ.passing.used = σ.used := ⟨k.same rfl rfl fun _ => rfl, rfl, rfl⟩
  obtain ⟨i, move⟩ | i := move
  · simp only [Ground.turnWith]; split; swap; · exact sure _ pass
    rename_i turns y own ν e _
    split; swap; · exact sure _ ⟨k.same rfl rfl (k.kept e (by decide) _ _), rfl, rfl⟩
    rename_i a
    obtain _ | m := move
    · have l y' := k.links e a y'
      have lt : Y.firsts none + σ.links < Y.size := by have := (l y).2; show _ < _ - 1 + 1 + _; omega
      simp only [Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      refine Eq.trans ?_ (new ⟨_, lt⟩ (by have := k.1.2.1; simp only [Ground.used]; omega) (fun a => (besides x i true ν a).run h) _ fun y' => ⟨(l y').1, rfl, fun j => by simp only [Ground.used, Ground.linking, Fin.ext_iff]; omega⟩)
      rw [gen, decide_eq_true (by show _ - 1 < _ + _; omega), first]
    simp only [Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    exact still _ _ fun _ => ⟨k.same rfl rfl (k.kept e (by decide) _ _), rfl, rfl⟩
  simp only [Ground.turnWith]; split; swap; · exact sure _ pass
  rename_i fits
  have j ν y := k.joins fits ν y (none' i)
  simp only [Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  rw [PMF.bind_comm (Spokes.fill ..)]; refine congrArg _ (funext fun ν => ?_)
  have lt : σ.joined.length < Y.firsts none := by have := (fits.2.1 none).1; simp at this; omega
  refine Eq.trans ?_ (new ⟨σ.joined.length, by show _ < _ - 1 + 1 + _; omega⟩ (by simp only [Ground.used]; omega) (fun a => (besides x i false ν a).run h) _ fun y' => ⟨(j ν y').1, rfl, fun j => by simp only [Ground.used, Ground.joining, Fin.ext_iff, List.length_append, List.length_singleton]; omega⟩)
  rw [gen, decide_eq_false (by show ¬_ - 1 < σ.joined.length; omega), first]
theorem steps_ahead (room : 0 < Y.firsts none) (D : Deck Y) {a} {a' : (Fin Y.size → Y.Print) → RA (Commitment × Unit × D.S)} {sched} (E : Adversary Y.face) : ∀ n v s T, (D.ground s).Sane → (D.ground s).first = μ → (((D.lazy x z).world a).steps sched E n v s).run h =
    (Spokes.fill h ((D.ground s).made T) (gen z μ)).bind fun U => (((D.eager x (wide any U)).world (a' U)).steps sched E n v s).run h := by
  induction E with
  | «stop» => exact fun _ _ _ _ _ _ => (PMF.bind_const ..).symm
  | query y _ ih =>
    intro n v s T k e
    simp only [World.steps, Star.Layer.world, bind, Ride.run_bind, run_ask, PMF.pure_bind]; exact ih _ _ _ _ T k e
  | sample b _ ih =>
    intro n v s T k e
    simp only [World.steps, Star.Layer.world, bind, Ride.run_bind]; rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => ih _ _ _ _ T k e)
  | askPart t u _ ih =>
    intro n v s T k e
    simp only [World.steps, Star.Layer.world, Deck.layer, bind, Ride.run_bind]; rw [PMF.bind_comm]
    refine bind_on fun y m => ?_
    obtain ⟨p, q, r, w⟩ := D.stays h s t u y m
    refine (ih _ _ _ _ T (k.same q r w) (p.trans e)).trans ?_
    unfold Ground.made Ground.used; rw [q, r]; rfl
  | nextBatch _ ih =>
    rintro (_ | n) v s T k e; · exact (PMF.bind_const ..).symm
    simp only [World.steps]; cases sched v; · exact (PMF.bind_const ..).symm
    simp only [Star.Layer.world, Deck.layer, bind, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    refine turn_ahead x z μ any room k e T _ _ _ _ _ _ _ fun o T k e => ?_
    have f := D.finished s ‹_› o
    exact (ih _ _ _ _ T (f ▸ k) (f ▸ e)).trans (by rw [f]; rfl)
/-- **Ahead**: the world is that with all copies of the weights made at the start. -/
theorem ahead (room : 0 < Y.firsts none) (D : Deck Y) {limits} (run : Run Y.face limits) : let first := master Tail (Y.model.part false).anchor.2.leaves
    (((D.lazy x z).world (first.bind fun μ => .done (default, (), D.begin μ))).experiment run.scheduler run.adversary run.batchCount).run h =
      (first.run h).bind fun μ => ((each (gen z μ)).run h).bind fun U => (((D.eager x (wide any U)).world (.done (default, (), D.begin μ))).experiment run.scheduler run.adversary run.batchCount).run h := by
  simp only [World.experiment, Star.Layer.world, bind, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  refine congrArg _ (funext fun μ => (steps_ahead x z μ any room D (a' := fun _ => .done (default, (), D.begin μ)) _ _ _ _ (fun _ => any) (by rw [D.begun]; exact ⟨⟨List.nodup_nil, Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨by simp, Nat.zero_le _⟩, rfl⟩) (by rw [D.begun])).trans ?_)
  rw [D.begun]; refine congrArg (PMF.bind · _) (congrArg (RandomizedOracleAlgorithm.run h <| each ·) (funext fun e => ?_))
  rw [Ground.made, if_neg (by simp [Ground.used])]; rfl
end FlashProve.Compiler.Yard
