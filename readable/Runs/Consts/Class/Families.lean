-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Shift
/- The families' tests, from three layers. -/
open KL KL.Bridge KL.Spec KL.Menu
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Consts.Class
attribute [local instance] Depth.reach
theorem later_zero (j k s) : later j ⟨k, 0, s⟩ = ⟨k, 0, s⟩ := by cases k <;> rfl
theorem moved_zero {j l} : moved j l = 0 ↔ l = 0 := by rw [moved_eq]; split <;> omega
theorem moved_mod {j l} (h : j < 99) : moved j l % 128 = moved j (l % 128) ∧ moved j l % 1024 = moved j (l % 1024) ∧ moved j l / 128 = l / 128 := by simp only [moved_eq]; split_ifs <;> omega
/-- The marks of a family: by key a kind and indices; by layer and kind the switch and the masks. -/
def marksBy {α} (keys : List String) (t : String → Option (α × List Spec.Ix)) (f : ℕ → α → Nm × Masks) : Marks := fun n => if n.kind = .cell ∧ n.key ∈ keys then (t n.key).map fun q =>
  ((f n.layer q.1).1, q.2.reverse.map fun | .on [v] => ((f n.layer q.1).2.find v).map (·.2) | _ => none) else none
theorem follows {α keys t j} {f : ℕ → α → Nm × Masks} (h : ∀ l k, (f (moved j l) k).1 = later j (f l k).1 ∧ (f (moved j l) k).2.axes = (masksAs (later j) (f l k).2).axes) : Follows (later j) (marksBy keys t f) := fun ⟨k, l, s⟩ => by
  unfold marksBy; by_cases c : k = .cell ∧ s ∈ keys; swap; · rw [if_neg c, if_neg (by exact c)]; rfl
  rw [if_pos c, if_pos (by exact c), Option.map_map]; obtain ⟨rfl, -⟩ := c
  refine congrArg (Option.map · _) (funext fun q => Prod.ext (h ..).1 ((List.map_congr_left fun x _ => ?_).trans List.map_map.symm))
  dsimp only [Function.comp]; split; swap; · rfl
  have := find_as (g := later j) (K := (f l q.1).2) ‹_›; rw [Masks.find, ← (h ..).2] at this; exact (congrArg _ this).trans (by simp [Function.comp_def])
theorem whole_moved (j l) : ((Sized.whole (moved j l)).map fun m => (m.axis, m.name)) = ((Sized.whole l).map fun m => (m.axis, m.name)).map fun q => (q.1, later j q.2) := by
  simp only [Sized.whole, moved_zero]; split <;> rfl
def owning {α : Type} (l : List (α × Masks × Rules)) : List (String × α × List Spec.Ix) := l.flatMap fun q =>
  (q.2.2.bits.map (fun b => (b.1.table, b.1.ixs)) ++ q.2.2.zero.filterMap fun | .add a _ => q.2.1.head a | _ => none).map fun b => (b.1.key, q.1, b.2)
def numbered (l : List (Masks × List Tab × Rules)) := owning (l.zipIdx.map fun q => (q.2, q.1.1, q.1.2.2))
variable [Depth] {B : Batch}
structure Jobs (J : ℕ → List Job) (M : Marks) : Prop where
  (e : ∀ j, J (j + 2) = (J 2).map (Job.as (later j))) (a : (J 0).all (·.cuts M) = true) (b : (J 1).all (·.cuts M) = true) (c : (J 2).all (·.cuts M) = true)
structure Tasks (J : ℕ → List Task) (M : ℕ → Bool → Marked) : Prop where
  (e : ∀ j, J (j + 2) = (J 2).map (Task.as (later j))) (a : (J 0).all (·.tame (M 0)) = true) (b : (J 1).all (·.tame (M 1)) = true) (c : (J 2).all (·.tame (M 2)) = true)
theorem ranged {n} {p : ℕ → Bool} (h : ∀ i, p i) : (List.range n).all p := List.all_eq_true.2 fun i _ => h i
macro "case_layer" : tactic => `(tactic| (rintro j b ⟨k, l, s⟩ q; by_cases z : l = 0 <;> by_cases y : l = 2 <;> cases k <;> cases b <;> (try omega) <;> (try subst l) <;> (try rw [later_zero])))

namespace Ints
open Sized KL.Ints
variable [Reach] [D : Llama.Dial]
def seats (l k : ℕ) : Nm × Masks := (Sized.gate l ([if l = 0 then "family" else "block", "plain"].getD k "experts"), Sized.under (if k = 2 then Sized.part else Sized.whole l) 0)
def marks (t : List (String × ℕ × List Spec.Ix)) := marksBy layerKeys (t.lookup ·) seats
def owned := firsts (numbered (Sized.kinds ⟨8, 1, 32, false⟩ 1)).reverse []
def tail (B : Batch) (i : ℕ) : List Job := let _ := Sized.rooms; let x := (Sized.under Sized.part (switch i "experts"), Sized.gate i "experts", [Sized.gate i "block"], ·, ·)
  [(Sized.under [Menu.wide] (switch i "plain"), Sized.gate i "plain", [Sized.gate i "block"], [inner.inner B i none], (inner.inner B i none).own), x [routedInner B i, routedTable B i] (routing B i), x [⟨choice B i, 51, [], {}⟩] (promisedPart B i)]
def jobs (B : Batch) (i : ℕ) : List Job := let _ := Sized.rooms; let a := (Sized.under (Sized.whole i) (awake i), Sized.gate i (family.lead i), [], ·, ·)
  a (Sized.tables B i) (Sized.layer B i) :: if i = 0 then [] else a [] (promisedWhole B i) :: tail B i
theorem cut {t} (o : owned = t) (r : Sized.once.reads Sized.onceKeys boundData) (h : Jobs (jobs B) (marks t)) : Sized.cut B := by
  have m : Sized.marks owners = marks t := congrArg (fun f => marksBy layerKeys f seats) (funext fun k => .trans (by simp only [numbered, owning, List.flatMap_map]; rfl) (table (l := numbered (Sized.kinds ⟨8, 1, 32, false⟩ 1)) o k))
  have k := Consts.Class.jobs (fun j _ => follows fun l k => ⟨by simp only [seats, moved_zero]; rfl, by dsimp only [seats]; split; exacts [rfl, whole_moved ..]⟩) (by simp [jobs, tail]; refine ⟨?_, ?_, ?_⟩ <;> intros <;> rfl) h.e h.a h.b h.c
  unfold Sized.cut; rw [m]; refine decide_eq_true ⟨r, fun i le => ?_⟩
  have := k i (le.trans deep); simp only [jobs, Ints.tail, List.forall_mem_cons] at this
  refine ⟨this.1, fun z => ?_⟩; simp only [if_neg z, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true, and_true] at this; exact this.2
def sizes (i : ℕ) (b : Bool) : Marked := if b then Sized.marked i else Sized.loose i
theorem sizes_later : ∀ j b n q, sizes 2 b n = some q → sizes (j + 2) b (later j n) = some q := by
  have r j : @Sized.ranges _ (j + 2) Sized.rooms = @Sized.ranges _ 2 Sized.rooms ∧ Sized.singles (j + 2) = Sized.singles 2 ∧ moved j 2 = j + 2 := ⟨rfl, rfl, rfl⟩
  case_layer <;> simp [sizes, Sized.marked, Sized.loose, Sized.known, tight, Sized.heads, groupMask, Mask.name, later, List.find?_cons, eq_comm (a := 2), r, *] <;> (repeat' split) <;> simp_all
def tasks (i : ℕ) : List Task := let _ := Sized.rooms; let a := Sized.under (Sized.whole i) 0; let b := Sized.under Sized.part 0
  (a, false, Sized.bounds i) :: if i = 0 then [] else [(a, true, headRooms i), (a, false, bare (curveZeros i "" dense)), (b, false, bare (curveZeros i "routed_" group)), (b, false, halfRooms i "routed_" group)]
theorem tame (h : Tasks tasks sizes) : Sized.tame := ranged fun i => by
  have := Consts.Class.tasks sizes_later h.e h.a h.b h.c i; simp only [tasks, List.all_cons, Bool.and_eq_true] at this
  refine decide_eq_true ⟨this.1, fun z => ?_⟩; simp only [if_neg z, List.all_cons, Bool.and_eq_true] at this
  exact ⟨this.2.1, bare_small this.2.2.1, bare_small this.2.2.2.1, this.2.2.2.2.1⟩
end Ints

namespace FarInts
open Sized KL.Ints Reach Reach.Int
attribute [local instance 2000] Reach.far
variable {c : KL.Ints.Cells} [Deal]
def seats (l k : ℕ) : Nm × Masks := let i := l % 1024; (Sized.gate i ([if i = 0 then "family" else "block", "far", "plain"].getD k "experts"), Sized.under (if k = 3 then Sized.part else Sized.whole i) 0)
def marks (t : List (String × ℕ × List Spec.Ix)) := marksBy Reach.Int.layerKeys (t.lookup ·) seats
def owned (c) := firsts (numbered (Reach.Int.kinds c 1)).reverse []
def jobs (c : KL.Ints.Cells) (i : ℕ) : List Job := let _ := Sized.rooms; let _ := dial c; let a := (beneath (Sized.whole i) (awake i), Sized.gate i (Sized.family.lead i), [], ·, ·)
  a (Reach.Int.tables c i) (Reach.Int.layer c i) :: if i = 0 then [] else a [] (promisedWhole Reach.room i) :: (Ints.tail Reach.room i ++ [(beneath farMasks (switch i "far"), Sized.gate i "far", [Sized.gate i "block"], farTables c i, farAll c i)])
theorem cut {t} (o : owned c = t) (r : (Reach.Int.once c).reads (Reach.Int.onceKeys c) boundData) (h : Jobs (jobs c) (marks t)) : Reach.Int.cut c := by
  have m : marksOf (Reach.Int.owners c) = marks t := congrArg (fun f => marksBy Reach.Int.layerKeys f seats) (funext fun k => .trans (by simp only [numbered, owning, List.flatMap_map]; rfl) (table (l := numbered (Reach.Int.kinds c 1)) o k))
  have k := Consts.Class.jobs (fun j lt => follows fun l k => by simp only [seats, moved_mod lt, moved_zero]; exact ⟨rfl, by split; exacts [rfl, whole_moved ..]⟩) (by simp [jobs, Ints.tail]; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rfl) h.e h.a h.b h.c
  unfold Reach.Int.cut; rw [m]; refine decide_eq_true ⟨r, fun i le => ?_⟩
  have := k i (le.trans deep); simp only [jobs, Ints.tail, List.forall_mem_cons] at this
  refine ⟨this.1, fun z => ?_⟩; simp only [if_neg z, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true, and_true] at this
  exact ⟨this.2.1, this.2.2.1.1, this.2.2.1.2.1, this.2.2.1.2.2, this.2.2.2⟩
def fitsAt (c : KL.Ints.Cells) (i : ℕ) : Bool := let _ := Sized.rooms
  ((Reach.Int.kinds c i).all fun q => q.1.takes q.2.2 ∧ q.2.1.all fun t => q.1.under t ∧ ∀ m ∈ t.cell.table :: t.inner, m.kind = .cell) ∧ (Sized.under (Sized.whole i) 1).takes (switched i (awake i) (heatRooms i))
def heated (i : ℕ) : Bool := let _ := Sized.rooms; i ≠ 0 → (heatRooms i).all ((Sized.under (Sized.whole i) 0).tame (Sized.loose i))
theorem fits (a : @Sized.fits _ (dial c) _ Reach.room) (b : @Sized.tame _ (dial c) _) (h : (List.range (layers + 1)).all heated = true) (x : ∀ i, fitsAt c i) : Reach.Int.fits c :=
  decide_eq_true ⟨a, b, List.all_eq_true.2 fun i m => decide_eq_true (and_assoc.1 ⟨of_decide_eq_true (x i), of_decide_eq_true (List.all_eq_true.1 h i m)⟩)⟩
end FarInts

namespace Wide
open Broad KL.Ints
def seats (l k : ℕ) : Nm × Masks := (Broad.gate l (((if l = 0 then "family" else "block") :: "plain" :: "experts" :: normedKinds).getD k ""), Broad.under (if k = 2 then Broad.part l else Broad.whole l) 0)
def marks (t : List (String × ℕ × List Spec.Ix)) := marksBy Broad.layerKeys (t.lookup ·) seats
def owned := firsts (numbered (Broad.kinds ⟨8, 1, 32, false⟩ 1)).reverse []
def jobs (B : Batch) (i : ℕ) : List Job := let _ := aimed; let a := (Broad.under (Broad.whole i) (awake i), Broad.gate i (family.lead i), [], ·, ·); let x ms k := (Broad.under ms (switch i k), Broad.gate i k, [Broad.gate i "block"], ·, ·)
  a (Broad.tables B i) (Broad.layer B i) :: if i = 0 then [] else a [] (promisedWhole B i) :: x [Menu.wide] "plain" [inner.inner B i none] (inner.inner B i none).own ::
    x (Broad.part i) "experts" [routedInner B i, Broad.lines B i, routedTable B i] (routing B i) :: x (Broad.part i) "experts" [] (promisedPart B i) :: normedKinds.map fun k => x (Broad.whole i) k [] (further B i k)
theorem cut {t} (o : owned = t) (r : Broad.once.reads Broad.onceKeys Broad.onceData) (h : Jobs (jobs B) (marks t)) : Broad.cut B := by
  have m : Broad.marks owners = marks t := congrArg (fun f => marksBy Broad.layerKeys f seats) (funext fun k => .trans (by simp only [numbered, owning, List.flatMap_map]; rfl) (table (l := numbered (Broad.kinds ⟨8, 1, 32, false⟩ 1)) o k))
  have k := Consts.Class.jobs (fun j _ => follows fun l k => ⟨by simp only [seats, moved_zero]; rfl, by simp only [seats, Broad.whole, moved_zero]; split_ifs <;> simp [Broad.under, masksAs, Broad.part, headMask, denseMask, groupMask, expertMask, chosenMask, Menu.wide, Mask.name, later_zero] <;> rfl⟩)
    (by simp only [jobs, List.forall_mem_cons, if_neg two_ne_zero, List.forall_mem_map]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl) h.e h.a h.b h.c
  unfold Broad.cut; rw [m]; refine decide_eq_true ⟨r, fun i le => ?_⟩
  have := k i (le.trans deep); simp only [jobs, Ints.tail, List.forall_mem_cons] at this
  refine ⟨this.1, fun z => ?_⟩; simp only [if_neg z, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true, and_true] at this ⊢; exact this.2
def sizes (i : ℕ) (b : Bool) : Marked := if b then tightly i else Broad.loose i
theorem sizes_later : ∀ j b n q, sizes 2 b n = some q → sizes (j + 2) b (later j n) = some q := by
  have r j : @Broad.ranges _ (j + 2) Broad.rooms = @Broad.ranges _ 2 Broad.rooms ∧ Broad.singles (j + 2) = Broad.singles 2 ∧ moved j 2 = j + 2 := ⟨rfl, rfl, rfl⟩
  case_layer <;> simp [sizes, tightly, Broad.loose, Broad.known, tight, later, List.find?_cons, eq_comm (a := 2), r, *] <;> (repeat' split) <;> simp_all
def tasks (i : ℕ) : List Task := let _ := aimed; let a := Broad.under (Broad.whole i) 0; let b := Broad.under (Broad.part i) 0
  (a, false, Broad.bounds i) :: if i = 0 then [] else [(a, true, blockRooms i), (a, false, bare (curveZeros i "" Sized.dense)), (a, false, [secondLine i]), (b, false, bare (flatZeros i)), (b, false, routedLine i :: shareRooms i)]
def norms (i : ℕ) : Bool := i ≠ 0 → ∀ k ∈ normedKinds, ∀ q ∈ normRooms i k, q.tame (Broad.known i)
theorem tame (h : Tasks tasks sizes) (n : (List.range (layers + 1)).all norms = true) : Broad.tame := decide_eq_true fun i le => by
  have := Consts.Class.tasks sizes_later h.e h.a h.b h.c i; simp only [tasks, List.all_cons (f := (Task.tame _ ·)), Bool.and_eq_true] at this
  refine ⟨this.1, fun z => ?_⟩; simp only [if_neg z, List.all_cons (f := (Task.tame _ ·)), Bool.and_eq_true] at this
  exact ⟨⟨this.2.1, bare_small this.2.2.1, this.2.2.2.1⟩, ⟨bare_small this.2.2.2.2.1, this.2.2.2.2.2.1⟩, of_decide_eq_true (List.all_eq_true.1 n i (List.mem_range.2 (Nat.lt_succ_of_le le))) z⟩
end Wide

namespace Mixed
open Super.Hybrid
def seats (l : ℕ) (k : String) : Nm × Masks := let k := if l / 128 = 3 then "narrow" else k; (⟨.weight, l % 128, key k⟩, Super.Hybrid.under (l % 128) k)
def marks (t : List (String × String × List Spec.Ix)) := marksBy Super.Hybrid.keys (t.lookup ·) seats
omit [Depth] in
def all := owning ((@Super.Hybrid.roomy ⟨.plain⟩ ⟨8, 1, 32, false⟩ 0 ++ @Super.Hybrid.roomy ⟨.plain⟩ ⟨8, 1, 32, false⟩ 1).map fun P => (P.kind, Super.Hybrid.under 1 P.kind, P.rules))
omit [Depth] in
def owned := firsts all.reverse []
def jobs (B : Batch) (i : ℕ) : List Job := (Super.Hybrid.roomy B i).flatMap fun P : Super.Hybrid.Part => let c := (Super.Hybrid.under i P.kind, ⟨.weight, i, key P.kind⟩, wholes i P.kind, ·, ·); [c P.tabs P.rules, c P.laid P.promised]
def rest (B : Batch) (i : ℕ) : Bool := (∀ P ∈ Super.Hybrid.roomy B i, P.promised.zero.isEmpty ∧ ∀ t ∈ P.tabs, (Super.Hybrid.under i P.kind).under t ∧ ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) ∧ (∀ q ∈ @onces rooms ⟨2⟩ i, (Super.Hybrid.under i q.1).takes q.2) ∧ B.spans ≤ 256
theorem checked {t} (o : owned = t) (r : Super.Hybrid.once.reads onceKeys []) (h : Jobs (jobs B ) (marks t)) (y : ∀ i, rest B i) : Super.Hybrid.checked B := by
  have m : Super.Hybrid.marks = marks t := congrArg (fun f => marksBy Super.Hybrid.keys f seats) (funext fun k => .trans (by simp only [all, owning, List.flatMap_map]; rfl) (table (l := all) o k))
  have k := Consts.Class.jobs (fun j lt => follows fun l k => by simp only [seats, moved_mod lt]; exact ⟨rfl, by rw [Super.Hybrid.under, show Super.Hybrid.masks (moved j _) = (Super.Hybrid.masks (l % 128)).map fun m => { m with layer := moved j m.layer } from rfl, List.filter_map, masksAs, Super.Hybrid.under, List.map_map, List.map_map]; rfl⟩)
    (by simp only [jobs, List.forall_mem_flatMap, List.forall_mem_cons]; exact fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, nofun⟩) h.e h.a h.b h.c
  simp only [jobs, List.forall_mem_flatMap, List.forall_mem_cons] at k; replace y i := of_decide_eq_true (y i)
  have u i (le : i ≤ layers) := And.intro (fun P m => let a := k i (le.trans deep) P m; And.intro a.1 (And.intro (And.intro a.2.1 ((y i).1 P m).1) ((y i).1 P m).2)) (y i).2.1
  unfold Super.Hybrid.checked; rw [m]; exact decide_eq_true ⟨⟨u, r⟩, (y 0).2.2⟩
end Mixed

namespace FarMixed
open Super.Hybrid
def seats (l : ℕ) (k : String) : Nm × Masks := let k := if l / 128 = 3 then "narrow" else k; (⟨.weight, l % 128, key k⟩, Far.under (l % 128) k)
def marks (t : List (String × String × List Spec.Ix)) := marksBy Far.keys (t.lookup ·) seats
omit [Depth] in
def all := owning ((@Far.roomy ⟨.plain⟩ ⟨2⟩ 0 ++ @Far.roomy ⟨.plain⟩ ⟨2⟩ 1).map fun P => (P.kind, Far.under 1 P.kind, P.rules))
omit [Depth] in
def owned := firsts all.reverse []
variable [Reach.Deal]
def jobs (i : ℕ) : List Job := (Far.roomy i).flatMap fun P : Super.Hybrid.Part => let c := (Far.under i P.kind, ⟨.weight, i, key P.kind⟩, wholes i P.kind, ·, ·); [c P.tabs P.rules, c P.laid P.promised]
def rest (i : ℕ) : Bool := (∀ P ∈ Far.roomy i, P.promised.zero.isEmpty ∧ ∀ t ∈ P.tabs, (Far.under i P.kind).under t ∧ ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) ∧ (∀ q ∈ @onces Far.rooms ⟨2⟩ i, (Far.under i q.1).takes q.2) ∧ ∀ P ∈ Far.roomy i, let K := Far.upon i P.kind; K.takes P.rules ∧ (∀ t ∈ P.tabs, K.takes t.own ∧ K.first t.cell.ixs) ∧ ∀ t ∈ P.laid, K.first t.cell.ixs
theorem checked {t} (o : owned = t) (r : Far.once.reads onceKeys []) (h : Jobs (jobs ) (marks t)) (y : ∀ i, rest i) : Far.checked := by
  have m : Far.marks = marks t := congrArg (fun f => marksBy Far.keys f seats) (funext fun k => .trans (by simp only [all, owning, List.flatMap_map]; rfl) (table (l := all) o k))
  have k := Consts.Class.jobs (fun j lt => follows fun l k => by simp only [seats, moved_mod lt]; exact ⟨rfl, by rw [Far.under, show Far.masks (moved j _) = (Far.masks (l % 128)).map fun m => { m with layer := moved j m.layer } from rfl, List.filter_map, masksAs, Far.under, List.map_map, List.map_map]; rfl⟩)
    (by simp only [jobs, List.forall_mem_flatMap, List.forall_mem_cons]; exact fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, nofun⟩) h.e h.a h.b h.c
  simp only [jobs, List.forall_mem_flatMap, List.forall_mem_cons] at k; replace y i := of_decide_eq_true (y i)
  have u i (le : i ≤ layers) := And.intro (fun P m => let a := k i (le.trans deep) P m; And.intro a.1 (And.intro (And.intro a.2.1 ((y i).1 P m).1) ((y i).1 P m).2)) (y i).2.1
  unfold Far.checked; rw [m]; exact decide_eq_true ⟨u, r, fun i _ => (y i).2.2⟩
end FarMixed
omit [Depth] in
def given (K : Menu.Parts) (t : List (String × ℕ × ℕ)) : Menu.Parts := { K with cells := (t.lookup ·) }
omit [Depth] in
def spots (K : Menu.Parts) (F : Family) := firsts (spotted K F).reverse []
omit [Depth] in
open Lean in
def classTables (n : Lean.Name) (P : Depth) (D : Llama.Dial) : CoreM Unit := do
  quoted (n.str "ownInts") Ints.owned; quoted (n.str "ownMixed") Mixed.owned
  quoted (n.str "atInts") (spots (intsParts D) Sized.family); quoted (n.str "atSuper") (spots superParts Super.Hybrid.family); quoted (n.str "atPick") (spots pickParts leaner)
  if P.broad then quoted (n.str "ownWide") Wide.owned; quoted (n.str "atWide") (spots broadParts Broad.family)
  if P.far then if let some c := D.cells then
    quoted (n.str "ownFarMixed") FarMixed.owned
    for k in [2, 4, 8, 16] do quoted (n.str s!"ownFarInts{k}") (@FarInts.owned ⟨k⟩ c)
    let _ : Reach.Deal := ⟨2⟩
    quoted (n.str "atFarInts") (spots (Reach.intsParts c) (Reach.Int.family c)); quoted (n.str "atFarSuper") (spots Reach.superParts Super.Hybrid.Far.family); quoted (n.str "atFarPick") (spots Reach.pickParts Reach.leaner)
macro "any_layer" : tactic => `(tactic| (lifted; hidden_number; kern))
macro "by_layers" : tactic => `(tactic| exact ⟨by any_layer, by brisk, by brisk, by brisk⟩)
set_option maxHeartbeats 0 in
#raise Ints.marks Ints.owned Ints.jobs Ints.sizes Ints.tasks FarInts.marks FarInts.owned FarInts.jobs FarInts.fitsAt FarInts.heated Wide.marks Wide.owned Wide.jobs Wide.sizes Wide.tasks Wide.norms Mixed.marks Mixed.owned Mixed.jobs Mixed.rest
  FarMixed.marks FarMixed.owned FarMixed.jobs FarMixed.rest given spots Job.cuts Job.as Task.tame Task.as opening Slice.of Slice.as shut taken tabOk level

end Consts.Class
