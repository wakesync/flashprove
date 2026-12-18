-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardServe.lean: sites that join on the way serve as each does alone on its masters. -/
import KL.Yard
import KL.KeysLinkRuns
import KL.YardFront
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Star
/-- Views and states that a service comes to by turns that are admitted. -/
inductive Service.Comes {I : Interface} (S : Service I) (admits : I.Mode → List ClientRequest → Prop) (h : Hash) : ServiceView I → S.State → Prop
  | start {x} : x ∈ (S.start.run h).support → Comes S admits h { commitment := x.1, published := x.2.1 } x.2.2
  | batch {v σ} (b : Batch I.Mode) {y} : Comes S admits h v σ → admits b.mode (b.members.map (·.1)) → y ∈ ((S.batch σ b.mode (b.members.map (·.1))).run h).support →
      Comes S admits h { v with batches := v.batches ++ [(b.mode, y.1, (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, y.2.1 member.2))] } y.2.2
  | part {v σ t a y} : Comes S admits h v σ → t < v.batches.length → y ∈ ((S.part σ t a).run h).support → Comes S admits h { v with parts := v.parts ++ [(t, a, y.1)] } y.2
theorem Service.Comes.holds {I : Interface} {S : Service I} {admits h v σ P} (c : S.Comes admits h v σ) (k : ∀ b p, HoldsInEveryRun S ⟨admits, b, 0, p⟩ P) : P h v := by
  suffices ∀ (B : Adversary I) (l : List (Batch I.Mode)) p w, (∀ x ∈ l, admits x.mode (x.members.map (·.1))) → B.Bounded 0 p v.batches.length →
      (∀ old : List (Batch I.Mode), old.length = v.batches.length → w ∈ ((S.world.steps (fun y => (old ++ l)[y.batches.length]?) B l.length v σ).run h).support) → P h w from
    this .stop [] 0 v nofun trivial fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl
  induction c with
  | start u => exact fun B l p w ok bounded mem => k l.length p ⟨fun y => l[y.batches.length]?, fun _ _ => B, l.length, fun _ x m => ok x (List.mem_of_getElem? m), fun _ _ => bounded, le_rfl⟩ h _ (into_bind u (mem [] rfl))
  | batch b _ fits u ih =>
    refine fun B l p w ok bounded mem => ih (.nextBatch fun _ => B) (b :: l) p w (List.forall_mem_cons.2 ⟨fits, ok⟩) (fun _ => by simpa using bounded) fun old len => ?_
    have := mem (old ++ [b]) (by simp [len])
    rw [List.length_cons, World.steps, ← len]
    simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, List.append_assoc, List.singleton_append] at this ⊢
    exact into_bind (into_bind u ((PMF.mem_support_pure_iff ..).2 rfl)) this
  | part _ lt u ih => exact fun B l p w ok bounded mem => ih (.askPart _ _ fun _ => B) l (p + 1) w ok ⟨Nat.succ_pos _, lt, fun _ => bounded⟩ fun old len => into_bind u (mem old len)
namespace Front
variable {I : Interface} {M P F : Type} (w : Front I M P F) (h : Hash)
/-- At one hash function the party goes from state to state: it picks each inner mode and writes each file. -/
inductive Walk (σ : w.State) : List (Shown I) → List (Shown (I.as M P F)) → w.State → Prop
  | nil : Walk σ [] [] σ
  | snoc {inner outer τ c z} (m file own) : Walk σ inner outer τ → c = (w.call τ m).evaluate h → z = (w.file c.2 c.1 file).evaluate h →
      Walk σ (inner ++ [(c.1, file, own)]) (outer ++ [(m, z.1, own.map (Prod.map id z.2.1))]) z.2.2
/-- **The view v is the view u through the party.** -/
def Shows (u : ServiceView I) (v : ServiceView (I.as M P F)) : Prop := let y := w.fresh u.commitment u.published
  (v.commitment = u.commitment ∧ v.published = y.1) ∧ (∃ τ, w.Walk h y.2 u.batches v.batches τ) ∧ v.parts = u.parts.map fun a => (a.1, a.2.1, v.batches[a.1]?.bind fun b => a.2.2.map (w.part b.2.1))
variable {w}
omit h in
/-- **What holds in every run is seen through the party**, if the modes that it picks are admitted. -/
theorem holds {s : Service I} {admits Q} {outer : Limits M} (keeps : ∀ h σ m l, outer.admits m l → admits ((w.call σ m).evaluate h).1 l) (k : ∀ b p, HoldsInEveryRun s ⟨admits, b, 0, p⟩ Q) :
    HoldsInEveryRun (s.fronted w) outer fun h v => ∃ u, Q h u ∧ w.Shows h u v := fun run h view seen => by
  obtain ⟨_, u, comes, a, b, -, c⟩ := Keys.invariant (s.fronted w) run h (fun v σ => ∃ u, s.Comes admits h u σ.2.2 ∧ (v.commitment = u.commitment ∧ v.published = (w.fresh u.commitment u.published).1) ∧ w.Walk h (w.fresh u.commitment u.published).2 u.batches v.batches σ.1 ∧
      ((σ.2.1 = v.batches.map (·.2.1) ∧ u.batches.length = v.batches.length) ∧ ∀ a ∈ u.parts, a.1 < v.batches.length) ∧ v.parts = u.parts.map fun a => (a.1, a.2.1, v.batches[a.1]?.bind fun b => a.2.2.map (w.part b.2.1)))
    (fun _ m => by obtain ⟨x, u, rfl⟩ := mem_map_run m; exact ⟨_, .start u, ⟨rfl, rfl⟩, .nil, ⟨⟨rfl, rfl⟩, nofun⟩, rfl⟩) (fun _ _ _ _ k => k)
    (fun v σ ⟨mode, members⟩ ok ⟨u, comes, a, walk, ⟨⟨files, len⟩, past⟩, parts⟩ _ m => by
      obtain ⟨_, c, m₁⟩ := mem_bind m; rw [Ride.run_step, PMF.mem_support_pure_iff] at c; subst c; obtain ⟨y, inner, m₂⟩ := mem_bind m₁; obtain ⟨_, z, rfl⟩ := mem_map_run m₂; rw [Ride.run_step, PMF.mem_support_pure_iff] at z; subst z
      refine ⟨_, comes.batch ⟨_, members⟩ (keeps h _ _ _ ok) inner, a, ?_, ⟨⟨by simp [files], by simp [len]⟩, fun x m => by have := past x m; simp; omega⟩, parts.trans (List.map_congr_left fun x m => by rw [List.getElem?_append_left (past x m)])⟩
      have := walk.snoc mode y.1 ((members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, y.2.1 member.2)) rfl rfl; rwa [List.map_map] at this)
    (fun v σ t ask lt ⟨u, comes, a, walk, ⟨⟨files, len⟩, past⟩, parts⟩ _ m => by
      obtain ⟨y, inner, rfl⟩ := mem_map_run m
      exact ⟨_, comes.part (len ▸ lt) inner, a, walk, ⟨⟨files, len⟩, List.forall_mem_append.2 ⟨past, List.forall_mem_singleton.2 lt⟩⟩, by simp only [parts, files, List.map_append, List.map_cons, List.map_nil, List.getElem?_map, Option.bind_map]; rfl⟩) view seen
  exact ⟨u, comes.holds k, a, ⟨_, b⟩, c⟩
end Front
end VerifiableInference
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Function
open Kits (Master master)
open Keys (invariant)
variable {V Report Tail : Type} (Y : Yard V Report Tail)
abbrev Own (i : Y.Site) : Interface := Ride.Linked (Y.desk i).Mode Report
/-- The site that joins at a turn, with its commitment and first files. -/
def joining : Shown Y.face → Option (Y.Site × Commitment × List ProofFiles) | (.inr i, .inr (some y), _) => some (i, y) | _ => none
def members (l : List (Shown Y.face)) : List Y.Site := l.filterMap fun b => (Y.joining b).map (·.1)
def ownTurn (i : Y.Site) : Shown Y.face → Option (Shown (Y.Own i)) | (.inl ⟨j, move⟩, .inl file, packages) => if e : j = i then some (e ▸ move, file, packages) else none | _ => none
/-- The turns of a site, from its joining on. -/
def ownTurns (l : List (Shown Y.face)) (i : Y.Site) : List (Option (Shown (Y.Own i))) := l.mapIdx fun t b => if i ∈ Y.members (l.take t) then Y.ownTurn i b else none
/-- **What a view shows of one site**, with these first files. -/
def own (v : ServiceView Y.face) (i : Y.Site) (y : Commitment × List ProofFiles) : ServiceView (Y.Own i) := let turns := Y.ownTurns v.batches i
  { commitment := y.1, published := y.2, batches := turns.filterMap id, parts := v.parts.filterMap fun a => if turns[a.1]?.join.isSome then some ((turns.take a.1).countP (·.isSome), a.2) else none }
/-- A site joins just if it fits, and a site that hasn't joined shows nothing. -/
def JoinsWithin (v : ServiceView Y.face) : Prop := ∀ t shown, v.batches[t]? = some shown → let ahead := Y.members (v.batches.take t); match shown.1 with
  | .inr i => if Y.Fits (ahead ++ [i]) then ∃ y, shown.2.1 = .inr (some y) else shown.2.1 = .inr none
  | .inl z => shown.2.1.isLeft ∧ (z.1 ∉ ahead → shown.2.1 = .inl none)
/-- As takes, for any batches. -/
def taking (adm : ∀ i, (Y.desk i).Mode → List ClientRequest → Prop) : Y.face.Mode → List ClientRequest → Prop | .inl ⟨i, some m⟩ => adm i m | _ => (· = [])
variable [Fintype Tail] [Nonempty Tail]
/-- **One site on given masters.** -/
def site (x : Y.Secrets) (i : Y.Site) (μ ν : Master Tail) : LinkingService (proofsOnly (Y.desk i).Mode (List ProofFiles) Report) (List ProofFiles) where
  State := (Y.keys i).Kept × List (ProofFiles × List Bytes × List Report)
  start := (Y.copiesOn x i false μ ν).bind fun y => .done (y.2.1.2.commitment, Y.files y, y, [])
  batch σ m := ((Y.keys i).service (Y.at' x i)).batch σ ⟨0, m⟩
  part σ t _ := .done (σ.2[t]?, σ)
  link σ _ := (Y.copiesOn x i true μ ν).bind fun y => .done (Y.files y, y, σ.2)
def Drawn (h : Hash) (P : Committed ℕ Unit) (μ : Master Tail) : Prop := μ ∈ ((master Tail P.anchor.2.leaves).run h).support
variable {Y}
omit [Fintype Tail] [Nonempty Tail] in
theorem turns_concat (l : List (Shown Y.face)) (b i) : Y.ownTurns (l ++ [b]) i = Y.ownTurns l i ++ [if i ∈ Y.members l then Y.ownTurn i b else none] := by
  rw [ownTurns, List.mapIdx_concat, List.take_left' rfl]; congr 1
  exact List.ext_getElem (by simp [ownTurns]) fun t a _ => by simp only [ownTurns, List.getElem_mapIdx]; rw [List.take_append_of_le_length (by simpa using a.le)]
omit [Fintype Tail] [Nonempty Tail] in
theorem own_concat (v : ServiceView Y.face) (past : ∀ a ∈ v.parts, a.1 < v.batches.length) (b i y) : Y.own { v with batches := v.batches ++ [b] } i y =
    { Y.own v i y with batches := (Y.own v i y).batches ++ (if i ∈ Y.members v.batches then Y.ownTurn i b else none).toList } := by
  have n : (Y.ownTurns v.batches i).length = v.batches.length := List.length_mapIdx
  simp only [own, turns_concat]; congr 1
  · rw [List.filterMap_append]; generalize (if i ∈ Y.members v.batches then Y.ownTurn i b else none) = o; cases o <;> rfl
  · exact List.filterMap_congr fun a m => by rw [List.getElem?_append_left (n ▸ past a m), List.take_append_of_le_length (n ▸ (past a m).le)]
omit [Fintype Tail] [Nonempty Tail] in
theorem own_fresh {v : ServiceView Y.face} {i} (no : i ∉ Y.members v.batches.dropLast) (last : ∀ b ∈ v.batches.getLast?, Y.ownTurn i b = none) (y) : Y.own v i y = { commitment := y.1, published := y.2 } := by
  have none (t : ℕ) : (Y.ownTurns v.batches i)[t]?.join = none := by
    rw [ownTurns, List.getElem?_mapIdx]; cases e : v.batches[t]? with | none => rfl | some b => ?_
    have lt := (List.getElem?_eq_some_iff.1 e).1; show ite _ _ _ = _; split; swap; · rfl
    rename_i m; by_cases z : t + 1 = v.batches.length; · exact last b (by rw [List.getLast?_eq_getElem?, ← z]; exact e)
    exact absurd ((List.Sublist.filterMap _ (by rw [List.dropLast_eq_take]; exact List.take_sublist_take_left (by omega))).subset m) no
  simp only [own, none, Option.isSome_none, Bool.false_eq_true, if_false, List.filterMap_none]; congr 1
  exact List.filterMap_eq_nil_iff.2 fun a m => by obtain ⟨t, e⟩ := List.mem_iff_getElem?.1 m; have := none t; rwa [e] at this
omit [Fintype Tail] [Nonempty Tail] in
theorem batchAt_concat {l : List Served} {s c} (lt : c < l.length) : batchAt (l ++ [s]) c = batchAt l c := by simp only [batchAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
/-- **Each site that joined shows what holds of it alone**, on one master of the weights and one for each safeguard. -/
theorem holds_joined {x : Y.Secrets} {b q p} {adm : ∀ i, (Y.desk i).Mode → List ClientRequest → Prop} {P : ∀ i, Master Tail → Master Tail → Hash → ServiceView (Y.Own i) → Prop}
    (k : ∀ i μ ν b p, HoldsInEveryRun ((Y.site x i μ ν).within (Y.budget i)) (Limits.withLinks ⟨adm i, b, 0, p⟩) (P i μ ν)) :
    HoldsInEveryRun (Y.service x) ⟨Y.taking adm, b, q, p⟩ fun h v => (Y.JoinsWithin v ∧ Y.Fits (Y.members v.batches)) ∧ ∃ (μ : Master Tail) (late : Y.Guard → Option (Master Tail)), Drawn h (Y.model.part false) μ ∧
      ∀ shown ∈ v.batches, ∀ z ∈ Y.joining shown, ∃ ν ∈ late (Y.ward z.1), Drawn h ((Y.guard (Y.ward z.1)).part false) ν ∧ P z.1 μ ν h (Y.own v z.1 z.2) := fun run h view seen => by
  let Where (l : List (Shown Y.face)) (who : List (Option (Y.Site × ℕ))) (i) (s : List Served × (Y.keys i).Kept × List (ProofFiles × List Bytes × List Report)) : Prop := let turns := Y.ownTurns l i
    (s.1.length = turns.countP (·.isSome) ∧ s.2.2.length = s.1.count .batch) ∧ ∀ t < l.length, if turns[t]?.join.isSome then who[t]?.join = (batchAt s.1 ((turns.take t).countP (·.isSome))).map (i, ·) else ∀ n, who[t]?.join ≠ some (i, n)
  have grows {l who i s} b o (w : Where l who i s) (len : who.length = l.length) (none : Y.ownTurn i b = none) (other : ∀ n, o ≠ some (i, n)) : Where (l ++ [b]) (who ++ [o]) i s := by
    have n : (Y.ownTurns l i).length = l.length := List.length_mapIdx
    simp only [Where, turns_concat, none, ite_self, List.countP_append] at w ⊢; refine ⟨by simpa using w.1, fun t lt => ?_⟩
    by_cases e : t = l.length; · subst e; rw [List.getElem?_append_right n.le, List.getElem?_append_right len.le, n, len, Nat.sub_self]; exact other
    have lt : t < l.length := by simp at lt; omega
    rw [List.getElem?_append_left (n ▸ lt), List.getElem?_append_left (len ▸ lt), List.take_append_of_le_length (n ▸ lt.le)]; exact w.2 t lt
  have steps {l who i s} (b o u c s') (w : Where l who i s) (len : who.length = l.length) (m : i ∈ Y.members l) (is : Y.ownTurn i b = some u) (count : s'.2.length = (s.1 ++ [c]).count .batch)
      (other : o = if c = .batch then some (i, s.2.2.length) else none) : Where (l ++ [b]) (who ++ [o]) i (s.1 ++ [c], s') := by
    have n : (Y.ownTurns l i).length = l.length := List.length_mapIdx
    simp only [Where, turns_concat, is, if_pos m, List.countP_append] at w ⊢; refine ⟨⟨by simp [w.1.1], count⟩, fun t lt => ?_⟩
    by_cases e : t = l.length
    · subst e; rw [List.getElem?_append_right n.le, List.getElem?_append_right len.le, List.take_left' n, ← w.1.1, n, len]; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.join_some, Option.isSome_some, if_true, batchAt, other, w.1.2]
      by_cases z : c = .batch <;> simp [z]
    have lt : t < l.length := by simp at lt; omega
    rw [List.getElem?_append_left (n ▸ lt), List.getElem?_append_left (len ▸ lt), List.take_append_of_le_length (n ▸ lt.le)]; have := w.2 t lt; split at this <;> rename_i z
    · rw [if_pos z, batchAt_concat]; · exact this
      obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 z; rw [w.1.1]; conv_rhs => rw [← List.take_append_drop t (Y.ownTurns l i), List.drop_eq_getElem_cons (n ▸ lt), List.countP_append]
      rw [List.getElem?_eq_getElem (n ▸ lt), Option.join_some] at e; simp [e]
    · rwa [if_neg z]
  obtain ⟨σ, ⟨within, fits, joined, first⟩, -, ⟨-, late⟩, each⟩ := invariant (Y.service x) run h (fun v σ => (Y.JoinsWithin v ∧ Y.Fits σ.joined ∧ σ.joined = Y.members v.batches ∧ Drawn h (Y.model.part false) σ.first) ∧
      (σ.who.length = v.batches.length ∧ ∀ a ∈ v.parts, a.1 < v.batches.length) ∧ (((∀ i ∉ σ.joined, σ.site i = none) ∧ ∀ z, some z ∈ σ.who → z.1 ∈ σ.joined) ∧ ∀ g, ∀ ν ∈ σ.late g, Drawn h ((Y.guard g).part false) ν) ∧
      ∀ shown ∈ v.batches, ∀ z ∈ Y.joining shown, ∃ ν ∈ σ.late (Y.ward z.1), ∃ s ∈ σ.site z.1, ((Y.site x z.1 σ.first ν).within (Y.budget z.1)).Comes (fun move l => move.elim (l = []) (adm z.1 · l)) h (Y.own v z.1 z.2) s ∧ Where v.batches σ.who z.1 s)
    (fun _ m => by
      obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨μ, d, rfl⟩ := mem_map_run u
      exact ⟨⟨nofun, by simp [Fits], rfl, d⟩, ⟨rfl, nofun⟩, ⟨⟨fun _ _ => rfl, nofun⟩, nofun⟩, nofun⟩) (fun _ _ _ _ k => k)
    (fun v σ ⟨mode, members⟩ ok ⟨⟨within, fits, joined, first⟩, ⟨len, past⟩, ⟨⟨absent, known⟩, late⟩, each⟩ _ m => by
      obtain ⟨y, m', rfl⟩ := mem_map_run m; clear m; have m := m'; clear m'; dsimp only
      generalize e : (mode, y.1, (members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, y.2.1 member.2)) = b
      have mine {shown z} (a : shown ∈ v.batches) (c : z ∈ Y.joining shown) : z.1 ∈ Y.members v.batches := List.mem_filterMap.2 ⟨_, a, by rw [show Y.joining shown = some z from c]; rfl⟩
      have more (now : let ahead := Y.members v.batches; match b.1 with | .inr i => if Y.Fits (ahead ++ [i]) then ∃ y, b.2.1 = .inr (some y) else b.2.1 = .inr none | .inl z => b.2.1.isLeft ∧ (z.1 ∉ ahead → b.2.1 = .inl none)) :
          Y.JoinsWithin { v with batches := v.batches ++ [b] } := fun t shown at' => by
        by_cases lt : t < v.batches.length; · rw [List.getElem?_append_left lt] at at'; rw [List.take_append_of_le_length lt.le]; exact within t shown at'
        have : t = v.batches.length := by have := (List.getElem?_eq_some_iff.1 at').1; simp at this; omega
        subst this; rw [List.getElem?_append_right le_rfl, Nat.sub_self] at at'; cases at'; rw [List.take_left' rfl]; exact now
      have named (t : ℕ) i n (r : σ.who[t]?.join = some (i, n)) : i ∈ σ.joined := known _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 r))
      have knows {o : Option (Y.Site × ℕ)} {l} (a : σ.joined ⊆ l) (c : ∀ z ∈ o, z.1 ∈ l) z (r : some z ∈ σ.who ++ [o]) : z.1 ∈ l := (List.mem_append.1 r).elim (a <| known z ·) fun r => c z (List.mem_singleton.1 r).symm
      have lens (o : Option (Y.Site × ℕ)) : (σ.who ++ [o]).length = (v.batches ++ [b]).length ∧ ∀ a ∈ v.parts, a.1 < (v.batches ++ [b]).length := ⟨by simp [len], fun a m => by have := past a m; simp; omega⟩
      have same {i y} (none : Y.ownTurn i b = none) : Y.own { v with batches := v.batches ++ [b] } i y = Y.own v i y := by rw [own_concat v past, none, ite_self]; exact congrArg (fun l => { Y.own v i y with batches := l }) (List.append_nil _)
      have still (none : Y.joining b = none) : Y.members (v.batches ++ [b]) = Y.members v.batches := by simp [Yard.members, none]
      obtain ⟨j, move⟩ | j := mode <;> unfold Ground.turn at m <;> dsimp only at m
      · have no : Y.joining b = none := e ▸ rfl
        have apart {i} (n : j ≠ i) : Y.ownTurn i b = none := by subst e; obtain ⟨_ | _, _⟩ := y; exacts [dif_neg n, rfl]
        have all (σ' : Y.Ground _) o (a : σ'.first = σ.first ∧ σ'.late = σ.late ∧ σ'.joined = σ.joined ∧ σ'.who = σ.who ++ [o]) (c : ∀ i ≠ j, σ'.site i = σ.site i) (d : j ∉ σ.joined → σ'.site j = none ∧ b.2.1 = .inl none) (left : b.2.1.isLeft) (f : ∀ z ∈ o, z.1 = j ∧ j ∈ σ.joined)
            (g : ∀ z ν s, ν ∈ σ.late (Y.ward j) → s ∈ σ.site j → j ∈ Y.members v.batches → ((Y.site x j σ.first ν).within (Y.budget j)).Comes (fun move l => move.elim (l = []) (adm j · l)) h (Y.own v j z) s → Where v.batches σ.who j s →
              ∃ s ∈ σ'.site j, ((Y.site x j σ.first ν).within (Y.budget j)).Comes (fun move l => move.elim (l = []) (adm j · l)) h (Y.own { v with batches := v.batches ++ [b] } j z) s ∧ Where (v.batches ++ [b]) (σ.who ++ [o]) j s) :
            (Y.JoinsWithin { v with batches := v.batches ++ [b] } ∧ Y.Fits σ'.joined ∧ σ'.joined = Y.members (v.batches ++ [b]) ∧ Drawn h (Y.model.part false) σ'.first) ∧ (σ'.who.length = (v.batches ++ [b]).length ∧ ∀ a ∈ v.parts, a.1 < (v.batches ++ [b]).length) ∧
            (((∀ i ∉ σ'.joined, σ'.site i = none) ∧ ∀ z, some z ∈ σ'.who → z.1 ∈ σ'.joined) ∧ ∀ g, ∀ ν ∈ σ'.late g, Drawn h ((Y.guard g).part false) ν) ∧ ∀ shown ∈ v.batches ++ [b], ∀ z ∈ Y.joining shown, ∃ ν ∈ σ'.late (Y.ward z.1), ∃ s ∈ σ'.site z.1,
              ((Y.site x z.1 σ'.first ν).within (Y.budget z.1)).Comes (fun move l => move.elim (l = []) (adm z.1 · l)) h (Y.own { v with batches := v.batches ++ [b] } z.1 z.2) s ∧ Where (v.batches ++ [b]) σ'.who z.1 s := by
          obtain ⟨a₁, a₂, a₃, a₄⟩ := a; rw [a₁, a₂, a₃, a₄, still no]
          refine ⟨⟨more (by subst e; exact ⟨left, fun n => (d (joined ▸ n)).2⟩), fits, joined, first⟩, lens _, ⟨⟨fun i n => if z : i = j then z ▸ (d (z ▸ n)).1 else (c i z).trans (absent i n), knows (List.Subset.refl _) fun z r => (f z r).1 ▸ (f z r).2⟩, late⟩, fun shown a ⟨i, z⟩ u => ?_⟩
          replace a := (List.mem_append.1 a).resolve_right fun a => by rw [List.mem_singleton.1 a, no] at u; cases u
          obtain ⟨ν, n, s, at', comes, w⟩ := each shown a _ u; refine ⟨ν, n, ?_⟩
          by_cases is : i = j; · subst is; exact g z ν s n at' (mine a u) comes w
          exact ⟨s, (c i is).trans at', (same (apart (Ne.symm is))).symm ▸ comes, grows b o w len (apart (Ne.symm is)) fun _ r => is (f _ r).1⟩
        split at m; swap
        · rename_i bad; obtain rfl := Proof.mem_done m
          exact all _ none ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) (fun n => ⟨absent j n, e ▸ rfl⟩) (e ▸ rfl) nofun fun _ ν s a c => (bad s.1 s.2.1 s.2.2 ν c a).elim
        rename_i turns now bitChecks ν at' born
        have here : j ∈ σ.joined := by by_contra n; cases at'.symm.trans (absent j n)
        have turn (z) : Y.own { v with batches := v.batches ++ [b] } j z = { Y.own v j z with batches := (Y.own v j z).batches ++ (Y.ownTurn j b).toList } := by rw [own_concat v past, if_pos (joined ▸ here)]
        have fits' : move.elim ((members.map (·.1)) = []) fun m => adm j m (members.map (·.1)) := by cases move <;> exact ok
        split at m <;> rename_i allows
        · cases move
          · obtain ⟨y', u, rfl⟩ := mem_map_run m
            refine all _ none ⟨rfl, rfl, rfl, rfl⟩ (fun _ n => update_of_ne n ..) (absurd here) (e ▸ rfl) nofun fun z _ _ a c inside' comes w => ?_
            cases a.symm.trans born; cases c.symm.trans at'; have is : Y.ownTurn j b = some (none, some (.inr (Y.files y')), b.2.2) := by subst e; exact dif_pos rfl
            refine ⟨_, update_self j _ σ.site, ?_, steps b _ _ .link (y', bitChecks) w len inside' is (by simpa using w.1.2) rfl⟩
            rw [turn, is]; subst e
            exact comes.batch ⟨none, members⟩ (y := (some (.inr (Y.files y')), fun _ => none, turns ++ [.link], y', bitChecks)) (by cases members; exacts [rfl, nomatch fits'])
              (by simp only [LinkingService.within, if_pos allows]; exact into_bind (into_bind u ((PMF.mem_support_pure_iff ..).2 rfl)) ((PMF.mem_support_pure_iff ..).2 rfl))
          · rename_i mode; obtain ⟨_, u₀, rfl⟩ := mem_map_run m; obtain ⟨y', u, rfl⟩ := mem_map_run u₀; clear u₀ m
            have kept : y'.2.2.1 = now ∧ y'.2.2.2.length = bitChecks.length + 1 := by obtain ⟨_, -, u₁⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_map_run u₁; exact ⟨rfl, List.length_append⟩
            refine all _ (some (j, bitChecks.length)) ⟨rfl, rfl, rfl, rfl⟩ (fun _ n => update_of_ne n ..) (absurd here) (e ▸ rfl) (by rintro _ ⟨⟩; exact ⟨rfl, here⟩) fun z _ _ a c inside' comes w => ?_
            cases a.symm.trans born; cases c.symm.trans at'; have is : Y.ownTurn j b = some (some mode, some (.inl y'.1), b.2.2) := by subst e; exact dif_pos rfl
            refine ⟨_, update_self j _ σ.site, ?_, steps b _ _ .batch (now, y'.2.2.2) w len inside' is (by simpa [kept.2] using w.1.2) rfl⟩
            rw [turn, is, ← kept.1]; subst e
            exact comes.batch ⟨some mode, members⟩ (y := (some (.inl y'.1), fun n => some (y'.2.1 n), turns ++ [.batch], y'.2.2)) fits'
              (by simp only [LinkingService.within, if_pos allows]; exact into_bind u ((PMF.mem_support_pure_iff ..).2 rfl))
        · obtain rfl := Proof.mem_done m
          refine all _ none ⟨rfl, rfl, rfl, rfl⟩ (fun _ n => update_of_ne n ..) (absurd here) (e ▸ rfl) nofun fun z _ _ a c inside' comes w => ?_
          cases a.symm.trans born; cases c.symm.trans at'; have is : Y.ownTurn j b = some (move, none, b.2.2) := by subst e; exact dif_pos rfl
          refine ⟨_, update_self j _ σ.site, ?_, steps b _ _ .refused (now, bitChecks) w len inside' is (by simpa using w.1.2) rfl⟩
          rw [turn, is]; subst e
          exact comes.batch ⟨move, members⟩ (y := (none, fun _ => none, turns ++ [.refused], now, bitChecks)) (by cases move <;> exact fits') (by simp only [LinkingService.within, if_neg allows]; exact (PMF.mem_support_pure_iff ..).2 rfl)
      have apart (i) : Y.ownTurn i b = none := e ▸ rfl
      split at m <;> rename_i room; swap
      · obtain rfl := Proof.mem_done m; have no : Y.joining b = none := e ▸ rfl
        refine ⟨⟨more (by subst e; exact (if_neg (joined ▸ room)).mpr rfl), fits, (still no).symm ▸ joined, first⟩, lens _, ⟨⟨absent, knows (List.Subset.refl _) nofun⟩, late⟩, fun shown a z u => ?_⟩
        replace a := (List.mem_append.1 a).resolve_right fun a => by rw [List.mem_singleton.1 a, no] at u; cases u
        obtain ⟨ν, n, s, at', comes, w⟩ := each shown a _ u; exact ⟨ν, n, s, at', (same (apart _)).symm ▸ comes, grows b none w len (apart _) nofun⟩
      obtain ⟨ν, drawn, m⟩ := mem_bind m; obtain ⟨y', u, rfl⟩ := mem_map_run m
      have new : j ∉ σ.joined := fun n => (List.nodup_append.1 room.1).2.2 j n j (.head _) rfl
      have old g ν' (n : ν' ∈ σ.late g) : update σ.late (Y.ward j) (some ν) g = some ν' := by
        by_cases z : g = Y.ward j; swap; · exact (update_of_ne z ..).trans n
        subst z; rw [show σ.late _ = some ν' from n] at drawn; rw [update_self, Proof.mem_done drawn]
      have is : Y.joining b = some (j, y'.2.1.2.commitment, Y.files y') := e ▸ rfl
      refine ⟨⟨more (by subst e; exact (if_pos (joined ▸ room)).mpr ⟨_, rfl⟩), room, by simp [Yard.members, is, joined], first⟩, lens _, ⟨⟨fun i n => ?_, knows (List.subset_append_left ..) nofun⟩, fun g ν' n => ?_⟩, fun shown a z c => ?_⟩
      · rw [List.mem_append, not_or, List.mem_singleton] at n; exact (update_of_ne n.2 ..).trans (absent i n.1)
      · by_cases z : g = Y.ward j; swap; · exact late g ν' ((update_of_ne z ..).symm.trans n)
        subst z; cases (update_self (Y.ward j) (some ν) σ.late).symm.trans n; cases r : σ.late (Y.ward j) <;> rw [r] at drawn; exacts [drawn, Proof.mem_done drawn ▸ late _ _ r]
      obtain a | a := List.mem_append.1 a
      · obtain ⟨ν', n, s, at', comes, w⟩ := each shown a _ c
        exact ⟨ν', old _ _ n, s, (update_of_ne (fun r : z.1 = j => new (by rw [joined, ← r]; exact mine a c)) ..).trans at', (same (apart _)).symm ▸ comes, grows b none w len (apart _) nofun⟩
      cases List.mem_singleton.1 a; cases is.symm.trans c
      have fresh := own_fresh (v := { v with batches := v.batches ++ [b] }) (i := j) (by rw [List.dropLast_concat]; exact joined ▸ new) (fun _ r => by rw [List.getLast?_concat] at r; cases r; exact apart _) (y'.2.1.2.commitment, Y.files y')
      refine ⟨ν, update_self (Y.ward j) _ σ.late, _, update_self j _ σ.site, by rw [fresh]; exact Service.Comes.start (S := (Y.site x j σ.first ν).within (Y.budget j)) (x := (_, _, [], y', [])) (into_bind (into_bind u ((PMF.mem_support_pure_iff ..).2 rfl)) ((PMF.mem_support_pure_iff ..).2 rfl)), ?_⟩
      refine grows b none ?_ len (apart _) nofun
      have out (t : ℕ) : j ∉ Y.members (v.batches.take t) := fun r => new (joined ▸ (List.Sublist.filterMap _ (List.take_sublist ..)).subset r)
      have quiet : Y.ownTurns v.batches j = v.batches.map fun _ => none := List.ext_getElem (by simp [ownTurns]) fun t _ _ => by simp [ownTurns, out]
      refine ⟨⟨by rw [quiet, List.countP_map]; exact (List.countP_eq_zero.2 fun _ _ => Bool.false_ne_true).symm, rfl⟩, fun t lt => ?_⟩
      rw [if_neg (by simp [quiet, lt])]; exact fun n r => new (named t j n r))
    (fun v σ t ask lt ⟨a, ⟨len, past⟩, c, each⟩ _ m => by
      obtain rfl := Proof.mem_done m
      refine ⟨a, ⟨len, List.forall_mem_append.2 ⟨past, List.forall_mem_singleton.2 lt⟩⟩, c, fun shown d z u => ?_⟩
      obtain ⟨ν, n, s, at', comes, w⟩ := each shown d z u; refine ⟨ν, n, s, at', ?_, w⟩
      have here := w.2 t lt; simp only [own, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]; split at here <;> rename_i is
      · rw [if_pos is]; refine comes.part (y := (_, s)) ?_ ?_
        · have n : (Y.ownTurns v.batches z.1).length = v.batches.length := List.length_mapIdx
          obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 is; rw [List.getElem?_eq_getElem (n ▸ lt), Option.join_some] at e
          show _ < ((Y.ownTurns v.batches z.1).filterMap id).length
          rw [List.length_filterMap_eq_countP]; conv_rhs => rw [← List.take_append_drop t (Y.ownTurns v.batches z.1), List.drop_eq_getElem_cons (n ▸ lt), List.countP_append]
          simp [e]
        rw [here]; obtain ⟨turns, s⟩ := s; simp only [LinkingService.within]; cases batchAt turns _; · exact (PMF.mem_support_pure_iff ..).2 rfl
        simp only [Option.map_some, Option.bind_some, show σ.site z.1 = _ from at']; exact into_bind ((PMF.mem_support_pure_iff ..).2 rfl) ((PMF.mem_support_pure_iff ..).2 rfl)
      · rw [if_neg is, List.append_nil]; exact comes) view seen
  exact ⟨⟨within, joined ▸ fits⟩, σ.first, σ.late, first, fun shown a z u => let ⟨ν, n, _, _, comes, _⟩ := each shown a z u; ⟨ν, n, late _ ν n, comes.holds (k z.1 _ ν)⟩⟩
variable (Y) (x : Y.Secrets) (h : Hash) (i : Y.Site) (μ ν : Master Tail)
/-- Copies on these masters. -/
def Copied (link : Bool) (y : (Y.keys i).Kept) : Prop := let A := Y.model; let B := Y.guard (Y.ward i); y.1 = (drawString (Y.pieces i)).evaluate h ∧
  (y.2.1.1.2.Full 32 ∧ y.2.1.2 = ((Kits.filled (A.part link)).salted.release [] ((A.prover link x.1 μ.1 y.2.1.1.1).salted (μ.onto y.2.1.1.2))).evaluate h) ∧
  (y.2.2 0).1.2.Full 32 ∧ (y.2.2 0).2 = ((Kits.filled (B.part link)).salted.release [] ((B.prover link (x.2 _) ν.1 (y.2.2 0).1.1).salted (ν.onto (y.2.2 0).1.2))).evaluate h
/-- **What a site's run shows**, as Keys.ShowsLinked. -/
def Shows (Q : (Y.keys i).Kept → (Y.desk i).Mode → List ClientRequest → (ℕ → ProofFiles × Bytes) → Prop) (view : ServiceView (Y.Own i)) : Prop :=
  ∃ y, Y.Copied x h i μ ν false y ∧ (view.commitment, view.published) = (y.2.1.2.commitment, Y.files y) ∧ view.ServedWithin (Y.budget i) ∧
    (∀ turn m file own more, view.batches[turn]? = some (some m, some (.inl file), own :: more) → ∃ z, (view.linkBefore turn = none ∨ Y.Copied x h i μ ν true z) ∧ (view.linkBefore turn).getD view.published = Y.files z ∧ KL.OnFiles (Y.files z) file.1) ∧
    ∀ n shown, view.withoutLinks.batches[n]? = some shown → let m := shown.1; let B := Y.desk i; ∃ requests files reports, (Q y m requests files ∧ reports = B.reports (x.1, x.2 (Y.ward i)) m requests) ∧
    shown.2.1.1 = { (files 0).1 with client := [] } ∧ (∀ part, (n, (), part) ∈ view.withoutLinks.parts → part = some (shown.2.1.1, (List.range (B.Q m).slots).map fun slot => (files slot).2, reports)) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → ∃ j, requests[j]? = some request ∧ slot = B.slot m j ∧
      own = if B.relation (x.1, x.2 (Y.ward i)) m request.prompt request.output then some (files slot).1.client else none
variable {Y x h i μ ν}
theorem made (free : Y.model.draw.QueryBound 0 ∧ (Y.guard (Y.ward i)).draw.QueryBound 0) {link y} (m : y ∈ ((Y.copiesOn x i link μ ν).run h).support) : Y.Copied x h i μ ν link y := by
  have one {A : Lode Tail} {z a σ} (free : A.draw.QueryBound 0) (m : a ∈ ((A.make Y.trees Y.leaves link z σ).run h).support) : a.1.2.Full 32 ∧ a.2 = ((Kits.filled (A.part link)).salted.release [] ((A.prover link z σ.1 a.1.1).salted (σ.onto a.1.2))).evaluate h := by
    obtain ⟨d, u, m₁⟩ := mem_bind m; obtain ⟨_, v, rfl⟩ := mem_map_run m₁; rw [Ride.run_step, PMF.mem_support_pure_iff] at v; exact ⟨KL.salts_full free u, v⟩
  obtain ⟨a, u, m₁⟩ := mem_bind m; obtain ⟨b, v, m₂⟩ := mem_bind m₁; obtain ⟨_, z, rfl⟩ := mem_map_run m₂; rw [Ride.run_step, PMF.mem_support_pure_iff] at z
  exact ⟨z, one free.1 u, one free.2 v⟩
omit h in
theorem site_shows (free : (Y.model.draw.QueryBound 0 ∧ (Y.guard (Y.ward i)).draw.QueryBound 0) ∧ ∀ m, ((Y.desk i).tape m).QueryBound 0) {b q p} {adm : (Y.desk i).Mode → List ClientRequest → Prop} {Good : Hash → Prop} {Q : Hash → (Y.keys i).Kept → (Y.desk i).Mode → List ClientRequest → (ℕ → ProofFiles × Bytes) → Prop}
    (wrote : ∀ h first y m (t : _ × Salts) requests, Good h → Y.Copied x h i μ ν false first → y = first ∨ Y.Copied x h i μ ν true y → t.2.Full 40 → adm m requests → Q h first m requests ((Y.keys i).files (Y.at' x i) h y ⟨0, m⟩ t requests)) :
    HoldsInEveryRun ((Y.site x i μ ν).within (Y.budget i)) (Limits.withLinks ⟨adm, b, q, p⟩) fun h view => Good h → Y.Shows x h i μ ν (Q h) view := fun run h view seen good => by
  let P (y : (Y.keys i).Kept) (shown : Shown (proofsOnly (Y.desk i).Mode (List ProofFiles) Report)) (bitCheck : ProofFiles × List Bytes × List Report) : Prop := let m := shown.1; let B := Y.desk i; ∃ requests files reports, (Q h y m requests files ∧ reports = B.reports (x.1, x.2 (Y.ward i)) m requests) ∧
    shown.2.1.1 = { (files 0).1 with client := [] } ∧ bitCheck = (shown.2.1.1, (List.range (B.Q m).slots).map fun slot => (files slot).2, reports) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → ∃ j, requests[j]? = some request ∧ slot = B.slot m j ∧ own = if B.relation (x.1, x.2 (Y.ward i)) m request.prompt request.output then some (files slot).1.client else none
  let First (c : Commitment × List ProofFiles) (y : (Y.keys i).Kept) : Prop := Y.Copied x h i μ ν false y ∧ c = (y.2.1.2.commitment, Y.files y)
  obtain ⟨⟨⟨y, bitChecks⟩, first, start, -, batches, parts⟩, lies⟩ := VerifiableInference.Links.within_keeps (Y.site x i μ ν) (Y.budget i) ⟨adm, b, q, p⟩ b h
    (fun u l σ => ∃ first, First (u.commitment, u.published) first ∧ ((σ.1 = first ∧ l.getLast? = none ∨ Y.Copied x h i μ ν true σ.1) ∧ l.getLast?.getD u.published = Y.files σ.1) ∧ List.Forall₂ (P first) u.batches σ.2 ∧ ∀ a ∈ u.parts, a.1 < σ.2.length ∧ a.2.2 = σ.2[a.1]?)
    (fun c l s => ∃ z, (l = none ∨ Y.Copied x h i μ ν true z) ∧ l.getD c.2 = Y.files z ∧ KL.OnFiles (Y.files z) s.2.1.1)
    (fun _ m => by obtain ⟨y, u, rfl⟩ := mem_map_run m; exact ⟨y, ⟨made free.1 u, rfl⟩, ⟨.inl ⟨rfl, rfl⟩, rfl⟩, .nil, nofun⟩) (fun _ _ _ _ _ k => k)
    (fun u l ⟨y, bitChecks⟩ ⟨m, members⟩ ⟨first, start, now, batches, parts⟩ ok s w => by
      obtain ⟨t, drawn, w₂⟩ := mem_bind w; obtain ⟨f, z, rfl⟩ := mem_map_run w₂; rw [Ride.run_step, PMF.mem_support_pure_iff] at z; obtain rfl : (Y.keys i).files (Y.at' x i) h y ⟨0, m⟩ t _ = f := z.symm
      refine ⟨⟨first, start, now, List.rel_append batches (.cons ⟨_, _, _, ⟨wrote h first y m t _ good start.1 (now.1.imp_left (·.1)) (KL.salts_full (free.2 ..) drawn) ok, rfl⟩, rfl, rfl, fun request s mine z => ?_⟩ .nil), fun a z =>
        ⟨(parts a z).1.trans_le (by simp), (parts a z).2.trans (List.getElem?_append_left (parts a z).1).symm⟩⟩, y, now.1.imp_left (·.2), now.2, _, rfl, ?_⟩
      · obtain ⟨⟨⟨r, bit⟩, j⟩, mem, e⟩ := List.mem_map.1 z
        cases e
        have at' : (members.map (·.1))[j]? = some r := by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mem).1]; rfl
        refine ⟨j, at', rfl, ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl⟩
        rw [Keys.Desk.texts, List.getElem?_map, at']; simp; rfl
      · simp only [Keys.files, Kits.proveOn, Kits.writeOn, evaluate_bind, evaluate_pure]; rfl)
    (fun u l ⟨y, bitChecks⟩ n ask ⟨first, start, now, batches, parts⟩ lt s w => by
      obtain rfl := Proof.mem_done w
      exact ⟨first, start, now, batches, fun a m => (List.mem_append.1 m).elim (parts a) fun e => List.mem_singleton.1 e ▸ ⟨batches.length_eq ▸ lt, rfl⟩⟩)
    (fun u l ⟨y, bitChecks⟩ ⟨first, start, now, batches, parts⟩ _ s w => by
      obtain ⟨z, w₁, rfl⟩ := mem_map_run w
      exact ⟨first, start, ⟨.inr (made free.1 w₁), by rw [List.getLast?_concat]; rfl⟩, batches, parts⟩) run view seen
  have served := VerifiableInference.Links.served _ run h view seen
  refine ⟨first, start.1, start.2, served, fun turn mode file own more e => ?_, fun n s e => ?_⟩
  · obtain ⟨s, u, k⟩ | k := lies turn _ e
    · obtain ⟨_, _, _⟩ := s; cases (Prod.mk.inj u).1; cases (Prod.mk.inj (Prod.mk.inj u).2).1; exact k
    have := served turn _ e
    split at this
    exacts [absurd (this.2 own (.head _)) (by rw [k own (.head _)]; nofun), nomatch this]
  obtain ⟨bitCheck, kept, requests, files, reports, b, c, d, f⟩ := Proof.forall₂_at batches e
  exact ⟨requests, files, reports, b, c, fun part m => (parts _ m).2.trans (kept.trans (congrArg some d)), f⟩
end FlashProve.Compiler.Yard
