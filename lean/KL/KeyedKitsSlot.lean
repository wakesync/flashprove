-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsSlot.lean: if bit checks open the first slots alone, the simulator of services on common masters needs no other report. -/
import KL.KeyedSlotHide
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Prob Later Star Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
variable {Report Tail : Type}
/-- Node.bitCheck, which opens the first slots alone and reads no other report. -/
def Star.Node.bitCheckSome (A : Node Report) (count : ℕ) (σ : A.Own) (t : ℕ) (told : Option (List Report)) : RA ((Option A.face.Part × A.Own) × List (Bytes × Digest)) := match batchAt σ.1 t, told with
  | some k, some reports => match σ.2.2[k]? with
    | none => .done ((none, σ), [])
    | some (draft, some files) => .done ((some (draft.files, files, reports), σ), [])
    | some (draft, none) => (A.core.salts draft).bind fun z =>
      let opened := (List.range (min count (A.core.bitChecked draft.outcome))).map fun slot => A.core.open draft (z.1 slot) slot (reports[slot]?.bind A.honest.verdictOf)
      .done ((some (draft.files, opened.map (·.1), reports), σ.1, σ.2.1, σ.2.2.set k (draft, some (opened.map (·.1)))), opened.map (·.2) ++ z.2)
  | _, _ => .done ((none, σ), [])
/-- Life.program with this bit check. -/
def Kits.Life.programSome (A : Kits.Life Report Tail) (count : ℕ) (y : A.Begun) : Program A.node.face (Option (List Bool × List ℕ)) (Option (List Report)) :=
  { A.program y with part σ t _ told := (A.node.bitCheckSome count σ.2.2 t told).bind fun made => .done (made.1.1, σ.1, programAll σ.2.1 made.2, made.1.2) }
namespace Kits.Sites
variable [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail) (count : ℕ)
/-- Sites.program with these copies. -/
def programSome : Program (nodes S.node) (Option (List Bool × List ℕ)) (Option (List Report)) := before S.turns <|
  programs (I := Ride.Linked Unit Report) S.masters (fun e => (S.life e).programSome count (S.life e).any) fun e μ => ((S.life e).begin (S.life e).bare.blank (μ ∘ S.of e)).bind fun y => ((S.life e).program y).start
end Kits.Sites
namespace OwnSlot
variable {I : Interface} {A B α β : Type}
abbrev lazily (a : RA α) (T : Table) := a.answeredBy Table.answer T
/-- A second way to hand out parts, which is told less. "Ahead z σ τ": σ lays what τ lays but at inputs that hit a draw in z; "shut" counts the batches without a bit check. -/
structure Trim (P : Program I A B) (part : P.State → ℕ → I.Ask → B → RA (Option I.Part × P.State)) (cut : I.Part → I.Part) (less : B → B) (most : ℕ) where
  Ahead : List Bytes → P.State → P.State → Prop
  shut : P.State → ℕ
  more : ∀ z z' σ τ, Ahead z σ τ → Ahead (z ++ z') σ τ
  laid : ∀ z σ τ y, Ahead z σ τ → (∀ x ∈ z, x ∉ Hit y) → P.laid σ y = P.laid τ y
  batch : ∀ z σ τ m l a T, Ahead z σ τ → Over (lazily (P.batch σ m l a) T) (lazily (P.batch τ m l a) T) fun x y => x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.2 = y.2 ∧ Ahead z x.1.2.2 y.1.2.2 ∧ shut x.1.2.2 ≤ shut σ + 1
  part : ∀ τ i ask b', ∃ k, ∀ z σ b T, less b = b' → Ahead z σ τ → Over (lazily (P.part σ i ask b) T) ((lazily (part τ i ask b') T).bind fun y => (draws (List.replicate k (lawOf (drawBytes 32)))).map (y, ·))
    fun x y => x.1.1.map cut = y.1.1.1 ∧ x.2 = y.1.2 ∧ Ahead (z ++ y.2) x.1.2 y.1.1.2 ∧ y.2.length + shut x.1.2 * most ≤ shut σ * most
theorem idle {a : α} {b : β} {R : α → β × List Bytes → Prop} (r : R a (b, [])) : Over (PMF.pure a) ((PMF.pure b).bind fun y => (draws (List.replicate 0 (lawOf (drawBytes 32)))).map (y, ·)) R :=
  .of (.pure r) rfl ((PMF.pure_bind ..).trans (PMF.pure_map ..))
theorem drawn_map {γ δ : Type} {a : PMF α} {b : PMF β} {p : PMF (List Bytes)} {R R'} (s : Over a (b.bind fun y => p.map (y, ·)) R) {f : α → γ} {g : β → δ} (t : ∀ x y, R x y → R' (f x) (g y.1, y.2)) :
    Over (a.map f) ((b.map g).bind fun y => p.map (y, ·)) R' := .of (s.map (g := fun y => (g y.1, y.2)) t) rfl (by simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl)
variable {cut : I.Part → I.Part} {less : B → B} {most : ℕ}
/-- Programs side by side. -/
def Trim.all {n} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} {part : ∀ i, (P i).State → ℕ → I.Ask → B → RA (Option I.Part × (P i).State)} (g : ∀ i, Trim (P i) (part i) cut less most) (start) :
    Trim (I := I.all M) { Program.all P with start } (Program.all fun i => { P i with part := part i }).part cut less most :=
  have step {z σ τ i a b} (r : ∀ j, (g j).Ahead z (σ j) (τ j)) (k : (g i).Ahead z a b) (j) : (g j).Ahead z (update σ i a j) (update τ i b j) := by
    by_cases c : j = i
    · subst c; rwa [update_self, update_self]
    · rw [update_of_ne c, update_of_ne c]; exact r j
  have total (σ : ∀ i, (P i).State) (i a) : ∑ j, (g j).shut (update σ i a j) + (g i).shut (σ i) = ∑ j, (g j).shut (σ j) + (g i).shut a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, Finset.sum_congr rfl fun j m => by rw [update_of_ne (Finset.ne_of_mem_erase m)]]
    omega
  { Ahead z σ τ := σ.2 = τ.2 ∧ ∀ i, (g i).Ahead z (σ.1 i) (τ.1 i)
    shut σ := ∑ i, (g i).shut (σ.1 i)
    more _ _ _ _ r := ⟨r.1, fun i => (g i).more _ _ _ _ (r.2 i)⟩
    laid _ _ _ y r u := congrArg (List.findSome? · _) (funext fun i => (g i).laid _ _ _ y (r.2 i) u)
    batch := by
      rintro z ⟨σ, who⟩ ⟨τ, _⟩ ⟨i, m⟩ l a T ⟨⟨⟩, r⟩
      refine .of (((g i).batch z _ _ m l a T (r i)).map fun x y k => ?_) (answeredBy_map' ..) (answeredBy_map' ..)
      exact ⟨k.1, k.2.1, k.2.2.1, ⟨rfl, step r k.2.2.2.1⟩, by have := total σ i x.1.2.2; have := k.2.2.2.2; dsimp only at *; omega⟩
    part := by
      rintro ⟨τ, who⟩ t ask b'
      rcases e : who[t]? with _ | i
      · refine ⟨0, ?_⟩
        rintro z ⟨σ, _⟩ b T - ⟨rfl : _ = who, r⟩
        simp only [Program.all, e]
        exact idle ⟨rfl, rfl, ⟨rfl, by simpa using r⟩, by simp⟩
      obtain ⟨k, lies⟩ := (g i).part (τ i) ((who.take t).count i) ask b'
      refine ⟨k, ?_⟩
      rintro z ⟨σ, _⟩ b T u ⟨rfl : _ = who, r⟩
      simp only [Program.all, e, Option.elim_some, lazily, answeredBy_map']
      refine drawn_map (lies z _ b T u (r i)) fun x y k => ⟨k.1, k.2.1, ⟨rfl, step (fun j => (g j).more _ _ _ _ (r j)) k.2.2.1⟩, ?_⟩
      have := congrArg (· * most) (total σ i x.1.2); have := k.2.2.2
      simp only [add_mul] at *; omega }
/-- A party before the program. -/
def Trim.before {M X : Type} (w : Wrap I M X) {P : Program I A B} {part} (g : Trim P part cut less most) : Trim (Kits.before w P) (Kits.before w { P with part }).part cut less most where
  Ahead z σ τ := σ.1 = τ.1 ∧ g.Ahead z σ.2 τ.2
  shut σ := g.shut σ.2
  more _ _ _ _ r := ⟨r.1, g.more _ _ _ _ r.2⟩
  laid _ _ _ y r u := congrArg₂ Option.or (congrArg (w.top · y) r.1) (g.laid _ _ _ y r.2 u)
  batch := by
    rintro z ⟨s, σ⟩ ⟨_, τ⟩ m l a T ⟨⟨⟩, r⟩
    simp only [Kits.before]
    obtain m' | no := w.pass s m
    · exact .of ((g.batch z _ _ m' l a T r).map fun x y k => by exact ⟨k.1, k.2.1, k.2.2.1, ⟨rfl, k.2.2.2.1⟩, k.2.2.2.2⟩) (answeredBy_map' ..) (answeredBy_map' ..)
    · exact .pure ⟨rfl, rfl, rfl, ⟨rfl, r⟩, Nat.le_succ _⟩
  part := by
    rintro ⟨s, τ⟩ t ask b'
    rcases e : w.place s t with _ | i
    · refine ⟨0, ?_⟩
      rintro z ⟨_, σ⟩ b T - ⟨rfl : _ = s, r⟩
      simp only [Kits.before, e]
      exact idle ⟨rfl, rfl, ⟨rfl, by simpa using r⟩, by simp⟩
    obtain ⟨k, lies⟩ := g.part τ i ask b'
    refine ⟨k, ?_⟩
    rintro z ⟨_, σ⟩ b T u ⟨rfl : _ = s, r⟩
    simp only [Kits.before, e, Option.elim_some, lazily, answeredBy_map']
    exact drawn_map (lies z _ b T u r) fun x y k => ⟨k.1, k.2.1, ⟨rfl, k.2.2.1⟩, k.2.2.2⟩
/-- From programs to worlds, with the first answers kept. -/
def Trim.world [Inhabited I.Package] {P : Program I A B} {part} (g : Trim P part cut less most) (fresh : ∀ y ∈ (lazily P.start fun _ => none).support, g.Ahead [] y.1.2.2 y.1.2.2 ∧ g.shut y.1.2.2 = 0) (leak count all) (room : count * most ≤ all) :
    Shut (cutWorld cut ((P.simulator.extend (same I).remembering).world leak count)) ((({ P with part } : Program I A B).simulator.extend (same I).remembering).world (trimmedLeak less leak) count) (lawOf (drawBytes 32)) Hit count all where
  Ahead n z σ τ := σ.1.1 = τ.1.1 ∧ σ.1.2.2 = τ.1.2.2 ∧ τ.2 = σ.2.map less ∧ g.Ahead z σ.1.2.1 τ.1.2.1 ∧ z.length + (g.shut σ.1.2.1 + n) * most ≤ all
  few _ _ _ _ r := le_self_add.trans r.2.2.2.2
  start := by
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulator, same, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.pure_map, comp_def]
    refine (supported _).bind ?_
    rintro y _ ⟨rfl, m⟩
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, (fresh y m).1, by simpa [(fresh y m).2] using room⟩
  draw := rfl
  query := by
    rintro n z ⟨⟨⟨log, _⟩, σ, T⟩, kept⟩ ⟨⟨_, τ, _⟩, _⟩ y ⟨⟨⟩, ⟨⟩, ⟨⟩, r, v⟩ u
    have e := g.laid _ _ _ y r u
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulator, same, Extension.remembering] at e ⊢
    obtain _ | d := List.lookup y log <;> simp only [e, Option.elim, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, comp_def]
    · obtain _ | d := P.laid τ y <;> simp only [Star.ask, Option.elim, bind, pure, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, PMF.bind_bind]
      exacts [.both fun _ => .pure ⟨rfl, rfl, rfl, rfl, r, v⟩, .pure ⟨rfl, rfl, rfl, rfl, r, v⟩]
    · exact .pure ⟨rfl, rfl, rfl, rfl, r, v⟩
  batch := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, _⟩ b
    refine ⟨0, ?_⟩
    rintro n z ⟨⟨_, σ, _⟩, kept⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, r, v⟩
    refine undrawn ?_; simp only [List.append_nil]
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulator, same, Extension.remembering, trimmedLeak, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, comp_def]
    refine .both fun told => (g.batch z σ τ b.mode b.corrupted told.1 T r).bind fun x y k => .pure ?_
    exact ⟨by rw [k.1, k.2.1], rfl, k.2.2.1, by simp, k.2.2.2.1, le_trans (by have := k.2.2.2.2; dsimp only at this ⊢; gcongr _ + ?_ * _; omega) v⟩
  part := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, kept'⟩ i ask
    rcases e : kept'[i]? with _ | b'
    · refine ⟨0, ?_⟩
      rintro n z ⟨⟨_, σ, _⟩, kept⟩ ⟨⟨⟩, ⟨⟩, rfl, r, v⟩
      have e' : kept[i]? = none := by simpa using e
      simp only [cutWorld, ServiceSimulator.world, e, e', bind, pure, PMF.pure_bind]
      exact .of (.pure (by exact ⟨rfl, rfl, rfl, rfl, by simpa using r, by simpa using v⟩)) rfl (PMF.pure_map ..)
    obtain ⟨k, lies⟩ := g.part τ i ask b'
    refine ⟨k, ?_⟩
    rintro n z ⟨⟨_, σ, _⟩, kept⟩ ⟨⟨⟩, ⟨⟩, rfl, r, v⟩
    obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ e)
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulator, same, Extension.remembering, trimmedLeak, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, comp_def, e, e', Option.elim_some]
    refine .of (drawn_map (lies z σ b T rfl r) (f := fun a => (a.1.1.map cut, ((log, ()), a.1.2, a.2), kept)) (g := fun a => (a.1.1, ((log, ()), a.1.2, a.2), kept.map less)) fun x y k => ?_) rfl (by rw [PMF.bind_map]; rfl)
    exact ⟨k.1, rfl, k.2.1, rfl, k.2.2.1, by have := k.2.2.2; simp only [List.length_append, add_mul] at v ⊢; omega⟩
section
variable (k : ℕ) (A : Node Report) (small : ∀ m, (A.protocol m).slots ≤ most)
abbrev shorter (σ : A.Own) : A.Own := (σ.1, σ.2.1, σ.2.2.map (Prod.map id (Option.map (·.take k))))
include small in
theorem bitCheck_over {z L L'} (u : Agree z L L') (σ : A.Own) (t told T) :
    Over (lazily (A.bitCheck σ t told) T) ((lazily (A.bitCheckSome k (shorter k A σ) t (told.map (·.take k))) T).bind fun b => (draws (List.replicate ((told.map (·.take k)).elim 0 fun _ => (batchAt σ.1 t).elim 0 fun i =>
      (shorter k A σ).2.2[i]?.elim 0 fun d => if d.2.isNone then (A.protocol d.1.outcome.1).slots - min k (A.protocol d.1.outcome.1).slots else 0) (lawOf (drawBytes 32)))).map (b, ·)) fun x y =>
      x.1.1.1.map (firstSlots k) = y.1.1.1.1 ∧ x.2 = y.1.2 ∧ y.1.1.1.2 = shorter k A x.1.1.2 ∧ Agree (z ++ y.2) (programAll L x.1.2) (programAll L' y.1.1.2) ∧ y.2.length + Node.shut x.1.1.2 * most ≤ Node.shut σ * most := by
  obtain ⟨w, r, a⟩ := σ
  simp only [Node.bitCheck, Node.bitCheckSome, List.getElem?_map]
  obtain _ | i := batchAt w t <;> obtain _ | reports := told
  iterate 3 exact idle ⟨rfl, rfl, rfl, by simpa using u.both [], by simp⟩
  simp only [Option.map, Option.elim]
  rcases e : a[i]? with _ | ⟨d, _ | files⟩
  on_goal 2 =>
    let n := (A.protocol d.outcome.1).slots
    simp only [Option.map, Prod.map, id, Option.isNone_none, if_true, lazily, answeredBy_map']
    erw [salts_law A.honest d T]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
    refine .both fun names => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (min_le_right k n)
    rw [show (A.protocol d.outcome.1).slots - min k (A.protocol d.outcome.1).slots = j by omega]
    refine anew _ hj fun c c' z' lc lz => ?_
    let f (s : List Bytes) (told : List Report) slot := A.honest.drafter.open d (s.getD slot []) slot (told[slot]?.bind A.honest.verdictOf)
    have same : (List.range (min k n)).map (f (c ++ c') (reports.take k)) = (List.range (min k n)).map (f (c ++ z') reports) := List.map_congr_left fun slot m => by
      have := List.mem_range.1 m
      simp only [f, List.getD_eq_getElem?_getD, List.getElem?_append_left (lc ▸ this), List.getElem?_take_of_lt (this.trans_le (min_le_left ..))]
    have cuts : (((List.range n).map (f (c ++ z') reports)).map (·.1)).take k = ((List.range (min k n)).map (f (c ++ c') (reports.take k))).map (·.1) := by
      rw [same, ← List.map_take, ← List.map_take, List.take_range]
    refine ⟨congrArg (fun x => some (d.files, x, reports.take k)) cuts, rfl, congrArg (w, r, ·) (.trans ?_ List.map_set.symm), ?_, ?_⟩
    · exact congrArg (fun x => List.set _ i (d, some x)) cuts.symm
    · have app T p q : programAll T (p ++ q) = programAll (programAll T p) q := List.foldl_append
      show Agree (z ++ z') (programAll L (((List.range n).map (f (c ++ z') reports)).map (·.2) ++ _)) (programAll L' (((List.range (min k n)).map (f (c ++ c') (reports.take k))).map (·.2) ++ _))
      rw [same, app, app]
      conv => enter [2, 1, 2]; rw [hj, List.range_add, List.map_append, List.map_append]
      rw [app]
      refine ((u.both _).left ?_).both _
      simp only [ins, List.forall_mem_map, List.mem_range]
      refine fun slot lt => ⟨_, ?_, ⟨24, .head _, _, rfl⟩, 24, _, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
      have pos : 0 < a.countP (·.2.isNone) := List.countP_pos_iff.2 ⟨_, List.getElem_mem lt, by rw [e]; rfl⟩
      have := small d.outcome.1
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
      simp only [Node.shut, List.countP_set lt, e, hw, lz, Option.isNone_none, Option.isNone_some, if_true, Nat.add_sub_cancel, add_mul, n] at hj ⊢
      simp; omega
  all_goals exact idle ⟨rfl, rfl, rfl, by simpa using u.both [], by simp⟩
end
/-- One copy. -/
def life (A : Kits.Life Report Tail) (k : ℕ) (y : A.Begun) (small : ∀ m, (A.Q m).slots ≤ most) : Trim (A.program y) (A.programSome k y).part (firstSlots k) (Option.map (·.take k)) most where
  Ahead z σ τ := σ.1 = τ.1 ∧ Agree z σ.2.1 τ.2.1 ∧ τ.2.2 = shorter k A.node σ.2.2
  shut σ := Node.shut σ.2.2
  more _ _ _ _ r := ⟨r.1, fun y n => r.2.1 y fun x m => n x (List.mem_append_left _ m), r.2.2⟩
  laid _ _ _ y r u := r.2.1 y u
  batch := by
    rintro z ⟨kept, L, t, r, a⟩ ⟨_, L', _⟩ move l told T ⟨⟨⟩, u, ⟨⟩⟩
    obtain _ | m := move <;> obtain _ | told := told <;> simp only [Kits.Life.program]
    on_goal 4 => split
    on_goal 4 =>
      refine .of ((Over.refl _).map ?_) (answeredBy_map' ..) (answeredBy_map' ..)
      rintro d _ rfl
      exact ⟨rfl, rfl, rfl, ⟨rfl, u.both _, by simp⟩, by simp [Node.shut]⟩
    all_goals exact .pure ⟨rfl, rfl, rfl, ⟨rfl, u, rfl⟩, Nat.le_succ _⟩
  part := by
    rintro ⟨kept, L', τ⟩ t _ b'
    refine ⟨b'.elim 0 fun _ => (batchAt τ.1 t).elim 0 fun i => τ.2.2[i]?.elim 0 fun d => if d.2.isNone then (A.Q d.1.outcome.1).slots - min k (A.Q d.1.outcome.1).slots else 0, ?_⟩
    rintro z ⟨_, L, σ⟩ b T rfl ⟨⟨⟩, u, ⟨⟩⟩
    simp only [Kits.Life.program, Kits.Life.programSome, Node.program, lazily, answeredBy_map', PMF.map_comp]
    exact drawn_map (bitCheck_over k A.node small u σ t b T) fun x y w => ⟨w.1, w.2.1, ⟨rfl, w.2.2.2.1, w.2.2.1⟩, w.2.2.2.2⟩
/-- Each result has this property. -/
def Ends (a : RA α) (Q : α → Prop) : Prop := ∀ T, ∀ y ∈ (lazily a T).support, Q y.1
theorem Ends.done {a : α} {Q} (k : Q a) : Ends (.done a) Q := fun _ _ m => (PMF.mem_support_pure_iff ..).1 m ▸ k
theorem Ends.bind {a : RA α} {f : α → RA β} {P Q} (u : Ends a P) (k : ∀ x, P x → Ends (f x) Q) : Ends (a.bind f) Q := fun T y m => by
  rw [lazily, answeredBy_bind] at m
  obtain ⟨x, v, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact k _ (u T x v) _ y m
theorem Ends.any (a : RA α) : Ends a fun _ => True := fun _ _ _ => trivial
theorem Ends.each : ∀ {n} {α : Fin n → Type} {f : ∀ i, RA (α i)} {Q : ∀ i, α i → Prop}, (∀ i, Ends (f i) (Q i)) → Ends (each f) fun a => ∀ i, Q i (a i)
  | 0, _, _, _, _ => .done finZeroElim
  | _ + 1, _, _, _, k => (k 0).bind fun _ u => (Ends.each fun i => k i.succ).bind fun _ v => .done (Fin.cases u v)
end OwnSlot
end FlashProve.Compiler
