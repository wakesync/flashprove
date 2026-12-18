-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Each
import Proofs.JointSource.Picked

/-! The service of a rule is the implementation's picked halls. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)
open KL.Final (HallsBy)
open FlashProve.Compiler.Joint (gate)

attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts FlashProve.Compiler.Star.Stock.id KL.Stamp.id

variable {S : Statements.Searches} {R : InstallationRule S} {c : Fin (R.last + 1)} (Z : ∀ x, Seating (R.pick x) (c.cast (R.choices x)))

variable (R) in
abbrev longest : ℕ := Finset.univ.sup fun x => (R.pick x).cells

theorem same_leaves (x) : (Z x).leaves = R.symbols := funext fun k => (R.sized x _ _).trans (congrArg R.symbols ((Z x).owns k))

abbrev hallAt (x) := (Z x).hall (longest R) (same_leaves Z x)

@[reducible] def halls (most : ℕ) : HallsBy ⟨R.n, longest R, R.symbols⟩ S.count := ⟨R.k, most, R.named, hallAt Z, R.usual⟩

abbrev Modes (x : Fin R.k → Commitment) : Type := (FlashProve.Compiler.Joint.courtFace (Places (hallAt Z x)) Unit (fun j => (KL.Final.noNode j).T.Mode) (hallAt Z x).seated.Published ℕ S.count).Mode

abbrev first (x) (m : Σ k, Option ((Z x).seat k).Places) : Modes Z x := ⟨0, m⟩

abbrev wholeAdds (x) : Adds ((hallAt Z x).face Unit S.count).Mode ((hallAt Z x).face Unit S.count).Published (Modes Z x) ((hallAt Z x).face Unit S.count).Published :=
  courtAdds (hallAdds (hallAt Z x)) (fun j => j.elim0) Unit S.count

def pickedAdds : Adds (Σ x, ((hallAt Z x).face Unit S.count).Mode) (Σ x, ((hallAt Z x).face Unit S.count).Published) (Σ x, Modes Z x) (Σ x, ((hallAt Z x).face Unit S.count).Published) :=
  VerifiableInference.Recast.chosen (I := FlashProve.Compiler.Ride.Linked Unit ℕ) (wholeAdds Z)
    (fun x => ((wholeAdds Z x).start default (fun _ => (default, .inr []), fun _ => default)).evaluate default) newPart

theorem whole_fine (few : ∀ x, (hallAt Z x).n ≤ 16) (x) : Fine (wholeAdds Z x) (2 * 2 ^ 57) := Fine.court Unit (hall_fine _ (Z x).formed (few x)) (fun j => j.elim0) _

def pickedTurns : Turns R.interface.Mode (Σ x, Modes Z x) :=
  ⟨fun m => ⟨m.1, ((Z m.1).turns (first Z m.1)).mode m.2⟩, fun m => ((Z m.1).turns (first Z m.1)).slots m.2⟩

abbrev ownOf (x) (p : ((hallAt Z x).face Unit S.count).Published) : (hallAt Z x).seated.Published := (p.1 0).2.elim id default

abbrev Shown : Type := Σ x, ((hallAt Z x).face Unit S.count).Published × Notes (R.pick x) S

def readPicked (p : Shown Z) : R.interface.Published × (R.interface.Mode → Setups) :=
  let y := readAll (R.pick p.1) S (fun i => (ownOf Z p.1 p.2.1).1 (place _ i)) (ownOf Z p.1 p.2.1).2 p.2.2
  (⟨p.1, y.1⟩, fun m => if e : m.1 = p.1 then y.2 (e ▸ m.2) else (([], []), {}, {}))

/-- What the picked installation adds, and its first proofs and keys. -/
def pickedNoted (v : (Fin R.k → Commitment) → Fin S.count → KL.Paths.Indexed KL.Tag) := noting (pickedAdds Z) fun _ p => do
  pure (⟨p.1, p.2, ← noteAll (R.pick p.1) S (Z p.1).more (fun i => (ownOf Z p.1 p.2).1 (place _ i)) (pastes (v p.1) p.2.2)⟩ : Shown Z)

theorem picked_fine (few : ∀ x, (hallAt Z x).n ≤ 16) (few' : S.count ≤ 16) (v) : Fine (pickedNoted Z v) (2 ^ 59) :=
  ((Fine.chosen (whole_fine Z few) _).noting (b := 2 ^ 54) fun _ p => FlashProve.Compiler.Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _
    (VerifiableInference.ManyProofsKit.qb_mono (by have : _ + _ ≤ 16 := few p.1; show _ ≤ (2 : ℕ) ^ 54; omega) (noteAll_few _ S (fun _ => more_few ((Z p.1).formed _) _) (pastes_few ..)))).mono (by norm_num)

def pickedNow (ν : ∀ x, Now ((R.pick x).interface S).Mode ((hallAt Z x).face Unit S.count).Mode) : Now R.interface.Mode (Σ x, ((hallAt Z x).face Unit S.count).Mode) :=
  ⟨fun m => (ν m.1).setup m.2, fun m => ⟨m.1, (ν m.1).mode m.2⟩, fun m => (ν m.1).file m.2⟩

theorem picked_now (h k setup) : nowOf (pickedTurns Z) h (pickedAdds Z) k setup =
    pickedNow Z fun x => nowOf ((Z x).turns (first Z x)) h (wholeAdds Z x) (k x) fun m => setup ⟨x, m⟩ := rfl

theorem whole_now (x h C p) : nowOf ((Z x).turns (first Z x)) h (wholeAdds Z x) (((wholeAdds Z x).start C p).evaluate (ruledHash h)) (fun m => (Z x).setups h (fun i => (ownOf Z x p).1 (place _ i)) m.1) =
    let own := ownOf Z x p
    .all (P := fun i => ((R.pick x).server i).iop) ((Z x).nowAt h fun i => own.1 (place _ i)) fun i m => ⟨0, place _ i, m⟩ := by
  have e : ((wholeAdds Z x).start C p).evaluate (ruledHash h) = _ := VerifiableInference.DeterministicOracleAlgorithm.evaluate_each ..
  have first : ((hallAdds (hallAt Z x)).start (p.1 0).1 ((p.1 0).2.elim id default)).evaluate (ruledHash h) = _ := VerifiableInference.DeterministicOracleAlgorithm.evaluate_each ..
  rw [e]
  simp only [nowOf, Now.all, Now.mk.injEq]
  refine ⟨rfl, funext fun ⟨i, m⟩ => ?_, funext fun ⟨i, m⟩ => ?_⟩
  · exact congrArg (fun k => (⟨0, (hallAdds (hallAt Z x)).mode k ⟨_, (turnsBy ((Z x).at' i).μ).mode m⟩⟩ : ((hallAt Z x).face Unit S.count).Mode)) first
  · exact congrArg (fun k f => let X := hallAdds (hallAt Z x); ((X.file k (X.mode k ⟨_, (turnsBy ((Z x).at' i).μ).mode m⟩) f).evaluate (ruledHash h)).1) first

variable {Z} {most : ℕ} {y : R.Secrets} {X : (halls Z most).Secrets} (holds : ∀ x, (Z x).Holds _ (same_leaves Z x) (y.each x) (X x)) (blank : Stocks S)

variable (c y) in
abbrev pickedScore (m : R.interface.Mode) := scoreOf (c.cast (R.choices m.1)) (y.each m.1) m.2.1
variable (y) in
abbrev pickedAdmits (m : R.interface.Mode) := ((R.pick m.1).limits (y.each m.1) 0).admits m.2
theorem count_gate {α : Type} [DecidableEq α] (x : α) (l : List α) : (l.map fun y => decide (y = x)).count true = l.count x := by
  induction l <;> simp_all [List.count_cons]

theorem gate_sims {h x shared found a u} {X : (hallAt Z x).Secrets} {begin'} {b : (HallBy.whole X Unit (blank.shelf.at u) (blank.lines (y.collections x))).State} {ν : ∀ x, Now ((R.pick x).interface S).Mode ((hallAt Z x).face Unit S.count).Mode} (idle : ∀ x m, (ν x).file m none = none)
    (k : Sims (fun m => pickedScore c y ⟨x, m⟩) ((R.pick x).service S (y.each x) (c.cast (R.choices x)) (pure shared) (pure found))
      (HallBy.whole X Unit (blank.shelf.at u) (blank.lines (y.collections x))) (fun m => pickedAdmits y ⟨x, m⟩) h ((Z x).turns (first Z x)).slots (ν x) a b) :
    Sims (pickedScore c y) (pickedInner R y c) (FlashProve.Compiler.Ahead.solo (Mode := fun x => ((hallAt Z x).face Unit S.count).Mode) (Files := fun x => ((hallAt Z x).face Unit S.count).Published) x
      (HallBy.whole X Unit (blank.shelf.at u) (blank.lines (y.collections x))) begin') (pickedAdmits y) h (pickedTurns Z).slots (pickedNow Z ν) ⟨x, shared, found, a, []⟩ ([], b) := by
  obtain ⟨Q, sim, begun⟩ := k
  refine ⟨fun log A B => ∃ a b, A = ⟨x, shared, found, a, log.map (·.1.1)⟩ ∧ B = ((log.map (·.1.1)).map fun y => decide (y = x), b) ∧ Q (turnsOf x log) a b,
    ⟨?_, ?_⟩, a, b, rfl, rfl, begun⟩
  · rintro log _ _ ⟨x', m⟩ l ⟨a, b, rfl, rfl, r⟩ ok
    simp only [pickedInner, FlashProve.Compiler.Ahead.solo, gate, pickedTurns, pickedNow]
    by_cases e : x' = x
    · subst e
      simp only [↓reduceDIte, Option.elim, RandomizedAlgorithm.run_bind, run_bind']
      refine (sim.batch _ a b m l r ok).bind fun u _ v _ ⟨file, packages, next⟩ => Coupled.pure ⟨file, packages, u.2.2, v.2.2, by simp, by simp, ?_⟩
      rwa [turnsOf_append, turnsOf_self]
    · simp only [e, ↓reduceDIte, Option.elim]
      refine Coupled.pure ?_
      dsimp only; rw [idle]
      exact ⟨rfl, fun _ _ _ _ => rfl, a, b, by simp, by simp [e], by rwa [turnsOf_append, turnsOf_other e, show turnsOf x [] = [] from rfl, List.append_nil]⟩
  · rintro before ⟨x', m⟩ z after _ _ ⟨a, b, rfl, rfl, r⟩
    have at₁ := at_length (before.map (·.1.1)) x' (after.map (·.1.1))
    have at₂ := at_length ((before.map (·.1.1)).map fun y => decide (y = x)) (decide (x' = x)) ((after.map (·.1.1)).map fun y => decide (y = x))
    simp only [List.length_map] at at₁ at₂
    simp only [pickedInner, FlashProve.Compiler.Ahead.solo, FlashProve.Compiler.Kits.placed, List.map_append, List.map_cons, at₁, at₂,
      Option.some.injEq, decide_eq_true_eq, pickedNow]
    by_cases e : x' = x
    · subst e
      rw [turnsOf_append, turnsOf_self] at r
      obtain ⟨e, u, v⟩ := sim.bitCheck _ _ _ _ _ _ r
      rw [turnsOf_length] at u v
      simp only [↓reduceIte, ↓reduceDIte, Option.elim]
      rw [List.take_left' (by simp), List.take_left' (by simp), count_gate]
      erw [u, v]
      exact ⟨e, rfl, rfl⟩
    · simp only [e, ↓reduceIte, Option.elim]
      exact ⟨none, rfl, rfl⟩

theorem same_lines (y : R.Secrets) (x x' j) (named : .inr j ∈ Set.range R.named) : blank.lines (y.collections x) j = blank.lines (y.collections x') j :=
  blank.same _ _ _ (y.sameCollection x x' j named)

include holds

theorem same_held : HallsBy.SameHeld X := fun x => ⟨(holds x).tied, fun i j named => by
  let of (z : (Bool × ((KL.Code × ℕ × ℕ × Bytes) × Option (List (Bytes × ℕ) × List KL.Claim × ℕ)) × Bytes) × (List Bytes → List ℕ → Scalar)) :
      Bool × KL.Stamp p128 × List Bytes × (List Bytes → List ℕ → Scalar) :=
    let f := z.1.2.1.1
    (z.1.1, ⟨f.1.n, f.1.len, f.2.1, f.2.2.1, z.1.2.2, KL.clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0), f.1.skip⟩, z.1.2.1.2.elim [] fun i => KL.Index.pieces { labels := i.1 }, z.2)
  have held x : HallBy.held (X x) j = let o := (Z x).owner j
      of (((R.pick x).server o.1).form o.2, (R.pick x).matrix (y.each x).coServices (y.each x).judge (c.cast (R.choices x)) o.1 o.2) := by
    dsimp only [HallBy.held, HallBy.plain]
    erw [(holds x).matrix, (KL.Final.Seat.forms (KL.Final.Chair.seat _) _ _).1, (KL.Final.Seat.forms (KL.Final.Chair.seat _) _ false).2.1]
    rw [(Z x).form_eq]
    cases ((Z x).owner j).2 <;> rfl
  rw [held, held]
  refine congrArg of (y.same c _ _ _ _ _ _ ?_ ?_) <;> simp only [(Z _).owns]
  exact ⟨i, named⟩⟩

omit holds in
theorem values_eq {x h u} {ω : HallBy.Drawn blank.shelf.base ⟨R.n, longest R, R.symbols⟩} {a t b} (k : (Z x).Seats (same := same_leaves Z x) (y.each x) (X x) h (Prod.fst ω) a t b) (held : HallsBy.SameHeld X) :
    R.values ⟨x, fun i => ((a i).1, (a i).2.1), t, fun j => shown (ruledHash h) j (blank.found (y.collections x) u (ruledHash h) ω.2 j)⟩ =
      (halls Z most).pick ((HallsBy.ids X blank.shelf.base (blank.lines (y.collections R.usual)) ω).evaluate (ruledHash h)) := by
  have e : Sum.elim ((R.pick x).value fun i => ((a i).1, (a i).2.1)) (fun j => (blank.found (y.collections x) u (ruledHash h) ω.2 j).1) ∘ R.named =
      (HallsBy.ids X blank.shelf.base (blank.lines (y.collections R.usual)) ω).evaluate (ruledHash h) := by
    rw [HallsBy.ids_eq]
    funext i
    have same := (held x).2 i
    dsimp only [Function.comp] at same ⊢
    have named : R.named i ∈ Set.range R.named := ⟨i, rfl⟩
    revert same named
    obtain j | j := R.named i <;> intro same named
    · exact (k.value j).trans ((KL.Final.Halls.Proof.last ..).trans ((congrArg _ (HallBy.id_eq ..)).trans
        (congrArg (fun z => (KL.Stamp.id z.2.1 z.1 z.2.2.1 z.2.2.2 (ω.1 j)).evaluate (ruledHash h)) (same j rfl))))
    · simp only [Sum.elim_inr, Stocks.found, HallBy.id, FlashProve.Compiler.Joint.stock_id, blank.ids, same_lines blank y x R.usual j named]
  have z (f g : Fin S.count → Commitment) : f = g := funext fun j => (j.cast S.none).elim0
  rw [← e, InstallationRule.values, HallsBy.pick, z (fun j => (blank.found (y.collections x) u (ruledHash h) ω.2 j).1)]

omit holds in
variable (y X) in
/-- The draws, the hall that they pick, and its seats' start. -/
def pickedLaw (h : Hash) : PMF (HallBy.Drawn blank.shelf.base ⟨R.n, longest R, R.symbols⟩ × Σ x, Commitment × (hallAt Z x).seated.Published × (HallBy.seats (X x)).State) :=
  ((FloorBy.draw ⟨R.n, longest R, R.symbols⟩).run h).bind fun ν => ((FlashProve.Compiler.Joint.stockDraws blank.shelf.base).run h).bind fun d =>
    (fun x => ((HallBy.seatsFrom (X x) ν).run h).bind fun a => PMF.pure ((ν, d), ⟨x, a⟩))
      ((halls Z most).pick ((HallsBy.ids X blank.shelf.base (blank.lines (y.collections R.usual)) (ν, d)).evaluate h))

theorem picked_coupled (h) (marked : ∀ x, (Z x).Marked h) : let u := tagsAt S (ruledHash h)
    Coupled (fun a b => let x := b.2.1; let f j := shown (ruledHash h) j (blank.found (y.collections x) u (ruledHash h) b.1.2 j)
      ∃ s t shared, a = (fun _ => false, ⟨x, fun i => ((s i).1, (s i).2.1), t, f⟩, ⟨x, shared, f, (fun i => (s i).2.2, []), []⟩) ∧
        (Z x).Seats (same := same_leaves Z x) (y.each x) (X x) h b.1.1 s t b.2.2 ∧ R.values a.2.1 = x)
    ((pickedInner R y c).start.run h) (pickedLaw y X blank (ruledHash h)) := by
  intro u
  have held := same_held holds
  let F shared (f : Fin S.count → Commitment × Search.Files) x : PMF (Commitment × R.interface.Published × (pickedInner R y c).State) :=
    ((S.prove (y.collections x)).run h).bind fun anew => let f j := if Sum.inr j ∈ Set.range R.named then f j else anew j
      (Seating.seatsLaw (c.cast (R.choices x)) (y.each x) h shared).bind fun a =>
        PMF.pure (fun _ => false, ⟨x, fun i => ((a.1 i).1, (a.1 i).2.1), a.2, f⟩, ⟨x, shared, f, (fun i => (a.1 i).2.2, []), []⟩)
  have page : (pickedInner R y c).start.run h = ((inOrder fun _ => drawShared (longest R)).run h).bind fun shared => ((S.prove (y.collections R.usual)).run h).bind fun f =>
      (Seating.seatsLaw (c.cast (R.choices _)) (y.each R.usual) h shared).bind fun trial =>
        F shared f (R.values ⟨R.usual, fun i => ((trial.1 i).1, (trial.1 i).2.1), trial.2, f⟩) := by
    have run x shared f {β : Type} (G : _ → PMF β) : (((R.pick x).service S (y.each x) (c.cast (R.choices x)) (pure shared) (pure f)).start.run h).bind G =
        (Seating.seatsLaw (c.cast (R.choices x)) (y.each x) h shared).bind fun a => G (fun _ => false, (fun i => ((a.1 i).1, (a.1 i).2.1), a.2, f), fun i => (a.1 i).2.2, []) := by
      rw [Seating.run_seats]
      simp only [RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.bind_bind]
    simp only [pickedInner, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
    exact congrArg (PMF.bind _) (funext fun shared => congrArg (PMF.bind _) (funext fun f => (run ..).trans
      (congrArg (PMF.bind _) (funext fun trial => congrArg (PMF.bind _) (funext fun anew => run ..)))))
  rw [page, pickedLaw]
  refine (Seating.draws h (same_leaves Z R.usual) _ _).bind fun shared _ ν drawn shares => ?_
  erw [← each_mix (ruledHash h) _ fun j => Sum.inr j ∈ Set.range R.named]
  refine (blank.draws _ h).bind ?_
  rintro _ - d - rfl
  have each x := Seating.seats_coupled (holds x) h (marked x) shares drawn
  rw [bind_congr_support fun trial m => congrArg (F _ _) (let ⟨_, _, k⟩ := (each _).left m; values_eq (ω := (ν, d)) blank k held), PMF.bind_const]
  have ids (d' : ∀ j, (blank.shelf.base j).Drawn × Salts) :
      (HallsBy.ids X blank.shelf.base (blank.lines (y.collections R.usual)) (ν, fun j => if Sum.inr j ∈ Set.range R.named then d j else d' j)).evaluate (ruledHash h) =
      (HallsBy.ids X blank.shelf.base (blank.lines (y.collections R.usual)) (ν, d)).evaluate (ruledHash h) := by
    rw [HallsBy.ids_eq, HallsBy.ids_eq]
    funext i
    have named : R.named i ∈ Set.range R.named := ⟨i, rfl⟩
    revert named
    dsimp only
    obtain j | j := R.named i <;> intro named
    · rfl
    · simp only [HallBy.id, if_pos named]
  have values {x a t b} d' k := (values_eq (y := y) (x := x) (h := h) (u := u) (a := a) (t := t) (b := b) blank k held).trans (congrArg _ (ids d'))
  generalize e : (halls Z most).pick _ = x at values
  refine (blank.draws _ h).bind ?_
  rintro _ - d' - rfl
  let f M d j := shown (ruledHash h) j (blank.found M u (ruledHash h) d j)
  have mixed : (fun j => if Sum.inr j ∈ Set.range R.named then f (y.collections R.usual) d j else f (y.collections x) d' j) =
      f (y.collections x) fun j => if Sum.inr j ∈ Set.range R.named then d j else d' j := funext fun j => by
    by_cases named : Sum.inr j ∈ Set.range R.named
    · simp only [f, Stocks.found, if_pos named, same_lines blank y x R.usual j named]
    · simp only [f, Stocks.found, if_neg named]
  dsimp only
  erw [mixed, ids, e]
  exact (each x).bind fun a _ b _ k => Coupled.pure ⟨a.1, a.2, shared, rfl, k, values d' k⟩

theorem whole_sims {h x ν s t b shared f u} (k : (Z x).Seats (same := same_leaves Z x) (y.each x) (X x) h ν s t b) :
    Sims (fun m => pickedScore c y ⟨x, m⟩) ((R.pick x).service S (y.each x) (c.cast (R.choices x)) (pure shared) (pure f))
      (HallBy.whole (X x) Unit (blank.shelf.at u) (blank.lines (y.collections x))) (fun m => pickedAdmits y ⟨x, m⟩) h ((Z x).turns (first Z x)).slots
      (.all (P := fun i => ((R.pick x).server i).iop) ((Z x).nowAt h fun i => b.2.1.1 (place _ i)) fun i m => ⟨0, place _ i, m⟩) (fun i => (s i).2.2, []) (Fin.cons b.2.2 (Fin.cons () finZeroElim), []) :=
  (((Seating.switch (X x)).court (fun j => (KL.Final.noNode j).service j.elim0) Unit (blank.shelf.at u) (blank.lines (y.collections x))).comap Sum.inl_injective).sims
    (P := fun i => ((R.pick x).server i).iop) (Z := batchProverOf _ (y.each x)) (first := pure s)
    (s := (Fin.cons b.2.2 (Fin.cons () finZeroElim), [])) (σ := fun i => b.2.2.1 (place _ i)) (a := fun i => (s i).2.2)
    (score := scoreOf (c.cast (R.choices x)) (y.each x)) (admits := ((R.pick x).limits (y.each x) 0).admits)
    (Seating.seats_sims (holds x) k) ⟨Sum.rec (fun i => b.2.2.1 (place _ i)) (·.elim0), ⟨⟨rfl, k.log⟩, (·.elim0), rfl⟩, rfl⟩

omit holds in
variable (Z y) in
theorem picked_own : (pickedScore c y).FactorsThrough (pickedTurns Z).mode := by
  rintro ⟨x, m⟩ ⟨x', m'⟩ e
  obtain ⟨⟨⟩, e⟩ := Sigma.mk.inj e
  exact (Z x).own_turns (put := first Z x) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2) (y.each x) (eq_of_heq e)

end Proofs.Joint
