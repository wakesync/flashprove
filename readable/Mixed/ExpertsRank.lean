-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The picks and their shares. -/
import Mixed.ExpertsRanking
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Readable.Model Readable.Bfloat Bfloat Readable.Mixed Function
open KL.Bf16.Mix (Experts)
open Nemotron (tok each)
variable [M : Mixed] {i : ℕ} {z : Spec.Dy} [Setting] [Booked] [S : Short] [Manifold] {name : String} {n : Normed.V}
local notation "Z" => M.frame
local notation "E" => several
attribute [local irreducible] Spec.Dy.val Tensor.summed.V
omit M S in
theorem map_newName_off {A B C : Axes} (h : ∀ a ∈ C, a ∉ A) : C.map (newName A B) = C := by
  refine (List.map_congr_left fun a m => ?_).trans (List.map_id _)
  rw [newName, List.lookup_eq_none_iff.2 fun q u => by simpa using fun k : a = q.1 => h a m (k ▸ (List.of_mem_zip u).1)]; rfl
omit M S in
theorem map_newName_self {A B : Axes} (h : A.Nodup) (l : A.length = B.length) : A.map (newName A B) = B := by
  induction A generalizing B <;> rcases B with _ | ⟨b, B⟩ <;> first | rfl | cases l | skip
  rename_i a A ih; obtain ⟨n, h⟩ := List.nodup_cons.1 h
  refine List.cons_eq_cons.2 ⟨by simp [newName], (List.map_congr_left fun c m => ?_).trans (ih h (Nat.succ.inj l))⟩
  simp [newName, List.lookup_cons, beq_false_of_ne (show c ≠ a from fun e => n (e ▸ m))]
theorem Yields.picks {β H C names R post} {j : Grid.V → XV β} (k : ∀ t, Yields (fun x => H x ∧
      Equals x (poolBy :: pickDict) (Grid.field.V t "on") ((Experts.hot E batch i).val x.W)) (j t) C names R post) :
    Yields H (StateT.lift (table.V name [] [slot, span] (pick :: pool.take 1) [Mixed.member] Model.pos [("on", 1)] true 4 256 [Model.pos]) >>= j) C
      (⟨.cell, i, "picks"⟩ :: names) (fun x => x.Bits (Experts.picks E batch i (Experts.pick E), 1) ∧ R x) post := by
  have p : Spells (poolBy :: pickDict) (Experts.picks E batch i (Experts.pick E)).ixs (tokGroups ++ [[pick], pool]) :=
    spells_tok (by amid) (.one (by simp) (.one (.head _) .nil))
  refine .bind (names := [_]) (B := fun _ => True) (K := fun _ => True) (.lift ((Does.table ⟨.cell, i, "picks"⟩ (tokGroups ++ [[pick], pool]) Names.bare).mono ?_))
    (fun _ _ => trivial) fun t _ => k t
  rintro t _ ⟨rfl, f, a⟩
  have : Names (Grid.axes.V t) ["card", "slot", "span", "pick", "keeper", "member", "pos"] := by
    simp only [Grid.axes.V, Grid.place.V, a]; exact Names.wider
  refine ⟨trivial, rfl, .mono (.table (Dict.valid _) p f.good (covers_of ?_) f.width (.nil fun x k => ?_) fun _ => trivial) (fun _ => id) .rfl
    (fun _ _ => and_iff_left trivial) fun _ => id⟩
  · simp only [Grid.axes.V, Grid.place.V, a, pool]
    exact .cons _ (.cons _ (.cons _ (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _, _]))))
  · rw [f.field]; refine (Is.run k.2.2 (by simp [offset, f.width])).equals.congr fun _ _ _ => ?_
    simp [offset, spell, Experts.hot]; rfl
theorem Equals.reseated {x : Both} {a f} (h : Equals x (seatBy :: tokDict) a f) :
    Equals x ((Experts.seat E, routed) :: tokDict) (Tensor.rename.V a places routed) f := by
  have l : places.length = routed.length := by simpa [sizes] using congrArg List.length sizes_routed
  refine h.rename Names.bare Names.bare (fun _ m => size_of_zip sizes_routed m) (List.forall_mem_cons.2
    ⟨by rw [map_newName_self (Names.nodup places) l]; exact .head _, fun q m => ?_⟩)
  rw [map_newName_off fun a k => (Names.disjoint [slot, card, span, Model.pos] places) a (show a ∈ Dict.axes tokDict from List.mem_flatMap.2 ⟨q, m, k⟩)]; exact .tail _ m
set_option maxHeartbeats 400000 in
theorem Yields.rank (point : z.point = 133) (b : ∀ q ∈ manyGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => Pooled i x.W ∧ n.Is i "norm2" "gain2" z x) (Mixed.rank.V name n) (fun _ => True) (rankNames i) (Ranks i z)
      fun y x => Equals x ((Experts.member E, [owner, Mixed.member]) :: pickDict) y.1 ((Experts.hot E batch i).val x.W) ∧
        Equals x pickDict y.2 (((Experts.pickWords E batch i).field "share" * .two (-133)).val x.W) := by
  have sS : Spells (seatBy :: tokDict) (tok batch [Experts.seat E]) (tokGroups ++ [places]) := spells_on
  have sT : Spells (turnDict' ++ tokDict) (tok batch [Experts.lap, Experts.turn]) (tokGroups ++ [Mixed.turns.take 2, Mixed.turns.drop 2]) :=
    spells_tok (by amid) (.one (.head _) (.one (.tail _ (.head _)) .nil))
  have s0 : Spells tokDict (tok batch []) tokGroups := spells_tok (fun _ => id) .nil
  have sP : Spells pickDict (tok batch [Experts.pick E]) (tokGroups ++ [[pick]]) := spells_on
  have sub {x : Both} (h : Pooled i x.W) := And.intro (h.1.mono (longs_have (i := i)).2.2.2.1) (h.1.mono (longs_have (i := i)).2.2.2.2)
  have wr := Yields.words (name := s!"{name}/rank") (fields := [11, 6, 3, 6, 6, 32, 32, 32, 32]) (Experts.rankWords batch i) rfl
    (by simp [Experts.rankWords]; decide) (Dict.valid ((Bf16.word 160, [wordAxis 160]) :: (Bf16.lane, [bitLane]) :: tokDict)) s0
    (covers_of (A := tokens ++ []) (.of_eq rfl)) Names.bare
  have wp := Yields.words (name := s!"{name}/pick") (fields := [6, 7, 1, 1]) (Experts.pickWords E batch i) rfl
    (by simp [Experts.pickWords]; decide) (Dict.valid ((Bf16.word 16, [wordAxis 16]) :: (Bf16.lane, [bitLane]) :: pickDict)) sP
    (covers_of (A := tokens ++ [pick]) (.of_eq rfl)) Names.bare
  have vS {x : Both} {a n k} (h : "value" ∈ (Experts.scores E batch i).roles → Titled x n (tokGroups ++ [places]) k a) :=
    (h (by simp [Bf16.Site.roles, show (Experts.scores E batch i).entry.shape = .logistic from rfl])).equals sS
  have vT {x : Both} {a n k} (h : "value" ∈ (Experts.shares batch i).roles → Titled x n (tokGroups ++ [Mixed.turns.take 2, Mixed.turns.drop 2]) k a) :=
    (h (by simp [Bf16.Site.roles, show (Experts.shares batch i).entry.shape = .store from rfl])).equals sT
  unfold Mixed.rank.V
  simp only [List.flatMapM_cons, List.flatMapM_nil, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, show splitAxis "place" (Readable.volume pool) [4, 32] = places from rfl,
    show axis "earlier" pick.size = earlierPick from rfl, show places.take 2 ++ [axis "seat2" 32] = routed from rfl]
  refine' .mono (.site (Experts.scores E batch i) (A := places) (Dict.valid _) sS fun score ss _ => .site (Experts.ranks E batch i) (A := places) (Dict.valid _) sS
    fun rank sr _ => .site (Experts.shares batch i) (A := Mixed.turns) (Dict.valid _) sT (a := .of_eq (by simp [tokens, position, Short.spanAxes])) fun share sh _ => ?one) ?perm fun x _ => ?iff
  case' one => refine' .bind wr (fun x h => (sub h.1.1.1.1).1) ?two
  case' two => rintro ⟨t, _ | ⟨edge, _ | ⟨total, _ | ⟨factor, _ | ⟨below, _ | ⟨above, _ | ⟨last, _ | ⟨lower, _ | ⟨spare, _ | ⟨higher, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ wt <;> try apply Yields.fail
  refine' .bind wp (fun x h => (sub h.1.1.1.1.1).2) ?three
  case' three => rintro ⟨own, _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩⟩⟩ - <;> try apply Yields.fail
  refine .picks (i := i) fun picks => .closeAfter <| .closeAfter <| .made (makes_mapOf Names.bare (by simp)) fun seated hs => .made (makes_marking Names.bare) fun first hf =>
    .weigh "live" [(Experts.turn, Mixed.turns.drop 2)] b (.one (.head _) .nil) fun live e =>
    .title (n := ⟨.long, i, "live/bit"⟩) (k := 0) (D := [(Experts.turn, Mixed.turns.drop 2)]) (Dict.valid _) (.one (.head _) .nil) (covers_of (by simp))
      (Dict.valid [(Experts.turn, Mixed.turns.drop 2)]).proper (by simp [e]) _ (fun _ h => h.2) (fun x h e o => (h.1.1.1.1.1.1.1.1.2.2 e o).1) <|
    .weigh "scale" [(Experts.turn, Mixed.turns.drop 2)] b (.one (.head _) .nil) fun scale _ =>
    .weigh "sorter" [poolBy, (Frame.d Z, channels)] b (.one (.head _) (.one (.tail _ (.head _)) .nil)) fun sorter _ =>
    .bind (.equals ss (Experts.scoreSum E Z batch i z) (show 0 + (z.point + 0 + 133 + 148 + 133) ≤ 547 by omega) none nofun fun x h => ?_) (fun _ => id) fun _ _ =>
    .weigh "bonus" [(Bf16.piece, [Bfloat.piece]), poolBy] b (.one (.tail _ (.head _)) (.one (.head _) .nil)) fun bonus _ =>
    .bind (.equals sr (Experts.rankSum E batch i) ?_ none nofun fun x h => ?_) (fun _ => id) fun _ _ =>
    .made (makes_counting Names.bare ?_) fun number hn => .made (makes_marking Names.bare) fun before hb =>
    .quiet (.placed Names.bare (by simp)) fun lap ⟨_, hl⟩ =>
    .bind (.equals sh (Experts.shareSum E batch i) (Nat.le_refl 332) none nofun fun x h => ?_) (fun _ => id) fun _ _ =>
    .quiet (.placed (by rw [wt.slots, wt.lanes]; exact Names.bare) fun c m => List.eq_of_mem_replicate m ▸ by simp) fun ones ⟨_, ho⟩ =>
    .quiet (.spelled (v := Experts.seat E) (D := tokDict) (Dict.valid _)) fun a ha => .quiet (.spelled (v := Experts.member E) (D := pickDict) (Dict.valid _)) fun a' ha' =>
    .quiet (.spelled (v := Experts.seat E) (D := tokDict) (Dict.valid _)) fun a'' ha'' =>
    .bind (.exacts (zs := (Experts.ranking E batch i).tail) (D := pickDict) (Dict.valid _) (forall₂_under (fun x h => ?_) rfl)) (fun _ => id) fun _ _ =>
    .pure trivial fun x h => ?_
  · with_reducible casesm* _ ∧ _
    have := seated_is (x := x) hs; have := Normed.V.Is.tensor ‹_›
    refine ⟨‹_›, .congr (.over (z := Experts.seated E * Experts.given Z batch i z * weights i "sorter" (each [Experts.member E] ++ each [Frame.d Z]))
      [poolBy, (Frame.d Z, channels)] ?_) fun η e m => ?_, .none⟩
    · equals_at η e m; valued
    · simp [Experts.scoreSum, times, Finset.mul_sum, Experts.seated]
  · unfold Experts.rankSum; split <;> exact Nat.le_refl 175
  · with_reducible casesm* _ ∧ _
    have := seated_is (x := x) hs; have := vS (a := score.value) ‹_›
    obtain _ | ⟨_, -⟩ := fields_are ‹List.Forall₂ _ _ (edge :: _)› rfl s0
    have := Equals.along ‹Equals _ [(Bf16.piece, [Bfloat.piece]), poolBy] bonus _›
    unfold Experts.rankSum; rw [if_pos (show (several).pool % 128 = 0 from Nat.mod_eq_zero_of_dvd Manifold.pool)]
    refine ⟨‹_›, .congr (.add ‹Equals _ _ (score.value : Tensor.V) _› (.along (v := Experts.member E) (z := Experts.seated E * (.sum Bf16.piece (weights i "bonus"
      (each [Experts.member E, Bf16.piece])) - ((Experts.rankWords batch i).field "edge" * .two (-175) - .two 131))) ?_)) fun η e m => ?_, .none⟩
    · equals_at η e m; valued
    · simp only [Dy.val_sub, Dy.val_add, Dy.val_zero, sub_zero]; rfl
  · have := Manifold.ok.1.2.2.2; rw [volume_pool]; exact this.trans (by norm_num)
  · with_reducible casesm* _ ∧ _
    have d := (show Pooled i x.W from ‹_›).2.1; have f := first_is d hf; have := lap_is (hl x.θ); have := live_is (w := scale) (u := weights i "scale" (each [Experts.turn])) f ‹_›
    obtain _ | ⟨-, _ | ⟨-, _ | ⟨_, -⟩⟩⟩ := fields_are ‹List.Forall₂ _ _ (edge :: _)› rfl s0
    obtain _ | ⟨_, -⟩ := fields_are ‹List.Forall₂ _ _ (y0 :: _)› rfl sP
    unfold Experts.shareSum
    refine ⟨‹_›, .congr (.mul (.along (v := Experts.pick E) (z := Experts.turned E * Experts.scale E i * (Experts.rankWords batch i).field "factor" *
      (Experts.pickWords E batch i).field "score") ?_) .two) fun η e m => by valued, .none⟩
    equals_at η e m; unfold Experts.turned; valued
  · with_reducible casesm* _ ∧ _
    obtain ⟨l, d, -⟩ : Pooled i x.W := ‹_›
    have f := first_is d hf; have := lap_is (hl x.θ); obtain ⟨p, q, -⟩ := longs_have (i := i)
    have k := Spread.sits ‹Spread _ _ _ rank.table› sr.good sS
    have w : rank.table.table.width = rankEntry.width ∧ rank.first = 0 := ⟨sr.same.2.2.1.trans (Nat.zero_add _), sr.same.2.1⟩
    have zero := (sr.form (f := rankEntry.zero) ‹_› (show _ ∈ rankEntry.forms by simp [Entry.forms])).equals
    have low := (k.form (first := rank.first) (f := .plane 0) (by simp [w, Lin.plane]; decide)).equals
    refine ranking_are (fields_are ‹_› rfl s0) (fields_are ‹_› rfl sP) ‹_› (seated_is hs)
      (live_is f (Titled.equals ‹Titled _ _ _ _ live› (.one (.head _) .nil))) ?_
      (vS ‹_›) (vT ‹_›)
      (number_is d hn) (before_is d hb) (ones_is wt l ‹_› (ho _) fun j => ?_) (ha x _ (l.mono (by simpa using q)) (Equals.reseated (zero.congr fun _ _ _ => by valued)))
      (ha' x _ (l.mono (by simpa using p)) ‹_›) (ha'' x _ (l.mono (by simpa using q)) (Equals.reseated ?_))
    · equals_at η e m; unfold Experts.turned; valued
    · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    · refine ((Equals.ofNat.sub low).sub zero).congr fun _ _ _ => ?_; rw [w.2]; valued
  · with_reducible casesm* _ ∧ _
    obtain _ | ⟨-, _ | ⟨_, -⟩⟩ := fields_are ‹List.Forall₂ _ _ (y0 :: _)› rfl sP
    have off : ∀ a ∈ [axis "keeper" M.cards], a ∉ [Mixed.member, pick, slot, card, span, Model.pos] := Names.disjoint _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, not_or] at off
    refine ⟨Equals.rename (A := [axis "keeper" M.cards]) ‹_› Names.bare Names.bare (by simp; rfl) ?_, by equals_at η e m; valued⟩
    have k {a} (h : axis "keeper" M.cards ≠ a) : newName [axis "keeper" M.cards] [owner] a = a := (List.cons.inj (map_newName (A := [a]) (by simpa using h))).1
    simp only [List.forall_mem_cons, pool, List.map, k off.1, k off.2.1, k off.2.2.1, k off.2.2.2.1, k off.2.2.2.2.1, k off.2.2.2.2.2]
    simp [newName]
  case perm => exact .of_eq (by simp [rankNames, rankSites, wordNames, siteNames]; exact ⟨rfl, rfl, rfl⟩)
  case iff =>
    have := summed_iff (l := rankSites i z) (x := x)
    simp only [rankSites, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at this
    have r : (exactly (Experts.ranking E batch i)).Hold x.W ↔ x.Nil (Experts.lives i - weights i "live" (each [Experts.turn])) ∧
      (exactly (Experts.ranking E batch i).tail).Hold x.W := by rw [exactly_iff, exactly_iff]; exact List.forall_mem_cons
    have p : Spec.Both.Hold { plain := { bits := [(Experts.picks E batch i (Experts.pick E), 1)] } } x.W ↔
      x.Bits (Experts.picks E batch i (Experts.pick E), 1) := by simp [x.exact_iff, x.hold_iff]
    simp only [Ranks, Experts.rules, List.take, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, r, p, rankSites, Option.not_mem_none, Experts.lives, Bf16.long, each, List.map] at this ⊢
    tauto
end Readable.Direct.Dy
