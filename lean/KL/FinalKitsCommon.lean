-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKitsCommon.lean: kits that share the master of a safeguard have tied secrets and tables, once `klr beside` says yes. -/
import KL.FinalWholeCheck
import KL.FinalRoomsKeys
import KL.BondKlv
import KL.FinalName
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Hash KL.Klp.Rooms VerifiableInference
open Quick.Run (L)
theorem Proof.shaped_eq {a b : Setup} (e : Klp.Rooms.second a.schedules a.layout (a.further.map (·.1)) = Klp.Rooms.second b.schedules b.layout (b.further.map (·.1))) :
    a.schedules.guard = b.schedules.guard ∧ a.schedules.index.onWord = b.schedules.index.onWord ∧ a.meaning.Shaped = b.meaning.Shaped := by
  have far := And.intro (Proof.distant a) (Proof.distant b)
  obtain ⟨⟨⟨T, _, ⟨Y, U⟩, _, _⟩, x, _⟩, _, _⟩ := a; obtain ⟨⟨⟨T', _, ⟨_, U'⟩, _, _⟩, y, _⟩, _, _⟩ := b
  simp only [Klp.Rooms.second, ground, Klp.Rooms.Ground.mk.injEq, Cards.Rooms.Hull.mk.injEq] at e
  obtain ⟨⟨-, g, rfl, i, -⟩, -, u, q, e⟩ := e
  replace u : U.framed.core = U'.framed.core := Lineup.bytes_inj u
  have near : U.afar = U'.afar ∨ T'.terms.toManner.distant := by
    replace far : (U.afar → T.terms.toManner.distant) ∧ (U'.afar → T'.terms.toManner.distant) := far
    rw [show T.terms.toManner = _ from q] at far; revert far; cases U.afar <;> cases U'.afar <;> simp
  have k : guards T ⟨Y, U⟩ = guards T' ⟨Y, U'⟩ := congrArg (Guards Y · 3) (by unfold guarding pairAt; rw [show T.terms.toManner = _ from q]; exact guarding_framed u)
  refine ⟨g, i, ?_⟩
  obtain _ | ⟨X, _⟩ := x <;> obtain _ | ⟨X', _⟩ := y <;> simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at e; · exact k
  exact (Says.Further.upon_framed { X with fixes := {}, tells := false } (Y := Y) u q near (M := Says.Further.base T ⟨Y, U⟩) (M' := Says.Further.base T' ⟨Y, U'⟩) k).trans
    (congrArg (fun Z : Says.Further => (Z.upon T' ⟨Y, U'⟩ (Says.Further.base T' ⟨Y, U'⟩)).Shaped) e :)
namespace Beside
variable (J : Beside)
/-- A kit on another's master of the safeguard has the same one-time program and format for it, and asks the same of its further rows, which no public data enters. -/
def Common : Prop := ∀ kit, let other := J.keeper (J.guardOf kit); let files kit := (J.sets kit).setup 0
  let asked kit := (((J.site kit).provider.plans 0).fills.getD 0 {}).knows.filter (· ∉ (files kit).schedules.index.here.claims)
  kit = other ∨ ((files kit).schedules.guard = (files other).schedules.guard ∧ (files kit).schedules.index.onWord = (files other).schedules.index.onWord ∧ (files kit).meaning.Shaped = (files other).meaning.Shaped) ∧
    (files kit).schedules.index.reads = [] ∧ asked kit = asked other
variable {J}
/-- Safeguards' masters of their own are common. -/
theorem common_ofOwn (own : J.guardOf.Injective) : J.Common := fun _ => .inl (own (J.keeps _)).symm
/-- **Given the line on safeguards that `klr beside` prints**, Common holds, short of a collision. -/
theorem common_ofLines (frames : ∀ i j, J.guardOf i = J.guardOf j → (J.site i).papers.guard.frame = (J.site j).papers.guard.frame)
    {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Line} (lined : ∀ i, ((J.sets i).setup 0).Lined (plans i) (first i) (lines i) ∧ (plans i).map Klp.Rooms.wide = some ((J.site i).provider.plans 0)) (yes : common (List.ofFn lines))
    (noCollision : let bytes kit := let files := (J.sets kit).setup 0; write (Klp.Rooms.second files.schedules files.layout (files.further.map (·.1))); ∀ i j, L (blake false (bytes i)) = L (blake false (bytes j)) → bytes i = bytes j) : J.Common := fun i => by
  have line i := let ⟨⟨_, _, _, _, a, b⟩, e⟩ := lined i; And.intro (room_side _ _ _ _ _ _ _ _ _ a.read b e).1 (room_second _ _ _ _ _ _ _ _ _ a.read (Final.Proof.settled a) b e)
  refine (eq_or_ne i _).imp_right fun ne => ?_
  have mem i : (lines i, i.1) ∈ (List.ofFn lines).zipIdx := List.mem_zipIdx_iff_getElem?.2 ((List.getElem?_ofFn ..).trans (dif_pos i.2))
  obtain ⟨⟨a, b⟩, c, d⟩ := of_decide_eq_true yes _ (mem i) _ (mem (J.keeper (J.guardOf i))) (Fin.val_ne_of_ne ne) (decide_eq_true fun _ =>
    (congrArg (·.form.1.2.2.2) ((line i).1 true)).trans ((frames _ _ (J.keeps _).symm).trans (congrArg (·.form.1.2.2.2) ((line _).1 true)).symm))
  simp only [(line _).2.1, (line _).2.2, Option.some.injEq] at a b d
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
  have u := Option.ite_none_right_eq_some.1 a; have v := Option.ite_none_right_eq_some.1 (b.symm.trans a)
  exact ⟨Final.Proof.shaped_eq (Option.some.inj (u.1.symm.trans ((congrArg Klp.Rooms.read (noCollision _ _ ((Option.some.inj u.2).trans (Option.some.inj v.2).symm))).trans v.1))), (congrArg (·.form.2.reads) ((line i).1 true)).symm.trans c, d⟩
/-- **Tied secrets and tables exist**, at any weights and any safeguard for each master, for providers that prove where they are asked. -/
theorem Common.tied (common : J.Common) (asked : ∀ kit weights safeguard places requests, (J.site kit).provider.pick weights safeguard places requests = places) (weights : J.Weights) (safeguard : ∀ j, (J.sets (J.keeper j)).Safeguard) :
    ∃ safeguards : J.Safeguards, (∀ kit, (safeguards kit).1 = (safeguard (J.guardOf kit)).1) ∧ ∃ tables : J.Tables, Tied tables (secrets safeguards weights) := by
  let S i := ((J.sets i).setup 0).kernel; let o i := J.keeper (J.guardOf i)
  have alike i : ((S i).toPair.bare = (S (o i)).toPair.bare ∧ (S i).full = (S (o i)).full) ∧ (S i).Shaped = (S (o i)).Shaped := by
    obtain e | ⟨⟨g, x, s⟩, -⟩ := common i; · rw [show o i = i from e.symm]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    have b : (S i).toPair.bare = (S (o i)).toPair.bare := (congrArg₂ (fun (h : Half) (I : Index) => [h.code.len - h.tail - 1, h.rows - I.spare - 1]) g x :)
    refine ⟨⟨b, ?_⟩, s⟩
    funext _ _; unfold Guarded.full; rw [b, show (S i).guard.shape = (S (o i)).guard.shape from congrArg Half.shape g]
  let g i : (J.sets i).Safeguard := ⟨(safeguard (J.guardOf i)).1, (congrArg (clip · _) (alike i).1.1).trans (safeguard _).2.1, (congrFun (alike i).2 _).mpr (safeguard _).2.2⟩
  choose W meets any using fun i => Rooms.Proof.someIndex (J.site i).provider.accepted (.inr ⟨weights.1 i⟩)
  have zero i x : (W i).model.branch x = 0 := Nat.lt_one_iff.1 (((meets i).1 x).1.trans_eq ((List.length_map _).trans (Rooms.Proof.parts ((Rooms.Proof.sizes (J.site i).provider.accepted).2 0).2).1))
  let rows i s := (W (o i)).index s (weights.1 _, g _)
  have oo i : o (o i) = o i := congrArg J.keeper (J.keeps _)
  have full i (r : List ℕ → ZMod HashCore.F128.p128) : (S i).full (g i).1 r = (S (o i)).full (g (o i)).1 r := by
    have e (a b) (h : a = b) : Subtype.val (safeguard a) = Subtype.val (safeguard b) := by cases h; rfl
    exact (congrFun₂ (alike i).1.2 _ r).trans (congrArg (fun y => (S (o i)).full y r) (e (J.guardOf i) (J.guardOf (o i)) (J.keeps _).symm))
  have fills i s : (S i).Fills (((J.site i).provider.plans 0).fills.getD 0 {}) s (g i) (rows i s) := by
    have k := (any (o i)).1 s (weights.1 _, g _); dsimp only at k; rw [zero] at k
    obtain e | ⟨e, none, knows⟩ := common i; · have : rows i s = (W i).index s (weights.1 _, g _) := congrArg (fun j => (W j).index s (weights.1 j, g j)) e.symm
                                               have k := (any i).1 s (weights.1 _, g _); dsimp only at k; rw [zero] at k; exact this ▸ k
    have x := e.2.1
    have here : (S i).index.here = (S (o i)).index.here := (congrArg Index.here x :)
    refine fun σ a _ c m => k σ (a.trans (full i _)) (fun _ r => ?_) c ?_
    · rw [show (S (o i)).index.reads = [] from (congrArg Index.reads x :).symm.trans none] at r; cases r
    by_cases u : c ∈ (S i).index.here.claims; · exact List.mem_append_left _ (here ▸ u)
    exact List.mem_append_right _ (List.mem_of_mem_filter ((congrArg (c ∈ ·) knows).mp (List.mem_filter.2 ⟨(List.mem_append.1 m).resolve_left u, decide_eq_true u⟩)))
  classical
  choose V k using fun i => (any i).2 (fun s y => if y.2 = g i then rows i s else (W i).index s y) fun s y => by
    dsimp only; split; swap; · exact (any i).1 s y
    rw [zero, ‹y.2 = g i›]; exact fills i s
  have load i s : ((V i).load s (secrets g weights i)).2.1 = (S i).full (g i).1 (rows i s) :=
    congrArg ((S i).full (g i).1) ((congrFun₂ (k i).2.1 s (secrets g weights i)).trans (if_pos rfl))
  refine ⟨g, fun _ => rfl, fun i => ⟨(V i, 0), (k i).1, fun w s p l _ => .inl (asked ..)⟩, fun i => ⟨weights.2 i, fun s => (load ..).trans (.trans ?_ (load ..).symm)⟩⟩
  exact (full i _).trans (congrArg _ (congrArg (fun j => (W j).index s (weights.1 j, g j)) (oo i).symm))
end Beside
end KL.Final
