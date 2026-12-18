-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinCheck.lean: the programs' yeses, site by site, give the premises for sites that join on the way. -/
import KL.FinalJoinGood
import KL.FinalKeysOnceCheck
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends KL.Hash KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- Frame and first bytes fix a side and its matrices. -/
theorem Sets.Kept.oneSide {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kept : Sets.Kept sets) (kit g) : let T kit := ((sets kit).files 0).schedules; let H kit := Tie.halfAt (T kit) g
    H kit = H 0 → drawnKinds (T kit).kinds (Bridge.movesOf (H 0)) = drawnKinds (T 0).kinds (Bridge.movesOf (H 0)) := by
  intro T H same
  obtain ⟨texts, read, apart⟩ := kept; choose _ _ _ read using read
  let f (i) : Final.Proof.Sourced := let a := read i 0
    ⟨(sets i).setup 0, texts i 0, ((sets i).setup 0).meaning, ⟨a.read.1, Final.Proof.first a, a.kind⟩, Final.Proof.unfed _, (T i).model.frame, (T i).guard.frame, (T i).model.bound, (T i).guard.bound, (T i).describe, (T i).states, (T i).indexFrame, none⟩
  let all := (List.finRange _).flatMap fun i => Tie.digested (texts i 0) (T i) ((sets i).files 0).layout
  have known i := Tie.known (H := all.map fun x => (x, HashCore.Game.fn blake2b x)) (Final.Proof.first (read i 0)) (Final.Proof.tie ((sets i).setup 0)) (read i 0).named
    (fun x u => List.mem_map_of_mem (List.mem_flatMap.2 ⟨i, List.mem_finRange _, u⟩)) (some (g, some false))
  have k := Final.Proof.oneHalf (i := f 0) (j := f kit) (fun x y d u v => ?_) (known 0) (known kit) (by have := congrArg (fun h : Half => h.bound ++ h.frame) same.symm; cases g <;> exact this)
  · have := k.2.symm; cases g <;> exact this
  obtain ⟨_, a, ⟨⟩⟩ := List.mem_map.1 u; obtain ⟨_, b, e⟩ := List.mem_map.1 v; obtain ⟨rfl, z⟩ := Prod.mk.inj e
  simp only [all, List.mem_flatMap, List.mem_finRange, true_and] at a b
  exact apart (a.imp fun _ m => ⟨0, m⟩) (b.imp fun _ m => ⟨0, m⟩) (by rw [← Tie.hex_blake, ← Tie.hex_blake, evaluate_hash', evaluate_hash', z])
namespace Joining
variable (J : Joining)
/-- Some sites, as kits. -/
abbrev among {n : ℕ} (names : Fin (n + 1) → J.Name) (k : Fin (n + 1)) := J.sets (names k)
/-- klv keeps and seals the site's rooms, klr passes each and their roster, and klr beside's test on safeguards passes its line beside its keeper's.
Its second stack has no further rows. No collision is among its texts and those of the first site and of the copy's holder. -/
structure Listed (lines : ∀ i, (J.sets i).Room → Klp.Rooms.Line) (i : J.Name) : Prop where
  lined : ∃ (plans : _ → Option Scrolls) (first : _ → Bool), (∀ room, ((J.sets i).setup room).Lined (plans room) (first room) (lines i room)) ∧ (plans 0).map Klp.Rooms.wide = some ((J.site i).provider.plans 0)
  fit : Klp.Rooms.alike (List.ofFn (lines i)) ∧ Klp.Rooms.fit (List.ofFn (lines i))
  sealed : ∀ room, ∃ build, ((J.sets i).setup room).SealedAllAs build
  common : let other := lines (J.keeper (J.ward i)) 0; common [other, lines i 0] ∧ other.shares (lines i 0) true ∧ (lines i 0).guard.form.2.spare = 0
  kept : Sets.Kept (J.among ![J.first, i]) ∧ Sets.Kept (J.among ![J.keeper (J.ward i), i])
  noCollision : Set.InjOn hexDigest {x | ∃ room, x ∈ ((J.sets i).setup room).onceDigested} ∧ let bytes i := let files := (J.sets i).setup 0; write (second files.schedules files.layout (files.further.map (·.1)))
    L (blake false (bytes (J.keeper (J.ward i)))) = L (blake false (bytes i)) → bytes (J.keeper (J.ward i)) = bytes i
/-- **What the programs say of one site**: that, and klr copy passes its line beside the first site's.
No program says that the two safeguards' frames agree or that spare = 0; read the lines. A keeper is run beside its own line. -/
structure Passes (lines : ∀ i, (J.sets i).Room → Klp.Rooms.Line) (i : J.Name) : Prop extends J.Listed lines i where
  copy : oneCopy [lines J.first 0, lines i 0] 0 0
/-- **The same where endings differ** (meant for short and long bf16, but not checked against their lines; notEmpty doesn't take this form): klr beside passes the two lines, they show the same first bytes, and the site's text fixes no part of the weights. -/
structure PassesBeside (lines : ∀ i, (J.sets i).Room → Klp.Rooms.Line) (i : J.Name) : Prop extends J.Listed lines i where
  beside : beside [(lines J.first 0, 0), (lines i 0, 0)] ∧ (lines i 0).copy.1 = (lines J.first 0).copy.1 ∧ (lines i 0).copy.2.2 = {}
variable {J} {lines : ∀ i, (J.sets i).Room → Klp.Rooms.Line} (yes : ∀ i, J.Listed lines i)
include yes
namespace Proof
theorem line (i) : let T := (J.site i).papers; let X := (J.site i).provider.plans 0; let x := lines i 0; let files := (J.sets i).setup 0
    ((∀ c, x.side c = stack T X c) ∧ x.serves = X.serves T.pair) ∧ (x.opens = Scrolls.opens T.pair ∧ x.copy = copyOf T files.layout (files.further.map (·.1))) ∧ x.second = namedSecond T files.layout (files.further.map (·.1)) := by
  obtain ⟨_, _, a, e⟩ := (yes i).lined; obtain ⟨_, _, _, _, a, b⟩ := a 0
  exact ⟨(room_side _ _ _ _ _ _ _ _ _ a.read b e).imp_right (·.1), ⟨(room_copy a.read (Final.Proof.settled a) b e).2.1, (room_copy a.read (Final.Proof.settled a) b e).1⟩, (room_second _ _ _ _ _ _ _ _ _ a.read (Final.Proof.settled a) b e).1⟩
/-- A site's weights stand as the first site's. -/
def Beside (J : Joining) : Prop := ∀ i, let T := (J.site i).papers; let T' := (J.site J.first).papers
  Sets.OneFrame (J.among ![J.first, i]) ∧ T.model = T'.model ∧ drawnKinds T.kinds (Bridge.movesOf T'.model) = drawnKinds T'.kinds (Bridge.movesOf T'.model)
theorem ofCopy (copy : ∀ i, oneCopy [lines J.first 0, lines i 0] 0 0) : Beside J := fun i => by
  choose plans first lined _ using fun i => (yes i).lined
  have k := Sets.oneCopy_ofLines (yes i).kept.1 (plans := fun k => plans _) (first := fun k => first _) (lines := fun k => lines _) (fun k => lined _) (fun k => (yes _).fit) (copy i)
  exact ⟨k.one.1, k.half 1, k.3 1⟩
theorem ofBeside (k : ∀ i, beside [(lines J.first 0, 0), (lines i 0, 0)] ∧ (lines i 0).copy.1 = (lines J.first 0).copy.1 ∧ (lines i 0).copy.2.2 = {}) : Beside J := fun i => by
  have form : (lines i 0).model.form = (lines J.first 0).model.form := (((of_decide_eq_true (k i).1).2 _ (.head _)).2 false).2.2 _ (.tail _ (.head _)) rfl
  have frame : (J.site i).papers.model.frame = (J.site J.first).papers.model.frame := congrArg (·.1.2.2.2) ((congrArg (·.form) ((line yes i).1.1 false)).symm.trans (form.trans (congrArg (·.form) ((line yes _).1.1 false))))
  have free j b : ((J.sets j).setup 0).Unfixed b := fun _ _ => rfl
  exact ⟨Sets.oneFrame_ofKept (yes i).kept.1 (fun | 0 => rfl | 1 => frame) fun _ => free _,
    (yes i).kept.1.oneHalf 1 ((congrArg (·.1) (line yes i).2.1.2).symm.trans ((k i).2.1.trans (congrArg (·.1) (line yes _).2.1.2))) frame⟩
theorem shaped (i) : let a := (J.sets (J.keeper (J.ward i))).setup 0; let b := (J.sets i).setup 0; a.schedules.guard = b.schedules.guard ∧ a.schedules.index.onWord = b.schedules.index.onWord ∧ a.meaning.Shaped = b.meaning.Shaped := by
  obtain ⟨⟨a, b⟩, -⟩ := of_decide_eq_true (yes i).common.1 (_, 0) (.head _) (_, 1) (.tail _ (.head _)) zero_ne_one (yes i).common.2.1
  simp only [(line yes _).2.2] at a b
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
  have u := Option.ite_none_right_eq_some.1 a; have v := Option.ite_none_right_eq_some.1 (b.symm.trans a)
  exact Final.Proof.shaped_eq (Option.some.inj (u.1.symm.trans ((congrArg Klp.Rooms.read ((yes i).noCollision.2 ((Option.some.inj u.2).trans (Option.some.inj v.2).symm))).trans v.1)))
omit yes in
theorem oneFrame (near : Beside J) {n} (names : Fin (n + 1) → J.Name) (zero : names 0 = J.first) : Sets.OneFrame (J.among names) := by
  have one i := (near i).1
  refine ⟨fun k => (((one (names k)).frame 1).trans ((one (names 0)).frame 1).symm :), fun k e => ?_, fun k o w => ?_⟩
  · have u := (one (names k)).noCollision 1; have z : ∀ j, j = J.first → let text i := let files := (J.sets i).files 0; reading files.schedules files.layout false; hexDigest (text j) = hexDigest (text (names k)) → text j = text (names k) := by rintro _ rfl; exact u
    exact z _ zero e
  obtain ⟨a, e⟩ := (one (names k)).format 1 0 w; obtain ⟨b, e'⟩ := (one (names o)).format 0 1 a; exact ⟨b, e'.trans e⟩
theorem formed (near : Beside J) : J.Formed := fun i => by
  have own : Sets.Kept (J.among ![i]) := let ⟨t, r, a⟩ := (yes i).kept.1; ⟨fun | 0 => t 1, fun | 0 => r 1, a.mono (by rintro _ ⟨⟨_ | _, _⟩, m⟩; exacts [⟨1, m⟩, by omega])⟩
  have reads : (J.site i).papers.index.reads = [] := (congrArg (·.form.2.reads) ((line yes i).1.1 true)).symm.trans
    (of_decide_eq_true (yes i).common.1 (_, 1) (.tail _ (.head _)) (_, 0) (.head _) one_ne_zero (decide_eq_true fun y => (of_decide_eq_true (yes i).common.2.1 y).symm)).2.1
  have guard : (J.site i).papers.guard = (J.site (J.keeper (J.ward i))).papers.guard := (shaped yes i).1.symm
  refine ⟨(own.formedOnce (fun | 0, _ => rfl) ((yes i).noCollision.1.mono (by rintro _ ⟨⟨_ | _, _⟩, m⟩; exacts [m, by omega])) fun | 0 => (yes i).sealed).2.1 0, fun | false => (near i).2 | true => ⟨guard, (yes i).kept.2.oneSide 1 true guard⟩,
    (congrArg (·.form.2.spare) ((line yes i).1.1 true)).symm.trans (yes i).common.2.2, reads, Final.Proof.unfed ((J.sets i).setup 0)⟩
theorem secrets (near : Beside J) : (∀ j (weights : (J.sets j).Weights) (safeguard : ∀ g, (J.sets (J.keeper g)).Safeguard), ∃ x : J.Secrets, x.1.1 j = weights ∧ ∀ g, (x.2 g).1 _ (J.keeps g) = safeguard g) ∧ ∃ x, J.Quiet x := by
  have all j (weights : (J.sets j).Weights) (safeguard : ∀ g, (J.sets (J.keeper g)).Safeguard) : ∃ x : J.Secrets, x.1.1 j = weights ∧ ∀ g, (x.2 g).1 _ (J.keeps g) = safeguard g := by
    choose v e using fun i => (oneFrame near ![J.first, j, i] rfl).format 1 2 weights
    have alike i : (((J.sets i).setup 0).kernel.toPair.bare = ((J.sets (J.keeper (J.ward i))).setup 0).kernel.toPair.bare) ∧ ((J.sets i).setup 0).kernel.Shaped = ((J.sets (J.keeper (J.ward i))).setup 0).kernel.Shaped :=
      let ⟨g, x, s⟩ := shaped yes i; ⟨(congrArg₂ (fun (h : Half) (I : Index) => [h.code.len - h.tail - 1, h.rows - I.spare - 1]) g.symm x.symm :), s.symm⟩
    let s g i (e : J.ward i = g) : (J.sets i).Safeguard := ⟨(safeguard g).1, by subst e; exact ⟨(congrArg (clip · _) (alike i).1).trans (safeguard _).2.1, (congrFun (alike i).2 _).mpr (safeguard _).2.2⟩⟩
    exact ⟨(⟨v, fun i => (e i).trans (e J.first).symm⟩, fun g => ⟨s g, fun _ _ => rfl⟩), Subtype.ext (e j), fun _ => rfl⟩
  refine ⟨all, ?_⟩; let blank g : (J.sets (J.keeper g)).Safeguard := (J.site _).provider.tables.blank
  by_cases c : ∃ j r, (J.site j).provider.first r; swap
  · exact ⟨(all J.first (J.site _).provider.tables.model.blank blank).choose, fun i r k => absurd ⟨i, r, k⟩ c⟩
  obtain ⟨j, r, k⟩ := c; obtain ⟨w, q⟩ := Rooms.Proof.quiet (J.site j).provider.toStaff; obtain ⟨x, rfl, -⟩ := all j w blank
  refine ⟨x, fun i s u => ?_⟩
  obtain ⟨_, v⟩ := Rooms.Proof.quiet (J.site i).provider.toStaff
  rw [show (x.at i).1.1 = (x.1.1 j).1 from (x.1.2 i).trans (x.1.2 j).symm]
  exact Sets.Proof.hushed (oneFrame near ![J.first, j, i] rfl) (i := 1) (j := 2) (q r k) (v s u)
end Proof
open Proof
/-- **Room**, from the numbers in the lines. The size of a tail is the provers' own.
One count for all names, the smallest. No program checks these numbers as such (klr copy on up to 16 sets prints the count; klr beside on repeated lines gives the tails). -/
theorem hasRoom_ofLines {opens serves} (each : ∀ i, let x := lines i 0; let H := (J.site i).provider.planned 0; (x.opens ≤ opens ∧ (J.site i).budget.batches ≤ serves ∧ opens * serves ≤ x.opens * x.serves ∧ max H.size H.guard.size ≤ J.size) ∧ ∀ c, (x.side c).only)
    (tails : ∀ side, let s := (lines (J.owner side) 0).side side.isSome; 0 < J.firsts side ∧ J.firsts side * s.once + J.links side * s.link + 2 ≤ s.form.1.1.reach s.form.1.2.2.1)
    (few : serves ≤ 2 ^ 15 ∧ J.firsts none + J.links none ≤ 2 ^ 16 ∧ J.masters ≤ J.copies ∧ J.copies ≤ 2 ^ 16) : J.HasRoom opens serves := by
  simp only [fun i => (line yes i).1.1, fun i => (line yes i).1.2, fun i => (line yes i).2.1.1] at each tails
  exact ⟨fun i => (each i).1, fun i c => @of_decide_eq_true _ (_) ((each i).2 c), fun side => by have := tails side; cases side <;> exact this, few⟩
/-- **Counts from prints**: a batch reads as many places as the most that a line prints, a copy serves as many batches as the least allow, and half of a master's reach goes to first copies, half to links. -/
theorem hasRoom_ofPrints {opens serves} (most : ∀ i, let x := lines i 0; x.opens ≤ opens ∧ opens * serves ≤ x.opens * x.serves ∧ beside [(lines J.first 0, 0), (x, 0)])
    (own : ∀ i, let H := (J.site i).provider.planned 0; (J.site i).budget.batches ≤ serves ∧ max H.size H.guard.size ≤ J.size)
    (counts : ∀ side, let s := (lines (J.owner side) 0).side side.isSome; let half := (s.form.1.1.reach s.form.1.2.2.1 - 2) / 2; 0 < J.firsts side ∧ J.firsts side ≤ half / s.once ∧ J.links side ≤ half / s.link)
    (few : serves ≤ 2 ^ 15 ∧ J.firsts none + J.links none ≤ 2 ^ 16 ∧ J.masters ≤ J.copies ∧ J.copies ≤ 2 ^ 16) : J.HasRoom opens serves := by
  refine hasRoom_ofLines yes (fun i => ⟨⟨(most i).1, (own i).1, (most i).2.1, (own i).2⟩, fun c => (((of_decide_eq_true (most i).2.2).2 _ (.tail _ (.head _))).2 c).1⟩) (fun side => ⟨(counts side).1, ?_⟩) few
  obtain ⟨p, a, b⟩ := counts side; have u := (Nat.mul_le_mul_right _ a).trans (Nat.div_mul_le_self ..); have v := (Nat.mul_le_mul_right _ b).trans (Nat.div_mul_le_self ..)
  have := (Nat.div_pos_iff.1 (p.trans_le a)).2; have := (Nat.div_pos_iff.1 (p.trans_le a)).1; dsimp only at *; omega
omit yes
/-- **The form.** -/
theorem formed_ofLines (yes : ∀ i, J.Passes lines i) : J.Formed := formed (yes · |>.1) (ofCopy (yes · |>.1) (yes · |>.2))
/-- **Secrets exist**: at any weights of a site and any safeguard of each keeper, and quiet ones. -/
theorem secrets_ofLines (yes : ∀ i, J.Passes lines i) : (∀ j (weights : (J.sets j).Weights) (safeguard : ∀ g, (J.sets (J.keeper g)).Safeguard), ∃ x : J.Secrets, x.1.1 j = weights ∧ ∀ g, (x.2 g).1 _ (J.keeps g) = safeguard g) ∧ ∃ x, J.Quiet x := secrets (yes · |>.1) (ofCopy (yes · |>.1) (yes · |>.2))
/-- The sites with a property. -/
abbrev only (J : Joining) (P : J.Name → Prop) (first : P J.first) (keeper : ∀ g, P (J.keeper g)) : Joining :=
  { J with Name := {i // P i}, site i := J.site i.1, ward i := J.ward i.1, first := ⟨_, first⟩, keeper g := ⟨_, keeper g⟩ }
theorem Listed.only {P first keeper} {i : {i // P i}} (k : J.Listed lines i.1) : (J.only P first keeper).Listed (lines ·.1) i :=
  have two {a b : {i // P i}} (k : Sets.Kept (J.among ![a.1, b.1])) : Sets.Kept ((J.only _ first keeper).among ![a, b]) :=
    let ⟨t, r, u⟩ := k; ⟨fun | 0 => t 0 | 1 => t 1, fun | 0 => r 0 | 1 => r 1, u.mono (by rintro _ ⟨⟨_ | _ | _, _⟩, m⟩; exacts [⟨0, m⟩, ⟨1, m⟩, by omega])⟩
  ⟨k.1, k.2, k.3, k.4, ⟨two k.5.1, two k.5.2⟩, k.6⟩
/-- **Names may be all sites that pass.** -/
theorem passing (first : J.Passes lines J.first) (keeper : ∀ g, J.Passes lines (J.keeper g)) (i) : (J.only (J.Passes lines) first keeper).Passes (lines ·.1) i := ⟨i.2.1.only, i.2.2⟩
/-- **Providers exist** on the checked plans, for rooms with weights. -/
theorem providers_ofLines {Name : Type} {kinds : Name → ℕ → Bool} (sets : ∀ i, Rooms (kinds i)) {plans : ∀ i, (sets i).Room → Option Scrolls} {first : ∀ i, (sets i).Room → Bool} {lines : ∀ i, (sets i).Room → Klp.Rooms.Line}
    (lined : ∀ i room, ((sets i).setup room).Lined (plans i room) (first i room) (lines i room)) (fit : ∀ i, Klp.Rooms.alike (List.ofFn (lines i)) ∧ Klp.Rooms.fit (List.ofFn (lines i)))
    (weights : ∀ i, ((sets i).setup 0).Unfixed 0 ∨ Nonempty (sets i).Weights) : ∃ provider : ∀ i, (sets i).Provider, ∀ i room, (plans i room).map Klp.Rooms.wide = some ((provider i).plans room) := by
  choose staff a _ using fun i => (roomsChecker_givesStaff (sets i) (lined i) (fit i)).1 (weights i) fun _ => []
  exact ⟨fun i => (staff i).asAsked, fun i => (a i).1⟩
/-- **Two sites on two safeguards can join**, if the masters have room for them. -/
theorem fits_two {a b : J.Name} (apart : J.ward a ≠ J.ward b) (weights : 2 ≤ J.firsts none ∧ (J.site a).budget.links + (J.site b).budget.links ≤ J.links none)
    (own : ∀ i ∈ [a, b], 0 < J.firsts (some (J.ward i)) ∧ (J.site i).budget.links ≤ J.links (some (J.ward i))) (all : 2 ≤ J.masters ∧ ([a, b].map fun i => J.firsts (some (J.ward i)) + J.links (some (J.ward i))).sum ≤ J.copies) :
    J.Fits [a] ∧ J.Fits [a, b] := by
  have ne : a ≠ b := fun e => apart (congrArg _ e); simp only [List.forall_mem_cons, List.map, List.sum_cons] at own all
  refine ⟨⟨by simp, fun side => ?_, by simp; omega⟩, by simp [ne], fun side => ?_, by simp [List.dedup_cons_of_notMem, apart]; omega⟩ <;> obtain _ | g := side
  · simp; omega
  · by_cases e : J.ward a = g; · subst e; simp; omega
    simp [e]
  · simp; omega
  by_cases e : J.ward a = g; · subst e; simp [apart.symm]; omega
  by_cases e' : J.ward b = g; · subst e'; simp [apart]; omega
  simp [e, e']
end Joining
end KL.Final
