-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardDuo.lean: the providers' camp hides behind the program of a stand-in camp with the same plans and other tables. After KL/GlueFleet. -/
import KL.YardFleet
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Keys
variable {p : ℕ} [Big p]
namespace Stack
variable {D : Stack p} (L : D.Link) (N : ℕ)
/-- Tables of first proofs and of links, and the weights. -/
abbrev Link.Own : Type := Witness D.A × Witness (D.A.onto L.Q) × D.A.Weights
variable (D) in
abbrev other (W : Witness D.A) {R : Type} (root : R → D.A.Weights) (z : R) : Stack p := { D with Root := R, W, root, blank := z }
abbrev Link.member (y : L.Own) : (D.other y.1 (fun _ : Unit => y.2.2) ()).Link := ⟨L.Q, L.H, y.2.1⟩
variable (own : Bool → L.Own)
/-- The word and tables of the flag; false is blank. -/
def Link.duo : Lode (Slot p N) := let one b := (L.member (own b)).lode N
  { one false with
    Root := Bool, blank := false, committer := fun | false, b => (one b).committer false () | true, b => (one b).committer true ()
    Fit b := (one b).Fit (), word b := (one b).word (), answer b := (one b).answer (), copy b := (one b).copy (), tries link b := (one b).tries link () }
variable {L N own} {moves once trees room long : ℕ} {ε : ℝ≥0∞} (f : ∀ b, (D.other (own b).1 (fun _ : Unit => (own b).2.2) ()).Firm moves once ε ∧ (L.member (own b)).stack.Firm moves once ε)
include f
set_option maxHeartbeats 800000 in
def Link.duoGood (wide : moves + 2 ≤ trees) (few : room ≤ D.H.opens * D.H.serves ∧ room ≤ L.H.opens * L.H.serves) (size : D.H.size ≤ N) (light : L.Light) (le : 2 * moves + 1 ≤ long) :
    (L.duo N own).Good trees (2 ^ 35) room ε ⟨2 * moves + 1, 4 * moves + 2, moves, 1, once, 0⟩ long :=
  let g b := (f b).1.lode (L := L.member (own b)) (N := N) (f b).2 wide few size (fun | false => light false | true => light true) le
  let a b := (f b).1.good wide few.1; let a' b := (f b).2.good wide few.2
  { store := fun
      | false => { stock := { (a false).stock with small x := (a x).stock.small (), even x := (a x).stock.even (), asks x := (a x).stock.asks (), hides x := (a x).stock.hides (), salted x := (a x).stock.salted (), drops x := (a x).stock.drops () }
                   labels := (a false).labels, off := ⟨(a false).off.1, (a false).off.2.1, rfl, fun x => (a x).off.2.2.2 ()⟩, fits x := (a x).fits () }
      | true => { stock := { (a' false).stock with small x := (a' x).stock.small (), even x := (a' x).stock.even (), asks x := (a' x).stock.asks (), hides x := (a' x).stock.hides (), salted x := (a' x).stock.salted (), drops x := (a' x).stock.drops () }
                  labels := (a' false).labels, off := ⟨(a' false).off.1, (a' false).off.2.1, rfl, fun x => (a' x).off.2.2.2 ()⟩, fits x := (a' x).fits () }
    same := fun | false, _, _, _, _ | true, _, _, _, _ => rfl
    kept := (g false).kept
    copied := fun | false | true => ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    fits link x := (g x).fits link (), plain := (g false).plain, anchor := (g false).anchor, labels := (g false).labels
    neat link x := (g x).neat link (), long link x := (g x).long link (), inner := (g false).inner
    opened := fun | false, x => (g x).opened false () | true, x => (g x).opened true ()
    law := (g false).law
    beside := fun | false, x => (g x).beside false () | true, x => (g x).beside true ()
    drops link x := (g x).drops link () }
theorem Link.duoCovers (size : D.H.size ≤ N) {firsts links} (room : firsts * L.points false + links * L.points true + 2 ≤ D.stamp.reach) (x) : (L.duo N own).Covers x firsts links :=
  Firm.covers (D := D.other (own false).1 (fun b => (own b).2.2) false) (L := ⟨L.Q, L.H, (own false).2.1⟩) ⟨(f false).1.1, (f false).1.2, (f false).1.3, (f false).1.4, (f false).1.5, (f false).1.6, fun _ _ => le_top.trans_eq rfl⟩ size room x
omit f in
theorem Firm.at {E : Stack p} (k : E.Firm moves once ε) (x : E.Root) : (E.other E.W (fun _ : Unit => E.root x) ()).Firm moves once ε := ⟨k.1, k.2, k.3, k.4, k.5, k.6, fun _ => k.7 x⟩
end Stack
/-- Batches whose tables go by the secrets' name. -/
def Troupe.deskBy {I X D : Type} (C : Troupe p I) (W : X → Spun.Witnesses C.S) (t : X → List Bytes → C.Mode → C.Secrets → Texts → Leaves (ZMod p)) (v : X → C.Mode → C.Secrets → Texts → ℕ → ℕ) (secret : X → C.Secrets)
    (join : D → C.S.Both C.H) (admits : C.Mode → List ClientRequest → Prop) : Desk X D ℕ ℕ where
  Mode := C.Mode
  Tape _ := C.S.Reel C.H
  Q m := Kits.on (C.bareAt m) (fun _ _ _ _ => .reject) [] (Keys.hollow 0) (Keys.hollow 0)
  rounds m s := (C.bareAt m).rounds s
  tape _ := CodeToy.uniform _
  seat m y u l slot := let e := (C.taking (W y) (t y) (v y)).entry m (secret y) u l slot; ⟨e.prompt, e.output, [], e.masks, [], e.replyMask, [], e.verdictMasks, []⟩
  attempts m y d u l s a b second := ([0, second.toUInt8], ((C.taking (W y) (t y) (v y)).shade m (secret y) (join d) u l s a.1 b.1 second).dress ((C.room m.1).batchLayout second) 0 0 0 true)
  slot _ i := i
  relation y := C.relation (secret y).1
  reports y := (C.taking (W y) (t y) (v y)).reports (secret y)
  masks m outcome slot prompt output := ((C.room m.1).input m.2 slot prompt output).map fun mine => ((C.room m.1).unsealed (C.plan m.1) outcome mine, List.replicate 20 0)
  verdictMasks m outcome slot verdict := (C.room m.1).unsealed (C.plan m.1) outcome ((C.room m.1).reading m.2 slot (verdict.getD 0))
  admits := admits
/-- Desk.Before.Masked, by its parts. -/
def Masks {V R : Type} (of : R → Option V) (l : List (ClientRequest × Bool)) (slots : ℕ) (at' : ℕ → ℕ) (relation : List Token → List Token → Prop) (seat : ℕ → Seat) (masks : ℕ → List Token → List Token → Option (Bytes × Bytes)) (verdicts : ℕ → Option V → Bytes) (reports : List R) : Prop :=
  (∀ u ∈ l.zipIdx, let r := u.1.1; let slot := at' u.2; slot < slots ∧ (∀ other < u.2, at' other ≠ slot) ∧ (relation r.prompt r.output →
      (seat slot).prompt = r.prompt ∧ (seat slot).output = r.output ∧ masks slot r.prompt r.output = some ((seat slot).masks, (seat slot).replyMask))) ∧ ∀ slot < slots, (seat slot).verdictMasks = verdicts slot (reports[slot]?.bind of)
theorem masked_eq {X D V R} {B : Desk X D V R} (of) (v : B.Before) (t o) : let m := v.batch.mode; let l := v.batch.members.map (·.1)
    v.Masked of t o = Masks of v.batch.members (B.Q m).slots (B.slot m) (B.relation v.x m) (B.seat m v.x t (Desk.texts l)) (B.masks m o) (B.verdictMasks m o) (B.reports v.x m l) := rfl
namespace Troupe
variable {I X D : Type} {C : Troupe p I} {W : X → Spun.Witnesses C.S} {t : X → List Bytes → C.Mode → C.Secrets → Texts → Leaves (ZMod p)} {v : X → C.Mode → C.Secrets → Texts → ℕ → ℕ} {secret : X → C.Secrets}
  {join : D → C.S.Both C.H} {admits : C.Mode → List ClientRequest → Prop} {w b n asks : ℕ} {g ε : ℝ≥0∞} (r₀ : C.Steady w b n g ε) (r : ∀ y, (C.taking (W y) (t y) (v y)).Steady w b n g ε) {copies : X → D → Oracles ℕ}
  (lent : ∀ y d s, copies y d = clothe ((C.taking (W y) (t y) (v y)).words (secret y) (join d) s)) (few : ∀ i second, 2 * effort ((C.room i).online second) ≤ asks) (z : X)
theorem deskBy_attempt (y d s a b m l) (k : C.S.Reel C.H) : let T := C.taking (W y) (t y) (v y)
    let f (c : Bool) := (([0, c.toUInt8] : Bytes), (T.shade m (secret y) (join d) k (Desk.texts (List.map (·.1) l)) s (Prod.fst a) (Prod.fst b) c).dress ((C.room m.1).batchLayout c) 0 0 0 true)
    Desk.Before.attempt (B := C.deskBy W t v secret join admits) ⟨y, d, s, a, b, m, l⟩ k = f ∧ Desk.Before.attempt (B := T.desk (fun _ : X => secret y) join id admits T.shade) ⟨y, d, s, a, b, m, l⟩ k = f := ⟨rfl, rfl⟩
include r₀ r lent few z
def deskByGood {Runs : (C.deskBy W t v secret join admits).Before → Prop} (runs : ∀ u, Runs u → let T := C.taking (W u.x) (t u.x) (v u.x); T.Met (secret u.x) u.batch.mode (u.batch.members.map (·.1)) ∧ T.Indexed (secret u.x) (join u.d) u.string u.a.1 u.b.1)
    {opens trees start : ℕ} (wide : C.H.opens ≤ opens) (room : w + n ≤ trees) : (C.deskBy W t v secret join admits).Good some copies Runs opens ε g ⟨2 * w + 1, 4 * w + 2, w, n, start, asks + 1⟩ trees (2 ^ 35) asks :=
  let one y := Steady.deskGood (C := C.taking (W y) (t y) (v y)) (mix := fun _ : X => secret y) (join := join) (pick := id) (admits := admits) (r y) (r y).near (copies := fun _ => copies y) (fun _ => lent y)
    (Runs := fun u => (C.taking (W y) (t y) (v y)).Met (secret y) u.batch.mode (u.batch.members.map (·.1)) ∧ (C.taking (W y) (t y) (v y)).Indexed (secret y) (join u.d) u.string u.a.1 u.b.1) (fun _ => id) wide room (start := start) fun k c => (Nat.le_mul_of_pos_left _ two_pos).trans (few k c)
  have tried y d s a b m l k := deskBy_attempt (C := C) (W := W) (t := t) (v := v) (secret := secret) (join := join) (admits := admits) y d s a b m l k
  { places m s τ name := ((C.fed s).at m.1).openedOf τ (if name = KL.given then KL.given else guardWord)
    online m s τ a b table := ((((C.fed s).at m.1).simulateBoth (C.plan m.1).view C.H.size m.2 τ [a, b] [table KL.given, table guardWord]).map Prod.snd).map fun z : List (Iop.Move ℕ) × System.Outcome p => ([0, 0], Iop.Proof.dressMoves ((C.room m.1).batchLayout false) z.1 0 0 0, z.2)
    few := (one z).few, quiet := (one z).quiet, plain := (one z).plain, quick := le_rfl
    hides u τ run := by
      obtain ⟨y, d, s, a, b, m, l⟩ := u
      have h := (one y).hides ⟨y, d, s, a, b, m, l⟩ τ (runs _ run)
      simp only [Desk.Before.view, Desk.Before.play, (tried y d s a b m l _).1, (tried y d s a b m l _).2] at h ⊢
      refine ⟨h.1, h.2.1, fun k z => ?_⟩
      exact (masked_eq ..).mpr ((masked_eq ..).mp (h.2.2 k z) :)
    drops u run := by
      obtain ⟨y, d, s, a, b, m, l⟩ := u
      have h := (one y).drops ⟨y, d, s, a, b, m, l⟩ (runs _ run); simp only [(tried y d s a b m l _).1, (tried y d s a b m l _).2] at h ⊢; exact h
    small u k := by
      obtain ⟨y, d, s, a, b, m, l⟩ := u
      have h := (one y).small ⟨y, d, s, a, b, m, l⟩ k; rw [(tried y d s a b m l k).2] at h; rw [(tried y d s a b m l k).1]; exact h
    sends m := ⟨_, shapes_fit' (((C.room m.1).lengths.2.2.trans (r₀.one.small.2 m.1).1.2.1).trans (show w ≤ trees by omega)) (Option.isSome_of_eq_some (Pair.ran (r₀.one.each m.1).passes false).1), fun y _ _ _ _ _ _ => ((r y).near.follows ..).sends'⟩
    turn m y := (one y).turn m y }
def deskByFormed : (C.deskBy W t v secret join admits).Formed copies asks :=
  let two y := Steady.formed (C := C.taking (W y) (t y) (v y)) (mix := fun _ : X => secret y) (join := join) (pick := id) (admits := admits) (r y) (copies := fun _ => copies y) (fun _ => lent y) few
  { form m s o a b := (C.lax m s a.1 b.1 (Iop.isSecond o)).dress ((C.room m.1).batchLayout (Iop.isSecond o)) 0 0 0, costs := (two z).costs
    tracks := fun ⟨y, d, s, a, b, m, l⟩ k c => by
      have h := (two y).tracks ⟨y, d, s, a, b, m, l⟩ k c; rw [(deskBy_attempt y d s a b m l k).2] at h; rw [(deskBy_attempt y d s a b m l k).1]; exact h }
end Troupe
namespace Camp
variable (B : Camp p)
/-- Other tables and secrets on the same programs and plans. -/
structure Other where
  W : ∀ i, Spun.Witnesses (B.C i).S
  tables : ∀ i, List Bytes → (B.C i).Mode → (B.C i).Secrets → Texts → Leaves (ZMod p)
  verdict : ∀ i, (B.C i).Mode → (B.C i).Secrets → Texts → ℕ → ℕ
  Root : Type
  Safe : B.Guard → Type
  root : Root → B.model.A.Weights
  safe : ∀ g, Safe g → (B.guard g).A.Weights
  blank : Root × ∀ g, Safe g
  first : Witness B.model.A × Witness (B.model.A.onto B.link.Q)
  ward : ∀ g, Witness (B.guard g).A × Witness ((B.guard g).A.onto (B.relink g).Q)
  mix : ∀ i, Root × Safe (B.ward i) → (B.C i).Secrets
/-- Each index fits its own side. -/
def Apart : Prop := ∀ i x d s, let S := (B.C i).S; (∀ a, B.model.store.Fit x.1 d.1 a → S.model.CpIndex (B.mix i x).1 (S.model.tailOf _ (B.join i d).1 1) a.1) ∧
  ∀ a, (B.guard (B.ward i)).store.Fit x.2 d.2 a → (S.at s).safe.CpIndex ((B.C i).W.load s (B.mix i x)).2 (S.safe.tailOf _ (B.join i d).2 1) a.1
/-- The safeguard's word doesn't read the weights. -/
def Deaf : Prop := ∀ i s w w' y, ((B.C i).W.load s (w, y)).2.1 = ((B.C i).W.load s (w', y)).2.1
variable {B} (O : B.Other)
abbrev taking : Camp p := { B with
  C i := (B.C i).taking (O.W i) (O.tables i) (O.verdict i), model := B.model.other O.first.1 O.root O.blank.1, link := ⟨B.link.Q, B.link.H, O.first.2⟩
  guard g := (B.guard g).other (O.ward g).1 (O.safe g) (O.blank.2 g), relink g := ⟨(B.relink g).Q, (B.relink g).H, (O.ward g).2⟩, mix := O.mix }
variable (x : O.Root × ∀ g, O.Safe g) (admits : B.Admits)
abbrev Other.member (i) (c : Bool) := (B.C i).taking (bif c then O.W i else (B.C i).W) (bif c then O.tables i else (B.C i).tables) (bif c then O.verdict i else (B.C i).verdict)
def Other.secret (i) (c : Bool) : (B.C i).Secrets := bif c then O.mix i (x.1, x.2 _) else B.mix i (B.model.blank, (B.guard _).blank)
def Other.own (c : Bool) : B.link.Own := bif c then (O.first.1, O.first.2, O.root x.1) else (B.model.W, B.link.W, B.model.root B.model.blank)
def Other.wardOwn (g) (c : Bool) : (B.relink g).Own := bif c then ((O.ward g).1, (O.ward g).2, O.safe g (x.2 g)) else ((B.guard g).W, (B.relink g).W, (B.guard g).root (B.guard g).blank)
/-- A flag in both words: true for the providers at x, false for the stand-in's blank. Batches take the tables of the safeguard's flag. -/
def Other.duo : Yard ℕ ℕ (Slot p B.size) :=
  ⟨B.Site, B.Guard, B.link.duo B.size (O.own x), fun g => (B.relink g).duo B.size (O.wardOwn x g), B.ward, fun i => (B.C i).deskBy (fun y : Bool × Bool => bif y.2 then O.W i else (B.C i).W) (bif ·.2 then O.tables i else (B.C i).tables)
    (bif ·.2 then O.verdict i else (B.C i).verdict) (fun y => ((O.secret x i y.1).1, (O.secret x i y.2).2)) (B.join i) (admits i), fun i => (B.C i).S.index.pieces, B.budget, B.firsts, B.links, B.masters, B.copies, some, guardWord, B.trees, 2 ^ 35⟩
theorem Other.service_eq : (O.duo x admits).service (true, fun _ => true) = ((taking O).shade admits).service x := by
  delta Yard.service Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
theorem Other.tells_eq : (O.duo x admits).tells (true, fun _ => true) = ((taking O).shade admits).tells x ∧ (O.duo x admits).takes = ((taking O).shade admits).takes :=
  ⟨funext fun | ⟨.inl ⟨_, some _⟩, _⟩ | ⟨.inl ⟨_, none⟩, _⟩ | ⟨.inr _, _⟩ => rfl, funext fun | .inl ⟨_, some _⟩ | .inl ⟨_, none⟩ | .inr _ => rfl⟩
variable {O x admits} {w b n start asks opens serves spare long : ℕ} {g ε : ℝ≥0∞} (r : ∀ i, (B.C i).Steady w b n g ε ∧ ((taking O).C i).Steady w b n g ε) (firm : B.Firm w start ε ∧ (taking O).Firm w start ε)
  (lends : B.Lends ∧ (taking O).Lends) (apart : B.Apart ∧ (taking O).Apart) (deaf : B.Deaf ∧ (taking O).Deaf)
include r firm lends apart deaf
set_option maxHeartbeats 400000 in
def Other.good (met : ∀ i m, (∀ l, admits i m l → ((taking O).C i).Met (O.secret x i true) m l) ∧ ((taking O).C i).Met ((O.secret x i false).1, (O.secret x i true).2) m [] ∧ (B.C i).Met (O.secret x i false) m [])
    (wide : (∀ i, (B.C i).H.opens ≤ opens) ∧ (opens * serves ≤ B.model.H.opens * B.model.H.serves ∧ opens * serves ≤ B.link.H.opens * B.link.H.serves) ∧ ∀ g, opens * serves ≤ (B.guard g).H.opens * (B.guard g).H.serves ∧ opens * serves ≤ (B.relink g).H.opens * (B.relink g).H.serves)
    (room : w + n + 2 ≤ B.trees) (le : 2 * w + 1 ≤ long) (few : ∀ i k second, 2 * effort (((B.C i).room k).online second) ≤ asks) (pieces : ∀ i, (B.C i).S.index.pieces.length ≤ start) (some : Nonempty B.Site ∧ ∀ i, Nonempty (B.C i).Mode)
    (size : B.model.H.size ≤ B.size ∧ ∀ g, (B.guard g).H.size ≤ B.size) (light : B.link.Light ∧ ∀ g, (B.relink g).Light) (batches : ∀ i, (B.budget i).batches ≤ serves) (firsts : ∀ side, 0 < B.firsts side)
    (reach : B.firsts none * B.link.points false + B.links none * B.link.points true + 2 ≤ B.model.stamp.reach ∧ ∀ g, B.firsts (.some g) * (B.relink g).points false + B.links (.some g) * (B.relink g).points true + 2 ≤ (B.guard g).stamp.reach) :
    (O.duo x admits).Good (true, fun _ => true) ⟨opens, serves, spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, asks + 1⟩ ⟨2 * w + 1, 4 * w + 2, w, 1, start, 0⟩ long asks :=
  let Y := O.duo x admits; let z i (y : Bool × Bool) : (B.C i).Secrets := ((O.secret x i y.1).1, (O.secret x i y.2).2)
  have f c : (B.model.other (O.own x c).1 (fun _ : Unit => (O.own x c).2.2) ()).Firm w start ε ∧ (B.link.member (O.own x c)).stack.Firm w start ε := by
    cases c; exacts [⟨firm.1.1.1.at _, firm.1.1.2.at _⟩, ⟨firm.2.1.1.at x.1, firm.2.1.2.at x.1⟩]
  have f' k c : ((B.guard k).other (O.wardOwn x k c).1 (fun _ : Unit => (O.wardOwn x k c).2.2) ()).Firm w start ε ∧ ((B.relink k).member (O.wardOwn x k c)).stack.Firm w start ε := by
    cases c; exacts [⟨(firm.1.2 k).1.at _, (firm.1.2 k).2.at _⟩, ⟨(firm.2.2 k).1.at (x.2 k), (firm.2.2 k).2.at (x.2 k)⟩]
  have steady i c : (O.member i c).Steady w b n g ε := by cases c; exacts [(r i).1, (r i).2]
  have vec i (y : Bool × Bool) s : ((O.member i y.2).W.load s (z i y)).2.1 = ((O.member i y.2).W.load s (O.secret x i y.2)).2.1 := by obtain ⟨_, _ | _⟩ := y; exacts [deaf.1 i .., deaf.2 i ..]
  have lent i y d s : (Y.keys i).copies 0 y d = clothe ((O.member i y.2).words (z i y) (B.join i d) s) := by
    have own c : (Y.keys i).copies 0 (c, c) d = clothe ((O.member i c).words (O.secret x i c) (B.join i d) s) := by cases c; exacts [lends.1.copies i (_, _) d s, lends.2.copies i (x.1, x.2 _) d s]
    refine (congrArg₂ (fun a b => [a, b]) (List.cons.inj (own y.1)).1 (List.cons.inj (List.cons.inj (own y.2)).2).1).trans ?_
    unfold Troupe.words Guarded.copies; erw [vec i y s]; rfl
  have fit i y d s a a' (u : Y.model.Fit y.1 d.1 a) (v : (Y.guard (B.ward i)).Fit y.2 d.2 a') : (O.member i y.2).Indexed (z i y) (B.join i d) s a.1 a'.1 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨_ | _, _⟩ := y; exacts [(apart.1 i (_, _) d s).1 a u, (apart.2 i (x.1, x.2 _) d s).1 a u]
    have : ((B.C i).S.at s).safe.CpIndex ((O.member i y.2).W.load s (O.secret x i y.2)).2 ((B.C i).S.safe.tailOf _ (B.join i d).2 1) a'.1 := by obtain ⟨_, _ | _⟩ := y; exacts [(apart.1 i (_, _) d s).2 a' v, (apart.2 i (x.1, x.2 _) d s).2 a' v]
    exact this.imp fun _ e => e.trans (by erw [vec i y s]; rfl)
  have runs i (v : (Y.desk i).Before) (run : (Y.keys i).Runs (Y.at' (true, fun _ => true) i) 0 v) : (O.member i v.x.2).Met (z i v.x) v.batch.mode (v.batch.members.map (·.1)) ∧ (O.member i v.x.2).Indexed (z i v.x) (B.join i v.d) v.string v.a.1 v.b.1 := by
    obtain ⟨a, -, u, u'⟩ := run; refine ⟨?_, fit i _ _ _ _ _ u u'⟩
    obtain ⟨e, a⟩ | ⟨e | e, a⟩ := a <;> rw [e]
    exacts [(met i _).1 _ a, a ▸ (met i _).2.1, a ▸ (met i _).2.2]
  { model := Stack.Link.duoGood f (show w + 2 ≤ B.trees by omega) wide.2.1 size.1 light.1 le
    guard k := Stack.Link.duoGood (f' k) (show w + 2 ≤ B.trees by omega) (wide.2.2 k) (size.2 k) (light.2 k) le
    names := ⟨show guardWord ≠ B.model.name by rw [Stack.name, lends.1.sides.1]; decide, fun k => show (B.guard k).name = guardWord by rw [Stack.name, lends.1.sides.2]; rfl⟩
    desk i := Troupe.deskByGood (r i).1 (fun y : Bool × Bool => steady i y.2) (lent i) (few i) (false, false) (runs i) (wide.1 i) (show w + n ≤ B.trees by omega)
    formed i := Troupe.deskByFormed (fun y : Bool × Bool => steady i y.2) (lent i) (few i) (false, false)
    blind i m y d t := by
      have same {d d'} (a : B.model.A.tailOf _ d.1 1 = B.model.A.tailOf _ d'.1 1) (b : (B.guard (B.ward i)).A.tailOf _ d.2 1 = (B.guard (B.ward i)).A.tailOf _ d'.2 1) : (Y.desk i).attempts m y d = (Y.desk i).attempts m y d' :=
        congrArg (fun f : (B.C i).S.Reel (B.C i).H → _ → List Bytes → Bytes → Bytes → Bool → _ => fun t l s (a b : Data) (c : Bool) => (([0, c.toUInt8] : Bytes), (f t l s a.1 b.1 c).dress (((B.C i).room m.1).batchLayout c) 0 0 0 true))
          ((O.member i y.2).shade_tails (((lends.1.tails i d).1.trans a).trans (lends.1.tails i d').1.symm) (((lends.1.tails i d).2.trans b).trans (lends.1.tails i d').2.symm) ..)
      exact ⟨same (Stack.tail_later ..) rfl, same rfl (Stack.tail_later ..)⟩
    pieces, some, serves := batches, room := firsts
    covers := ⟨Stack.Link.duoCovers f size.1 reach.1 _, fun k => Stack.Link.duoCovers (f' k) (size.2 k) (reach.2 k) _⟩ }
end Camp
end KL
