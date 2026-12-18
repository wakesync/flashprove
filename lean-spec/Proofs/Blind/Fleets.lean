-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.JointFleet
import Proofs.Blind.Fleet
import Proofs.Blind.Kernel

/-! What ties ask of a grafted fleet. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted FlashProve.Compiler.Kits FlashProve.Compiler.Joint
open scoped Proofs.Blind.Kernel
variable {p : ℕ} [Big p]

section
variable {R Tail X : Type} [Fintype Tail] [Nonempty Tail] (S : Sites R Tail) {Y : Fin S.n → Type} (s : ∀ e, (S.life e).Side (Y e))

abbrev graftLives : Sites R Tail := { S with life e := (S.life e).graft (s e) }

theorem graftLives_program (first) (more : _ → RandomizedOracleAlgorithm X) : Joint.program (graftLives S s) first more = Joint.program S first more := by
  delta Joint.program copies Kits.program; delta Life.program; delta Star.Node.program Life.draft; delta Star.Node.turn Star.Node.bitCheck
  delta Star.Node.turn.match_1 Star.Node.bitCheck.match_1 Star.Node.bitCheck.match_3 Life.program.match_1; rfl

theorem graftLives_sided {first x} (k : Sided (S := S) first S.blank x) : Sided (S := graftLives S s) first (graftLives S s).blank x := k
end

theorem Troupe.livesSide_sides {I : Type} {C : Troupe p I} (f : C.Filling) (N L K first blank blank' x admits trees) (yes : C.S.passes) (budget : LinkBudget) (link) (no : link = false) :
    let A := (C.refilled f).node L first blank' trees budget; let B := Life.graft _ (C.livesSide f N L K first blank blank' x admits trees budget.batches link)
    ∀ h μ r, (A.sides x (C.written N μ ((C.carried N L K first blank trees budget.batches link).2.2 r))).evaluate h =
      (Joint.sides B.lengths ((B.made (some x) μ r).evaluate h)).evaluate h := by
  subst no
  exact (Troupe.lives_sides (C := C.refilled f) (L := L) (K := K) N first blank' trees yes budget false rfl).2 x

theorem Troupe.livesSide_wide {I : Type} {C : Troupe p I} {f : C.Filling} {N L K first} {blank blank' x : C.Secrets} {admits : C.Mode → List ClientRequest → Prop} {batches} {g ε : ℝ≥0∞}
    (k : (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) g ε ∧ (C.atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) g ε) ∧
      L.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48)
    (k' : (C.refilled f).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) g ε ∧ ((C.refilled f).atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) g ε)
    (idle : ∀ m, C.Met blank m []) (met : ∀ m l, (admits m l → (C.refilled f).Met x m l) ∧ (C.refilled f).Met blank' m [])
    (work : ∀ r c, effort ((C.room r).online c) ≤ 2 ^ 53) (serves : batches ≤ C.H.serves) (size : ∀ c, (C.S.plansOf C.H c).size ≤ N)
    (only : ∀ c, ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) {places shows : ℕ}
    (wide : C.H.opens ≤ places ∧ places * (batches + shows) ≤ C.H.opens * C.H.serves) (link) :
    ∃ r, Nonempty ((Life.graft _ (C.livesSide f N L K first blank blank' x admits (2 ^ 26) batches link)).Good ⟨places, batches + shows, r, ε, g⟩
      ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
  obtain ⟨⟨u, v⟩, q, w⟩ := k
  have met z m l : z = x ∧ admits m l ∨ z = blank' ∧ l = [] → (C.refilled f).Met z m l := by
    rintro (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(met ..).1 a, (met _ []).2]
  cases link
  · have := (Steady.graftGood (C := C) (f := f) (N := N) (first := first) (blank := blank) (blank' := blank') (V := (· = x))
      (admits := admits) (batches := batches) (link := false) (trees := 2 ^ 26) (moves := 2 ^ 26) (asks := 2 ^ 53) (once := 2 ^ 48) u k'.1 idle met
      (by norm_num) (by norm_num) work w.1 serves size only).some.eased wide.1 wide.2 (same% (Nat.le_add_right batches shows))
    exact ⟨C.H.spare, ⟨same% this⟩⟩
  have := (Steady.graftGood (C := C.atLink L K) (f := ⟨f.W.atLink C.S, f.tables, f.verdict⟩) (N := N) (first := first) (blank := blank) (blank' := blank') (V := (· = x))
    (admits := admits) (batches := batches) (link := true) (trees := 2 ^ 26) (moves := 2 ^ 26) (asks := 2 ^ 53) (once := 2 ^ 48) v (same% k'.2) (same% idle) (same% met)
    (by norm_num) (by norm_num) work w.2 serves (fun | false => size false | true => size true)
    fun | false => ((of_decide_eq_true q).2 false).2 | true => ((of_decide_eq_true q).2 true).2).some.eased wide.1 wide.2 (same% (Nat.le_add_right batches shows))
  exact ⟨(C.atLink L K).H.spare, ⟨same% this⟩⟩

namespace Fleet
variable {F : Fleet p} (f : ∀ i, (F.C i).Filling) (blank blank' x : F.Secrets) (admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop) (ready : F.Ready)

def graftedLives : (F.grafted f blank blank' x admits).Lives x fun e => some (x (F.split e).1) :=
  have L₀ := lived blank ready x (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) (fun _ _ _ => True) fun _ _ _ => id
  ⟨F.firsts blank, fun e => (F.carry blank e).2.2, L₀.counts, L₀.only, fun e =>
    have u := Troupe.livesSide_run (f := f _) (L := F.L (F.split e).1) (K := F.K _) F.size (F.first _) (blank _) (blank' _) (x _) (admits _) (2 ^ 26)
      ((ready.steady (F.split e).1).1.imp (·.one.base.1.passes) (·.one.base.1.passes)) (F.budget (F.split e).1) ((F.split e).2.1 != 0)
    ⟨u.1, fun m => ⟨(Troupe.livesSide_admits (C := F.C (F.split e).1) (f := f _) (L := F.L (F.split e).1) (K := F.K _) F.size (F.first _) (blank _) (blank' _) (x _) (admits _) (2 ^ 26)
      (F.budget (F.split e).1).batches ((F.split e).2.1 != 0)).2 m, u.2.1 m⟩, fun h => (u.2.2 h).imp_right fun k μ r => (k _ r).imp (fun v z => v fun y => bne_iff_ne.1 y z) fun v z => v (bne_iff_ne.2 z) _⟩⟩

include ready

theorem grafted_sided : Sided (S := F.grafted f blank blank' x admits) (F.firsts blank) (fun e => some (x (F.split e).1)) x := fun h w m i => by
  let L := lived blank ready x (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) (fun _ _ _ => True) fun _ _ _ => id
  have zero := L.counts i 0 (Nat.zero_le _); obtain ⟨d, m⟩ := mem_begun m
  let S := F.sites blank
  replace d : w.1 ∈ (S.masters.run h).support := d
  suffices k : ∀ e : {e // S.site e = i}, S.number e = 0 → let r := S.write i w.1 (e.2 ▸ F.firsts blank e (w.2 e).1); r ∈ (lawOf (S.node i).honest.sample).support ∧
    ((((F.refilled f).sites blank').node i).sides (x i) r).evaluate h = (Joint.sides (S.life e).lengths (w.2 e).2).evaluate h from k _ zero
  clear zero; rintro ⟨e, rfl⟩ zero
  have yes : (F.C (F.split e).1).S.passes := (ready.steady (F.split e).1).1.1.one.base.1.passes
  have own : F.firsts blank e (w.2 e).1 ∈ ((S.node (S.site e)).honest.sample.run h).support :=
    (congrArg (fun μ : PMF _ => _ ∈ μ.support) ((L.each e).2.2 h).1.1).mpr ((PMF.mem_support_map_iff ..).2 ⟨_, (m e).1, rfl⟩)
  have free {α} [Fintype α] [Nonempty α] a b c := run_quiet h (fun _ _ => false) _ (withSalts_noQuery (program := CodeToy.uniform α) (fun _ => trivial) a b c)
  have quiet : (S.node (S.site e)).honest.sample.run h = lawOf (S.node (S.site e)).honest.sample := free (α := (F.C (F.split e).1).S.Both (F.C _).H) (2 ^ 26) (2 ^ 35) 32
  have drawn := Troupe.written_drawn (N := F.size) (first := F.first _) (blank := blank _) (V := fun _ => True) (trees := 2 ^ 26) h (w.1 ∘ F.base (F.split e).1)
    (F.firsts blank e (w.2 e).1) yes (by norm_num) (fun c => by
      have := Star.mem_each (masters_eq blank ready ▸ d) (F.base (F.split e).1 c)
      simp only [(ready.alike _ c).1, ← (ready.alike _ c).2.1] at this; cases c <;> exact this) own
  refine ⟨(congrArg (fun μ : PMF _ => _ ∈ μ.support) quiet).mp (show S.write _ w.1 (F.firsts blank e (w.2 e).1) ∈ ((S.node (S.site e)).honest.sample.run h).support from drawn), ?_⟩
  exact (Troupe.livesSide_sides (f _) F.size (F.L _) (F.K _) (F.first _) (blank _) (blank' _) (x _) (admits _) (2 ^ 26) yes (F.budget _) ((F.split e).2.1 != 0)
    (bne_eq_false_iff_eq.2 zero) h (w.1 ∘ F.base _) (w.2 e).1).trans (congrArg (fun k => (Joint.sides (S.life e).lengths k).evaluate h) (m e).2.symm)

variable {f blank blank' x admits}

theorem grafted_wide (ready' : (F.refilled f).Ready) (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size) (idle : ∀ i m, (F.C i).Met (blank i) m [])
    (met : ∀ i m l, (admits i m l → ((F.refilled f).C i).Met (x i) m l) ∧ ((F.refilled f).C i).Met (blank' i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves) :
    ∃ spare : _ → ℕ, Nonempty ((F.grafted f blank blank' x admits).Good (fun e => ⟨places (F.split e).1, (F.budget (F.split e).1).batches + shows (F.split e).1, spare e, 1 / 2 ^ 180, 1 / 2 ^ 381⟩)
      ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
  have life e : ∃ r, Nonempty ((Life.graft _ (F.side f blank blank' x admits e)).Good ⟨places (F.split e).1, (F.budget (F.split e).1).batches + shows (F.split e).1, r, 1 / 2 ^ 180, 1 / 2 ^ 381⟩
      ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) :=
    Troupe.livesSide_wide (ready.steady _) (ready'.steady (F.split e).1).1 (idle _) (met _) (work _) (serves _) (size _) (only _) (wide _) _
  choose r life using life
  obtain ⟨_, ⟨g⟩⟩ := Fleet.good (x := blank) (admits := fun _ _ _ => False) ready k' size (fun i m _ => ⟨nofun, idle i m⟩) work serves only wide
  exact ⟨r, ⟨⟨fun e => (life e).some, g.makes, g.two, g.same, g.labels, g.tied⟩⟩⟩

end Fleet
end KL
