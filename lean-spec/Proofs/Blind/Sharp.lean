-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Links
import Proofs.Framing.Source

/-! The implementation's providers and staffs, simulated from any others with the same plans, at the general error. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind.Sharp
open KL KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Proofs.Prover Proofs.Framing
open VerifiableInference.Sealed (FromTables)
open HashCore.F128 (p128)
attribute [local irreducible] FromTables

/-- Zero knowledge, also after `n` earlier queries. -/
def Both {I : Interface} {A B : Type} (sim : VerifiableInference.Table → ServiceSimulator I A B) (Z : Service I) (leak : Batch I.Mode → PMF (A × B))
    (limits : Limits I.Mode) (e : ℕ → ℝ≥0∞) : Prop :=
  ZeroKnowledgeBy (sim fun _ => none) Z leak limits (e limits.queries) ∧ ∀ n, FromTables n sim Z leak limits (e (limits.queries + n))
theorem Both.mono {I : Interface} {A B : Type} {sim : _ → ServiceSimulator I A B} {Z leak limits e e'} (h : Both sim Z leak limits e) (le : ∀ q, e q ≤ e' q) :
    Both sim Z leak limits e' := ⟨fun run => (h.1 run).imp_left (·.trans (le _)), fun n => (h.2 n).mono (le _)⟩

section
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {Tape : T.Mode → Type} {B A : Honest protocol Secrets Tape Report} {admits admits' : T.Mode → List ClientRequest → Prop}
  {leak leak' : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {bounds : HidingBounds} {sizes : ProverSizes}

theorem both_of_joint (j : Joint B A leak' leak admits bounds fun _ => bounds.abort) (fb : B.Form admits' sizes) (fa : A.Form admits sizes)
    (alike : akin B A = A) (guarded : (protocol B.first).safeguard.isSome) (k q parts x) (valid : A.Valid x) :
    Both (B.simulator ·) (A.service x) (leak x) ⟨admits, k, q, parts⟩ (Compiler.hidingError bounds sizes (protocol B.first).model.copies k) := by
  obtain ⟨C, rfl⟩ : ∃ C, akin B C = A := ⟨A, alike⟩
  obtain ⟨h, e⟩ := j
  have form : (join B (akin B C)).Form admits sizes := join_form fb fa
  exact ⟨Final.compilerHides _ ⟨admits, k, q, parts⟩ h form (.inr guarded) (some x) valid,
    Sealed.core (honest := join B (akin B C)) (limits := ⟨admits, k, q, parts⟩) (x := some x) h e form guarded valid⟩

theorem both_of_linked {L : LinkStrategies protocol Secrets Tape} {P Q} (L') {opens}
    (h : Linked (join B A) (joinLater B L P Q) (fun x => x.elim (leak' B.blank) leak) admits bounds sizes opens)
    (alike : akin B A = A) (later : akinLater L P Q = L') (guarded : (protocol B.first).safeguard.isSome)
    (budget : LinkBudget) (room : budget.links * opens ≤ bounds.spare) (k q parts x) (valid : A.Valid x) :
    Both (fun t => (B.linkingSimulator L t).within budget) ((A.linkingService L' x).within budget) (leakWithLinks (leak x))
      (Limits.withLinks ⟨admits, k, q, parts⟩) (hidingErrorWithLinks bounds sizes (protocol B.first).model.copies budget k) := by
  refine ⟨h.cross alike later guarded budget room k q parts x valid, fun n => ?_⟩
  obtain ⟨h, e, form, l⟩ := h
  obtain ⟨⟨l⟩, forms⟩ := l budget.links
  have z := Sealed.coreLinked (honest := join B A) (later := joinLater B L P Q) (budget := budget) (x := some x) (limits := ⟨admits, k, q, parts⟩)
    h e form guarded valid n l forms room
  rw [join_linkingService, alike, later] at z
  exact z
end

section
open KL.Spun
variable {S : Spun p128} {H : PairPlans} {W₀ W : S.Witnesses} {L : PairLinks} (first : S.Mode) {trees : ℕ}

omit first in
theorem spun_named (x) : (S.named x).tells (W.named x) = S.tells W ∧ (S.named x).scoreFrom = S.scoreFrom ∧ (S.named x).leakError H = S.leakError H ∧ (S.named x).linkError H = S.linkError H := ⟨rfl, rfl, rfl, rfl⟩

theorem spun_plain {round all certs tails} (c : S.Vouched round all) (h : S.Planned H W certs tails) (m₀ : S.Meets H W₀) (big : S.forest ≤ trees) (k q parts x) :
    Both ((S.dressed H W₀ first trees).simulator ·) ((S.dressed H W first trees).service x) (S.tells W x) ⟨W.admits, k, q, parts⟩ (S.leakError H (up tails.count) k) := by
  have rare W m := S.seldom H W S.bareKinds id id first c.passes h.plans (Spun.settled c) m h.hopes h.overflow
  have form W m := (laidHides first trees c.passes h.plans m (rare W m) (sizes := S.toPair.sizes) h.sizes.1 ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ big).2
  exact both_of_joint (spun_joint c.passes h.plans m₀ h.meets (rare _ m₀) (rare _ h.meets) h.sizes.1 big) (form _ m₀) (form _ h.meets) rfl rfl k q parts x trivial

theorem spun_links {ε} (t : Tested S H L trees ε) (m₀ : S.Meets H W₀) (m : S.Meets H W) (budget : LinkBudget) (room : budget.links * L.opens ≤ H.spare) (k q parts x) :
    Both (fun T => ((S.dressed H W₀ first trees).linkingSimulator (S.later H W₀ L first trees) T).within budget)
      (((S.dressed H W first trees).linkingService (S.later H W L first trees) x).within budget) (leakWithLinks (S.tells W x))
      (Limits.withLinks ⟨W.admits, k, q, parts⟩) (S.linkError H ε budget k) := by
  rw [later_eq, later_eq]
  exact both_of_linked (S.later' H W L first trees) (t.linked first m₀ m (below_left _ S.atLink.toPair.sizes) (below_right S.toPair.sizes _))
    rfl rfl rfl budget room k q parts x trivial
end

section
open KL.Spun
variable {S : Spun p128} {H : PairPlans} {W₀ W : S.Witnesses} {L : PairLinks} {round all certs tails} (c : S.Vouched round all) (h : S.Planned H W certs tails)
  (h₀ : S.Planned H W₀ certs tails) (F : S.Formed) (free : H.unkeyed) (big : S.forest ≤ 2 ^ 26) (n : ℕ) (first : S.Mode × Tag)
include c h h₀ F free big

theorem tagged_plain (k q parts x) : Both (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) ((Spun.dressed (S.tagged n) H (W₀.tagged n) first (2 ^ 26)).simulator ·)
    ((Spun.dressed (S.tagged n) H (W.tagged n) first (2 ^ 26)).service x) (fun b => S.tells W x ⟨b.mode.1, b.members⟩) ⟨(W.admits ·.1), k, q, parts⟩ (S.leakError H (up tails.count) k) :=
  spun_plain (S := S.tagged n) first (vouched_tagged c F.free F.none) (h.tagged F.free free) (h₀.tagged F.free free).meets big k q parts x

theorem tagged_links {tails' ε} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (r : up tails.count ≤ ε) (r' : up tails'.count ≤ ε)
    (big' : S.atLink.forest ≤ 2 ^ 26) (budget : LinkBudget) (room : budget.links * L.opens ≤ H.spare) (k q parts x) :
    Both (I := turnsAt (S.Mode × Tag))
      (fun T => ((Spun.dressed (S.tagged n) H (W₀.tagged n) first (2 ^ 26)).linkingSimulator (Spun.later (S.tagged n) H (W₀.tagged n) L first (2 ^ 26)) T).within budget)
      (((Spun.dressed (S.tagged n) H (W.tagged n) first (2 ^ 26)).linkingService (Spun.later (S.tagged n) H (W.tagged n) L first (2 ^ 26)) x).within budget)
      (leakWithLinks fun b => S.tells W x ⟨b.mode.1, b.members⟩) (Limits.withLinks ⟨(W.admits ·.1), k, q, parts⟩) (S.linkError H ε budget k) :=
  have v := vouched_tagged (front := n) c F.free F.none; have p := h.tagged (front := n) F.free free
  spun_links (S := S.tagged n) first ⟨v.passes, Spun.settled v, p.sizes.1, p.plans, links, ⟨_, _, _, p.hopes, hopes, p.overflow, r, r'⟩, big, big'⟩
    (h₀.tagged F.free free).meets p.meets budget room k q parts x
end

section
variable {setup : Setup} (formed : setup.Formed) (other provider : Provider setup) (same : provider.plans = other.plans) (places : provider.somePlaces = other.somePlaces)
include formed same places

theorem provider_plain {k : ℕ} (few : k ≤ provider.plans.serves setup.schedules.pair) (q parts) (x : setup.kernel.Secrets) :
    let Hides sim Z := Both (I := proofsOnly (setup.Places × Tag) (List ProofFiles) ℕ) sim Z (fun b => setup.kernel.tells provider.tables x ⟨b.mode.1, b.members⟩)
      ⟨(provider.tables.admits ·.1), k, q, parts⟩ (linkBound 0 k · (tier setup.schedules.pair))
    Hides ((wideProvers other).simulator ·) ((wideProvers provider).service x) ∧
      ∀ y, Hides ((namedProvers other y).simulator ·) ((namedProvers provider y).service x) := by
  have all₀ := (Final.Proof.plannedAll other).1
  obtain ⟨X, _, W₀, m₀, _, _, _, first, _⟩ := other
  obtain rfl : provider.plans = X := same
  obtain rfl : provider.somePlaces = first := places
  obtain ⟨-, small, guess, u, v, start, batch⟩ := honest_plain (S := setup.kernel) (Final.Proof.planned provider) rfl rfl rfl
  have all := (Final.Proof.plannedAll provider).1
  have big : setup.kernel.forest ≤ 2 ^ 26 := (Nat.add_le_add_right (Nat.add_le_add u v) 2).trans (by norm_num)
  have le q : setup.kernel.leakError provider.planned (up provider.plans.tails.count) k q ≤ linkBound 0 k q (tier setup.schedules.pair) :=
    leak_linked (System.overload_zero (H := provider.planned.toPlans) k few) v start small guess u batch q
  refine ⟨(tagged_plain (Final.Proof.checked setup.accepted).1 all all₀ formed (Keyed.Proof.plansFree provider) big _ _ k q parts x).mono le, fun y => ?_⟩
  have z := tagged_plain (S := setup.kernel.named (setup.names y)) (vouched_named _) (all.named _) (all₀.named _) (Spun.formedNamed _ formed) (Keyed.Proof.plansFree provider) big
    y.batch.length (provider.somePlaces, someTag) k q parts x
  obtain ⟨a, -, b, -⟩ := spun_named (S := setup.kernel) (H := provider.planned) (W := provider.tables) (setup.names y)
  rw [a, b] at z
  exact z.mono le

theorem provider_links {budget : LinkBudget} (linked : honestLinks setup.schedules provider.plans)
    (room : budget.links * Scrolls.reads setup.schedules.pair ≤ provider.plans.spare setup.schedules.pair)
    (few : budget.batches ≤ provider.plans.serves setup.schedules.pair) (k q parts) (x : setup.kernel.Secrets) :
    let Hides sim Z := Both (I := turnsAt (setup.Places × Tag)) sim Z (leakWithLinks fun b => setup.kernel.tells provider.tables x ⟨b.mode.1, b.members⟩)
      (Limits.withLinks ⟨(provider.tables.admits ·.1), k, q, parts⟩) (linkBound budget.links k · (tier setup.schedules.pair))
    Hides (fun T => ((wideProvers other).linkingSimulator (wideRenewals other) T).within budget)
        (((wideProvers provider).linkingService (wideRenewals provider) x).within budget) ∧
      ∀ y, Hides (fun T => ((namedProvers other y).linkingSimulator (namedRenewals other y) T).within budget)
        (((namedProvers provider y).linkingService (namedRenewals provider y) x).within budget) := by
  have all₀ := (Final.Proof.plannedAll other).1
  obtain ⟨X, _, W₀, m₀, _, _, _, first, _⟩ := other
  obtain rfl : provider.plans = X := same
  obtain rfl : provider.somePlaces = first := places
  have h := Final.Proof.planned provider
  have all := (Final.Proof.plannedAll provider).1
  obtain ⟨-, -, -, u, v, -⟩ := honest_plain (S := setup.kernel) h rfl rfl rfl
  obtain ⟨⟨-, links, hopes, -, r, r'⟩, -⟩ := links_plain (S := setup.kernel) h linked rfl rfl rfl few 0 0
  have u' : setup.schedules.pair.atLink.widest ≤ 2 ^ 24 := by
    have more := linked; simp only [honestLinks, Bool.and_eq_true, decide_eq_true_eq] at more
    exact more.2.2.2.1
  have big : setup.kernel.forest ≤ 2 ^ 26 := (Nat.add_le_add_right (Nat.add_le_add u v) 2).trans (by norm_num)
  have big' : setup.kernel.atLink.forest ≤ 2 ^ 26 := (Nat.add_le_add_right (Nat.add_le_add u' v) 2).trans (by norm_num)
  have le q := (links_plain (S := setup.kernel) h linked rfl rfl rfl few k q).2
  refine ⟨(tagged_links (Final.Proof.checked setup.accepted).1 all all₀ formed (Keyed.Proof.plansFree provider) big _ _ links hopes r r' big' budget room k q parts x).mono le, fun y => ?_⟩
  have z := tagged_links (S := setup.kernel.named (setup.names y)) (vouched_named _) (all.named _) (all₀.named _) (Spun.formedNamed _ formed) (Keyed.Proof.plansFree provider) big
    y.batch.length (provider.somePlaces, someTag) (PairLinks.passes_named _ _ links) (Spun.hopes_named hopes _) r r' big' budget room k q parts x
  obtain ⟨a, -, -, b⟩ := spun_named (S := setup.kernel) (H := provider.planned) (W := provider.tables) (setup.names y)
  rw [a, b] at z
  exact z.mono le
end

section
variable {I : Type} {most : ℕ} (C₀ : Troupe p128 I)

theorem troupe_plain (W tables verdict) (first : C₀.Mode) (blank₀ blank x : C₀.Secrets) {admits : C₀.Mode → List ClientRequest → Prop} :
    let C : Troupe p128 I := { C₀ with W, tables, verdict }
    C₀.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) → C.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) →
    (∀ m, C₀.Met blank₀ m []) → (∀ m, C.Met blank m []) → (∀ m l, admits m l → C.Met x m l) → C₀.S.toPair.sizes.start ≤ 2 ^ 48 → ∀ k ≤ C₀.H.serves, ∀ q parts,
    Both (I := proofsOnly C₀.Mode (List ProofFiles) ℕ) ((C₀.dressed first blank₀ (fun _ => True) (2 ^ 26)).simulator ·) ((C.dressed first blank (fun _ => True) (2 ^ 26)).service x) (C.tells x)
      ⟨admits, k, q, parts⟩ (linkBound 0 k · most) := by
  intro C r₀ r idle₀ idle fits start k few q parts
  have met₀ : ∀ y m l, False ∧ admits m l ∨ y = blank₀ ∧ l = [] → C₀.Met y m l := by rintro y m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact idle₀ m
  have met : ∀ y m l, y = x ∧ admits m l ∨ y = blank ∧ l = [] → C.Met y m l := by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [fits m l a, idle m]
  have z := (both_of_joint (troupe_joint (trees := 2 ^ 26) C₀ W tables verdict first blank₀ blank (fun _ => False) (· = x) r₀ r met₀ met (by norm_num))
    (r₀.laidHides first blank₀ (2 ^ 26) met₀ (by norm_num) start).2 (r.laidHides (C := C) first blank (2 ^ 26) met (by norm_num) start).2 rfl rfl k q parts x rfl).mono
    (leak_linked (System.overload_zero (H := C₀.H.toPlans) k few) le_rfl le_rfl le_rfl le_rfl le_rfl (le_refl most))
  exact z

theorem troupe_links {L K} (W tables verdict) (first : C₀.Mode) (blank₀ blank x : C₀.Secrets) {admits : C₀.Mode → List ClientRequest → Prop} :
    let C : Troupe p128 I := { C₀ with W, tables, verdict }
    let Steady (C : Troupe p128 I) := C.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)
    Steady C₀ → Steady (C₀.atLink L K) → Steady C → Steady (C.atLink L K) →
    (∀ m, C₀.Met blank₀ m []) → (∀ m, C.Met blank m []) → (∀ m l, admits m l → C.Met x m l) → L.passes C₀.S.toPair C₀.H →
    C₀.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C₀.S).toPair.sizes.start ≤ 2 ^ 48 →
    ∀ budget : LinkBudget, budget.links * L.opens ≤ C₀.H.spare → budget.batches ≤ C₀.H.serves → ∀ k q parts,
    Both (I := (proofsOnly C₀.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles))
      (fun T => ((C₀.dressed first blank₀ (fun _ => True) (2 ^ 26)).linkingSimulator (C₀.later L first blank₀ (fun _ => True) (2 ^ 26)) T).within budget)
      (((C.dressed first blank (fun _ => True) (2 ^ 26)).linkingService (C.later L first blank (fun _ => True) (2 ^ 26)) x).within budget) (leakWithLinks (C.tells x))
      (Limits.withLinks ⟨admits, k, q, parts⟩) (linkBound budget.links k · most) := by
  intro C _ r₀ r₀' r r' idle₀ idle fits links start budget room few k q parts
  have met : ∀ y m l, y = x ∧ admits m l ∨ y = blank ∧ l = [] → C.Met y m l := by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [fits m l a, idle m]
  have z := (both_of_linked (C.later' L first blank (· = x) (2 ^ 26))
    (troupe_linked (trees := 2 ^ 26) C₀ W tables verdict first blank₀ blank (fun _ => True) (· = x) r₀ r₀' r r' links idle₀ met (by norm_num) start)
    rfl rfl rfl budget room k q parts x rfl).mono (Cards.Rooms.link_closed most few k)
  rw [Troupe.later_eq, Troupe.later_eq]
  exact z

theorem troupe_plain_named (W tables verdict) (first : C₀.Mode) (blank₀ blank x : C₀.Secrets) {admits : C₀.Mode → List ClientRequest → Prop} (y : Names C₀.Mode) :
    let C : Troupe p128 I := { C₀ with W, tables, verdict }
    C₀.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) → C.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) →
    (∀ m, C₀.Met blank₀ m []) → (∀ m, C.Met blank m []) → (∀ m l, admits m l → C.Met x m l) → C₀.S.toPair.sizes.start ≤ 2 ^ 48 → ∀ k ≤ C₀.H.serves, ∀ q parts,
    Both (I := proofsOnly C₀.Mode (List ProofFiles) ℕ) (((C₀.named y).dressed first blank₀ (fun _ => True) (2 ^ 26)).simulator ·) (((C.named y).dressed first blank (fun _ => True) (2 ^ 26)).service x) (C.tells x)
      ⟨admits, k, q, parts⟩ (linkBound 0 k · most) := by
  intro C r₀ r idle₀ idle fits start k few q parts
  have r := r.named (C := C) y
  rw [← (Troupe.same_named (C := C) y).2]
  have z := troupe_plain (C₀.named y) (C.named y).W (C.named y).tables (C.named y).verdict first blank₀ blank x (admits := admits) (r₀.named y) r
    (fun m => (congrFun₃ (Troupe.same_named (C := C₀) y).1 ..).mpr (idle₀ m)) (fun m => (congrFun₃ (Troupe.same_named (C := C) y).1 ..).mpr (idle m))
    (fun m l a => (congrFun₃ (Troupe.same_named (C := C) y).1 ..).mpr (fits m l a)) start k few q parts
  exact z

theorem troupe_links_named {L K} (W tables verdict) (first : C₀.Mode) (blank₀ blank x : C₀.Secrets) {admits : C₀.Mode → List ClientRequest → Prop} (y : Names C₀.Mode) :
    let C : Troupe p128 I := { C₀ with W, tables, verdict }
    let Steady (C : Troupe p128 I) := C.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)
    Steady C₀ → Steady (C₀.atLink L K) → Steady C → Steady (C.atLink L K) →
    (∀ m, C₀.Met blank₀ m []) → (∀ m, C.Met blank m []) → (∀ m l, admits m l → C.Met x m l) → L.passes C₀.S.toPair C₀.H →
    C₀.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C₀.S).toPair.sizes.start ≤ 2 ^ 48 →
    ∀ budget : LinkBudget, budget.links * L.opens ≤ C₀.H.spare → budget.batches ≤ C₀.H.serves → ∀ k q parts,
    Both (I := (proofsOnly C₀.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles))
      (fun T => (((C₀.named y).dressed first blank₀ (fun _ => True) (2 ^ 26)).linkingSimulator ((C₀.named y).later L first blank₀ (fun _ => True) (2 ^ 26)) T).within budget)
      ((((C.named y).dressed first blank (fun _ => True) (2 ^ 26)).linkingService ((C.named y).later L first blank (fun _ => True) (2 ^ 26)) x).within budget) (leakWithLinks (C.tells x))
      (Limits.withLinks ⟨admits, k, q, parts⟩) (linkBound budget.links k · most) := by
  intro C _ r₀ r₀' r r' idle₀ idle fits links start budget room few k q parts
  have r := Troupe.Steady.named (C := C) y r; have r' := Troupe.Steady.namedLink (C := C) y r'
  rw [← (Troupe.same_named (C := C) y).2]
  have z := troupe_links (L := L) (K := K) (C₀.named y) (C.named y).W (C.named y).tables (C.named y).verdict first blank₀ blank x (admits := admits)
    (Troupe.Steady.named (C := C₀) y r₀) (Troupe.Steady.namedLink (C := C₀) y r₀') r r'
    (fun m => (congrFun₃ (Troupe.same_named (C := C₀) y).1 ..).mpr (idle₀ m)) (fun m => (congrFun₃ (Troupe.same_named (C := C) y).1 ..).mpr (idle m))
    (fun m l a => (congrFun₃ (Troupe.same_named (C := C) y).1 ..).mpr (fits m l a)) (PairLinks.passes_named _ _ links) start budget room few k q parts
  exact z
end

variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.Formed) (other staff : rooms.Staff) (same : staff.plans = other.plans) (places : staff.somePlaces = other.somePlaces)
  {most : ℕ} (le : most = 2 ^ 51 ∨ ∀ i, (rooms.files i).schedules.pair.sizes.batch ≤ most)
include formed same places le

theorem staff_plain {k : ℕ} (few : k ≤ staff.serves) (q parts) (x : staff.troupe.Secrets) :
    let Hides sim Z := Both (I := proofsOnly staff.tagged.Mode (List ProofFiles) ℕ) sim Z (staff.tagged.best.tells x) ⟨staff.tagged.Fits x, k, q, parts⟩ (linkBound 0 k · most)
    Hides ((staffProvers other).simulator ·) ((staffProvers staff).service x) ∧
      ∀ y : Names staff.tagged.Mode, Hides ((Cards.Rooms.sideUnder other.tagged other.someTagged other.blank y).simulator ·)
        ((Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank y).service x) := by
  obtain ⟨-, -, start, -⟩ := Rooms.Proof.steady staff
  have r₀ := (tagged_steady other formed le).1; have r := (tagged_steady staff formed le).1
  have idle₀ := fun m => (Keyed.Proof.idle formed other m).met
  have idle := fun m => (Keyed.Proof.idle formed staff m).met
  obtain ⟨X, f, ok, W₀, m₀, fill₀, ends₀, first⟩ := other
  obtain rfl : staff.plans = X := same
  obtain rfl : staff.somePlaces = first := places
  let other : rooms.Staff := ⟨staff.plans, f, ok, W₀, m₀, fill₀, ends₀, staff.somePlaces⟩
  refine ⟨?_, fun y => ?_⟩
  · have z := troupe_plain other.tagged.best staff.tagged.best.W staff.tagged.best.tables staff.tagged.best.verdict staff.someTagged other.blank staff.blank x
      (admits := staff.tagged.Fits x) r₀ r idle₀ idle (fun _ _ a => a.met) start k few q parts
    exact z
  · have z := troupe_plain_named other.tagged.best staff.tagged.best.W staff.tagged.best.tables staff.tagged.best.verdict staff.someTagged other.blank staff.blank x
      (admits := staff.tagged.Fits x) y r₀ r idle₀ idle (fun _ _ a => a.met) start k few q parts
    exact z

theorem staff_links {budget : LinkBudget}
    (room : budget.links * Scrolls.reads (rooms.files 0).schedules.pair ≤ (staff.plans 0).spare (rooms.files 0).schedules.pair)
    (few : budget.batches ≤ staff.serves) (k q parts) (x : staff.troupe.Secrets) :
    let Hides sim Z := Both (I := (proofsOnly staff.tagged.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles)) sim Z (leakWithLinks (staff.tagged.best.tells x))
      (Limits.withLinks ⟨staff.tagged.Fits x, k, q, parts⟩) (linkBound budget.links k · most)
    Hides (fun T => ((staffProvers other).linkingSimulator (Cards.Rooms.renewals other.tagged other.links other.someTagged other.blank) T).within budget)
        (Cards.Rooms.unruled staff.tagged staff.links staff.someTagged staff.blank budget x) ∧
      ∀ y : Names staff.tagged.Mode, Hides (Cards.Rooms.simulatorUnder other.tagged other.links other.someTagged other.blank budget y)
        (Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank budget y x) := by
  obtain ⟨-, links, start⟩ := Rooms.Proof.steady staff
  have r₀ := tagged_steady other formed le; have r := tagged_steady staff formed le
  have idle₀ := fun m => (Keyed.Proof.idle formed other m).met
  have idle := fun m => (Keyed.Proof.idle formed staff m).met
  obtain ⟨X, f, ok, W₀, m₀, fill₀, ends₀, first⟩ := other
  obtain rfl : staff.plans = X := same
  obtain rfl : staff.somePlaces = first := places
  let other : rooms.Staff := ⟨staff.plans, f, ok, W₀, m₀, fill₀, ends₀, staff.somePlaces⟩
  refine ⟨?_, fun y => ?_⟩
  · have z := troupe_links other.tagged.best staff.tagged.best.W staff.tagged.best.tables staff.tagged.best.verdict staff.someTagged other.blank staff.blank x
      (admits := staff.tagged.Fits x) r₀.1 r₀.2 r.1 r.2 idle₀ idle (fun _ _ a => a.met) links start budget room few k q parts
    exact z
  · have z := troupe_links_named other.tagged.best staff.tagged.best.W staff.tagged.best.tables staff.tagged.best.verdict staff.someTagged other.blank staff.blank x
      (admits := staff.tagged.Fits x) y r₀.1 r₀.2 r.1 r.2 idle₀ idle (fun _ _ a => a.met) links start budget room few k q parts
    exact z

end Proofs.Blind.Sharp
