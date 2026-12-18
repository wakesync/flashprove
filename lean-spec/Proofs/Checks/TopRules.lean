-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Checks.Conditions
open Statements
noncomputable section
namespace Top
open Check
scoped instance big : KL.Big modulus := (inferInstance : KL.Big HashCore.F128.p128)
scoped[Proofs] attribute [instance] Top.big
theorem box_eq (s) : indicesWithin s = KL.box s := by induction s <;> simp [indicesWithin, KL.box, *]
theorem terms_id {R : Type} [CommRing R] (σ : Arrays R) (κ ts e) : valueOfTerms σ κ ts e = KL.sumT σ e ts κ := terms_eq (RingHom.id R) σ κ ts e
theorem cube_id (σ : Arrays Scalar) (ts e ks κ) : sumOverCube σ ts e ks κ = KL.cube ks (KL.sumT σ e ts) κ := by
  induction ks generalizing κ with
  | nil => exact terms_id ..
  | cons k ks ih => simp only [sumOverCube, KL.cube, ih]; rfl
theorem all_env (P : KL.Env → Prop) : (∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) → P e) ↔ ∀ e, KL.Ok e → P e :=
  ⟨fun h e ok => h (fun v => e ⟨v.top, v.name⟩) fun v => ok ⟨v.top, v.name⟩, fun h e ok => h _ fun v => ok v⟩
theorem vanishes_iff (σ : Arrays Scalar) (c : KL.Claim) : Vanishes σ c ↔ c.Holds σ 0 0 := by
  simp only [Vanishes, cube_id]
  refine (all_env fun e => ∀ κ, KL.cube c.pending (KL.sumT σ e c.terms) κ = 0).trans ?_
  exact forall₂_congr fun e _ => forall_congr' fun κ => ⟨fun h _ => h, fun h => h nofun⟩
end Top
namespace Proofs.Plans
theorem rev_eq (n t) : HashCore.bitrev n t = ∑ b ∈ Finset.range n, if t.testBit b then 2 ^ (n - 1 - b) else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HashCore.bitrev, List.range_succ, List.foldl_append, ← HashCore.bitrev, ih, Finset.sum_range_succ, List.foldl_cons, List.foldl_nil, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b m => ?_
      have m := Finset.mem_range.1 m
      rw [show n + 1 - 1 - b = n - 1 - b + 1 by omega]; split_ifs <;> ring
    · rw [Nat.testBit_eq_decide_div_mod_eq]; rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ n) with h | h <;> simp [h]
theorem domain_eq (i) : codePoint i = KL.Word.point i := by
  have e : (HashCore.F128.p128 - 1) / 2 ^ 32 = 2 ^ 96 - 9 := by decide +kernel
  have s : HashCore.bitrev 32 (i % 2 ^ 32) = ∑ b ∈ Finset.range 32, if i.testBit b then 2 ^ (31 - b) else 0 :=
    (rev_eq ..).trans (Finset.sum_congr rfl fun b m => by rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 m), Bool.true_and])
  unfold KL.Word.point HashCore.F128.root codePoint
  rw [e, s]
  generalize (2 ^ 96 - 9 : ℕ) = a, (∑ b ∈ Finset.range 32, if i.testBit b then 2 ^ (31 - b) else 0) = b, i / 2 ^ 32 = c
  rfl

theorem codePoint_eq : codePoint = KL.Word.point := funext domain_eq

end Proofs.Plans
namespace Top
open Check
theorem rules_iff (G : KL.Ground modulus) (pt : KL.Word.point = G.pt) (base) (Rs : List KL.Props) (pub σ : Arrays Scalar) (f : G.Format (σ 5)) :
    rulesOf base Rs pub σ ↔ (∀ i ∈ base, σ i = pub i) ∧ ∀ R ∈ Rs, R.Holds G σ 0 0 :=
  Check.rules_iff G (Proofs.Plans.codePoint_eq.trans pt).symm base Rs pub σ (iff_of_true trivial f)

/-! The plans, moves, rules and tape sizes that the page picks are those of the implementation's provers at branch 0. -/
section
variable (F : KL.Final.PublicFiles) (X : KL.Klv.Scrolls)
local notation "H" => X.plans F.schedules.pair
local notation "S" => F.kernel
local notation "L" => X.links F.schedules.pair
theorem acts_eq (cfg) (cs : List KL.Cue) : ∀ ms z, (KL.run cfg ms z).isSome → actsOf cs ms (ScriptsEq.of z) = KL.expand cfg cs ms z := by
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro ms z h
    rcases c with a | ⟨a, d, i, D⟩
    · cases a <;> cases ms <;> simp only [actsOf, KL.expand, KL.Cue.at, ih _ _ h]
      rename_i m ms
      cases s : KL.step cfg z m with
      | none => simp [KL.run, s] at h
      | some y => rw [ScriptsEq.after_eq s, ih ms y (by simpa [KL.run, s] using h)]; rfl
    · simp only [actsOf, KL.expand, KL.Cue.at, ih _ _ h]
      have e : (ScriptsEq.of z).branches[d]?.bind (·[i]?) = z.claim d i := by simp [ScriptsEq.of, KL.State.claim, Option.bind_map, Function.comp_def]
      rw [e]
      rcases z.claim d i with _ | ⟨_ | ⟨k, rest⟩, ts⟩ <;> try rfl
      dsimp only; congr 3
      refine List.filter_congr fun t _ => ?_
      rw [KL.Term.rides, ← decide_not, decide_eq_decide]
      refine not_congr (and_congr .rfl ?_)
      simp only [KL.names, List.flatMap_singleton, List.mem_flatMap, not_exists, not_and]
      refine forall₂_congr fun ⟨f, _⟩ _ => ?_
      cases f <;> simp [KL.Head.names, eq_comm]
theorem randoms_eq {β} (f : KL.Act → Option β) (h : ∀ a k r ts D, f (.own a (.coefs k r ts D)) = none) (h' : ∀ a, f (.own a (.stack [])) = none) (cfg) (cs : List KL.Cue) :
    ∀ ms z z', (actsOf cs ms z).filterMap f = (KL.expand cfg cs ms z').filterMap f := by
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro ms z z'
    rcases c with a | ⟨a, d, i, D⟩
    · cases a <;> cases ms <;> simp only [actsOf, KL.expand, KL.Cue.at, List.filterMap_cons] <;> rw [ih]
    · simp only [actsOf, KL.expand, KL.Cue.at]
      rw [List.filterMap_cons_none (by split <;> simp only [h, h']), List.filterMap_cons_none (by split <;> simp only [h, h']), ih]
theorem attempt_eq (P : ListedProgram) (b) : P.attempt b = (KL.Klv.Tries.at P.data b, KL.Klv.Tries.at P.moves b) := by cases b <;> rfl
theorem unpack_eq (l : List KL.Draft) (cfg h) : (l.map (·.plan cfg h)).getD 0 ⟨[], [], []⟩ = (l.getD 0 {}).plan cfg h := by cases l <;> rfl
theorem mask_of (P : ListedProgram) (cfg) (h : KL.Mind) (M z C tapes R) (left : KL.Klv.Tries.at P.moves false = h.left) : (proverProgramOf M P z C tapes R).mask =
    let plan := ((KL.Klv.Tries.at P.data false).drafts.map fun D : KL.Draft => D.plan cfg h).getD 0 ⟨[], [], []⟩
    fun τ σ => definedArray (fun i => (plan.randoms.lookup i).elim (σ i) fun a => τ.array a.1 a.2) 0 plan.maskParams plan.maskBody := by
  rw [unpack_eq]; dsimp only [proverProgramOf]
  rw [randoms_eq _ (fun _ _ _ _ _ => rfl) (fun _ => rfl) cfg _ _ _ h.z, attempt_eq, left]; rfl
theorem moves_eq (t : KL.Klv.Tries KL.Tie) (b) : KL.Klv.Tries.at (t.1.moves, t.2.map (·.moves)) b = (t.at b).moves := by
  rcases t with ⟨_, _ | _⟩ <;> cases b <;> rfl
local notation "M" => matricesOf F.schedules.kinds
theorem start_link (P : KL.Programs) : P.start false = P.atLink.start false :=
  congrArg (fun l => { P.start false with sides := l }) (List.map_map (f := fun _ => ({} : KL.Props)) (g := fun _ => (⟨{}, [{}]⟩ : KL.Side)) (l := P.once.rules)).symm
theorem batch_rules (pub σ : Arrays Scalar) (some : 0 < (S).batch.rules.length) (f : (S).Format (σ 5)) :
    (batchProgramOf F X).Rules pub σ ↔ (∀ i ∈ (S).batch.book.base, σ i = pub i) ∧ ((H).owed (S).toPrograms true 0).Holds (S).toGround σ 0 0 := by
  have e : (H).owed (S).toPrograms true 0 = (F.schedules.part.rules.getD 0 {}).add ((X.batch.1.promised.getD 0 {}).add ⟨F.schedules.index.here.claims ++ (X.fills.getD 0 {}).knows, []⟩) := by
    refine congrArg (KL.Props.add (F.schedules.part.rules.getD 0 {})) ?_
    show (List.map _ (List.range (S).batch.rules.length)).getD 0 _ = _
    rw [List.getD_eq_getElem _ _ (by simpa using some), List.getElem_map, List.getElem_range]; rfl
  rw [e]
  have r := rules_iff (S).toGround rfl (S).batch.book.base [F.schedules.part.rules.getD 0 {}, X.batch.1.promised.getD 0 {}, ⟨(X.fills.getD 0 {}).knows, []⟩] pub σ f
  refine (and_congr_left' r).trans (and_assoc.trans (and_congr_right' ?_))
  have up : Function.update σ 5 (σ 12) = σ ∘ KL.reidBy [(5, 12)] := funext fun i => by
    by_cases h : i = 5 <;> simp [KL.reidBy, List.lookup, h]
    rw [show (i == 5) = false by simpa using h]; rfl
  simp only [SolvesSpareRows, List.forall_mem_cons, KL.Props.holds_add, vanishes_iff, up, ← KL.Claim.holds_reid]
  simp only [KL.Props.Holds, List.forall_mem_append, KL.Index.here, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, d, c⟩, fun ⟨a, b, d, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
theorem once_rules (G : KL.Ground modulus) (g) (pub σ : Arrays Scalar) (pt : (S).pt = G.pt) (f : G.Format (σ 5)) :
    (oneTimeProgramOf F X g false).Rules pub σ ↔ (∀ i ∈ ((S).toPair.side g).once.book.base, σ i = pub i) ∧ (((S).plansOf H g).owed ((S).toPair.side g) false 0).Holds G σ 0 0 ∧
      ∀ c ∈ (if g then (S).index.carried else []), c.Holds σ 0 0 := by
  rw [show (oneTimeProgramOf F X g false).Rules pub σ = rulesOf ((S).toPair.side g).once.book.base [((S).toPair.side g).once.rules.getD 0 {}, ((S).plansOf H g).promisedOnce.getD 0 {}, ⟨if g then (S).index.carried else [], []⟩] pub σ by cases g <;> rfl]
  refine (rules_iff G pt _ _ pub σ f).trans (and_congr_right' ?_)
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton, ← and_assoc]; exact and_congr KL.Props.holds_add.symm ⟨(·.1), fun h => ⟨h, fun _ m => absurd m List.not_mem_nil⟩⟩
end

/-! Keeping an attempt. -/
theorem solves_congr {σ σ' : Arrays Scalar} (κ) (ts) (h : ∀ i ∈ KL.ids ts, σ i = σ' i) : Held.Solves (σ, κ) ts ↔ Held.Solves (σ', κ) ts := by
  simp only [Held.Solves, terms_id]
  exact forall₂_congr fun e _ => by rw [KL.sumT_congr ts h (fun _ _ => rfl) fun _ _ _ _ => rfl]
theorem keeps_eq (cfg gen rule ms z last) (σ : Arrays Scalar) (κ) (run : KL.run cfg ms z = some last) (fin : last.final cfg) :
    (∀ q ∈ (Statements.Before.scheduleOf cfg gen rule ms z).equations, Held.Solves (σ, κ) q) ↔ KL.allPass cfg last σ κ := by
  simp only [Statements.Before.scheduleOf, run, List.partition_eq_filter_filter, fin, if_true, List.forall_mem_map, KL.allPass, List.all_eq_true]
  refine forall₂_congr fun c m => (solves_congr κ _ fun i mi => ?_).trans (solves_eq _ κ c)
  obtain ⟨m, s⟩ := List.mem_filter.1 m
  exact (if_pos ((List.mem_append.1 ((fin.2.2 c m).2.2 mi)).resolve_right (of_decide_eq_true s i mi))).symm
end Top
