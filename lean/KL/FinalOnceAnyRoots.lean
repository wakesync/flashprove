-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceAnyRoots.lean: bonds and twins for any files, where the plan's one-time file lies under a key. After KL/FinalAnyRoots and KL/FinalOnceAny. -/
import KL.FinalOnceAny
import KL.FinalRootOnce
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
namespace Bonded
variable {guard : Bool} (bond : Bonded guard)
/-- The plan's one-time program has the form that a key asks, if it has an index, and the root's has none. -/
def FormedOnce : Prop := bond.kernel.FormedOnce ∧ ¬ bond.kernel.hasIndex (!guard)
abbrev own : Half := Tie.halfAt bond.plan.files.schedules guard
/-- The tie, with the digests of the data that the plan's one-time index reads. -/
def tieOnce : Test := do pure ((← bond.tie) && (← Tie.onceTest bond.own))
def bitCheckOnce : BitCheck := (Paths.bitCheckOnce (bond.kernel.relinked bond.plan.setup.kernel.bareKinds id ()) (bond.kernel.takeOnce (fun _ => bond.own.indexFrame) guard)
  fun stamp => let key := bond.kernel.onceKey guard stamp; bif guard then (none, key) else (key, none)).underRule endRule
end Bonded
abbrev BondedOnce (guard : Bool) := {bond : Bonded guard // bond.FormedOnce}
/-- **The check** of a setup's commitment against the told one: they are equal, or a bond with its files, tag and seal passes. -/
def comparesAnyOnce (guard : Bool) (told own : Commitment) : Option (BondedOnce guard × Bond.Given × Tag × Bytes) → Test
  | none => pure (told = own)
  | some (bond, given, stamp) => do pure ((← bond.1.tieOnce) && (← Bond.passes bond.1.bitCheckOnce (order guard (told, own)) (given.1, given.2.1, (given.2.2.1, stamp), given.2.2.2)))
namespace Once.Bonds
open Final.Proof AnyFiles Guarded
local notation "Good" => HashCore.Game.Good
variable {g : Bool}
abbrev Seat (g : Bool) := BondedOnce g × Seals
abbrev kern (b : BondedOnce g) : Guarded p128 := b.1.kernel
def stamps (q : Seat g) (s : Bool) : Option Guarded.Stamp := if q.1.1.own.bound.length = 192 then (kern q.1).stampBy (fun _ => q.1.1.own.indexFrame) q.2 s else none
def Known (q : Seat g) (k : AnyFiles.Step) (H : HashCore.Game.Log) : Prop := Knows q.1.1 k H ∧ ∀ l, k = some (g, some l) → Tie.Sees q.1.1.own H
abbrev member := sealedOnce (taggedBy (kern (g := g))) (fun _ => ()) (fun q => (kern q.1).inputs ()) (fun _ => none) (fun _ _ => True) stamps fun q s H => s = g → Tie.Sees q.1.1.own H
theorem parts (b : BondedOnce g) : let A := (kern b).stack g; let h := b.1.own
    (h.part = A.once ∧ h.ties.1 = A.offline false ∧ A.onceData = h.data.leaves h.part) ∧ (A.bound = h.bound ∧ A.frame = h.frame) ∧ (kern b).hasIndex g = h.part.near.isSome := by cases g <;> exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
theorem only {b : BondedOnce g} {s} (has : (kern b).hasIndex s) : s = g := by_contra fun n => b.2.2 (Bool.eq_not_iff.2 n ▸ has)
theorem plan {q : Seat g} {l H} (a : Known q (some (g, some l)) H) : Tie.Known q.1.1.plan.texts q.1.1.plan.files.schedules q.1.1.plan.files.layout (some (g, some l)) H := by have := a.1.2; dsimp only at this; rwa [if_pos rfl] at this
theorem long192 {q : Seat g} {l H} (a : Known q (some (g, some l)) H) : q.1.1.own.bound.length = 192 := by
  have := (plan a).1; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at this; cases g; exacts [this.1, this.2.1]
theorem stamped_is {q : Seat g} {s t} (e : t ∈ stamps q s) : (q.1.1.own.bound.length = 192 ∧ (kern q.1).hasIndex s) ∧ t = ⟨q.1.1.own.indexFrame, (q.2 s).1.1, (q.2 s).2⟩ := by
  obtain ⟨n, e⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨h, e⟩ := Option.ite_none_right_eq_some.1 e; exact ⟨⟨n, h⟩, (Option.some.inj e).symm⟩
theorem briefOf (b : BondedOnce g) : Tie.Brief b.1.own := Brought.briefOf b.1.plan g
/-- Equal first bytes part into equal digests, tags and frames. -/
theorem cut {i j : Seat g} {s l K} (good : Good (places Tie.spelled) K) (u : Known i (some (s, some l)) K) (v : Known j (some (s, some l)) K)
    (e : ((taggedBy kern i).stack s).bound ++ ((kern i.1).stack s).frame = ((taggedBy kern j).stack s).bound ++ ((kern j.1).stack s).frame) :
    ((kern i.1).stack s).bound ++ ((kern i.1).stack s).frame = ((kern j.1).stack s).bound ++ ((kern j.1).stack s).frame ∧ (kern i.1).hasIndex s = (kern j.1).hasIndex s ∧ (kern i.1).tagsBy i.2 s = (kern j.1).tagsBy j.2 s := by
  rw [stack_tagged, stack_tagged] at e
  change _ ++ (kern i.1).tagsBy i.2 s ++ _ = _ ++ (kern j.1).tagsBy j.2 s ++ _ at e
  by_cases w : s = g; swap
  · have no (q : Seat g) : ¬ (kern q.1).hasIndex s := fun has => w (only has)
    simp only [tagsBy, if_neg (no _), List.append_nil] at e ⊢; exact ⟨e, by simp only [no], trivial⟩
  subst w
  rw [(parts i.1).2.1.1, (parts i.1).2.1.2, (parts j.1).2.1.1, (parts j.1).2.1.2] at e ⊢; rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨x, y⟩ := List.append_inj e ((long192 u).trans (long192 v).symm)
  have last {q : Seat s} (a : Known q (some (s, some l)) K) (t) : Tie.ending (t ++ q.1.1.own.frame) = Tie.ending q.1.1.own.frame := by
    obtain ⟨_, -, e⟩ := (plan a).2.2; replace e : Tie.ending q.1.1.own.frame = _ := e; have := (congrArg List.length e).trans (Tie.hex_length _); rw [Tie.ending, List.length_drop] at this
    rw [Tie.ending, Tie.ending, List.length_append, List.drop_append, List.drop_of_length_le (by omega), List.nil_append]; congr 1; omega
  obtain ⟨⟨c, r, t, -⟩, -⟩ := Layout.bytes_apart (Tie.Names.one good (plan u).2.2 (by rw [← last u, y, last v]; exact (plan v).2.2))
  have k := (plan u).2.1.one good (plan v).2.1 (by cases s <;> exact x)
  have h := congrArg (·.part.near.isSome) (half_same (sourced i.1.1.plan).taken.1 (sourced j.1.1.plan).taken.1 s k.1 (by cases s <;> exact k.2.2.1) (by cases s <;> exact Prod.ext c (Prod.ext r t)))
  have has : (kern i.1).hasIndex s = (kern j.1).hasIndex s := (parts _).2.2.trans (.trans (by cases s <;> exact h) (parts _).2.2.symm)
  obtain ⟨y, z⟩ := List.append_inj y (by unfold tagsBy; rw [has]; split; exacts [(i.2 s).1.2.trans (j.2 s).1.2.symm, rfl])
  exact ⟨congrArg₂ _ x z, has, y⟩
theorem alike : Guarded.Alike (taggedBy (kern (g := g))) (fun _ => ()) (fun q => (kern q.1).inputs ()) Tie.spelled Known := by
  have a := bondsAlike (g := g)
  refine ⟨fun q => a.wider q.1.1, fun q σ k e l K good s => ?_, fun i j σ b l K good u v e => ?_, fun i j σ b K good u v => ?_, fun i j σ K good u v x y z => ?_⟩
  · rintro ⟨r, c⟩ known
    have x := Brought.fronts (taggedBy (kern (g := g))) (fun _ => ()) (fun q => (kern q.1).inputs ()) q σ
    have x' := Brought.fronts (Bonded.kernel (guard := g)) (fun _ => ()) (fun b => b.kernel.inputs ()) q.1.1 σ
    rcases k with _ | ⟨b, _ | w⟩ <;> dsimp only at c x x'
    · rw [x.1.1, x.1.2] at c; exact ⟨a.early q.1.1 σ none e l K good s ⟨r, by dsimp only; rw [x'.1.1, x'.1.2]; exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, nofun⟩⟩ known.1, nofun⟩
    · rw [(x.2 b).1] at c; exact ⟨a.early q.1.1 σ _ e l K good s ⟨r, by dsimp only; rw [(x'.2 b).1]; cases b <;> exact c⟩ known.1, nofun⟩
    rw [(x.2 b).2, stack_tagged] at c
    by_cases n : b = g; swap
    · have no : (kern q.1).tagsBy q.2 b = [] := if_neg fun has => n (only has)
      refine ⟨a.early q.1.1 σ _ e l K good s ⟨r, ?_⟩ known.1, by rintro _ ⟨⟩; exact (n rfl).elim⟩
      dsimp only; rw [(x'.2 b).2]; rw [no] at c; exact ⟨c.1, by simpa [System.tagged] using c.2.1, by cases b <;> nofun⟩
    subst n; obtain ⟨y, d⟩ := e
    have top : (firstInput (label (some (b, some w))) (q.1.1.own.bound ++ (kern q.1).tagsBy q.2 b ++ q.1.1.own.frame ++ r), d) ∈ (y, d) :: l := by
      rw [← (parts q.1).2.1.1, ← (parts q.1).2.1.2, ← show y = _ from c.2.1]; exact .head _
    have k := Tie.Known.tagged good s (taken q.1.1.plan).2.1 c.1 top (plan known)
    exact ⟨⟨known.1.1, by dsimp only; rwa [if_pos rfl]⟩, fun _ _ => (Tie.Sees.early good s (briefOf _) (known.2 _ rfl)).1 k.2.1⟩
  · obtain ⟨x, -, y⟩ := cut good u v (by cases b <;> exact e)
    have q := a.once i.1.1 j.1.1 σ b l K good u.1 v.1 (by cases b <;> exact x)
    have t := q.texts; simp only [Prod.mk.injEq] at t
    have half (q : Seat g) : half (taggedBy kern) q σ b = (half Bonded.kernel q.1.1 σ b).tagged ((kern q.1).tagsBy q.2 b) := by cases b <;> rfl
    rw [half, half, y]
    exact ⟨q.1, by simp only [Prod.mk.injEq]; exact ⟨t.1, t.2.1, t.2.2.1, congrArg (· ++ _) t.2.2.2.1, t.2.2.2.2⟩, q.3, q.4, q.5⟩
  · have := a.point i.1.1 j.1.1 σ b K good u.1 v.1; cases b <;> exact this
  · have q := a.batch i.1.1 j.1.1 σ K good u.1 v.1 x y z; exact ⟨q.1, q.2, q.3, q.4, q.5, q.6⟩
theorem onceStamps : OnceStamps (taggedBy (kern (g := g))) (fun _ => none) (fun _ _ => True) stamps (fun q s H => s = g → Tie.Sees q.1.1.own H) Tie.spelled Known := by
  refine ⟨fun q b t e => ?_, fun q b H a n => a.2 false (by rw [n]), fun q b t e r d L H good l s a n => ?_, fun i j b l L good u v e => ?_, fun i j b b' L good u v t e t' e' x => ?_, fun _ _ _ _ _ _ _ _ _ => nofun⟩
  · obtain ⟨⟨n, has⟩, rfl⟩ := stamped_is e; obtain rfl := only has
    rw [stack_tagged, tagsBy, if_pos has]
    refine ⟨q.1.2.1.1 b has, System.points_tagged _ (q.2 b).1.2, fun l r _ => HashCore.Game.extra_mem (List.mem_append_right _ ?_)⟩
    show _ ∈ Tie.spelled (firstInput _ (_ ++ (q.2 b).1.1 ++ _ ++ r))
    rw [← List.take_append_drop 32 (q.2 b).1.1, ← List.append_assoc, List.append_assoc (_ ++ _), List.append_assoc (_ ++ _), List.take_append_drop]
    exact Tie.once_id nofun ((congrArg _ (parts _).2.1.1).trans n) (List.length_take_of_le (by rw [(q.2 b).1.2]; decide))
  · obtain ⟨-, rfl⟩ := stamped_is e
    exact (Tie.Sees.early (src := q.1.1.plan.texts) good s (briefOf _) (a n)).2 r d l (.head _)
  · obtain ⟨-, has, y⟩ := cut good u v (by cases b <;> exact e)
    by_cases n : b = g; swap
    · have no (q : Seat g) : stamps q b = none := by unfold stamps stampBy; rw [if_neg fun has => n (only has), ite_self]
      rw [no, no]
    subst n
    rw [stamps, stamps, if_pos (long192 u), if_pos (long192 v)]; simp only [stampBy, tagsBy, ← has] at y ⊢
    split <;> rename_i h; exacts [by simpa [h] using y, rfl]
  · obtain ⟨⟨-, has⟩, rfl⟩ := stamped_is e; obtain ⟨⟨-, has'⟩, rfl⟩ := stamped_is e'; obtain rfl := only has; obtain rfl := only has'
    obtain ⟨a, d⟩ := Tie.Sees.one good (u rfl) (v rfl) ⟨(parts _).2.2 ▸ has, (parts _).2.2 ▸ has'⟩ x
    have yes (q : Seat b') : ((kern q.1).stack b').accepts := by have := sides (bonded q.1.1).1.passes; cases b'; exacts [this.1, this.2]
    obtain ⟨n, -, rows⟩ := once_same ⟨yes i, yes j⟩ ⟨i.1.2.1.1 _ has, j.1.2.1.1 _ has'⟩ ⟨(parts _).1.1, (parts _).1.1⟩ ⟨(parts _).1.2.1, (parts _).1.2.1⟩ ⟨(parts _).1.2.2, (parts _).1.2.2⟩ a fun _ => d
    have at' (q : Seat b') (has : (kern q.1).hasIndex b') σ : (half (taggedBy kern) q σ b').onceRows = ((kern q.1).stack b').onceRows := by
      have u := (halfAt_once (q.1.2.1.onceTagged ((kern q.1).tagsBy q.2)) (b := b') (by cases b' <;> exact has) ((kern q.1).index.pieces.map (σ · |>.bytes))).2
      rw [stack_tagged, (q.1.2.1.1 _ has).rows_tagged] at u; cases b' <;> exact u
    exact ⟨Prod.ext (by cases b' <;> exact n) (Eq.refl Word.point), fun σ => (at' i has σ).trans (rows.trans (at' j has' σ).symm)⟩
/-- **One family, for any bonds, tags and seals.** -/
theorem roster : Roster (member (g := g)) (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) Fine Tie.spelled Known :=
  plain_roster (S := taggedBy kern) (m := fun _ => ()) (wide := fun q => (kern q.1).inputs ()) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (fun q => (bonded q.1.1).1.onceTagged _) alike onceStamps (fun q σ ok F => (granted q.1.1 σ ok F :)) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
theorem brief (q : Seat g) (c files links) : Few ((member q).batch c files links) Proof.asked Any := by
  have k := sealedOnce_few (A := taggedBy (kern (g := g))) (m := fun _ => ()) (wide := fun q => (kern q.1).inputs ()) (z := fun _ => none) (Knows := fun _ _ => True) (y := stamps) (Sees := fun q s H => s = g → Tie.Sees q.1.1.own H) (i := q)
    ((bonded q.1.1).1.onceTagged _).passes nofun (.inr (bonded q.1.1).2.1) fun b t e => stack_tagged (S := kern q.1) _ b ▸ (q.1.2.1.1 b (stamped_is e).1.2).tagged _
  exact few_le (k.few c files links) (by have : (taggedBy kern q).calls ≤ 2 ^ 48 := (bonded q.1.1).2.1; unfold Proof.asked; omega)
theorem opens {b : Bonded g} {h H} (a : Logged h H (Compiler.asks h b.tieOnce)) (y : b.tieOnce.evaluate h = true) : (Logged h H (Compiler.asks h b.tie) ∧ b.tie.evaluate h = true) ∧ Tie.Sees b.own H := by
  simp only [Bonded.tieOnce, evaluate_bind, evaluate_pure, asks_bind, logged_append, Bool.and_eq_true] at a y
  exact ⟨⟨a.1, y.1⟩, Tie.test_logged a.2.1 y.2⟩
theorem checked (b : BondedOnce g) (t : Tag × Bytes) {h} (yes : b.1.tieOnce.evaluate h = true) (cs x y) : Check.at h ((member (b, fun _ => t)).batch cs x y) =
    Check.at h (Paths.batchOnce (b.1.kernel.relinked b.1.plan.setup.kernel.bareKinds id ()) (b.1.kernel.takeOnce (fun _ => b.1.own.indexFrame) g) (fun stamp => let key := b.1.kernel.onceKey g stamp; bif g then (none, key) else (key, none)) cs (x, y) t) := by
  have n : b.1.own.bound.length = 192 := by
    simp only [Bonded.tieOnce, Bonded.tie, Picked.tie, Tie.tie, evaluate_bind, evaluate_pure, Bool.and_eq_true, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, List.cons.injEq] at yes
    cases g; exacts [yes.1.1.2.1.1, yes.1.1.2.1.2.1]
  have e : (member (b, fun _ => t)).batch = (underOnce (fun _ : Unit => kern b) (fun _ => ()) (fun _ => (kern b).inputs ()) (fun _ _ => b.1.own.indexFrame) ((), fun _ => t)).batch := by
    have e : stamps (b, fun _ => t) = (kern b).stampBy (fun _ => b.1.own.indexFrame) fun _ => t := funext fun _ => if_pos n
    unfold member underOnce sealedOnce Guarded.stamped; simp only [e]; rfl
  rw [e]; refine (underOnce_batch b.1.plan.setup.kernel.bareKinds id h () (fun _ => t) (G := b.2.1) cs x y).trans ?_
  have u : (kern b).takeOnce (fun _ => b.1.own.indexFrame) (!g) t = pure () := if_neg b.2.2
  have v : (kern b).onceKey (!g) t = none := if_neg b.2.2
  cases g <;> simp only [Paths.batchOnce, Bool.not_false, Bool.not_true, cond_false, cond_true] at u v ⊢ <;> simp only [u, v, pure_bind, bind_pure_unit] <;> rfl
@[reducible] def joined (g : Bool) : BitCheck where
  ClientFiles := BondedOnce g × (ProofFiles × LinkFiles) × Tag × Bytes
  Shared := BondedOnce g × (ProofFiles × LinkFiles) × Tag × Bytes
  Evidence := List Bytes
  Reading := Bonded g × Option (Option ℕ)
  shared π := (π.1, ({ π.2.1.1 with client := [] }, π.2.1.2), π.2.2)
  slot π := number ((π.2.1.1.client.drop 1).take 4)
  check c p o π := do pure ((← π.1.1.tieOnce) && (← π.1.1.bitCheckOnce.check (c.1, π.2.1.1.safeguardCommitment) p o π.2))
  read c s e := do let t ← s.1.1.tieOnce; let r ← s.1.1.bitCheckOnce.read c s.2 e; pure fun slot => some (s.1.1, if s.2.1.1.safeguardCommitment = c.2 then some (if t then r slot else none) else none)
theorem summed {q a : ℕ} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + (1 : ℕ) * ((193 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt (10 + 42) (q + 1 * a) + 1 / 2 ^ 250 ≤ errorOfABond q := by
  rw [errorOfABond, add_right_comm _ setupError, add_right_comm _ setupError, add_right_comm _ _ (1 / 2 ^ 250), add_assoc (_ * _) _ (1 / 2 ^ 250)]
  gcongr ?_ + ?_ + ?_ + _
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (b := up (193 / 2 ^ 128 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) + 1 / 2 ^ 250)) (by simp [up, div_eq_mul_inv]) ((up_mono (b := 73 / 2 ^ 125) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]))
  · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc, one_mul]; gcongr; norm_num
theorem bonds : VerdictsSound (joined g) (fun c l => some (c, l)) (fun c _ => some c) (fun x c' _ _ r => ∀ u ∈ r.2, u.isSome → Final.Proof.Shown r.1 x.1 c' x.2) errorOfABond := by
  let A (b : Bonded g) := Paths.bitCheckOnce (b.kernel.relinked b.plan.setup.kernel.bareKinds id ()) (b.kernel.takeOnce (fun _ => b.own.indexFrame) g) fun stamp => let key := b.kernel.onceKey g stamp; bif g then (none, key) else (key, none)
  have all := roster.memberKeys rare (variants := ([·])) (n := 1) (fun _ => le_rfl) brief Tie.spelled_few (·.1.1.tieOnce) (tests := 193)
    (fun q => Counted.step (tie_few _) (fun _ _ => Counted.step (Tie.onceTest_few (briefOf _)) (fun _ _ => Counted.done trivial) le_rfl) (by omega)) (fun q _ _ x y k => have o := opens x y; ⟨(knows _ o.1.1 o.1.2).1 k, fun _ _ => o.2⟩)
    (F := (joined g).ClientFiles) (fun π => (π.1, fun _ => π.2.2)) (·.2.1) (fun π r => ((π.1.1, r) : (joined g).Reading)) (shared := (joined g).shared)
    (check := fun c p o π => do pure ((← π.1.1.tieOnce) && (← (A π.1.1).check (c.1, π.2.1.1.safeguardCommitment) p o π.2)))
    (read := fun c s e => do let t ← s.1.1.tieOnce; let r ← (A s.1.1).read c s.2 e; pure fun slot => some (s.1.1, if s.2.1.1.safeguardCommitment = c.2 then some (if t then r slot else none) else none))
    (e := fun c l => some (c, l)) (e' := fun c _ => some c) (IsRight := fun x c' _ _ r => ∀ u ∈ r.2, u.isSome → Final.Proof.Shown r.1 x.1 c' x.2) (fun h c p o π => ?_) (fun h c π y slot => ?_)
    fun c c' log ⟨⟨b, _⟩, _⟩ _ _ r w a t k => ⟨_, rfl, _, rfl, fun u m z => ?_⟩
  · replace all := offRule (A := joined g) all fun h k => by
      simp only [Bonded.bitCheckOnce, BitCheck.underRule, evaluate_bind, evaluate_pure, evaluate_underRule, k]; exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    exact fun q q' _ _ a _ b => (oneReading all q q' _ _ a _ b).trans (summed (by norm_num))
  · simp only [evaluate_bind, evaluate_pure]
    cases t : π.1.1.tieOnce.evaluate h; · exact (Bool.false_and _).trans (Bool.false_and _).symm
    simp only [A, Paths.bitCheckOnce, evaluate_bind, evaluate_pure, and_true, Bool.decide_eq_true]
    exact congrArg (true && Option.isSome ·) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (checked π.1 π.2.2 t ..).symm).trans (Check.at_bind ..).symm))
  · simp only [evaluate_bind, evaluate_pure]
    refine congrArg (fun x => some ((π.1.1, x) : (joined g).Reading)) (ite_congr rfl (fun _ => congrArg some (ite_congr rfl (fun t => ?_) fun _ => rfl)) fun _ => rfl)
    simp only [A, Paths.bitCheckOnce, AnyFiles.Member.unveil, evaluate_bind, evaluate_pure]
    exact congrArg (Option.bind · _) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) ((checked π.1 π.2.2 t ..).symm.trans (congrArg _ (AnyFiles.Member.batch_client ..)))).trans (Check.at_bind ..).symm))
  have less {f d} : AnyFiles.Told Tie.spelled b.tieOnce f d log → AnyFiles.Told Tie.spelled b.tie f d log := fun ⟨h, L, H, a, s, e, x, y, f⟩ => ⟨h, L, H, a, s, e, (opens x y).1.1, (opens x y).1.2, f⟩
  replace t := less t.1
  obtain ⟨t', s, a', right⟩ := k u m; obtain ⟨v, z⟩ := Option.isSome_iff_exists.1 z; replace t' := less t'
  have root {d} (t : AnyFiles.Told Tie.spelled b.tie b.frame d log) : Tie.Beneath b.frame b.layout d log ∧ ∀ x ∈ b.said, Tie.Spells log (Tie.statedIn b.frame) (tagged 9 x.toUTF8.toList) :=
    let ⟨_, _, y, k, k'⟩ := Tie.beneath t; have := knows b y.1 y.2; ⟨k _ (this.1 none).2.2.2.1, fun x m => k' _ (this.2.2 x m)⟩
  have own {d} : AnyFiles.Told Tie.spelled b.tie (Tie.halfAt b.plan.files.schedules g).frame d log → Tie.Under b.plan.files.schedules b.plan.files.layout b.plan.part g d log :=
    fun ⟨h, L, H, a, s, e, x, y, f⟩ => (Tie.under ⟨h, L, H, a, s, e, (knows b x y).2.1.1, (knows b x y).2.1.2, f⟩).plain
  have rows := reads b.schedules (b.root.meaning b.plan.setup.schedules g) b.plan.setup.kernel.bareKinds id
  obtain ⟨x, mx, ex⟩ := rows.1 c log w a; obtain ⟨y, my, ey⟩ := rows.2 c' log s a'
  refine ⟨by cases g; exacts [⟨root t', own t⟩, ⟨root t, own t'⟩], x, mx, y, my, ?_⟩
  rw [← rows_clip mx, ← ex, ← clip_clip, ← ey]; have := right v z; cases g <;> exact this
theorem holds {W : Picked → Type} {e : ∀ p, Reader (W p)} {value : ∀ p, W p → Rows} (under : ∀ p c l, ∀ w ∈ e p c l, let T := p.files.schedules
      Tie.Under T p.files.layout p.part g c l ∧ ∃ x ∈ Bond.rowsOf (Tie.halfAt T g) c l, value p w = clip (if g then T.pair.bare else T.model.shape) x) :
    Holds (comparesAnyOnce g) rowsUnder (fun c l => some (e · c l)) (fun x w => ∀ p, ∀ v ∈ w p, OfTheTold g x p (value p v)) errorOfABond := fun q a ha => by
  have own {c l} : ∀ w ∈ some (e · c l), ∃ x ∈ rowsUnder c l, ∀ p, ∀ v ∈ w p, OfTheTold g x p (value p v) := by
    rintro _ ⟨⟩; exact ⟨_, rfl, fun p v m => let ⟨u, x, k, z⟩ := under p c l v m; .inl ⟨x, (if_pos ⟨u.1, nofun⟩).trans k, z⟩⟩
  rcases isEmpty_or_nonempty (BondedOnce g × Bond.Given × Tag × Bytes) with _ | ⟨⟨some⟩⟩
  · refine le_trans (MeasureTheory.lintegral_mono (g := 0) fun h => ?_) (MeasureTheory.lintegral_zero.trans_le zero_le)
    simp only [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
    refine (ManyProofsKit.ep_bind_zero fun ⟨⟨⟨_, _⟩, f⟩, _⟩ => ManyProofsKit.ep_pure_zero fun k => k.2 ?_).le
    cases f; swap; · exact isEmptyElim ‹BondedOnce g × Bond.Given × Tag × Bytes›
    cases of_decide_eq_true k.1; exact own
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (bonds q 0 _ (a.bind fun x => let f := x.2.getD some; .done (order g x.1, f.2.1.1, f.2.1.2.1, (f.1, f.2.1.2.2.1, f.2.2), f.2.1.2.2.2)) (ManyProofsKit.qb_bind (n := 0) ha fun _ => trivial) .done fun _ => trivial)
  simp only [bind, pure, ManyProofsKit.log_map, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  refine ep_bind_le fun ⟨⟨⟨c, c'⟩, f⟩, l⟩ => ManyProofsKit.ep_pure_le fun bad => ?_
  obtain ⟨ok, no⟩ := bad
  rcases f with _ | ⟨⟨b, formed⟩, ⟨p, o, π, ev⟩, stamp⟩; · cases of_decide_eq_true ok; exact absurd own no
  simp only [comparesAnyOnce, Bond.passes, evaluate_bind, evaluate_pure, through_evaluate_bind, DeterministicOracleAlgorithm.evaluate, Bool.and_eq_true] at ok
  have z : π.1.safeguardCommitment = (order g (c, c')).2 := by
    have := ok.2.1; simp only [Bonded.bitCheckOnce, BitCheck.underRule, evaluate_underRule, Paths.bitCheckOnce, evaluate_bind, evaluate_pure, decide_eq_true_eq] at this; exact this.2
  simp only [Option.getD_some, through_evaluate_bind, ok.1]
  refine ⟨(congrArg (fun d => (b.bitCheckOnce.check (_, d) p o (π, stamp)).evaluate h) z).trans ok.2.1, _, rfl, ?_⟩
  rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; refine no ?_
  obtain ⟨⟨told, mine⟩, x, mx, y, my, eq⟩ := k _ (if_pos z) ok.2.2
  rintro _ ⟨⟩; refine ⟨_, rfl, fun p v m => .inr ⟨b, ?_⟩⟩
  obtain ⟨u, x', k, z⟩ := under p _ _ v m
  obtain ⟨f, r, said⟩ := (show Tie.Under b.plan.files.schedules b.plan.files.layout b.plan.part g c' l by cases g <;> exact mine).one u; obtain ⟨⟨s1, s2, s3, -⟩, s4⟩ := Layout.bytes_apart r
  rw [← Cards.Rooted.rows_same f s1 s2 s3] at k
  have fits := (bonded b).2.2
  refine ⟨⟨by cases g <;> exact r, said⟩, ?_⟩
  cases g
  · obtain rfl : x = x' := Option.mem_unique mx k
    obtain ⟨t, all, word⟩ := of_decide_eq_true fits
    replace eq : Equal b.root.pairs (value p v) y := (congrArg₂ (Equal b.root.pairs) (z.trans (rows_clip (h := p.files.schedules.model) (Cards.Rooted.rows_same f s1 s2 s3 ▸ k))).symm (rows_clip my)).mp eq
    exact ⟨y, (if_pos told).trans my, t, fun d => carries_ok eq (each all rfl d), fun n => congrArg ZMod.val (terms_ok eq (word.resolve_left n) ok_zero)⟩
  · obtain rfl : y = x' := Option.mem_unique my k
    obtain ⟨t, all⟩ := of_decide_eq_true fits
    rw [show b.schedules.pair.bare = p.files.schedules.pair.bare from congrArg₂ ([·, ·]) (congrArg₂ (fun (C : Code) t => C.len - t - 1) s1 s3) (congrArg₂ (· - · - 1) s2 (asked_inj s4).2)] at eq
    replace eq : Equal b.root.pairs x (value p v) := z ▸ eq
    exact ⟨x, (if_pos told).trans mx, t, all.length_eq, fun d => let ⟨p, q⟩ := each all ⟨rfl, rfl⟩ d; (carries_ok eq.swap p).tensors q⟩
theorem holdsOnce {W : Picked → Type} {e : ∀ p, Reader (W p)} {value : ∀ p, W p → Rows} (under : ∀ p c l, ∀ w ∈ e p c l, let T := p.files.schedules
      Tie.Under T p.files.layout p.part g c l ∧ ∃ x ∈ Bond.rowsOf (Tie.halfAt T g) c l, value p w = clip (if g then T.pair.bare else T.model.shape) x) :
    Holds (comparesAnyOnce g) rowsUnder (fun c l => some (e · c l)) (fun x w => (∀ p, ∀ v ∈ w p, OfTheTold g x p (value p v)) ∧ ∃ y, ∀ p, ∀ v ∈ w p, p.laidOut g (value p v) = y) errorOfABond := fun q a ha => by
  have one c l : ∃ y, ∀ p, ∀ v ∈ e p c l, p.laidOut g (value p v) = y := by
    by_cases k : ∃ p v, v ∈ e p c l; swap; · exact ⟨([], 0), fun p v m => (k ⟨p, v, m⟩).elim⟩
    obtain ⟨b, t, n⟩ := k; refine ⟨b.laidOut g (value b t), fun p v m => .symm ?_⟩
    obtain ⟨u', y, k', z'⟩ := under b _ _ t n; obtain ⟨u, x, k, z⟩ := under p _ _ v m
    obtain ⟨f, r, -⟩ := u'.one u; obtain ⟨⟨s1, s2, s3, -⟩, s4⟩ := Layout.bytes_apart r
    have k₀ := k; rw [← Cards.Rooted.rows_same f s1 s2 s3] at k
    obtain rfl : y = x := Option.mem_unique k' k
    refine Prod.ext r (z'.trans (.trans ?_ z.symm))
    cases g
    · exact (rows_clip (h := b.files.schedules.model) k').trans (rows_clip (h := p.files.schedules.model) k₀).symm
    · exact congrArg (clip · y) (show b.files.schedules.pair.bare = p.files.schedules.pair.bare from congrArg₂ ([·, ·]) (congrArg₂ (fun (C : Code) t => C.len - t - 1) s1 s3) (congrArg₂ (· - · - 1) s2 (asked_inj s4).2))
  refine le_trans (MeasureTheory.lintegral_mono fun _ => (PMF.toOuterMeasure _).mono ?_) (holds under q a ha)
  exact fun z bad => ⟨bad.1, fun k => bad.2 fun w m => let ⟨x, u, v⟩ := k w m; ⟨x, u, v, Option.some.inj m ▸ one _ _⟩⟩
end Once.Bonds
/-- With their own bytes the files that klo takes are among these, and under BLAKE2b the check is klo's. -/
theorem Once.anyBond_atTheProgram (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) (guard) (root : Bond.Root) {texts'} (read' : papers texts' = .ok (root.papers, true))
    (taken : ∃ said ∈ Bond.statement statement tokens setup.schedules setup.layout, Speaks guard root said ∧ Listed.listed (root.on setup.schedules guard) root.proofs ∧ hashed guard texts' setup.schedules root)
    (carries : guard → root.papers.index.carried = setup.schedules.index.carried) (formed : root.FormedOnce setup.schedules guard) {told own given}
    (yes : (comparesOnce setup (some root) guard told own given).evaluate blake2b = true) :
    ∃ bond : BondedOnce guard, bond.1.plan.files = setup.toPublicFiles ∧ bond.1.root = root ∧ bond.1.half = root.half guard ∧ (comparesAnyOnce guard told own (some (bond, given))).evaluate blake2b = true := by
  let T := setup.schedules
  obtain ⟨said, stated, speaks, taken⟩ := taken
  obtain ⟨plan, files, rfl, ⟨rfl, rfl⟩, tie⟩ := Final.anyFiles_atTheProgram setup read
  replace yes : (Bond.passes (root.bitCheckOnce T plan.setup.layout guard plan.setup.kernel.bareKinds id) (order guard (told, own)) (given.1.1, given.1.2.1, (given.1.2.2.1, given.2), given.1.2.2.2)).evaluate blake2b = true := yes
  have ok : (root.ahead T plan.setup.layout guard ()).isSome := by
    by_contra n; simp only [Bond.passes, Root.bitCheckOnce, BitCheck.underRule, if_neg n] at yes; cases yes
  let b : Bonded guard := ⟨plan, root, texts', read', ⟨ok, taken⟩, said, ⟨_, _, read, stated⟩, (root.half guard).frame, (root.half guard).bound, root.papers.describe, by rintro rfl; exact decide_eq_true_iff.symm,
    by rintro rfl z; exact (speaks rfl z).elim, carries⟩
  have e : b.schedules = { root.on T guard with indexFrame := if guard then T.indexFrame else root.papers.indexFrame } := by unfold Bonded.schedules; rw [files]; cases guard <;> rfl
  have k := Bool.and_eq_true_iff.1 taken.2; have l := (of_decide_eq_true k.2).1; have fits := (Proof.bonded b).2.2
  have mine : b.own = Tie.halfAt T guard := congrArg (Tie.halfAt ·.schedules guard) files
  have once : (Tie.onceTest b.own).evaluate blake2b = true := mine ▸ Tie.once_blake (by have := tied_once plan.named guard; cases guard <;> exact this)
  refine ⟨⟨b, by unfold Bonded.FormedOnce Bonded.kernel; rw [e]; exact formed⟩, files, rfl, rfl, ?_⟩
  simp only [comparesAnyOnce, Bonded.tieOnce, once, Bonded.tie, e, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, Tie.hex_blake, List.forall_mem_map]
  refine ⟨⟨⟨tie, ⟨by cases guard <;> exact l, .trans (by cases guard <;> rfl) (Tie.first_blake (Bool.and_eq_true_iff.1 k.1).1), .trans (by cases guard <;> rfl) (Tie.first_blake (Bool.and_eq_true_iff.1 k.1).2), ?_, trivial⟩, fun x m => ?_⟩, trivial⟩, ?_⟩
  · cases guard; exacts [(of_decide_eq_true (of_decide_eq_true fits).1).1, (of_decide_eq_true (of_decide_eq_true fits).1.1).2 true]
  · cases m
  · unfold Root.bitCheckOnce at yes; rw [ok] at yes
    have (P : Papers) (e : P = { root.on T guard with indexFrame := if guard then T.indexFrame else root.papers.indexFrame }) (f) (e' : f = (bif guard then T.guard else T.model).indexFrame) : let B := P.guarded (root.meaning T guard)
        (Bond.passes ((Paths.bitCheckOnce (B.relinked plan.setup.kernel.bareKinds id ()) (B.takeOnce (fun _ => f) guard) fun stamp => let key := B.onceKey guard stamp; bif guard then (none, key) else (key, none)).underRule endRule) (order guard (told, own))
          (given.1.1, given.1.2.1, (given.1.2.2.1, given.2), given.1.2.2.2)).evaluate blake2b = true := by subst e e'; exact yes
    exact this _ e _ (by rw [mine]; cases guard <;> rfl)
end
end KL.Final
