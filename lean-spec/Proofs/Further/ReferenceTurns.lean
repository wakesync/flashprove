-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.OwnSlots
import Proofs.Extra.EqualBonds
import Proofs.Further.ReferenceDesk

/-! Requests and bonds on one log, under commitments that are named at any time. -/

set_option maxRecDepth 20000
noncomputable section
namespace KL.Guarded
open FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open scoped ENNReal NNRat Classical
theorem leafyAt {p : ℕ} [Big p] {I : Type} {S : I → Guarded p} {m wide z Knows y Sees more Known} {round total : ℚ≥0} (c : ∀ i, (S i).Vouched round total) (o : OnceStamps S z Knows y Sees more Known)
    (batch : ∀ i, ∀ t ∈ z i, (S i).Formed) (i) : Leafy (sealedOnce S m wide z Knows y Sees i).protocol := by
  have r := Guarded.Vouched.regular (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (m i) (c i)
  have a := r.model.rounds; have b := (r.safeguard _ rfl).rounds
  have one g direct (old : ∀ s o, Rounds.RegularTrees (direct s o)) s u : (roundsBy ((S i).halfAt g) (y i g) direct s u).RegularTrees := by
    cases e : y i g; · exact old s u
    show Rounds.RegularTrees (ite ..); split; swap; · trivial
    unfold System.onceRounds; split; swap; · trivial
    intro found
    obtain ⟨-, v, e, c, -⟩ := Programs.FormedOnce.calm (S := (S i).halfAt g s) (by have := (o.formed i g _ e).1; cases g <;> exact this) _ (Iop.isSecond u) _
    dsimp only; rw [e]; exact (c.regular (bound := ⊤) (errors := []) (System.low _ _ _) nofun).trees
  refine ⟨⟨⟨(a false).1, (a false).2.1, one false _ (a false).trees.2.2⟩, by rintro _ ⟨⟩; exact ⟨(b false).1, (b false).2.1, one true _ (b false).trees.2.2⟩, fun s u x w => ?_⟩, (a true).trees, by rintro _ ⟨⟩; exact (b true).trees⟩
  show Rounds.RegularTrees (Option.elim (z i) _ _)
  cases e : z i; · exact ((r.online u).2 ..).trees
  show Rounds.RegularTrees (ite ..); split; swap; · trivial
  obtain ⟨-, v, e, c, w⟩ := (batch i _ e).calm _ (Iop.isSecond u) _
  exact e ▸ (c.regular' (bound := ⊤) (errors := []) (fun j => (Pair.work_le _ _ j).1.trans (by omega)) w nofun).trees
end KL.Guarded

namespace KL.AnyFiles
open KL.OneLog KL.Visit FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open scoped Classical ENNReal
/-- The later log shows under the digest what the first shows. -/
def Near (X : Compiler.Bytes → List Dig) (d : Commitment) (log later : QueryLog) : Prop :=
  ∃ L H, Game.Good X H ∧ L <:+ H ∧ preimage log = preAt L ∧ preimage later = preAt H ∧ pre (digOfDigest d) H = pre (digOfDigest d) L
abbrev Asked {A} (B : BitCheck A) : Type := List Token × List Token × B.ClientFiles × B.Evidence
abbrev Heard {A} (B : BitCheck A) : Type := List (List Token × Bool) × (ℕ → Option B.Reading)
def Misread {A} (B : BitCheck A) (right : QueryLog → Commitment × A → List Token → List Token → B.Reading → Prop) (log : QueryLog) (c : Commitment × A) (x : Asked B) (s : Heard B) : Prop :=
  ∃ p, (p, true) ∈ s.1 ∧ ∃ r ∈ s.2 (B.slot x.2.2.1), ¬ right log c p x.2.1 r

def Misled {A A'} (B : BitCheck A) (B' : BitCheck A') (right : QueryLog → Commitment × A → List Token → List Token → B.Reading → Prop) (right' : QueryLog → Commitment × A' → List Token → List Token → B'.Reading → Prop) (X : Compiler.Bytes → List Dig) (told : List Commitment) (ids : Commitment → Commitment × A') (log : QueryLog)
    (r : List ((((Commitment × A) × Asked B) ⊕ Commitment × Asked B') × (Heard B ⊕ Heard B'))) : Prop :=
  ∀ later, (∀ e ∈ told, Near X e log later) → (∃ x s, (.inl x, .inl s) ∈ r ∧ Misread B right later x.1 x.2 s) ∨ ∃ x s, (.inr x, .inr s) ∈ r ∧ Misread B' right' later (ids x.1) x.2 s

theorem twoDesks {A A' C State : Type} {B : BitCheck A} {B' : BitCheck A'} {X X' round total tests tests' Fine v right right' k t string price}
    (d : Desk X round total tests Fine B v right) (d' : Desk X' round total tests' Fine B' v right') (sub : ∀ x, X' x ⊆ X x) (few : ∀ x, (X x).length ≤ k)
    (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) (le : tests ≤ tests') (cost : tests' * round + (7 * round + 5 * total) ≤ price)
    (one : C → Commitment) (told : C → List Commitment) (count : ∀ c, (told c).length ≤ 7 + t) (ids : C → Commitment → Commitment × A') {cq pq n : ℕ}
    {committer : Game.Alg (C × State)} (hc : committer.QueryBound cq) {party : State → AdaptiveParty (((Commitment × A) × Asked B) ⊕ Commitment × Asked B') (Heard B ⊕ Heard B')} (hp : ∀ s, (party s).Bound pq n) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.2).interact (amid (fun x => B'.answer v (ids a.1.1 x.1) x.2) fun x => B.answer v x.1 x.2)).bind fun r =>
      .done (Misled B B' right right' X' (one a.1.1 :: told a.1.1) (ids a.1.1) a.2 r)) {p | p}
      ≤ 2 * ((cq + pq : ℕ) * round + n * price) + string + collisionErrorAt (k + t) (cq + pq + n * 2 ^ 49) + 1 / 2 ^ 250 := by
  obtain ⟨b, plain, bX, bR, bT, k₁⟩ := d; obtain ⟨b', plain', bX', bR', bT', k₂⟩ := d'
  let Z (i : Bool) := bif i then b' else b
  let run (c : C) := amid (fun x : Commitment × Asked B' => plain' (ids c x.1) x.2) fun x : (Commitment × A) × Asked B => plain x.1 x.2
  have bound i : (Z i).Z.bound = round := by cases i; exacts [bR, bR']
  have caps i : (checkLabels.map (Z i).T).sum = 7 * round + 5 * total := by cases i; exacts [bT ▸ labelCap_sum .., bT' ▸ labelCap_sum ..]
  have p := Visit.games Z (Y := fun x => X x ++ (List.range t).map fun i => digAt x (32 * (8 + i))) (k := k + t)
    (by rintro (_ | _) x y m; exacts [List.mem_append_left _ (bX ▸ m), List.mem_append_left _ (sub x (bX' ▸ m))]) (fun x => le_max_of_le_right (by simpa using few x)) rare (fun c => one c :: told c)
    (fun c x i lt => by
      by_cases low : i < 8; · exact digAt_mem _ low
      have := count c
      exact extra_mem (List.mem_append_right _ (List.mem_map.2 ⟨i - 8, List.mem_range.2 (by simp at lt; omega), by rw [Nat.add_sub_cancel' (by omega)]⟩)))
    (fun _ => List.cons_ne_nil _ _) (V := 2 ^ 49) (A := fun _ => price) (answer := run) (Won := fun c => Misled B B' right right' X' (one c :: told c) (ids c)) hc hp (fun c x => ?_) ?_
  · refine (endRule_rare.prob (fun h e => ?_) _).trans (add_le_add (p.trans_eq ?_) le_rfl)
    · have same c x : (amid (fun x : Commitment × Asked B' => B'.answer v (ids c x.1) x.2) (fun x : (Commitment × A) × Asked B => B.answer v x.1 x.2) x).evaluate h = (run c x).evaluate h := by
        obtain x | x := x <;> simp only [run, amid, evaluate_bind, evaluate_pure, (k₁ ..).1 h e, (k₂ ..).1 h e]
      have all c (P : AdaptiveParty _ _) : (P.interact (amid (fun x : Commitment × Asked B' => B'.answer v (ids c x.1) x.2) fun x : (Commitment × A) × Asked B => B.answer v x.1 x.2)).run h = (P.interact (run c)).run h := by
        induction P with
        | «stop» => rfl
        | query x n ih => exact ih _
        | sample m n ih => exact congrArg (PMF.bind _) (funext ih)
        | send x n ih => simp only [AdaptiveParty.interact, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, same, ih]
      simp only [ManyProofsKit.run_bind, all]
    · simp only [bound, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  · obtain x | x := x
    · refine ⟨FewAlg.queryBound (Q := Any) ((k₁ ..).2.1.bind (fun _ _ => trivial) le_rfl), fun i h H good _ l => ?_⟩
      simp only [run, amid, asks_bind, asks_pure, List.append_nil] at l ⊢
      exact ((k₁ ..).2.2.1 _ (bound i).le h H good l).trans ((add_le_add (mul_le_mul_left (Nat.cast_le.2 le) _) (caps i).le).trans cost)
    · refine ⟨FewAlg.queryBound (Q := Any) ((k₂ ..).2.1.bind (fun _ _ => trivial) le_rfl), fun i h H good _ l => ?_⟩
      simp only [run, amid, asks_bind, asks_pure, List.append_nil] at l ⊢
      exact ((k₂ ..).2.2.1 _ (bound i).le h H good l).trans ((add_le_add le_rfl (caps i).le).trans cost)
  · intro h c log sent qs H ended fine lg won
    have first i := ended i _ (.head _)
    obtain ⟨later, e, last⟩ := lastLog (first false).good (first false).of
    have g : Game.Good X H := bX ▸ (first false).good
    have g' : Game.Good X' H := bX' ▸ (first true).good
    obtain ⟨x, s, m, bad⟩ | ⟨x, s, m, bad⟩ := won later fun z mz => by
      obtain ⟨L, s, u, k⟩ := (ended true z mz).first
      refine ⟨L, H, g', s, u, e, ?_⟩
      cases q : pre (digOfDigest z) H with
      | none => exact (Option.eq_none_iff_forall_ne_some.2 fun y w => by rw [g'.pre (s.subset (pre_some w))] at q; cases q).symm
      | some y => exact ((g'.mono s).pre (k _ (pre_some q))).symm
    all_goals
      obtain ⟨_, a, u⟩ := List.mem_map.1 m; obtain ⟨rfl, u⟩ := Prod.mk.inj u
      have l := lg _ a
      simp only [run, amid, asks_bind, asks_pure, List.append_nil, evaluate_bind, evaluate_pure] at l u
      cases u
    exacts [⟨false, (k₁ ..).2.2.2 h _ H later (last g) fine l bad⟩, ⟨true, (k₂ ..).2.2.2 h _ H later (last g') fine l bad⟩]
end KL.AnyFiles
attribute [local irreducible] KL.AnyFiles.Desk

namespace KL.Final.Once.Bonds
open KL.Klv KL.Main KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Final.Proof AnyFiles Guarded
open scoped ENNReal Classical
variable {g : Bool}
theorem desk : Desk (places Tie.spelled) (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)) 193 (fun g => Fine (pieceOf g)) (joined g) ([·]) fun log c _ _ r => ∀ u ∈ r.2, u.isSome → Final.Proof.Shown r.1 c.1 c.2 log := by
  let A (b : Bonded g) := Paths.bitCheckOnce (b.kernel.relinked b.plan.setup.kernel.bareKinds id ()) (b.kernel.takeOnce (fun _ => b.own.indexFrame) g) fun stamp => let key := b.kernel.onceKey g stamp; bif g then (none, key) else (key, none)
  have all := roster.deskAll (leafyAt (fun q => (bonded q.1.1).1.onceTagged _) onceStamps fun _ _ e => (Option.some_ne_none _ e.symm).elim) (variants := ([·])) (n := 1) (fun _ => le_rfl) brief (tests := 193) (by norm_num) (·.1.1.tieOnce)
    (fun q => Counted.step (tie_few _) (fun _ _ => Counted.step (Tie.onceTest_few (briefOf _)) (fun _ _ => Counted.done trivial) le_rfl) (by omega)) (fun q _ _ x y k => have o := opens x y; ⟨(knows _ o.1.1 o.1.2).1 k, fun _ _ => o.2⟩)
    (F := (joined g).ClientFiles) (A := Commitment) (fun c _ => c) (fun π => (π.1, fun _ => π.2.2)) (·.2.1) (fun π r => ((π.1.1, r) : (joined g).Reading)) (shared := (joined g).shared) (slot := fun π => number ((π.2.1.1.client.drop 1).take 4))
    (check := fun c p o π => do pure ((← π.1.1.tieOnce) && (← (A π.1.1).check (c.1, π.2.1.1.safeguardCommitment) p o π.2)))
    (read := fun c s e => do let t ← s.1.1.tieOnce; let r ← (A s.1.1).read c s.2 e; pure fun slot => some (s.1.1, if s.2.1.1.safeguardCommitment = c.2 then some (if t then r slot else none) else none))
    (IsRight := fun log c _ _ r => ∀ u ∈ r.2, u.isSome → Final.Proof.Shown r.1 c.1 c.2 log) (fun π => congrArg (fun x : ProofFiles => number ((x.client.drop 1).take 4)) (Eq.refl π.2.1.1)) (fun h c p o π => ?_) (fun h c π y slot => ?_)
    fun ⟨c, c'⟩ log ⟨⟨b, _⟩, _⟩ _ _ r w a t k u m z => ?_
  · exact Desk.offRule (A := joined g) all fun h k => by
      simp only [Bonded.bitCheckOnce, BitCheck.underRule, evaluate_bind, evaluate_pure, evaluate_underRule, k]; exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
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
end KL.Final.Once.Bonds

namespace Proofs.Further.Reference
open KL KL.Final KL.Final.Once KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Proofs.Core AnyFiles
open scoped ENNReal Classical
theorem leafy (q) : Leafy (Brought.member Brought.chair Brought.program q).protocol :=
  have ok' := (Brought.placed · |>.toSeated)
  Guarded.leafyAt (S := Brought.system Brought.chair) (fun q => Keyed.Brought.tagV ((Keyed.Brought.formed ok' q.1.1).onceTagged _) _ ((Keyed.Brought.vouched ok' q.1.1).onceTagged _)) (Brought.onceStamps Brought.placed)
    (fun q _ _ => Keyed.Brought.tagF ((Keyed.Brought.formed ok' q.1.1).onceTagged _) _) q

theorem desk {A} (told : A → List Commitment) : Desk (places Keyed.Brought.more) (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)) 138 (fun g => Final.Proof.Fine (pieceOf g)) (ownBitCheck A) ([·])
    fun log c p o r => TrueUnder (A := A) (·.weights c.1 log) (told c.2, (·.safeguard · log)) p o r := by
  have all := (Brought.roster (P := Brought.program) Brought.placed rfl).deskSome leafy (variants := ([·])) (n := 1) (fun _ => le_rfl) (Brought.brief (P := Brought.program) Brought.placed rfl) (tests := 138) (by norm_num)
    (tie ·.1.1.1.1) (fun q => Brought.tie_few _) Brought.opensAt
    (F := (ownBitCheck A).ClientFiles) (A := A) (fun c π => (c.1, (only π).2.2.2.1.safeguardCommitment)) (Brought.who <| only ·) (only · |>.2.2.2)
    (fun π r => (⟨(only π).1, (only π).2.2.2.1.safeguardCommitment, r.map (·.map ((only π).2.1.1, ·))⟩ : (ownBitCheck A).Reading)) (shared := (ownBitCheck A).shared) (slot := fun π => number (((only π).2.2.2.1.client.drop 1).take 4))
    (check := fun c p o π => do pure ((← tie (only π).1) && (← ((only π).1.1.files.outer.check false c.1 p o (only π).2).run).isSome))
    (read := fun c s e => do
      let t ← tie s.1
      let r ← (s.1.1.files.outer.bitCheckSome false).read (c.1, s.2.2.2.1.safeguardCommitment) s.2 e
      pure fun slot => some ⟨s.1, s.2.2.2.1.safeguardCommitment, some (if t then r slot else none)⟩)
    (IsRight := fun log c p o r => TrueUnder (A := A) (·.weights c.1 log) (told c.2, (·.safeguard · log)) p o r) (fun π => congrArg (fun x : ProofFiles => number ((x.client.drop 1).take 4)) (Eq.refl (only π).2.2.2.1)) ?_ ?_ ?_
  · exact Desk.offRule (A := ownBitCheck A) all fun h k => by
      simp only [ownBitCheck, Once.bitCheckOfAnyFiles, PublicFiles.onceBitCheckSome, PublicFiles.onceVerify, BitCheck.underRule, evaluate_bind, evaluate_pure, evaluate_underRule, k]; exact ⟨fun _ _ _ _ => trivial, fun c x y => funext fun slot => congrArg (fun u : ℕ → Option (x.1.1.files.Places × ℕ) =>
        (some ⟨x.1, x.2.2.2.1.safeguardCommitment, some (if (tie x.1.1).evaluate h = true then u slot else none)⟩ : Option (ownBitCheck A).Reading))
        (rule_idle ((x.1.1.files.outer.bitCheckSome false).read (c.1, x.2.2.2.1.safeguardCommitment) x.2 y) k)⟩
  · rintro h c p o (π | x); swap; · exact x.elim
    dsimp only [Core.only, Sum.elim_inl, id]
    simp only [evaluate_bind, evaluate_pure, tie_who]
    change ((tie π.1).evaluate h && _) = _
    cases t : (tie π.1).evaluate h; · exact (Bool.false_and _).trans (Bool.false_and _).symm
    exact congrArg (true && Option.isSome ·) ((Brought.checkedAt π t).1 ..).symm
  · rintro h c (π | x) e slot; swap; · exact x.elim
    dsimp only [Core.only, Sum.elim_inl, id]
    simp only [evaluate_bind, evaluate_pure, tie_who]
    refine congrArg (fun x => some (⟨π.1, π.2.2.2.1.safeguardCommitment, x⟩ : (ownBitCheck A).Reading)) ?_
    rw [if_pos True.intro, Option.map_some]
    refine congrArg some ?_
    change (if (tie π.1.1).evaluate h = true then _ else _) = _
    by_cases t : (tie π.1.1).evaluate h = true; swap; · rw [if_neg t, if_neg t]; rfl
    rw [if_pos t, if_pos t, (Brought.checkedAt π t).2.2]
    simp only [Paths.Outer.bitCheckSome, evaluate_bind, evaluate_pure]
    rfl
  · rintro c log (π | x) p o r w a b k; swap; · exact x.elim
    have e := Brought.found (x := π.1.1) |>.1 b.1 ((Brought.extracted (Brought.who π)).1 a)
    refine ⟨w, e, (Brought.extracted (Brought.who π) (c := default) (log := [])).2.2 b.2, fun _ q _ => ?_⟩
    obtain ⟨u, z, rfl⟩ := Option.map_eq_some_iff.1 q; obtain ⟨t, s, b, k⟩ := k u z
    refine ⟨s, Brought.found (x := π.1.1) |>.2 t ((Brought.extracted (Brought.who π)).2.1 b), fun _ q => ?_⟩
    obtain ⟨v, z, rfl⟩ := Option.map_eq_some_iff.1 q; exact (Final.Proof.right_iff ..).1 (k v z)

end Proofs.Further.Reference
