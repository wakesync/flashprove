-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootMore.lean: under a root, statement 2, the bar, the programs, and the errors in numbers. -/
import KL.FinalRootNamed
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal Classical
/-- A twin whose texts pass beside two setups with one program for the weights, as rooms have, is checked alike beside both. -/
theorem twinTo_eq {setup other : Setup} {root : Bond.Root} (model : setup.schedules.model = other.schedules.model) (taken : TakesRoot setup root) (taken' : TakesRoot other root) : twinTo setup root = twinTo other root := by
  have e : root.on setup.schedules false = root.on other.schedules false := by simp only [Root.on, model]; rfl
  unfold twinTo compares Cards.Rooted.check; simp only [Option.elim_some]; unfold Root.check Root.bitCheck relinkedBitCheck Root.meaning Root.meant
  rw [show (before _ _ _ _ (root.rest setup.schedules setup.layout false)).isSome = true from taken, show (before _ _ _ _ (root.rest other.schedules other.layout false)).isSome = true from taken', e, model]
/-- klo answers as the twin's check does under BLAKE2b, and a yes gives its checks of the texts. -/
theorem twin_atTheProgram (setup : Setup) (root : Bond.Root) (told own) : (∀ log files, Rooted.verifier setup.schedules setup.layout (some root) false log told own files = (twinTo setup root told own (files.given false told own)).evaluate blake2b) ∧
    ∀ hash given, (twinTo setup root told own given).evaluate hash = true → TakesRoot setup root := by
  refine ⟨fun _ _ => compares_eq .., fun h x yes => by_contra fun n => ?_⟩
  replace yes : (Bond.passes (root.bitCheck setup.schedules setup.layout false setup.kernel.bareKinds id) (order false (told, own)) x).evaluate h = true := yes
  simp only [Bond.passes, BitCheck.underRule, if_neg (show ¬(before ..).isSome = true from n), through_evaluate_bind, evaluate_underRule] at yes; cases yes
/-- **Shown verdicts agree too**, with the stock safeguard or under statements with one part on the safeguard. -/
theorem rootFixesTheVerdicts {setup other : Setup} {root root'} (one : OneRoot setup other root root') (named : ¬root.alone) {rows} {weights : setup.Weights} {weights' : other.Weights} (a : OfTheRoot setup root rows weights) (b : OfTheRoot other root' rows weights')
    (function : OneFunction setup other) (frame : setup.schedules.guard.frame = other.schedules.guard.frame) (noCollision : let x := reading setup.schedules setup.layout true; let y := reading other.schedules other.layout true; hexDigest x = hexDigest y → x = y)
    (marks : setup.schedules.terms.marked ∨ setup.longest = other.longest) (same : setup.further = none ∧ other.further = none ∨
      ∃ statement pin texts tokens statement' pin' texts' tokens', setup.Read pin texts statement tokens ∧ other.Read pin' texts' statement' tokens' ∧ setup.part statement = other.part statement')
    (safeguard : setup.Safeguard) (safeguard' : other.Safeguard) (vector : safeguard.1 = safeguard'.1) (prompt output) (taken : setup.WellFormed prompt output ∧ other.WellFormed prompt output) :
    setup.IsVerdict weights safeguard prompt output = other.IsVerdict weights' safeguard' prompt output :=
  have k := (((((rootFixesTheClaims one named a b).2 function).2 _ _ taken).2 frame noCollision).2 marks _ _ vector)
  statementFixesTheVerdicts setup other same _ _ _ _ k.1 (.inr k.2.2) _ _ taken
/-- **The same for any files**, where the safeguard's commitment fixes the statement's part. -/
theorem toldRows_fixTheVerdicts (one other : Picked) {commitment log} : ∀ told ∈ rowsUnder commitment log, told.Named → ∀ (weights : one.files.Weights) (weights' : other.files.Weights), OfTheTold false told one weights.1 → OfTheTold false told other weights'.1 →
    OneFunction one.files other.files → one.files.schedules.terms.marked ∨ one.files.longest = other.files.longest → ∀ commitment' log', ∀ safeguard ∈ one.safeguard commitment' log', ∀ safeguard' ∈ other.safeguard commitment' log',
      ∀ prompt output, one.files.WellFormed prompt output ∧ other.files.WellFormed prompt output → one.files.IsVerdict weights safeguard prompt output = other.files.IsVerdict weights' safeguard' prompt output := fun _ m named w v a b far mark _ _ s x t y p o taken => by
  have k := ((((toldRows_fixTheClaims one other _ m named w v a b).2 far p o taken).2 _ _ s x t y).2 mark)
  obtain ⟨_, _, c⟩ := one.read; obtain ⟨_, _, d⟩ := other.read
  exact statementFixesTheVerdicts one.setup other.setup (.inr ⟨_, _, _, _, _, _, _, _, c, d, ((Option.ite_none_right_eq_some.1 x).1.one (Option.ite_none_right_eq_some.1 y).1).2.2 rfl⟩) w s v t k.1 (.inr k.2.2) p o taken
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)}
namespace UnderRoot
variable (under : UnderRoot sets) (like : Fin (last + 1))
/-- The token that weights of these rows draw in kits with this kit's function (kitsAgree: in all of them). -/
def nextToken (rows : RootRows (under.root like)) (words : List Token) : Option Token :=
  if found : ∃ weights : Σ kit, (sets kit).Weights, OneFunction ((sets weights.1).setup 0) ((sets like).setup 0) ∧ under.Of _ rows.1 weights.2 then (sets _).nextToken found.choose.2 words else none
abbrev Coins : Type := RootCoins ((sets like).setup (under.room like)) (under.root like)
theorem Proof.drawn (named : ¬(under.root 0).alone) {scoreClass : ℕ} (exact : scoreClass % 7 = 0) (x : RootRows (under.root like)) (p o) : (∃ kit, decide (OneFunction ((sets kit).setup 0) ((sets like).setup 0)) ∧ ∃ w, under.Of kit x.1 w ∧ (sets kit).ValidOutput w (scoreClass :: p) o) →
    ∀ i (hi : i < o.length), under.nextToken like x (p ++ o.take i) = some o[i] := by
  rintro ⟨kit, same, w, of, ⟨r, fit⟩, valid⟩ i hi
  have found : ∃ weights : Σ kit, (sets kit).Weights, OneFunction ((sets weights.1).setup 0) ((sets like).setup 0) ∧ under.Of _ x.1 weights.2 := ⟨⟨kit, w⟩, of_decide_eq_true same, of⟩
  have k := ((under.kitsAgree named found.choose_spec.2 of 0 r).2 (found.choose_spec.1.trans ((of_decide_eq_true same).symm.trans (Proof.moves _ 0 r (under.root 0)).2.2))).1.1
  exact (dif_pos found).trans ((congrFun k _).trans ((validOutput_atExactClass _ _ _ exact p o).1 (valid r fit) i hi))
end UnderRoot
end Sets
/-- **What a true yes gives**: at a class without gaps the tokens of the weights' function, and at the client's bar a reply near its own, in each room that takes the request. -/
theorem Rooms.TrueOf.gives {kinds} {rooms : Rooms kinds} {weights found scoreClass words output reading} (true : rooms.TrueOf weights found (scoreClass :: words) output reading) :
    (scoreClass % 7 = 0 → ∀ position (within : position < output.length), rooms.nextToken weights (words ++ output.take position) = some output[position]) ∧
    ∀ room, (rooms.setup room).WellFormed (scoreClass :: words) output → Entry.Bar (request (scoreClass :: words) output) → Near (rooms.setup room) (weights.at room) (scoreClass :: words) output :=
  ⟨fun exact i hi => let ⟨⟨j, fit⟩, v⟩ := true.1; (congrFun (Proof.agree 0 j weights).1 _).trans ((validOutput_atExactClass _ _ _ exact _ _).1 (v j fit) i hi), fun room fit => validOutput_near _ _ (true.1.2 room fit)⟩
/-- The errors for a site, up to 2^64 queries: a query counts twice, a check once, and the twin once. -/
theorem errorsUnderRoot_le {queries checks : ℕ} (asked : queries < 2 ^ 64) (few : checks ≤ 2 ^ 15) : let bound (check rest : ℝ≥0∞) := 2 * queries / 2 ^ 128 + checks * check + rest
    withTwin errorForMany queries checks ≤ bound (23 / 2 ^ 124) (29 / 2 ^ 124) ∧ withTwin Rooms.errorForMany queries checks ≤ bound (23 / 2 ^ 124) (33 / 2 ^ 124) ∧
    withTwin Sets.errorForMany queries checks ≤ bound (47 / 2 ^ 125) (30 / 2 ^ 124) ∧ errorAtAnySites 1 queries checks ≤ bound (15 / 2 ^ 123) (26 / 2 ^ 123) := by
  have c {n m : ℕ} (le : n ≤ m) : collisionError n ≤ collisionError m := Rooted.grows.2 le
  have a : collisionError (queries + 1 + checks * 2 ^ 49) ≤ collisionError (2 ^ 65) := c (by omega); have b : collisionError (queries + 1 + 1 * 2 ^ 49) ≤ collisionError (2 ^ 64 + 2 ^ 49) := c (by omega)
  have b' : collisionError (queries + 1 + 2 ^ 49) ≤ collisionError (2 ^ 64 + 2 ^ 49) := c (by omega); have d : collisionError queries ≤ collisionError (2 ^ 64) := c asked.le
  simp only [withTwin, errorAtAnySites, withAnyTwin, errorForAnyFiles, errorOfABond, soundnessError, Rooms.errorForMany, Rooms.collisions, Sets.errorForMany, errorForMany, stringError, setupError]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | grw [a, b, d] | grw [a, b', d]
  all_goals
    unfold collisionError; rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    push_cast; ring_nf; linarith
end KL.Final
