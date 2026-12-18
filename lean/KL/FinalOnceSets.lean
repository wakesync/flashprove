-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSets.lean: statements 1 to 3 for several kits of rooms on one commitment to the weights, under keys for batches and one-time files. After KL/FinalKeyedSets. -/
import KL.FinalKeyedSets
import KL.FinalOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Cards KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- The bit check opens all slots, or some. -/
def Rooms.readUnderKeys {kinds} (rooms : Rooms kinds) (every : Bool) (commitments : Ids) (shared : rooms.KeyedProof) (evidence : List Bytes) : DeterministicOracleAlgorithm (ℕ → Option rooms.bitCheck.Reading) :=
  bif every then rooms.onceBitCheck.read commitments shared evidence else rooms.onceBitCheckSome.read commitments shared evidence
/-- As Rooms.heard, under a key. -/
@[reducible] def Rooms.heardUnderKeys {kinds} (rooms : Rooms kinds) (every : Bool) : BitCheck where
  ClientFiles := rooms.KeyedProof
  Shared := rooms.KeyedProof
  Evidence := List Bytes
  Reading := Option (Option rooms.bitCheck.Reading)
  shared := rooms.onceBitCheck.shared
  slot := rooms.onceBitCheck.slot
  check commitments := rooms.onceVerify commitments.1
  read commitments shared evidence := do
    let readings ← rooms.readUnderKeys every commitments shared evidence
    pure fun slot => some (if shared.2.2.1.safeguardCommitment = commitments.2 then some (readings slot) else none)
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- Beside AllFormed: the one-time programs have the form that keys ask, those of a side all have an index or none, one frame names one index, and none is the frame of a batch's. -/
def AllFormedOnce : Prop := AllFormed sets ∧ (∀ kit, (sets kit).FormedOnce) ∧ ∀ kit room kit' room', let setup := (sets kit).setup room; let other := (sets kit').setup room'
  ∀ guard, setup.kernel.hasIndex guard = other.kernel.hasIndex guard ∧ (setup.kernel.hasIndex guard → setup.onceFrame guard ≠ other.indexFrame ∧ ∀ guard', other.kernel.hasIndex guard' → setup.onceFrame guard = other.onceFrame guard' →
    (Guarded.stack setup.kernel guard).once.near = (Guarded.stack other.kernel guard').once.near ∧ (Guarded.stack setup.kernel guard).onceRows = (Guarded.stack other.kernel guard').onceRows)
def onceVerify (commitment : Commitment) (prompt output : List Token) (proof : KeyedProof sets) : Test := (sets proof.1).onceVerify commitment prompt output proof.2
/-- **The argument system under keys.** -/
def onceSystem (prover : KeyedProver sets) : ArgumentSystem := ⟨Weights sets, Unit, fun _ => (), Randomness sets, KeyedProof sets, fun _ _ => none, prover.1, commit sets, prover.2, onceVerify sets⟩
/-- The bit check opens all slots, or some. Each kit's safeguard has a commitment that is told ahead. -/
abbrev onceBitCheck : BitCheck (Fin (last + 1) → Commitment) := Among.bitCheck fun kit => (sets kit).onceBitCheck
abbrev onceBitCheckSome : BitCheck (Fin (last + 1) → Commitment) := Among.bitCheck fun kit => (sets kit).onceBitCheckSome
def onceBitCheckOfKit : BitCheck Unit := ⟨KeyedProof sets, Fin (last + 1), Unit, Fin (last + 1), (·.1), fun _ => 0, fun told => onceVerify sets told.1, fun _ kit _ => pure fun _ => some kit⟩
/-- The prompt's first word is the number of a kit, and the verifier takes proofs of kits with its function alone. -/
def onceSystemByName (prover : KeyedProver sets) : ArgumentSystem :=
  { onceSystem sets prover with verify commitment prompt output proof := if Same sets proof.1 (.ofNat _ (prompt.headD 0)) then onceVerify sets commitment prompt.tail output proof else pure false }
namespace Once
namespace Proof
open Final.Once.Proof
open Final.Keyed.Proof (Brought wider)
open Keyed.Proof (Right someProof each drawn)
variable {A : Type}
def heardAt (every : Bool) (ids : Commitment × A → Fin (last + 1) → Ids) : BitCheck A := ⟨KeyedProof sets, KeyedProof sets, List Bytes, Sets.Reading sets, fun π => ⟨π.1, (sets π.1).onceBitCheck.shared π.2⟩, fun π => (sets π.1).onceBitCheck.slot π.2,
  fun c p o π => onceVerify sets (ids c π.1).1 p o π, fun c π y => (((sets π.1).heardUnderKeys every).read (ids c π.1) π.2 y).bind fun r => .done fun slot => (r slot).map (⟨π.1, ·⟩)⟩
variable {sets}
theorem kin (kept : Kept sets) (formed : AllFormedOnce sets) : Kin (each sets) := by
  refine ⟨Keyed.Proof.kin kept formed.1, fun _ => 192, fun j => ((formed.2.1 j.1).2 j.2).1.2.1, fun i j b => (formed.2.2 i.1 i.2 j.1 j.2 b).1, fun j b _ => ?_,
    fun i j b b' u v e => let k := ((formed.2.2 i.1 i.2 j.1 j.2 b).2 u).2 b' v e; ⟨congrArg (·, Word.point) k.1, k.2⟩, fun i j b u => ((formed.2.2 i.1 i.2 j.1 j.2 b).2 u).1⟩
  obtain ⟨texts, read, apart⟩ := kept; choose _ _ _ read using read
  have := Final.Proof.first (read j.1 j.2); simp only [firstTied, Bool.and_eq_true, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, hashedFirst, List.cons.injEq] at this
  cases b; exacts [this.2.1.1, this.2.1.2.1]
attribute [local irreducible] PublicFiles.outer Rooms.outer
theorem watched (kept : Kept sets) (formed : AllFormedOnce sets) (every) (ids : Commitment × A → Fin (last + 1) → Ids) (aim) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach (heardAt sets every ids) variants (fun c _ => some c) (fun a l => some (a, l)) (Right sets ids aim) keyedErrorForMany := by
  obtain ⟨wide, front, fronts, R, brief, k⟩ := seen (kin kept formed) (fun j => (Final.Proof.checked (each sets j).accepted).1.count.1) fun (c : Commitment) _ => c
  let M := Final.Once.Proof.marked (each sets) fun (c : Commitment) _ => c
  let pick (π : KeyedProof sets) : Brought (each sets) := ⟨⟨π.1, π.2.1.1.1⟩, (π.2.1.1.2, π.2.1.2), π.2.2⟩
  let keep (π : KeyedProof sets) (l : List (ℕ × ℕ)) : Bool := !every || (l.map (·.1)).Perm (List.range ((sets π.1).files π.2.1.1.1).schedules.slots)
  let mark (π : KeyedProof sets) (r : Option (List (ℕ × ℕ))) (slot : ℕ) : Sets.Reading sets := ⟨π.1, r.map fun l => (((some l).filter (keep π)).bind (·.lookup slot)).map (π.2.1.1, ·)⟩
  let check (c : Commitment × A) (p o) (π : KeyedProof sets) := M.check (ids c π.1) p o (pick π)
  let read (c : Commitment × A) (π : KeyedProof sets) (y) : DeterministicOracleAlgorithm (ℕ → Option (Sets.Reading sets)) := do let r ← M.read (ids c π.1) (pick π) y; pure fun slot => (r slot).map fun x => mark π x.2.1 slot
  have all := R.someSlots Final.Proof.rare few (brief · · · · |>.1) (fields := 1) (fun _ => le_rfl) (F := KeyedProof sets) (A := A) (fun c π => ids c π.1) aim
    (fun π => seat (each sets) (pick π)) (·.2.2.2) mark (shared := (heardAt sets every ids).shared) (check := check) (read := read)
    (e := fun c _ => some c) (e' := fun a l => some (a, l)) (IsRight := Right sets ids aim) (fun h c p o π => (k h (pick π)).1 _ p o)
    (fun h c π y slot => (congrFun (evaluate_bind ..) slot).trans (congrArg (Option.map _) ((k h (pick π)).2 _ y slot))) fun c log π p o r slot k => ⟨_, rfl, _, rfl, fun z => ?_⟩
  · refine (Final.Proof.offRule (A := heardAt sets every ids) all fun h e => ⟨fun c p o π => ?_, fun c π y => ?_⟩).fromOne fun q n _ => (add_le_add_left (summed (by norm_num)) _).trans wider
    · have same c : (sets π.1).outer.check false c p o π.2 = (each sets (pick π).1).outer.check false c p o (pick π).2 := congrArg (· >>= _) (Rooms.Once.Proof.batch_eq _ (formed.2.1 _) ..)
      exact (evaluate_underRule ..).trans (by rw [e]; exact congrArg (fun x : Check Unit => DeterministicOracleAlgorithm.evaluate h (do pure (← x.run).isSome)) (same _))
    have some c y : (sets π.1).outer.readSome c π.2 y = (each sets (pick π).1).outer.readSome c (pick π).2 y := congrArg (· >>= _) (Rooms.Once.Proof.batch_eq _ (formed.2.1 _) ..)
    have flat (r : Option (List (ℕ × ℕ))) (k slot) : ((Option.some (r.getD [])).filter k).bind (·.lookup slot) = (r.filter k).bind (·.lookup slot) := by
      cases r; swap; · rfl
      simp only [Option.getD_none, Option.filter]; split <;> rfl
    let found := Check.at h ((each sets (pick π).1).outer.readSome (ids c π.1) (pick π).2 y)
    have own slot : ((sets π.1).readUnderKeys every (ids c π.1) π.2 y).evaluate h slot = ((found.filter (keep π)).bind (·.lookup slot)).map (π.2.1.1, ·) := by
      rw [show found = Check.at h _ from congrArg (Check.at h) (some ..).symm]
      cases every <;> refine (congrFun (((evaluate_underRule ..).trans (congrArg (DeterministicOracleAlgorithm.evaluate · _) e)).trans (evaluate_bind ..)) slot).trans (congrArg (fun x : Option (List (ℕ × ℕ)) => (x.bind (·.lookup slot)).map (π.2.1.1, ·)) ?_)
      exacts [(show ∀ x : Option (List (ℕ × ℕ)), x = x.filter fun _ => true by rintro (_ | _) <;> rfl) _, whole ..]
    have other slot : (M.read (ids c π.1) (pick π) y).evaluate h slot = .some (⟨(pick π).1, (pick π).2.1.1⟩, if π.2.2.2.1.safeguardCommitment = (ids c π.1).2 then .some (found.getD []) else none, slot) := congrFun (evaluate_bind ..) slot
    refine (through_evaluate_bind ..).trans (.trans (funext fun slot => ?_) (evaluate_bind ..).symm)
    refine (congrArg (fun r : ℕ → Option (Option (Option (sets π.1).bitCheck.Reading)) => (r slot).map (Sigma.mk π.1)) (evaluate_bind ..)).trans (.trans ?_ (congrArg (Option.map fun x => mark π x.2.1 slot) (other slot)).symm)
    refine congrArg (fun x => Option.some (Sigma.mk π.1 x)) ?_
    dsimp only; split; swap; · rfl
    exact congrArg Option.some ((own slot).trans (congrArg _ (flat ..).symm))
  obtain ⟨i, π⟩ := π
  obtain ⟨w, a, b, k⟩ := k z
  have f := Rooms.Proof.finds (sets i) π.1.1.1
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((f _ log).1.symm.trans a)
  refine ⟨w, a', Rooms.Proof.valid ((Final.Proof.relation_iff ((sets i).setup π.1.1.1) _ π.1.1.2 p o).1 b), fun _ m => ?_⟩
  obtain ⟨u, m', rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨s, d, k⟩ := k u m'
  obtain ⟨s, d', rfl⟩ := Option.map_eq_some_iff.1 ((f _ log).2.symm.trans d)
  refine ⟨s, d', fun _ y => ?_⟩
  obtain ⟨x, y', rfl⟩ := Option.map_eq_some_iff.1 y; obtain ⟨l, n, y⟩ := Option.bind_eq_some_iff.1 y'; cases (Option.filter_eq_some_iff.1 n).1
  exact (Final.Proof.right_iff ..).1 (k x (mem_of_lookup y))
theorem always (every) (ids : Commitment × A → Fin (last + 1) → Ids) (h c x y slot) : ∃ r, ((heardAt sets every ids).read c x y).evaluate h slot = some ⟨x.1, r⟩ :=
  ⟨_, (congrFun (through_evaluate_bind ..) slot).trans (congrArg (fun r : ℕ → _ => Option.map _ (r slot)) (evaluate_bind ..))⟩
theorem told (every) (ids : Commitment × A → Fin (last + 1) → Ids) (h c) (x : KeyedProof sets) (y slot) (e : x.2.2.2.1.safeguardCommitment = (ids c x.1).2) :
    ((heardAt sets every ids).read c x y).evaluate h slot = some ⟨x.1, some (((sets x.1).readUnderKeys every (ids c x.1) x.2 y).evaluate h slot)⟩ :=
  (congrFun (through_evaluate_bind ..) slot).trans ((congrArg (fun r : ℕ → Option (Option (Option (sets x.1).bitCheck.Reading)) => (r slot).map fun u => (⟨x.1, u⟩ : Sets.Reading sets)) (evaluate_bind ..)).trans (congrArg (fun r => some (⟨x.1, r⟩ : Sets.Reading sets)) (if_pos e)))
theorem blind {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} (X : Paths.Outer modes) (c) (π : X.Proof) (x) : X.batch c (π.1, π.2.1, { π.2.2.1 with safeguardCommitment := x }, π.2.2.2) = X.batch c π := by
  simp only [Paths.Outer.batch, Paths.Outer.front, Paths.resolve, bind_assoc, pure_bind]; rfl
theorem unseen {kinds} (rooms : Rooms kinds) (every c) (π : rooms.KeyedProof) (y x) : rooms.readUnderKeys every c (π.1, π.2.1, { π.2.2.1 with safeguardCommitment := x }, π.2.2.2) y = rooms.readUnderKeys every c π y := by
  cases every <;> simp only [Rooms.readUnderKeys, cond, Rooms.onceBitCheck, Rooms.onceBitCheckSome, BitCheck.underRule, Paths.Outer.bitCheck, Paths.Outer.bitCheckSome, Paths.Outer.read, Paths.Outer.readSome, blind]
theorem byKit (one : OneFrame sets) (kept : Kept sets) (formed : AllFormedOnce sets) (every : Bool) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) {read}
    (same : ∀ c π y, read c π y = ((sets π.1).readUnderKeys every (c.1, c.2 π.1) π.2 (y π.1)).bind fun v => .done fun slot => (v slot).map (⟨π.1, ·⟩)) :
    VerdictsSoundAdaptiveAtEach { onceBitCheck sets with read } variants (extractor sets) (safeguardExtractor sets) (IsReading sets) ((last + 1) * keyedErrorForMany · ·) := by
  let ids (c : Commitment × (Fin (last + 1) → Commitment)) (kit) : Ids := (c.1, c.2 kit)
  refine Among.follows ((Among.sides (B := heardAt sets every ids) (Right := fun c x p o v => Right sets ids (ids · v.1) c x p o v) (·.1) (fun kit => watched kept formed every ids (ids · kit) few) fun _ _ _ _ _ => id).fromOne fun _ _ _ => by simp)
    (A := { onceBitCheck sets with read }) (fun c x => (⟨x.1.1, x.1.2.1, x.1.2.2.1, { x.1.2.2.2.1 with safeguardCommitment := c.2 x.1.1 }, x.1.2.2.2.2⟩, x.2 x.1.1)) (fun c π => π.2.2.2.1.safeguardCommitment = c.2 π.1)
    (fun r => r.2.join.map (⟨r.1, ·⟩)) (fun h c π y => ⟨fun p o => ?_, rfl, ?_⟩) ?_
  · refine ((evaluate_underRule ..).trans (evaluate_bind ..)).trans ?_
    by_cases e : π.2.2.2.1.safeguardCommitment = c.2 π.1; swap; · exact (decide_eq_false fun z => e z.2).trans (by rw [decide_eq_false e]; rfl)
    rw [decide_eq_true e, Bool.true_and]; dsimp only; rw [← e]
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans (.symm ((evaluate_underRule ..).trans ((evaluate_bind ..).trans rfl)))
  · refine (congrArg _ (same ..)).trans ((through_evaluate_bind ..).trans (funext fun slot => .symm ((congrArg (Option.bind · _) (told every ids h c _ _ slot rfl)).trans ?_)))
    exact congrArg (fun x : DeterministicOracleAlgorithm (ℕ → Option (sets π.1).bitCheck.Reading) => (x.evaluate h slot).map (Sigma.mk (β := fun kit => (sets kit).bitCheck.Reading) π.1)) (unseen (sets π.1) every (c.1, c.2 π.1) ((sets π.1).onceBitCheck.shared π.2) (y π.1) (c.2 π.1))
  · rintro c c' log p o r u m _ ⟨⟩ _ ⟨⟩ k
    obtain ⟨w, a, -, b⟩ := k rfl; obtain ⟨v, a', rfl⟩ := Sets.Proof.lifts one a
    obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨s, d, b⟩ := b _ (Option.join_eq_some_iff.1 n)
    exact ⟨v, a', _, rfl, s, d, b x rfl⟩
theorem binds (prover : KeyedProver sets) : BindsWith (onceSystem sets prover) (extractor sets) keyedError :=
  Among.binds (B := onceSystem sets prover) (A := ⟨_, Unit, fun _ => (), _, Unit, fun _ _ => none, prover.1, (sets 0).commit, fun _ _ _ _ => .done (), fun _ _ _ _ => .done false⟩) (·.1 0) id (fun _ _ => rfl) (fun _ _ _ => Sets.Proof.found.2)
    ((Final.Keyed.Proof.binds ((sets 0).setup 0)).1 prover.1)
end Proof
attribute [local irreducible] PublicFiles.outer Rooms.outer
variable {sets}
section
variable (formed : ∀ kit, (sets kit).FormedOnce)
include formed
/-- **1 and 2** for one proof, at the sum of the errors. The files needn't be kept. -/
theorem soundness (one : OneModel sets) (prover : KeyedProver sets) : let error queries := (last + 1) * keyedError queries
    (SoundForWith (onceSystem sets prover) (extractor sets) (ValidOutput sets) error ∧ BindsWith (onceSystem sets prover) (extractor sets) error) ∧
    ∀ scoreClass, scoreClass % 7 = 0 → SoundAndBinding (behind (onceSystem sets prover) [scoreClass] (nextToken sets)) error := by
  intro error
  let some kit := (Keyed.Proof.someProof (sets := sets) kit).some
  have a : SoundForWith (onceSystem sets prover) (extractor sets) (ValidOutput sets) error := by
    rw [show error = fun q => ∑ _ : Fin (last + 1), keyedError q from funext fun _ => by simp [error]]
    exact Among.sound (B := onceSystem sets prover) (A := fun j => (sets j).onceSystem ((Sets.Proof.idle j).1, fun _ _ _ _ => .done (some j))) (·.1) (Among.move some) (fun _ _ _ π => by rw [Among.move_self]; rfl)
      (fun _ _ _ _ _ _ m v => let ⟨all, m', e⟩ := Sets.Proof.lifts one m; ⟨all, m', Sets.Proof.valid one (e ▸ v)⟩) fun j => (Rooms.Once.soundness (sets j) (formed j) _).1
  have b : BindsWith (onceSystem sets prover) (extractor sets) error := fun a b c d e f g => (Proof.binds prover a b c d e f g).trans (le_mul_of_one_le_left' le_add_self)
  exact ⟨⟨a, b⟩, fun s exact => (behind_sound (A := onceSystem sets prover) (words := [s]) (model := nextToken sets) a fun w p o v => Keyed.Proof.drawn (k := 0) one exact w p o ((validAs_iff one.function 0).2.1 ▸ v)).2 b⟩
end
variable (kept : Kept sets) (formed : AllFormedOnce sets)
include kept formed
/-- **1 and 3 over many proofs, for kits of several functions**: after a yes the output is valid under the function of the proof's kit. The error of 1 doesn't grow with the kits; that of 3 counts once for each. -/
theorem soundnessByKit (one : OneFrame sets) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach (onceBitCheckOfKit sets) variants (extractor sets) (fun _ _ => some ()) (fun weights _ prompt output kit => ValidAs sets kit weights prompt output) keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach (onceBitCheck sets) variants (extractor sets) (safeguardExtractor sets) (IsReading sets) ((last + 1) * keyedErrorForMany · ·) ∧
    VerdictsSoundAdaptiveAtEach (onceBitCheckSome sets) variants (extractor sets) (safeguardExtractor sets) (IsReading sets) ((last + 1) * keyedErrorForMany · ·) := by
  refine ⟨Among.names (Proof.watched kept formed false (fun (c : _ × Unit) _ => (c.1, c.1)) (fun c => (c.1, c.1)) few) (A := onceBitCheckOfKit sets) (fun _ => ()) (fun x => (x.1, [])) (·.1) (fun h c π y => ⟨fun p o => rfl, funext fun _ => ?_⟩) ?_,
    Proof.byKit one kept formed true few fun _ _ _ => rfl, Proof.byKit one kept formed false few fun _ _ _ => rfl⟩
  · exact let ⟨_, e⟩ := Proof.always false _ h _ _ _ _; .symm (congrArg (Option.map _) e)
  · rintro _ _ _ _ _ _ ⟨⟩ _ ⟨⟩ r; obtain ⟨w, a, b, -⟩ := r rfl; obtain ⟨v, a', rfl⟩ := Sets.Proof.lifts one a; exact ⟨v, a', Sets.Proof.validAs one rfl b⟩
/-- **1 over many proofs**, for kits of one function, and **1 and 2** for one proof at the error of one kit. -/
theorem soundnessForManyProofs (one : OneModel sets) (prover : KeyedProver sets) :
    (∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → SoundAdaptiveAtEachWith (onceSystem sets prover) (extractor sets) (ValidOutput sets) variants keyedErrorForMany) ∧
    SoundForWith (onceSystem sets prover) (extractor sets) (ValidOutput sets) keyedError ∧ ∀ scoreClass, scoreClass % 7 = 0 → SoundAndBinding (behind (onceSystem sets prover) [scoreClass] (nextToken sets)) keyedError := by
  have many variants (few : ∀ prompt, (variants prompt).length ≤ 42) : SoundAdaptiveAtEachWith (onceSystem sets prover) (extractor sets) (ValidOutput sets) variants keyedErrorForMany :=
    Among.replies (Proof.watched kept formed false (fun (c : _ × Unit) _ => (c.1, c.1)) (fun c => (c.1, c.1)) few) (A := onceSystem sets prover) (fun _ => ()) (·, []) (fun _ _ _ _ _ => rfl)
      (fun h c x y slot => let ⟨_, e⟩ := Proof.always false _ h c x y slot; Option.isSome_of_eq_some e)
      (by rintro _ _ _ _ _ _ ⟨⟩ _ ⟨⟩ r; obtain ⟨w, a, b, -⟩ := r rfl; obtain ⟨v, a', rfl⟩ := Sets.Proof.lifts one a; exact ⟨v, a', Sets.Proof.valid one b⟩)
  have a := soundFor_of_each (many ([·]) (by simp)).oneProof
  exact ⟨many, a, fun s exact => (behind_sound (A := onceSystem sets prover) (words := [s]) (model := nextToken sets) a fun w p o v => Keyed.Proof.drawn (k := 0) one exact w p o ((validAs_iff one.function 0).2.1 ▸ v)).2 (Proof.binds prover)⟩
/-- **1 and 2 for a named function**, at the error of one kit. -/
theorem soundnessByName (one : OneFrame sets) (prover : KeyedProver sets) :
    (SoundForWith (onceSystemByName sets prover) (extractor sets) (fun weights prompt => ValidAs sets (.ofNat _ (prompt.headD 0)) weights prompt.tail) keyedError ∧ BindsWith (onceSystemByName sets prover) (extractor sets) keyedError) ∧
    ∀ (meant : Fin (last + 1)) scoreClass, scoreClass % 7 = 0 → SoundAndBinding (behind (onceSystemByName sets prover) [meant, scoreClass] fun weights => (sets meant).nextToken (weights.1 meant)) keyedError := by
  have b : BindsWith (onceSystemByName sets prover) (extractor sets) keyedError := Proof.binds prover
  have a : SoundForWith (onceSystemByName sets prover) (extractor sets) (fun weights prompt => ValidAs sets (.ofNat _ (prompt.headD 0)) weights prompt.tail) keyedError := fun m n St c hc p hp => by
    have k := Sets.Proof.oneReading (soundnessByKit kept formed one ([·]) (by simp)).1
    refine le_trans ?_ (k m n St _ (queryBound_map (fun x => ((x.1, ()), x.2)) _ _ hc) (fun s => (p s).bind fun y => .done (y.1.tail, y.2.1, y.2.2, ())) fun s => queryBound_map _ _ _ (hp s))
    refine MeasureTheory.lintegral_mono fun h => ?_
    simp only [bind, pure, ManyProofsKit.log_map, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, Ride.event_bind]
    refine Prob.expect_mono _ fun ⟨⟨c, s⟩, log⟩ => Prob.expect_mono _ fun ⟨p, o, π⟩ => ?_
    simp only [eventProbability, PMF.toOuterMeasure_pure_apply]
    split; swap; · exact zero_le
    rename_i bad; obtain ⟨yes, no⟩ := bad; refine (if_pos ?_).ge
    simp only [onceSystemByName] at yes
    split at yes; swap; · cases yes
    rename_i same
    refine ⟨yes, _, rfl, fun ⟨w, u, _, _, v⟩ => no ⟨w, u, ?_⟩⟩
    exact ⟨v.1.imp fun _ => .imp fun _ => .imp_left (·.trans same), fun j r e => v.2 j r (e.trans same.symm)⟩
  exact ⟨⟨a, b⟩, fun k s exact => (behind_sound (A := onceSystemByName sets prover) (words := [k, s]) (model := fun weights => (sets k).nextToken (weights.1 k)) a fun (w : Weights sets) p o v => Keyed.Proof.drawn (k := k) one exact w p o (by simpa using v)).2 b⟩
end Once
end Sets
end KL.Final
