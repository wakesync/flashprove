-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsThin.lean: steps under cards 1 to 7 for texts with an index (check matrices from the public string, tapes), plain and with links. Texts without one are the case of an empty index. -/
import KL.Cards
import KL.Grants
import KL.BridgeIndex
import KL.IndexModes
namespace KL.Cards.Thin
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal NNRat
/-- The error, with that of the string. -/
noncomputable def narrow (q n : ℕ) : ℝ≥0∞ := q / 2 ^ 128 + 23 * n / 2 ^ 124 + Compiler.collisionError (q + n * 2 ^ 49) + 1 / 2 ^ 250
noncomputable def wider (q n : ℕ) : ℝ≥0∞ := narrow q n + stringError
theorem many_narrow {a q n : ℕ} (h : a ≤ 2 ^ 49) : Errors.compiledForMany ⟨up (1 / 2 ^ 128), up perCheck, 0⟩ a q n + 1 / 2 ^ 250 ≤ narrow q n := by
  have u (k : ℕ) : up (1 / 2 ^ k) = (2 ^ k)⁻¹ := by simp [up]
  rw [u, show up perCheck = 23 * (2 ^ 124)⁻¹ by simp [up, div_eq_mul_inv]]; simp only [Errors.compiledForMany, narrow, add_zero, ← mul_assoc, mul_comm (n : ℝ≥0∞) 23, div_eq_mul_inv, Compiler.collisionError]; gcongr
theorem one_narrow {a q : ℕ} (h : a ≤ 2 ^ 49) : Errors.compiled ⟨up (1 / 2 ^ 128), up perCheck, 0⟩ a q + 1 / 2 ^ 250 ≤ narrow q 1 := Final.compiledForMany_one _ a q ▸ many_narrow h
theorem narrow_le {q n k m : ℕ} (hq : q ≤ 2 ^ 64) (hn : n ≤ k) (h : 23 * (k : ℝ) / 2 ^ 124 + 8 * (2 ^ 64 + k * 2 ^ 49 + 1) * (2 ^ 64 + k * 2 ^ 49 + 2) / 2 ^ 256 + 1 / 2 ^ 250 ≤ 1 / 2 ^ m) : narrow q n ≤ 1 / 2 ^ 64 + 1 / 2 ^ m := by
  refine le_trans (b := narrow (2 ^ 64) k) (by unfold narrow Compiler.collisionError; gcongr) ?_
  unfold narrow Compiler.collisionError
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  push_cast; linarith
theorem many_wider {a q n : ℕ} (h : a ≤ 2 ^ 49) : Errors.compiledForMany ⟨up (1 / 2 ^ 128), up perCheck, up strung⟩ a q n + 1 / 2 ^ 250 ≤ wider q n :=
  le_of_eq_of_le (by simp only [Errors.compiledForMany, up_strung]; ring) (add_le_add_left (many_narrow h) _)
theorem one_wider {a q : ℕ} (h : a ≤ 2 ^ 49) : Errors.compiled ⟨up (1 / 2 ^ 128), up perCheck, up strung⟩ a q + 1 / 2 ^ 250 ≤ wider q 1 := Final.compiledForMany_one _ a q ▸ many_wider h
theorem none_wider {q n} : 0 + 1 / 2 ^ 250 ≤ wider q n := (zero_add _).trans_le (le_add_right le_add_self)
variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named)
/-- Few hash queries, the layout's digests, and the index apart from the safeguard. -/
def fit : Bool := T.pair.calls ≤ 2 ^ 48 ∧ tied T laid ∧ indexed T laid
def rest (_ : Unit) : Bool := fit T laid && (pairCheck T.thin.unfed laid once batch () && grants T.thin)
/-- The checks ahead of all proofs, at 2^-128 a round and 2^-119 in all. -/
def ahead (_ : Unit) : Option Ready := let few := fit T laid; let light := T.thin
  before T (1 / 2 ^ 128) perCheck proofs fun _ => few && (pairCheck light.unfed laid once batch () && grants light)
/-- **The programs.** -/
def verifier [SlotsRead] := plainOn T (ahead T proofs laid once batch)
def Linked.verifier [SlotsRead] := linkedOn T (ahead T proofs laid once batch)
def Taken : Prop := (before T (1 / 2 ^ 128) perCheck proofs (rest T laid once batch)).isSome
theorem Taken.checked {T proofs laid once batch} (yes : Taken T proofs laid once batch) : (pairOf T laid).Vouched (1 / 2 ^ 128) perCheck ∧ T.pair.calls ≤ 2 ^ 48 ∧ T.slots < 2 ^ 32 := by
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, -⟩ := vouched (pairMeaning T laid) h
  obtain ⟨few, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  obtain ⟨r, g⟩ := Bool.and_eq_true_iff.1 r
  have e := pair_strings (of_decide_eq_true few).2.2 a (List.isEmpty_iff.1 r)
  exact ⟨⟨a, b, fun s => (e.1 s).1, fun s => (e.1 s).2, c, fun m => ⟨fun _ => grants_ok T g rfl _ _ (blank_plain _ _), d m⟩, e.2⟩, (of_decide_eq_true few).1, (of_decide_eq_true a).2.1⟩
variable (U : ServiceTypes) (proof : U.Package → ProofFiles) {Secrets : Type} {Tape : Unit → Type}
  (provers : Iop.Provers (T := (pairOf T laid).kinds U proof) (pairOf T laid).strings Secrets Tape) (draws nextToken claims)
  (other : OtherFiles (Iop.laidOut (T := (pairOf T laid).kinds U proof) (pairOf T laid).strings (pairOf T laid).spun provers draws) Tape) (provider : U.Provider)
  (bitChecking : BitChecking (provers.laidOut (T := (pairOf T laid).kinds U proof) (pairOf T laid).strings (pairOf T laid).spun draws) other)
section
local notation "system" => spunSystem T (1 / 2 ^ 128) perCheck proofs (rest T laid once batch) (pairMeaning T laid) U proof provers draws nextToken claims other provider
local notation "bitCheck" => spunBitCheck T (1 / 2 ^ 128) perCheck proofs (rest T laid once batch) (pairMeaning T laid) U proof provers draws nextToken claims other bitChecking

/-- **1.** The program answers as the verifier, the client's check and the bit check do under BLAKE2b. -/
theorem answers (log c c' f all evidence x) : let said := verifier T proofs laid once batch log c c' f all evidence
    said.1 = all.map (fun x => (system).accepts blake2b c x.1 x.2.1 (f.files c' x.2.2)) ∧ said.1 = all.map (fun x => ((bitCheck).check (c, c') x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
    (fun slot => said.2.bind (·.lookup slot)) = ((bitCheck).read (c, c') ((bitCheck).shared (f.files c' x)) (evidence.map Quick.Run.L)).evaluate blake2b :=
  plainOn_eq T _ _ proofs _ _ U proof provers draws nextToken claims other provider bitChecking log c c' f all evidence x
end
/-- **6.** The error at 2^64 queries, for one check and for up to 2^15. -/
theorem numbers {q n : ℕ} (hq : q ≤ 2 ^ 64) : wider q 1 ≤ 1 / 2 ^ 64 + 1 / 2 ^ 119 + stringError ∧ (n ≤ 2 ^ 15 → wider q n ≤ 1 / 2 ^ 64 + 1 / 2 ^ 104 + stringError) :=
  ⟨add_le_add_left (narrow_le hq le_rfl (by norm_num)) _, fun hn => add_le_add_left (narrow_le hq hn (by norm_num)) _⟩
theorem fixed_read {T T' : Papers} {laid laid'} (U proof) (read : ∀ guard, reading T laid guard = reading T' laid' guard) (guard : T.guard.frame = T'.guard.frame) (x log) :
    (Guarded.bareOf (pairOf T laid) U proof x log).map (·.1) = (Guarded.bareOf (pairOf T' laid') U proof x log).map (·.1) := by
  obtain ⟨⟨-, -, -, -, o, -⟩, u⟩ := Layout.bytes_apart (read false)
  simp only [Bool.false_eq_true, if_false] at o u
  replace u := drawing_framed u
  have n : laid.laid.length = laid'.laid.length := by simpa [Layout.only] using congrArg List.length o
  obtain ⟨⟨c, r, t, -, o, -⟩, q⟩ := Layout.bytes_apart (read true)
  simp only [if_true] at o q
  obtain ⟨q, s⟩ := asked_inj q
  have g : guards T laid = guards T' laid' := (Guards.congr o (.trans (by rw [guarding, pairAt, Setup.members, n, q]; exact guarding_framed u) (congrArg (guardingAt _) (congrArg rawSizes o))))
  exact Guarded.bare_extracted (S := pairOf T laid) (S' := pairOf T' laid') guard c r t s (Eq.refl Word.point) g U proof x log
/-- **7.** That of KL/Cards holds as it is for weights, claim and verdict; the frames also fix the safeguard's own rows, also across the two functions in bf16. -/
theorem fixed {T T' : Papers} {laid laid'} (a : tied T laid) (b : tied T' laid') (U proof)
    (apart : ∀ guard, hexDigest (reading T laid guard) = hexDigest (reading T' laid' guard) → reading T laid guard = reading T' laid' guard) (model : T.model.frame = T'.model.frame) (guard : T.guard.frame = T'.guard.frame) (x log) :
    (Guarded.bareOf (pairOf T laid) U proof x log).map (·.1) = (Guarded.bareOf (pairOf T' laid') U proof x log).map (·.1) :=
  fixed_read U proof (Bool.rec (apart false (Bridge.tied_eq a b false model)) (apart true (Bridge.tied_eq a b true guard))) guard x log

/-! ## Cards 1, 2, 4 and 5 on copies that links tie to the commitments -/
namespace Linked
local notation "system" => relinkedSystem T (1 / 2 ^ 128) perCheck proofs (rest T laid once batch) (pairMeaning T laid) U proof provers draws nextToken claims other provider
local notation "bitCheck" => relinkedBitCheck T (1 / 2 ^ 128) perCheck proofs (rest T laid once batch) (pairMeaning T laid) U proof
theorem answers (log c c' f later all evidence x) : let said := verifier T proofs laid once batch log c c' f later all evidence; let links := (later.1.map L, later.2.map L)
    said.1 = all.map (fun x => (system).accepts blake2b c x.1 x.2.1 (f.files c' x.2.2, links)) ∧ said.1 = all.map (fun x => ((bitCheck).check (c, c') x.1 x.2.1 (f.files c' x.2.2, links)).evaluate blake2b) ∧
    (fun slot => said.2.bind (·.lookup slot)) = ((bitCheck).read (c, c') ((bitCheck).shared (f.files c' x, links)) (evidence.map L)).evaluate blake2b :=
  linkedOn_eq T _ _ proofs _ _ U proof provers draws nextToken claims other provider log c c' f later all evidence x
end Linked
end KL.Cards.Thin
