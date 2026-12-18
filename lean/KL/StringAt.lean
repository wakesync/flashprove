-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StringAt.lean: soundness at a given public string, and the string's independence of all other hash values. -/
import KL.StringGiven
import KL.KlvTop
set_option autoImplicit false
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference HashCore MeasureTheory OffString
open scoped ENNReal Classical
/-- The inputs of public strings. -/
def Public (input : BitString) : Prop := ∃ piece, input = bitsOfBytes (tagged 11 piece)
/-- The values of a hash function at all of them. -/
noncomputable def shown (fixed : Hash) (input : BitString) : Option Digest := if Public input then some (fixed input) else none
variable (fixed h : Hash)
theorem shown_on {input} (m : Public input) : hashWithValues (shown fixed) h input = fixed input := by simp [hashWithValues, shown, m]
theorem shown_off {input} (m : ∀ piece, input ≠ bitsOfBytes (tagged 11 piece)) : hashWithValues (shown fixed) h input = h input := by
  simp [hashWithValues, shown, show ¬ Public input from fun ⟨p, e⟩ => m p e]
theorem drawString_eq (names : List Compiler.Bytes) : (drawString names).evaluate h = names.map fun name => digestBytes (h (bitsOfBytes (tagged 11 name))) := by
  unfold drawString
  induction names with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact (through_evaluate_bind ..).trans ((through_evaluate_bind ..).trans (congrArg (_ :: ·) ih))
theorem string_shown (names : List Compiler.Bytes) : (drawString names).evaluate (hashWithValues (shown fixed) h) = (drawString names).evaluate fixed := by
  rw [drawString_eq, drawString_eq]; exact List.map_congr_left fun _ _ => congrArg _ (shown_on _ _ ⟨_, rfl⟩)
/-- **Public values from one uniform function and the rest from another make a uniform function.** -/
theorem splice : (uniformRandomOracle.prod uniformRandomOracle).map (fun q : Hash × Hash => hashWithValues (shown q.1) q.2) = uniformRandomOracle := by
  have e (q : Hash × Hash) (x) : hashWithValues (shown q.1) q.2 x = if Public x then q.1 x else q.2 x := by unfold hashWithValues shown; split <;> rfl
  have m : Measurable fun q : Hash × Hash => hashWithValues (shown q.1) q.2 := measurable_pi_iff.2 fun x => by
    simp only [e]; split
    exacts [(measurable_pi_apply x).comp measurable_fst, (measurable_pi_apply x).comp measurable_snd]
  unfold uniformRandomOracle
  refine Measure.eq_infinitePi _ fun s t mt => ?_
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet fun i _ => mt i),
    show _ ⁻¹' _ = (Set.pi (s.filter Public) t) ×ˢ (Set.pi (s.filter (¬ Public ·)) t) from Set.ext fun q => ?_, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => mt i), Measure.infinitePi_pi _ (fun i _ => mt i), Finset.prod_filter_mul_prod_filter_not]
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, e, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨fun k => ⟨fun i a => by simpa [a.2] using k i a.1, fun i a => by simpa [a.2] using k i a.1⟩, fun k i a => by
    split
    exacts [k.1 i ⟨a, ‹_›⟩, k.2 i ⟨a, ‹_›⟩]⟩
theorem off_tries (bits state) : ∀ tries first, Off (nonePasses bits state tries first) Any
  | 0, _ => ret trivial
  | n + 1, _ => seq (off_hash (clear_tagged (by omega) (by omega) _)) fun _ _ => by
    split
    exacts [ret trivial, off_tries bits state n _]
theorem rule_shown : endRule.on (hashWithValues (shown fixed) h) = hashWithValues (shown fixed) (endRule.on h) := funext fun x => by
  by_cases m : Public x
  · rw [shown_on _ _ m, ← shown_on fixed h m]
    unfold HashRule.on endRule
    split; · rfl
    rename_i e
    obtain ⟨p, m⟩ := m
    have e0 := List.find?_some e
    have e1 := of_decide_eq_true e0
    exact absurd (bitsOfBytes_injective (e1.symm.trans m)) (clear_tagged (use := 44) (by omega) (by omega) _ p)
  · have m p (e : x = bitsOfBytes (tagged 11 p)) := m ⟨p, e⟩
    rw [shown_off _ _ m]
    refine OffAlg.evaluate_of_agree (Q := Any) (fun _ => shown_off _ _) ?_
    unfold endRule
    split; · exact ⟨m, fun _ => trivial⟩
    refine seq (m := DeterministicOracleAlgorithm) (off_tries ..) fun _ _ => ?_
    split
    exacts [trivial, ⟨m, fun _ => trivial⟩]
theorem ruled_shown {α : Type} (ok : Bool) (x : DeterministicOracleAlgorithm α) (no : α) :
    (((if ok then x else pure no).underRule endRule).withValues (shown fixed)).evaluate h = ((if ok then x.withValues (shown fixed) else pure no).underRule endRule).evaluate h := by
  rw [evaluate_withValues, evaluate_underRule, evaluate_underRule, rule_shown, ← evaluate_withValues]; cases ok <;> rfl
variable {fixed}
theorem gate_shown {ok A e claim ε} (s : ok = true → SoundForWith (A.withValues (shown fixed)) e claim ε) :
    SoundForWithValues (shown fixed) ((Klv.gate ok A).underRule endRule) e claim fun q => ε q + 1 / 2 ^ 250 :=
  sound_conditioned _ (sound_same (system := (Klv.gate ok (A.withValues (shown fixed))).underRule endRule) _ _ _ _ (fun h _ _ _ _ => ruled_shown fixed h ok _ false)
    (SoundForWith.underRule endRule_rare (Klv.gate_sound s)))
theorem gateBitCheck_shown {W S : Type} {ok} {A : BitCheck} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right ε} (s : ok = true → VerdictsSound (A.withValues (shown fixed)) e e' right ε) :
    VerdictsSoundWithValues (shown fixed) ((Klv.gateBitCheck ok A).underRule endRule) e e' right fun q => ε q + 1 / 2 ^ 250 :=
  have k := VerdictsSound.underRule endRule_rare (Klv.gate_verdicts (ok := ok) s)
  verdicts_conditioned _ (verdicts_same (ClientFiles := A.ClientFiles) (Shared := A.Shared) (Evidence := A.Evidence) (Reading := A.Reading) A.shared A.slot
    (check := ((Klv.gateBitCheck ok (A.withValues (shown fixed))).underRule endRule).check) (read := ((Klv.gateBitCheck ok (A.withValues (shown fixed))).underRule endRule).read)
    (check' := (((Klv.gateBitCheck ok A).underRule endRule).withValues (shown fixed)).check) (read' := (((Klv.gateBitCheck ok A).underRule endRule).withValues (shown fixed)).read)
    (fun h _ _ _ _ => ruled_shown fixed h ok _ false) (fun h _ _ _ => ruled_shown fixed h ok _ _) k)
end KL
