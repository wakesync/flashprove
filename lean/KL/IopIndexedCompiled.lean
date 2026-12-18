-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexedCompiled.lean: the compiler keeps the soundness of an oracle proof with an index. No protocol is named.
Limits: general in the oracle proof, not in the layout, which has our labels and form of prompts, bounds on hash queries, and frames that fix Parts. Binding and the error for one proof aren't stated here. -/
import KL.IopIndexed
import KL.FinalKeyed
noncomputable section
namespace KL.IndexedIop
open FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open scoped ENNReal Classical
variable {Mode W G V : Type} {X : IndexedIop Mode W G V} (L : X.Layout) (U : ServiceTypes) (proof : U.Package → ProofFiles)
  {claim : Mode → W → List Token → List Token → Prop} {IsRight : Mode → W → G → List Token → List Token → V → Prop} {errors : Errors Mode} (S : X.RoundByRound claim IsRight errors)
/-- **What the compiler asks of a layout**: hash inputs can be told apart and parsed, first bytes name mode and tag, a frame names one index, and credited errors and queries stay within the bounds. -/
structure Layout.Regular (round total : ℝ≥0∞) (queries fields : ℕ) : Prop where
  form : ∀ m, let B := L.batch m; B.files = id ∧ B.label = "batch" ∧ B.head = (fun _ => []) ∧ B.text = List.tail
  labels : let names (A : Iop.SchemeLayout X.Name) := (A.label, A.linkLabel, A.sampleLabel, A.publicFiles); names L.model = ("weights", "link", "sample", []) ∧ names L.safeguard = ("safeguard", "link2", "sample2", [])
  pieces : L.randomString.length = X.stringLength ∧ L.randomString.Nodup ∧ ∀ piece ∈ L.randomString, piece.length ≤ 62
  slots : ∀ mode, X.slots mode ≤ 2 ^ 32
  words : ∀ m outcome slot masks prompt output, X.holds m outcome slot masks prompt output → ∀ word ∈ prompt.tail.length :: output.length :: prompt.tail ++ output, word < 2 ^ 32
  model : X.model.Regular L.model round errors.model
  safeguard : X.safeguard.Regular L.safeguard round errors.safeguard
  online : ∀ m options, let B := (L.batch m).online options; B.Distinct ∧ ∀ answers string data data', ((X.keyed m answers string options data data').dress B 0 0 0).Regular round (B.credit (errors.online m options)) 0 0
  samples : errors.sample ≤ round ∧ errors.index ≤ round ∧ ∀ mode, (L.shape mode).Regular
  sum : ∀ m, AnyFiles.most (L.model.credit errors.model false) + AnyFiles.most (L.model.credit errors.model true) + (AnyFiles.most (L.safeguard.credit errors.safeguard false) + AnyFiles.most (L.safeguard.credit errors.safeguard true)) +
    AnyFiles.most (fun options => ((L.batch m).online options).credit (errors.online m options)) + errors.index ≤ total
  apart : Function.Injective fun m => (L.batch m).configuration
  place : ∃ find : Bytes → List HashCore.Dig, (∀ x, (find x).length ≤ fields) ∧ ∀ m rest, HashCore.Dig.ofBytes (m.2.1.take 32) ∈ find (firstInput "batch" ((L.batch m).configuration ++ rest))
  frames : ∀ mode other, L.frame mode = L.frame other → X.size mode = X.size other ∧ ∀ string, S.Parts string mode = S.Parts string other
  calls : ∀ m, let P := (L.modes U proof).linked m; ∃ n l c, P.toProtocol.Sized n ∧ P.toProtocol.CheapLinks P.links l ∧ Paths.Light P.toProtocol n ∧ Small 35 (L.shape m.1) ∧ 2 * n + 2 * l + c + 16 ≤ queries ∧
    ∀ answers string options data data' transcript roots, (∀ e ∈ roots, Small 35 e.2.1) → Few (((X.keyed m answers string options data data').dress ((L.batch m).online options) 0 0 0).run transcript roots) c Any
/-- After so many queries of the adversary and checks of proofs, with so many variants of a prompt. -/
def error (round total string : ℝ≥0∞) (queries fields variants : ℕ) (q t : ℕ) : ℝ≥0∞ :=
  q * round + t * (4 * round + total + 3 * (1 / 2 ^ 256)) + string + collisionErrorAt (10 + fields) (q + t * (queries + variants * 35 + 2 ^ 32 * 34))

/-! ## Proofs -/

namespace Proof
def member (q : Mode × Tag × Bytes) : AnyFiles.Member X.Name X.Outcome V := let m := (q.1, q.2.1); let string (σ : Bytes → HashCore.Dig) := L.randomString.map (σ · |>.bytes)
  { W, G, pieces := L.randomString, model := (X.model.dress L.model).salted, guard := (X.safeguard.dress L.safeguard).salted
    link := ⟨L.model.linkLabel, X.model.rounds L.model true⟩, link' := ⟨L.safeguard.linkLabel, X.safeguard.rounds L.safeguard true⟩, configuration := (L.batch m).configuration
    slots := X.slots q.1, masks := X.masks q.1, verdictMasks := X.verdictMasks q.1
    rounds s o x y := if sample q.2.1 = (q.2.2.drop 32).take 32 ∧ X.True s q.1 ((q.2.2.drop 32).take 32) (q.2.2.drop 64) then (X.keyed m (q.2.2.drop 64) s o x y).dress ((L.batch m).online o) 0 0 0 else .reject
    holds := X.holds m, verdict := X.verdict m, extract := X.model.extract, extract' := X.safeguard.extract, Sep := X.model.Separates, Sep' := X.safeguard.Separates
    tied σ b a d x := bif b then S.FixesSafeguard (string σ) d x (X.safeguard.extract a) else ∃ w ∈ X.model.extract a, S.Fixes (string σ) d x w
    shown σ d d' x x' entries o := ∀ w found, S.Fixes (string σ) d x w → S.FixesSafeguard (string σ) d' x' found → ∀ slot < X.slots q.1, X.goal claim IsRight m w found o slot (entries slot)
    claim := claim q.1, IsRight := IsRight q.1, key := some ⟨X.name, L.shape q.1, L.frame q.1, q.2.1.1.take 32, q.2.2, errors.index⟩, Parts σ := S.Parts (string σ) q.1 }
theorem side {N A : Type} [DecidableEq N] {s : Iop.Scheme N A} {B : Iop.SchemeLayout N} {round e string tied} {fine : Prop} (r : s.Regular B round e) (t : fine → s.Ties string e tied) : ∃ est,
    Side.Sound ⟨AnyFiles.bare (s.dress B).salted string, ⟨B.linkLabel, fun _ => s.rounds B true string⟩, s.Separates, fun a => tied (s.extract a), none, fun _ => ∀ k ∈ (none : Option (AnyFiles.Key N)), _root_.True⟩ round fine (B.credit e false, B.credit e true, est) := by
  have regular l := And.intro (r.3 l).1 (And.intro (r.3 l).2.1 (And.intro (fun _ : List Bytes => (r.3 l).2.2.1 string) (r.3 l).2.2.2))
  by_cases ok : fine; swap; · exact ⟨fun _ => _root_.True, regular false, regular true, (absurd · ok)⟩
  obtain ⟨est, t⟩ := Iop.Proof.Ties.dress r (t ok)
  exact ⟨est, regular false, regular true, fun _ a z x y w => ⟨fun _ _ _ => (t a z x y w).1, (t a z x y w).2⟩⟩
variable {L U proof S} {round total : ℝ≥0∞} {queries fields : ℕ} (R : L.Regular U proof S round total queries fields)
include R
theorem roster {find} (place : ∀ (m : Mode × Tag) rest, HashCore.Dig.ofBytes (m.2.1.take 32) ∈ find (firstInput "batch" ((L.batch m).configuration ++ rest))) :
    Roster (member L S) round total (fun σ => S.Good (L.randomString.map (σ · |>.bytes))) find fun _ _ _ => _root_.True where
  labels _ _ b := by
    obtain ⟨a, c⟩ := R.labels; simp only [Prod.mk.injEq] at a c
    cases b; exacts [⟨fun | false => a.1 | true => a.2.1, a.2.2⟩, ⟨fun | false => c.1 | true => c.2.1, c.2.2⟩]
  pieces _ := R.pieces.2.2
  slots _ := R.slots _
  words _ := R.words _
  samples _ _ b := by cases b; exacts [fun a k => (S.sample.1 a k).trans R.samples.1, fun a k => (S.sample.2 a k).trans R.samples.1]
  sound q σ := by
    obtain ⟨e, a⟩ := side R.model (S.model (L.randomString.map (σ · |>.bytes))); obtain ⟨e', b⟩ := side R.safeguard (S.safeguard (L.randomString.map (σ · |>.bytes)))
    refine ⟨fun | false => (_, _, e) | true => (_, _, e'), _, fun | false => a | true => b, ⟨fun o x y => ?_, fun ok o x y word word' entries z u v w parts => ?_⟩, (congrArg (_ + ·) (AnyFiles.Member.sampling_direct (m := member L S q) fun _ => rfl)).trans_le (R.sum (q.1, q.2.1))⟩ <;>
      simp only [AnyFiles.Member.top, member] <;> split <;> try trivial
    · exact (R.online _ o).2 ..
    rename_i takes
    exact (Iop.Proof.enforcesDressed (R.online _ o).1).2 (S.online (q.1, q.2.1) _ ok _ o x y word word' z entries u v (w _ rfl) ((congrArg (X.True _ _ · _) takes.1).mpr takes.2) ((congrArg (S.Parts _ _ z) takes.1).mpr (parts _ rfl)))
  joins _ _ _ _ _ _ _ _ _ _ t t' shown := let ⟨w, a, b⟩ := t; ⟨w, a, shown w _ b t'⟩
  early _ _ _ _ _ _ _ _ _ _ := trivial
  sides _ _ _ b _ _ _ _ _ _ _ _ := by cases b <;> rfl
  points _ _ _ b _ _ _ _ := by cases b <;> exact fun _ => ⟨rfl, rfl⟩
  tops := by
    rintro ⟨m, tag, x⟩ ⟨_, _, y⟩ σ H good - - e - - a b
    cases R.apart e
    obtain ⟨-, d, n, id, a, a'⟩ := a _ rfl; obtain ⟨-, d', n', id', b, b'⟩ := b _ rfl
    obtain rfl : n = n' := (HashCore.Dig.ofBytes_bytes n).symm.trans ((congrArg _ (id.trans id'.symm)).trans (HashCore.Dig.ofBytes_bytes n'))
    obtain rfl : d = d' := (HashCore.Dig.ofBytes_bytes d).symm.trans ((congrArg _ (List.append_cancel_left (tagged_inj (by omega) (good.inj a' b')))).trans (HashCore.Dig.ofBytes_bytes d'))
    obtain rfl : x = y := tagged_inj (by omega) (good.inj a b)
    rfl
  keys q := by
    rintro _ ⟨⟩
    exact ⟨⟨R.samples.2.2 _, R.samples.2.1, fun σ => S.index _ _⟩, fun r => HashCore.Game.extra_mem (List.mem_append_right _ (place (q.1, q.2.1) r)), fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  parts q q' _ _ _ _ := by
    rintro _ ⟨⟩ _ ⟨⟩ e
    exact ⟨congrArg (Iop.Size.tree · _) (R.frames _ _ e).1, rfl, funext fun _ => (R.frames _ _ e).2 _⟩
end Proof
end KL.IndexedIop
