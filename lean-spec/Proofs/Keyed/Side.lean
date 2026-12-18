-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.JudgePrograms
import Proofs.Earlier.Judges
import Proofs.Keyed.Defs
import Proofs.Keyed.Equality

/-! One encoding under a key of its own, and the checks that have no index for batches. -/

noncomputable section
open scoped Classical
namespace Statements
open FlashProve KL.Paths Proofs.Compiler
local notation "srcCheck" => FlashProve.Compiler.Check.at
variable {Secret Secret' W G : Type} {h : Hash}

/-- The implementation's tag and seal for a key. -/
def IndexKey.src (key : IndexKey) : KL.Tag × Bytes := (key.tag, key.srcSeal)

/-- Without an index, the key is empty. -/
def Encoding.Suits (S : Encoding Secret) (key : IndexKey) : Prop := S.index = none → key = {}

structure Encoding.Side (S : Encoding Secret) (g : Bool) (part : Compiler.Committed ℕ Secret') (link : Compiler.LinkProof ℕ)
    (take : KL.Tag × Bytes → Compiler.Check Unit) (K : KL.Tag × Bytes → Option (Once ℕ)) : Prop where
  take : ∀ h key, S.Suits key → srcCheck h (take key.src) = Check.at h (S.checkKey key)
  keyed : ∀ h key, Check.at h (S.checkKey key) = some () → S.Keyed g part link key (K key.src)

theorem Encoding.suits_of {S : Encoding Secret} {key} (yes : Check.at h (S.checkKey key) = some ()) : S.Suits key := fun none => by
  rw [Encoding.checkKey, none, Check.at_guard] at yes; exact (Option.ite_none_right_eq_some.1 yes).1

theorem Encoding.Side.plain {S : Encoding Secret} {g} {part : Compiler.Committed ℕ Secret'} {link} (m : S.Matches g part) (l : S.LinkMatches g link) :
    S.Side g part link (fun _ => pure ()) fun _ => none :=
  ⟨fun h key suits => by rw [checkKey_plain m, if_pos (suits m.noIndex)]; rfl, fun h key yes => ⟨m, l, Encoding.suits_of yes m.noIndex⟩⟩

theorem Encoding.Side.key_eq {S : Encoding Secret} {g} {part : Compiler.Committed ℕ Secret'} {link take K} (k : S.Side g part link take K) (key) :
    Check.at h (S.checkKey key) = if S.Suits key then srcCheck h (take key.src) else none := by
  split; · exact (k.take h key ‹_›).symm
  cases e : Check.at h (S.checkKey key); exacts [rfl, absurd (Encoding.suits_of e) ‹_›]

variable {P : HolographicProtocol} {model : Compiler.Committed ℕ W} {guard : Compiler.Committed ℕ G} {link link' take take' K K'}
  (w : P.weights.Side false model link take K) (s : P.safeguard.Side true guard link' take' K')
include w s

/-- Both keys suit their encodings. -/
def ProofStrings.Suit (P : HolographicProtocol) (files : ProofStrings) : Prop := P.weights.Suits files.weights.key ∧ P.safeguard.Suits files.safeguard.key

theorem HolographicProtocol.published_eq (c files) : (P.checkPublished c files).evaluate h = (decide (files.Suit P) && (srcCheck (ruledHash h)
    (take files.weights.key.src >>= fun _ => take' files.safeguard.key.src >>= fun _ => liftM (Compiler.drawString P.randomString) >>= fun string =>
      Once.whole model link (K files.weights.key.src) string c.1 files.weights.commitString files.weights.link files.weights.copy >>= fun _ =>
      Once.whole guard link' (K' files.safeguard.key.src) string c.2 files.safeguard.commitString files.safeguard.link files.safeguard.copy >>= fun _ => pure ())).isSome) := by
  rw [HolographicProtocol.checkPublished, evaluate_workRuled]
  generalize ruledHash h = h
  refine (DeterministicAlgorithm.evaluate_bind h _ _).trans (?_ : (Check.at h _).isSome = _)
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some, checkFiles_split, Compiler.Check.at_bind, Compiler.Check.at_liftM, Once.whole, ← P.drawString_eq h]
  by_cases suit : files.Suit P; swap
  · rw [w.key_eq, s.key_eq]
    rcases not_and_or.1 suit with no | no <;> simp [no, suit]
  rw [w.take h _ suit.1, s.take h _ suit.2]
  cases a : Check.at h (P.weights.checkKey files.weights.key); · simp
  cases b : Check.at h (P.safeguard.checkKey files.safeguard.key); · simp
  simp only [Option.bind_some, filesAt_eq (w.keyed h _ a) _ _ _ rfl, filesAt_eq (s.keyed h _ b) _ _ _ rfl, suit, decide_true, Bool.true_and]
  cases Check.at h (filesAt P.weights ..) <;> cases Check.at h (filesAt P.safeguard ..) <;> rfl

variable {p : P.BatchLayout} {batch : Compiler.Batch ℕ Compiler.ProofFiles ℕ} {out : Bool → P.BatchResult → batch.Outcome} (b : P.BatchMatches p batch out)
  {Z : Type} {takes : Z → Compiler.Check Unit} {keys : Z → Option (Once ℕ) × Option (Once ℕ)} {z : Z} {files : ProofStrings}
  (one : ∀ h, srcCheck h (takes z) = (srcCheck h (take files.weights.key.src)).bind fun _ => srcCheck h (take' files.safeguard.key.src))
  (two : keys z = (K files.weights.key.src, K' files.safeguard.key.src))
include b one two
local notation "Q" => Src.assembled P.randomString model guard link link' batch

theorem HolographicProtocol.batchOnce_eq (cs) (client : Bytes) : (Check.at h (P.checkBatch p {} cs files)).map (fun r => (r.1, out r.2.1 r.2.2.1)) =
    if files.Suit P then srcCheck h (batchOnce Q takes keys cs (ProofStrings.src { files with slotString := client }) z) else none := by
  simp only [HolographicProtocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, b.noIndex, Option.elim_none, Check.at_pure, checkFiles_split, Option.bind_assoc]
  split; swap
  · rename_i suit
    rw [w.key_eq, s.key_eq]
    rcases not_and_or.1 suit with no | no <;> simp [no]
  rename_i suit
  rw [batchOnce, Compiler.Check.at_bind, one, two, w.take h _ suit.1, s.take h _ suit.2]
  cases a : Check.at h (P.weights.checkKey files.weights.key); · simp
  cases c : Check.at h (P.safeguard.checkKey files.safeguard.key); · simp
  have u := w.keyed h _ a; have v := s.keyed h _ c
  rw [Option.map_eq_bind]
  at_simp [resolve, Compiler.Protocol.checkBatch, HolographicProtocol.checkBatchString, ← P.drawString_eq h, ProofStrings.src, b.noIndex, Option.elim, Option.toList, List.map_nil]
  erw [interleave, filesAt_eq u _ _ _ rfl, filesAt_eq v _ _ _ rfl]
  at_simp [linkOf, keyed_free u, b.configuration, b.label, b.rounds, Compiler.Rounds.start, chain_eq, finished_bind, List.append_nil]
  refine Option.bind_congr fun x _ => Option.bind_congr fun y _ => Option.bind_congr fun options _ => Option.bind_congr fun root _ =>
    Option.bind_congr fun free _ => ?_
  rw [run_eq _ none _ nofun _ [(1, P.weights.copy, x.2.1), (8, P.safeguard.copy, y.2.1)], Option.bind_assoc]
  · refine Option.bind_congr fun ⟨r, rest⟩ _ => ?_
    cases rest <;> rfl
  · intro name _
    simp only [cond, List.cons_append, List.nil_append, List.lookup_cons]
    cases name == 1 <;> cases name == 8 <;> rfl

theorem HolographicProtocol.checkEquality_eq (master own prompt output evidence) : (P.checkEquality p master own ⟨prompt, output, files, evidence⟩).evaluate h = (decide (files.Suit P) &&
    (KL.Bond.passes ((bitCheckOnce Q takes keys).underRule Compiler.endRule) (own, master) (prompt, output, (files.src, z), evidence)).evaluate h) := by
  let A := (bitCheckOnce Q takes keys).underRule Compiler.endRule
  have behind {γ} (cs client) (f : Bytes × Bool × P.BatchResult × Transcript → Check γ) (f' : Bytes × batch.Outcome → Compiler.Check γ)
      (same : ∀ r, srcCheck (ruledHash h) (f' (r.1, out r.2.1 r.2.2.1)) = Check.at (ruledHash h) (f r)) : Check.at (ruledHash h) (P.checkBatch p {} cs files >>= f) =
      if files.Suit P then srcCheck (ruledHash h) (batchOnce Q takes keys cs (ProofStrings.src { files with slotString := client }) z >>= f') else none := by
    have e := HolographicProtocol.batchOnce_eq (h := ruledHash h) w s b one two cs client
    rw [Check.at_bind, Compiler.Check.at_bind, ← funext same]
    refine (Option.bind_map (f := fun r : Bytes × Bool × P.BatchResult × Transcript => (r.1, out r.2.1 r.2.2.1)) (g := fun r => srcCheck (ruledHash h) (f' r))).symm.trans ?_
    rw [e]; split <;> rfl
  have u (cs) := behind cs files.slotString (fun r => P.checkSlotString p r.1 r.2.1 r.2.2.1 prompt output files.slotString) (asClient (Q).toProtocol false prompt output files.slotString) fun r => client_part b ..
  have v (cs) := behind cs [] (fun r => P.checkOpenings p r.1 r.2.1 r.2.2.1 evidence) (asBitsRead (Q).toProtocol evidence) fun r => bitsRead_part b ..
  have check : (A.check (own, master) prompt output (files.src, z)).evaluate h = decide ((srcCheck (ruledHash h) (batchOnce Q takes keys (own, master) files.src z >>=
      asClient (Q).toProtocol false prompt output files.slotString)).isSome ∧ files.safeguardCommitment = master) := (Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)
  have read : (A.read (own, master) (A.shared (files.src, z)) evidence).evaluate h = fun slot => (srcCheck (ruledHash h) (batchOnce Q takes keys (own, master) (ProofStrings.src { files with slotString := [] }) z >>=
      asBitsRead (Q).toProtocol evidence)).bind (·.lookup slot) := (Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)
  have u' : (P.verify own prompt output (p, {}, files)).evaluate h = _ := (evaluate_workRuled ..).trans ((DeterministicAlgorithm.evaluate_bind ..).trans (congrArg Option.isSome (u _)))
  have v' : (P.readOpenings (own, master) (p, {}, files) evidence).evaluate h = _ :=
    (evaluate_workRuled ..).trans ((DeterministicAlgorithm.evaluate_bind ..).trans (congrArg (fun (o : Option (List (ℕ × ℕ))) (slot : ℕ) => o.bind (·.lookup slot)) (v _)))
  have last : (KL.Bond.passes A (own, master) (prompt, output, (files.src, z), evidence)).evaluate h = ((A.check (own, master) prompt output (files.src, z)).evaluate h &&
      ((A.read (own, master) (A.shared (files.src, z)) evidence).evaluate h (slotNumber files.slotString)).isSome) := by
    refine (Src.evaluate_bind h (A.check ..) _).trans ((Src.evaluate_bind h (A.read ..) _).trans ?_)
    rw [slotNumber, number_eq_old]; rfl
  rw [last, check, read]
  simp only [evaluate_checkEquality, u', v']
  by_cases named : files.safeguardCommitment = master; swap; · simp [named]
  subst named
  by_cases suit : files.Suit P; swap; · simp [suit]
  simp only [suit, if_true, true_and, and_true, decide_true, Bool.true_and, Bool.decide_and, Bool.decide_eq_true]
  rfl

end Statements
