-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NamedAny.lean: verdicts by name where client and bit check each name a protocol among the members. After KL/AnyFiles (anyUnder). -/
import KL.NamedGame
noncomputable section
namespace KL.ByName
open KL.AnyFiles FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
section
variable {N O V : Type} [DecidableEq N] (m : AnyFiles.Member N O V)
/-- A member's check of a batch, which also gives the last transcript. -/
def _root_.KL.AnyFiles.Member.ended (c : Commitment × Commitment) (files : ProofFiles) (links : LinkFiles) : Check ((Bytes × O) × Transcript) := m.front >>= fun _ =>
  m.resolve c files links >>= fun r => endedWith m.protocol.toProtocol m.roots c r.1 r.2
/-- **The name of a member's batch.** -/
def _root_.KL.AnyFiles.Member.name (c : Commitment × Commitment) (shared : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm (Option Bytes) := do pure (named (← (m.ended c shared.1 shared.2).run))
abbrev _root_.KL.AnyFiles.Member.once (c : Commitment) (files : ProofFiles) (links : LinkFiles) := onceBy m.protocol.toProtocol (m.ended (c, files.safeguardCommitment) files links) files
theorem _root_.KL.AnyFiles.Member.split (c files links) : m.batch c files links = m.ended c files links >>= fun x => pure x.1 := by
  simp only [Member.batch_eq, Member.ended, Member.inner, endedWith, Rounds.start, run_eq, bind_assoc, ← whole_map, pure_bind]
theorem _root_.KL.AnyFiles.Member.ended_files (c files links x y) : m.ended c { files with client := x, safeguardCommitment := y } links = m.ended c files links := by
  simp only [Member.ended, Member.resolve, Paths.resolve, bind_assoc, pure_bind]; rfl
theorem _root_.KL.AnyFiles.Member.unveil_eq {h : Hash} (c c' files links evidence further slot) : (m.unveil (c, c') (files, links) evidence).evaluate h slot =
    (m.protocol.together ((m.once c (files.under c') links [] [] evidence further).evaluate h).2.2).bind (·.lookup slot) := by
  rw [← by_read (m.split ..), m.split, show m.ended _ (files.under c') links = m.ended (c, c') files links from m.ended_files .., ← m.split, Member.unveil, evaluate_bind]; rfl
end
variable {N O V I : Type} [DecidableEq N] {h : Hash} {H : Game.Log} {M : I → AnyFiles.Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → AnyFiles.Step → Game.Log → Prop} (R : Roster M round total fine more Known)
  (tests : ∀ i j L, Game.Good (AnyFiles.places more) L → Known i none L → Known j none L → (M i).configuration = (M j).configuration → (M i).model.frame = (M j).model.frame → (M i).guard.frame = (M j).guard.frame →
    ∀ o s x p y, (M i).holds o s x p y → (M j).holds o s x p y)
include R tests
theorem caughtKeys {q c log qs i j files files' links links' ps o y f f' p} (ended : Ended (AnyFiles.places more) q h c log qs H) (ended' : Ended (AnyFiles.places more) q h files'.safeguardCommitment log qs H)
    (ok : fine (pieceOf (short (fn h)))) (nb : (AnyFiles.family M round fine more Known).Clean (short (fn h)) H) (known : ∀ k, Known i k H) (known' : ∀ k, Known j k H)
    (a : Logged h H (Compiler.asks h ((M i).once c files links ps o [] f))) (a' : Logged h H (Compiler.asks h ((M j).once c files' links' [] [] y f'))) :
    let r := ((M i).once c files links ps o [] f).evaluate h; let r' := ((M j).once c files' links' [] [] y f').evaluate h
    (p, true) ∈ r.2.1 → r.1.isSome → r.1 = r'.1 → f = f' ∧ (Framed H (M j).model.frame (digOfDigest c) ∧ Framed H (M j).guard.frame (digOfDigest files'.safeguardCommitment)) ∧
      ∃ w ∈ (M j).model.extractor (M j).extract c log, ∃ g ∈ (M j).guard.extractor (M j).extract' files'.safeguardCommitment log,
        (M j).Right w g p o (((M j).protocol.together r'.2.2).bind (·.lookup (number ((files.client.drop 1).take 4)))) := by
  intro _ _ z has eq; have good := ended.good
  obtain ⟨⟨root, outcome⟩, u, _, r, l, b, e, t, k⟩ := by_named ((M i).split ..) a has
  obtain ⟨⟨root', outcome'⟩, u', _, r', l', d, e', t', k'⟩ := by_named ((M j).split ..) a' ((congrArg Option.isSome eq).symm.trans has)
  have inner i {c x y z qs} (run : Check.Does h ((M i).ended c x y) z qs) (lg : Logged h H qs) : (∀ k ∈ (M i).key, k.Under H) ∧
      ∃ f kept qs, Check.Does h (endedWith (M i).protocol.toProtocol (M i).roots c f kept) z qs ∧ Logged h H qs := by
    rw [Member.ended, Check.does_bind] at run; obtain ⟨_, _, _, a, run, rfl⟩ := run
    rw [Check.does_bind] at run; obtain ⟨_, _, _, -, run, rfl⟩ := run
    simp only [logged_append] at lg; exact ⟨(Roster.under i a lg.1).1, _, _, _, run, lg.2.2⟩
  have form i {c x k y z u qs} := have p := R.priced i (pieceOf (short (fn h))); with_form good (h := h) (P := (M i).protocol.toProtocol) rfl (by rw [R.string_eq]; exact p.2.1.1) (p.1 false).1.2.1 (p.1 true).1.2.1
    ⟨lt_trans (by decide +kernel : "batch".length < 10) (by norm_num), by simp⟩ (more := (M i).roots) (fun e me => by obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 me); exact (R.keys i k a).1.1)
    (c := c) (files := x) (kept := k) (root := y) (outcome := z) (u := u) (qs := qs)
  obtain ⟨key, _, _, _, ran, lq⟩ := inner i r l; obtain ⟨key', _, _, _, ran', lq'⟩ := inner j r' l'
  have none i : (M i).model.fileHashes.evaluate h = [] := List.length_eq_zero_iff.1 ((fileHashes_length (M i).model).trans (by rw [show (M i).model.publicFiles = [] from (R.labels i 0 false).2.2]; rfl))
  obtain ⟨_, _, _, _, _, _, s, lo, lr, lf, x, w⟩ := form i ran lq e
  obtain ⟨_, _, _, _, _, _, s', lo', lr', lf', x', w'⟩ := form j ran' lq' e'
  obtain ⟨same, further⟩ := one_line good (x.long (length_littleEndian ..)) (x'.long (length_littleEndian ..)) t t' (k.symm.trans (eq.trans k'))
  obtain ⟨first, rfl⟩ := List.cons.inj (x.one good (same ▸ x'))
  obtain ⟨start, under, ⟨⟩, ⟨⟩⟩ := parts (lo.trans lo'.symm) (lr.trans lr'.symm) (lf.trans lf'.symm) (Prod.mk.inj first).2
  rw [(Prod.mk.inj first).2, R.string_eq] at w; rw [R.string_eq] at w'
  rw [none, none, List.append_nil, List.append_nil] at start
  obtain ⟨frames, -⟩ := R.shows i good known ended.of ok nb b l
  obtain ⟨frames', v, v', ⟨my, my'⟩, found, ew, all⟩ := R.shows j good known' ended.of ok nb d l'
  have one {a b c} : Framed H a c → Framed H b c → a = b := fun ⟨_, l, m⟩ ⟨_, l', m'⟩ => (List.append_inj' (tagged_inj (by omega) (good.inj m m')) (l.trans l'.symm)).1
  have f1 := one frames.1 frames'.1; have f2 := one ((Prod.mk.inj under).2 ▸ frames.2 :) frames'.2
  have top := R.tops i j (pieceOf (short (fn h))) H good (known _) (known' _) start f1 f2 key key'
  simp only [AnyFiles.Member.top, AnyFiles.Top.mk.injEq] at top
  obtain rfl : outcome = outcome' := by
    dsimp only [Committed.namedAt, Member.roots] at w w'; rw [top.1, top.2.1, top.2.2.2.2.1, top.2.2.2.2.2.2.1] at w; exact w.one w'
  obtain ⟨_, pass, lp⟩ := by_passes ((M i).split ..) a b.1 z
  obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M i).protocol.toProtocol) good pass lp
  have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
  dsimp only at s lt; rw [top.2.2.1] at s lt; rw [top.2.2.2.1] at s
  obtain ⟨g, eg, right⟩ := all _ lt _ s p rfl (tests i j H good (known _) (known' _) start f1 f2 _ _ _ _ _ holds)
  have p := (R.priced j (pieceOf (short (fn h)))).1
  exact ⟨further, frames', found, (ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew, g, (ended'.extractor _ _ (p true).1.1 my'.1 my'.2).trans eg, right.1, fun v read => right.2 v (by_reads ((M j).split ..) good a' d.1 read _ _ s)⟩
end KL.ByName
