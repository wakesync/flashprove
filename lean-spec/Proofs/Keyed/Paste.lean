-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Agree
import Proofs.Serves.Page
import Proofs.Writer.Release

/-! A batch under the indexer's key is the held batch with the index's openings pasted in. -/

noncomputable section
namespace Proofs.Keyed
open Statements Proofs.Prover Proofs.Compiler Proofs.Writer KL.Paths
open FlashProve.Compiler (besideSetup)
open DeterministicAlgorithm (evaluate_bind evaluate_pure)
local notation "srcRead" => FlashProve.Compiler.Reading.at
variable {α β : Type} {h : Hash} {name n : ℕ} {word : ℕ → Bytes} {tree : Statements.Tree} {out : α → β} {salts : ℕ × ℕ → Bytes}

theorem absorb_pending (t : Transcript) (label data) : ((t.absorb label data).evaluate h).pending = [] := by
  simp only [Transcript.absorb, chain, evaluate_bind, evaluate_pure]
theorem flush_pending (t : Transcript) : (t.flush.evaluate h).pending = [] := by
  unfold Transcript.flush; split; exacts [‹_›, rfl]
theorem flush_empty {t : Transcript} (e : t.pending = []) : t.flush.evaluate h = t := by rw [Transcript.flush, if_pos e]; rfl

theorem calm_toss {work count} {next : List Bytes → Verifier α} {clear} (c : Calm name n ((Verifier.toss work count next).toRounds out) clear) (coins) :
    Calm name n ((next coins).toRounds out) true := by
  rw [Verifier.toRounds] at c; split at c <;> exact c coins

/-- Both writers end alike. -/
theorem write_alike (v : Verifier α) : ∀ s i t sent file file' clear, Calm name n (v.toRounds out) clear → (clear → t.pending = []) → (∀ e ∈ sent, e.1 ≠ name) →
    ((v.write salts s i t (sent ++ [(name, word, tree)]) file).evaluate h).map (·.2) = (((v.inline name word).write salts s i t sent file').evaluate h).map (·.2) := by
  induction v with
  | query own places next ih =>
    intro s i t sent file file' clear c e a
    obtain ⟨k, l⟩ := lookup_last name (word, tree) sent a
    simp only [Verifier.toRounds, Calm, List.cons.injEq, and_true] at c
    rw [Verifier.inline]; split <;> rename_i z
    · subst z; rw [if_pos rfl] at c
      simp only [Verifier.write, k, evaluate_bind, flush_empty (e c.1.2.1)]
      exact ih _ _ _ _ _ _ _ _ (c.2 [_]) (fun _ => e c.1.2.1) a
    · simp only [Verifier.write, l own z]
      split
      · rfl
      · simp only [evaluate_bind]; exact ih _ _ _ _ _ _ _ _ (c.2 [_]) (fun _ => flush_pending _) a
  | message length next ih =>
    intro s i t sent file file' clear c e a
    cases s <;> simp only [Verifier.inline, Verifier.write]
    exact ih _ _ _ _ _ _ _ _ (c _) nofun a
  | oracle own format next ih =>
    intro s i t sent file file' clear c e a
    cases s <;> simp only [Verifier.inline, Verifier.write, evaluate_bind]
    exact ih _ _ _ (_ :: sent) _ _ _ c.2 (fun _ => absorb_pending ..) (List.forall_mem_cons.2 ⟨c.1, a⟩)
  | toss work count next ih =>
    intro s i t sent file file' clear c e a
    cases s <;> simp only [Verifier.inline, Verifier.write, evaluate_bind]
    split <;> simp only [evaluate_bind, evaluate_pure] <;> exact ih _ _ _ _ _ _ _ _ (calm_toss c _) (fun _ => absorb_pending ..) a
  | _ => intro s i t sent file file' clear c e a; cases s <;> rfl

theorem build_length (format : OracleFormat) (salt symbol) : ((format.build salt symbol).evaluate h).root.length = 32 := by
  have fours : ∀ l : List Bytes, ∀ x ∈ (levelOfFours l).evaluate h, x.length = 32 := fun l => by
    fun_induction levelOfFours l
    · simp only [evaluate_bind, evaluate_pure, List.forall_mem_cons]; exact ⟨length_hash _, ‹_›⟩
    · nofun
  simp only [OracleFormat.build, evaluate_bind]
  split <;> simp only [evaluate_bind, evaluate_pure] <;> refine Serves.over_length _ _ ?_
  · exact fours _
  · rw [DeterministicAlgorithm.evaluate_mapM]
    refine List.forall_mem_map.2 fun i _ => ?_
    unfold LeafRule.hash; split <;> simp only [evaluate_bind, length_hash]

theorem search_found {work state tries k} (e : (search work state tries).evaluate h = some k) :
    k < tries ∧ number ((Statements.hash (tagged 44 (state ++ littleEndian 8 k))).evaluate h) % 2 ^ work = 0 := by
  have : ∀ (l : List ℕ) (f : ℕ → DeterministicAlgorithm Bool), (l.findM? f).evaluate h = l.find? fun n => (f n).evaluate h := fun l f => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.findM?, evaluate_bind, List.find?_cons]; cases (f a).evaluate h; exacts [ih, rfl]
  rw [search, this] at e
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some e), by simpa using List.find?_some e⟩

theorem lookup_shapes (roots : List (ℕ × OracleFormat × Bytes)) (own) :
    (roots.map fun x => (x.1, x.2.1.toShape, x.2.2)).lookup own = (roots.lookup own).map fun y => (y.1.toShape, y.2) := by
  induction roots with
  | nil => rfl
  | cons a l ih => obtain ⟨a, b⟩ := a; simp only [List.map_cons, List.lookup_cons, ih]; split <;> rfl

theorem spent_at {x : FlashProve.Compiler.Reading α} {u rest b} (e : srcRead h x (u ++ rest) = some (b, rest)) : srcRead h (spent x) (u ++ rest) = some ((b, u), rest) := by
  refine (FlashProve.Compiler.Check.at_bind h (x _) _).trans ?_
  rw [show FlashProve.Compiler.Check.at h (x (u ++ rest)) = _ from e]; simp

/-- The held file, read and written anew, is the file under the key, which is in step. -/
theorem write_pasted {tree' format} (same : SameTree n tree tree') (opened : ∀ places : List ℕ, (∀ i ∈ places, i < n) → ∀ rest,
      Reading.at h (OracleFormat.opening format tree.root places) (tree.opening places ++ rest) = some (places.map word, rest)) (v : Verifier α) :
    ∀ s i t sent roots file file' clear, Calm name n (v.toRounds out) clear → (clear → t.pending = []) → (∀ e ∈ sent, e.1 ≠ name) → (∀ e ∈ roots, e.1 ≠ name) →
    InStep h salts (v.inline name word) s i t sent roots → ∃ a b r kept last,
      ((v.inline name word).write salts s i t sent file').evaluate h = some (file' ++ a, r, kept) ∧
      (v.write salts s i t (sent ++ [(name, word, tree)]) file).evaluate h = some (file ++ b, r, kept) ∧ ∀ rest,
      srcRead h (recode name (pasting word tree') (v.toRounds out) t.toSrc (roots.map fun x => (x.1, x.2.1.toShape, x.2.2))) (a ++ rest) = some ((out r, b), rest) ∧
      Reading.at h ((v.inline name word).run t roots) (a ++ rest) = some ((r, last), rest) ∧
      Reading.at h (v.run t (roots ++ [(name, format, tree.root)])) (b ++ rest) = some ((r, last), rest) := by
  induction v with
  | accept r =>
    intro s i t sent roots file file' clear c e a b k
    cases s <;> simp only [Verifier.inline, InStep] at k
    exact ⟨[], [], r, _, t, by rw [List.append_nil]; rfl, by rw [List.append_nil]; rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | reject => intro s i t sent roots file file' clear c e a b k; simp only [Verifier.inline, InStep] at k
  | message length next ih =>
    intro s i t sent roots file file' clear c e a b k
    cases s <;> simp only [Verifier.inline, InStep] at k
    rename_i bytes s
    obtain ⟨x, y, r, kept, last, u, w, z⟩ := ih _ _ _ _ _ _ (file ++ bytes) (file' ++ bytes) _ (c _) nofun a b k.2
    refine ⟨bytes ++ x, bytes ++ y, r, kept, last, by rw [← List.append_assoc]; exact u, by rw [← List.append_assoc]; exact w, fun rest => ?_⟩
    have z := z rest
    at_simp [Verifier.inline, Verifier.toRounds, recode, Verifier.run, List.append_assoc, FlashProve.Compiler.Reading.at_read_append h k.1, z.2, and_true]
    erw [z.1]; rfl
  | oracle own f next ih =>
    intro s i t sent roots file file' clear c e a b k
    cases s <;> simp only [Verifier.inline, InStep] at k
    have l := build_length (h := h) f (fun place => salts (i, place)) ‹ℕ → Bytes›
    simp only [Verifier.inline, Verifier.write, evaluate_bind]
    generalize (f.build _ _).evaluate h = T at k l ⊢
    obtain ⟨x, y, r, kept, last, u, w, z⟩ := ih _ _ _ _ _ (file ++ T.root) (file' ++ T.root) _ c.2 (fun _ => absorb_pending ..)
      (List.forall_mem_cons.2 ⟨c.1, a⟩) (List.forall_mem_cons.2 ⟨c.1, b⟩) k
    refine ⟨T.root ++ x, T.root ++ y, r, kept, last, by rw [← List.append_assoc]; exact u, by rw [← List.append_assoc]; exact w, fun rest => ?_⟩
    have z := z rest
    at_simp [Verifier.toRounds, recode, Verifier.run, List.append_assoc, FlashProve.Compiler.Reading.at_read_append h l, absorb_eq, z.2.1, true_and]
    exact ⟨by erw [z.1]; rfl, z.2.2⟩
  | toss work count next ih =>
    intro s i t sent roots file file' clear c e a b k
    cases s <;> simp only [Verifier.inline, InStep] at k
    by_cases zero : work = 0
    · simp only [if_pos zero] at k
      obtain ⟨x, y, r, kept, last, u, w, z⟩ := ih _ _ _ _ _ _ file file' _ (calm_toss c _) (fun _ => absorb_pending ..) a b k.2
      refine ⟨x, y, r, kept, last, ?_, ?_, fun rest => ?_⟩
      iterate 2 simp only [Verifier.inline, Verifier.write, if_pos zero, evaluate_bind, evaluate_pure, u, w]
      at_simp [Verifier.inline, Verifier.toRounds, recode, Verifier.run, if_pos zero, flush_eq, absorb_eq, state_eq, coins_eq, z rest, and_self]
    · simp only [if_neg zero] at k
      obtain ⟨m, found⟩ := Option.isSome_iff_exists.1 (k.1 zero).2
      have ok := search_found found
      have num : number (littleEndian 8 m) = m := by
        rw [← number_eq]
        exact (FlashProve.Compiler.CodeToy.number_littleEndian ..).trans (Nat.mod_eq_of_lt (ok.1.trans_le ((Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (k.1 zero).1 9)).trans (by norm_num))))
      rw [found, Option.getD_some] at k
      obtain ⟨x, y, r, kept, last, u, w, z⟩ := ih _ _ _ _ _ _ (file ++ littleEndian 8 m) (file' ++ littleEndian 8 m) _ (calm_toss c _) (fun _ => absorb_pending ..) a b k.2
      refine ⟨littleEndian 8 m ++ x, littleEndian 8 m ++ y, r, kept, last, ?_, ?_, fun rest => ?_⟩
      iterate 2 simp only [Verifier.inline, Verifier.write, if_neg zero, evaluate_bind, evaluate_pure, found, Option.getD_some, u, w, List.append_assoc]
      at_simp [Verifier.inline, Verifier.toRounds, recode, Verifier.run, if_neg zero, flush_eq, absorb_eq, state_eq, coins_eq, z rest, and_self, List.append_assoc,
        FlashProve.Compiler.Reading.at_read_append h (Serves.littleEndian_length 8 m), num, ok, if_true, flush_absorb]
  | query own places next ih =>
    intro s i t sent roots file file' clear c e a b k
    obtain ⟨found, l⟩ := lookup_last name (word, tree) sent a
    obtain ⟨found', l'⟩ := lookup_last name (format, tree.root) roots b
    simp only [Verifier.toRounds, Calm, List.cons.injEq, and_true] at c
    rw [Verifier.inline] at k ⊢
    by_cases z : own = name
    · subst z; rw [if_pos rfl] at c k ⊢
      obtain ⟨x, y, r, kept, last, u, w, z⟩ := ih (places.map word) _ _ _ _ _ (file ++ tree.opening places) file' _ (c.2 [_]) (fun _ => e c.1.2.1) a b k
      refine ⟨x, tree.opening places ++ y, r, kept, last, u, ?_, fun rest => ?_⟩
      · simp only [Verifier.write, found, evaluate_bind, flush_empty (e c.1.2.1), w, List.append_assoc]
      at_simp [Verifier.toRounds, recode, pasting, Verifier.run, if_true, found', List.append_assoc, opened _ c.1.2.2.2, flush_empty (e c.1.2.1), List.headD_cons, z rest,
        same.2 _ c.1.2.2.2, and_self]
    · rw [if_neg z] at k ⊢
      rw [InStep] at k
      obtain ⟨⟨symbols, T⟩, p, ⟨f, root⟩, q, opens, k⟩ := k
      replace p : sent.lookup own = _ := p
      replace q : roots.lookup own = _ := q
      obtain ⟨x, y, r, kept, last, u, w, z'⟩ := ih (places.map symbols) _ _ _ _ _ (file ++ T.opening places) (file' ++ T.opening places) _ (c.2 [_]) (fun _ => flush_pending _) a b k
      refine ⟨T.opening places ++ x, T.opening places ++ y, r, kept, last, ?_, ?_, fun rest => ?_⟩
      iterate 2 simp only [Verifier.write, l own z, p, evaluate_bind, u, w, List.append_assoc]
      have all : srcRead h (openAll (roots.map fun x => (x.1, x.2.1.toShape, x.2.2)) [own] places) (T.opening places ++ (x ++ rest)) = some ([places.map symbols], x ++ rest) := by
        at_simp [openAll, List.mapM_cons, List.mapM_nil, lookup_shapes, q, Option.map_some, ← opening_same _ _ _ _, opens]
      at_simp [Verifier.toRounds, recode, Verifier.run, List.cons.injEq, z, false_and, if_false, l' own z, q, List.append_assoc, opens, spent_at all, List.headD_cons,
        Bool.false_eq_true, flush_eq, z' rest, and_self]

theorem checkFile_head {Secret} {S : Encoding Secret} {g l s key C file r} (e : Check.at h (S.checkString g l s key C file) = some r) :
    r.1 = file.take (98 + S.answerLength) ∧ r.2.2 = (file.drop 66).take (32 + S.answerLength) := by
  simp only [Encoding.checkString, Encoding.readProof, Reading.at_whole, FlashProve.Compiler.finished, Reading.at_bind, Reading.at_read, Reading.at_pure, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨_, ⟨_, ⟨_, ⟨-, rfl⟩, _, ⟨-, rfl⟩, _, ⟨-, rfl⟩, _, ⟨-, rfl⟩, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩, _, -, rfl⟩, -, rfl⟩ := e
  simp only [List.drop_drop, and_true]
  rw [show 98 + S.answerLength = 2 + 32 + 32 + (32 + S.answerLength) by omega, List.take_add (i := 2 + 32 + 32), List.take_add (i := 2 + 32), List.take_add (i := 2)]

theorem checkFiles_value {Secret} {S : Encoding Secret} {g s} {files : SecretStrings} {r : CommitOutput} (shaped : Shaped S h r)
    (yes : (Check.at h (S.checkStrings g s r.commitment files)).isSome) (current : files.link.getD files.commitString = r.proof) (copy : files.copy = r.copy) :
    Check.at h (S.checkStrings g s r.commitment files) = some (r.statement, r.sent.2.root, r.sample) := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 yes
  rw [e]
  simp only [Encoding.checkStrings, Check.at_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, first, a, e⟩ := e
  have (y : Bytes × Bytes × Bytes) (k : y.1 = r.proof.take (98 + S.answerLength) ∧ y.2.2 = (r.proof.drop 66).take (32 + S.answerLength))
      (e : Check.at h (checkCopy r.commitment y.1 y.2.1 y.2.2 files.copy) = some x) : some x = some (r.statement, r.sent.2.root, r.sample) := by
    simp only [checkCopy, Check.at_bind, Check.at_liftM, Check.at_pure, Option.bind_some, Option.bind_eq_some_iff] at e
    obtain ⟨_, -, e⟩ := e
    rw [← e, shaped.statement, shaped.sample, ← shaped.root, k.1, k.2, copy]
  cases l : files.link <;> simp only [l, Option.getD, Check.at_bind, Check.at_pure, Option.bind_some, Option.bind_eq_some_iff] at e current
  · exact this _ (current ▸ checkFile_head a) e
  · obtain ⟨y, b, e⟩ := e; exact this _ (current ▸ checkFile_head b) e

theorem twoAttempts_alike {A B : Bool → DeterministicAlgorithm (Option (Bytes × α × Bool))} {Q : Bool → Bytes → Bytes → α → Prop} {U V}
    (u : (twoAttempts A).evaluate h = U) (v : (twoAttempts B).evaluate h = V) (alike : ((B false).evaluate h).map (·.2) = ((A false).evaluate h).map (·.2))
    (each : ∀ s : Bool, (¬s ∧ ∀ y, (A s).evaluate h = some y → y.2.2 = false) ∨
      ∃ a b r kept, (A s).evaluate h = some (a, r, kept) ∧ (B s).evaluate h = some (b, r, kept) ∧ Q s a b r) :
    ∃ s a b r, U = (s, a, some r) ∧ V = (s, b, some r) ∧ Q s a b r := by
  subst u v
  obtain ⟨d, -⟩ | ⟨a, b, r, _, u, w, q⟩ := each true
  · exact (d rfl).elim
  have first := each false
  simp only [twoAttempts, evaluate_bind]
  generalize (A false).evaluate h = x at alike first
  generalize (B false).evaluate h = y at alike first
  obtain _ | ⟨_, _, _ | _⟩ := x <;> obtain _ | ⟨_, _, _ | _⟩ := y <;> simp only [Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_false] at alike
  iterate 2 exact ⟨true, a, b, r, by simp [u], by simp [w], q⟩
  obtain ⟨-, d⟩ | ⟨a, b, r, _, ⟨⟩, ⟨⟩, q⟩ := first
  exacts [(nomatch d _ rfl), ⟨false, _, _, _, rfl, rfl, q⟩]

/-- The published files hold these releases, pass their checks, and lie beside the implementation's first files. -/
structure Front (P : HolographicProtocol) (h : Hash) (c : Commitment) (first : FlashProve.Compiler.ProofFiles) (published : ProofStrings) (r : CommitOutput × CommitOutput) : Prop where
  same : r.1.commitment = c ∧ r.2.commitment = first.safeguardCommitment
  beside : ∀ batch, besideSetup (first.weights, first.safeguardWeights) { srcFiles r with batch } = ProofStrings.src { published with batch }
  current : published.weights.link.getD published.weights.commitString = r.1.proof ∧ published.safeguard.link.getD published.safeguard.commitString = r.2.proof
  copy : published.weights.copy = r.1.copy ∧ published.safeguard.copy = r.2.copy
  passes : (Check.at h (P.weights.checkStrings false (P.drawString.evaluate h) c published.weights)).isSome ∧
    (Check.at h (P.safeguard.checkStrings true (P.drawString.evaluate h) first.safeguardCommitment published.safeguard)).isSome
  opened : Opened h P.weights.copy r.1.sent ∧ Opened h P.safeguard.copy r.2.sent
  bare : published.Bare

variable {P : HolographicProtocol} {Mode W G : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G ℕ} {X : Sealing modes} {p : P.BatchLayout} {mode : Mode}

theorem proveBatch_form (h : Hash) (p : P.BatchLayout) (r texts masks salts) : ∃ (root : Bytes) (readers : _), root.length = 32 ∧
    ∀ (Q : HolographicProtocol) (q : Q.BatchLayout) (index : CommittedIndex) (online : OnlineProver), Q.maxBatchSize q = P.maxBatchSize p →
      online.masks (index.key.sample.take 32) = masks → let string := Q.drawString.evaluate h
      let head (second : Bool) : Bytes := [0, second.toUInt8] ++ root ++ littleEndian 32 0
      let y := (twoAttempts fun second => do
        (Q.onlineBatch q second string r.1.sample r.2.sample index.key.sample).write (fun index => salts (2 + second.toNat, index))
          (online.prover second string r.1.sample r.2.sample (index.key.sample.take 32)) 0
          (← chain (littleEndian 32 0) "batch" (Q.batchHeader q index.key ++ r.1.statement ++ head second ++ r.2.statement))
          ([(1, r.1.sent), (8, r.2.sent)] ++ index.sent) []).evaluate h
      (Q.proveBatch q index r texts online salts).evaluate h = (head y.1 ++ y.2.1, readers) := by
  refine ⟨?_, ?_, ?_, fun Q q index online size same => ?_⟩
  rotate_left 3
  · simp only [HolographicProtocol.proveBatch, evaluate_bind, evaluate_pure, size, same, toUInt8_eq]; rfl
  · refine Serves.over_length _ _ ?_
    rw [DeterministicAlgorithm.evaluate_mapM]
    exact List.forall_mem_map.2 fun _ _ => length_hash _

theorem pasted (seals : P.Seals p mode modes X) (N : Indexing Mode KL.Tag) (all) (indexes : P.Indexes p mode X h (N.at all mode)) {c first published r}
    (front : Front P h c first published r) (shaped : Shaped P.weights h r.1 ∧ Shaped P.safeguard h r.2) {online : OnlineProver} {salts}
    (steady : Steady P.held h (p, (N.at all mode).tag) r (online.held (p, (N.at all mode).tag)) salts) (texts) :
    let m := (p, (N.at all mode).tag); let held := (P.held.proveBatch m {} r texts (online.held m) salts).evaluate h
    let made := (P.proveBatch p (P.indexer.evaluate h p) r texts online salts).evaluate h
    (made.1 = ((X.pasted N all c first mode { srcFiles r with batch := held.1 }).evaluate h).batch ∧ made.1.take 66 = held.1.take 66 ∧ made.2 = held.2) ∧
    ∀ client, Check.at h (P.checkBatch p (P.indexer.evaluate h p).key (c, first.safeguardCommitment) { published with batch := made.1, slotString := client }) =
      Check.at h (P.held.checkBatch m {} (c, first.safeguardCommitment) { published with batch := held.1, slotString := client }) := by
  obtain ⟨_, model, guard, link, link', batch, X, out, I, index, rfl, w, wl, s, sl, matched, key, rounds, take⟩ := seals
  simp only [Sealing.pasted, Sealing.paste, Src.evaluate_bind, Src.evaluate_pure, front.beside]
  generalize N.at all mode = own at *
  obtain ⟨honest, same, word⟩ := indexes
  obtain ⟨passes, tag⟩ := (take h _ _).1 honest.taken
  obtain ⟨name, shape, -⟩ := key own.tag own.sealed
  obtain ⟨⟨rfl, guarded⟩, -, current, copy, yes, opened, bare⟩ := front
  rw [← guarded] at yes ⊢
  have one := checkFiles_value shaped.1 yes.1 current.1 copy.1
  have two := checkFiles_value shaped.2 yes.2 current.2 copy.2
  have drawn := P.drawString_eq h
  generalize hs : P.drawString.evaluate h = string at *
  have truly : P.trueWord p string = I.word string := by rw [HolographicProtocol.trueWord, index]; rfl
  have tree := build_same (h := h) I.format (fun _ => []) (I.word string) (fun i => ([], I.word string i)) fun _ _ => rfl
  have opens := opened_build (h := h) I.format (salt := fun _ => []) (.inl (by have := honest.fills.bare; rwa [shape] at this)) (I.word string)
  have long := build_length (h := h) I.format (fun _ => []) (I.word string)
  have made := P.evaluate_indexer h index
  simp only [PublicIndex.commit, evaluate_bind, evaluate_pure, hs] at made
  rw [show (I.format.toShape.build _).evaluate h = own.tree by rw [honest.tree, shape, word, truly]; rfl] at tree
  generalize (I.format.build _ _).evaluate h = T at made tree opens long
  have pointed : ((I.point T.root).evaluate h).length = 32 := by simp only [PublicIndex.point, evaluate_bind, length_hash]
  generalize (I.point T.root).evaluate h = point at made pointed
  rw [← same] at passes tag
  have sealed : (P.indexer.evaluate h p).key.commitment = own.sealed := by rw [same]; rfl
  generalize P.indexer.evaluate h p = K at *
  have sample : K.key.sample = point ++ I.answer string point := by rw [made, IndexKey.sample, List.append_assoc, List.drop_left' long]
  have root : K.key.root = T.root := by rw [made, IndexKey.root, List.append_assoc, List.take_left' long]
  have cut : K.key.sample.take 32 = point := by rw [sample, List.take_left' pointed]
  have named : K.key.identifier.length = 32 := by rw [made]; simp only [PublicIndex.identifier, evaluate_bind, length_hash]
  have tagged : own.tag.1 = K.key.identifier ++ point := by rw [← tag, IndexKey.tag_val named (cut ▸ pointed), cut]
  have last : own.tag.1.drop 32 = point := by rw [tagged, List.drop_left' named]
  have true' : P.trueSample (p, own.tag) string = K.key.sample := by rw [HolographicProtocol.trueSample, index, last, sample]; rfl
  have described : P.held.batchHeader (p, own.tag) {} = P.batchHeader p K.key := by
    simp only [HolographicProtocol.batchHeader, IndexKey.tagBytes, cut, tagged, IndexKey.sample, List.drop_nil, List.take_nil, List.append_nil, List.append_assoc]
  have second (b : Bool) : FlashProve.Iop.isSecond [0, b.toUInt8] = b := by cases b <;> rfl
  have runs (b : Bool) := rounds own.tag own.sealed (by rw [last, ← sealed, cut]) string [0, b.toUInt8] (r.1.sample, []) (r.2.sample, [])
  simp only [second, ← sealed] at runs
  have calm (b : Bool) : Calm indexOracle I.format.symbols ((P.onlineBatch p b string r.1.sample r.2.sample K.key.sample).toRounds (out own.tag b)) true := by
    have := honest.fits.calm [0, b.toUInt8] (r.1.sample, []) (r.2.sample, [])
    rwa [name, shape, ← drawn, ← sealed, runs] at this
  obtain ⟨top, readers, wide, form⟩ := proveBatch_form h p r texts (online.masks point) salts
  rw [form P p K online rfl (by rw [cut]), form P.held (p, own.tag) {} (online.held (p, own.tag)) rfl (congrArg online.masks last)]
  replace steady := steady opened.1 opened.2
  have hs' : P.held.drawString.evaluate h = string := hs
  dsimp only [OnlineProver.held] at steady ⊢
  simp only [hs, hs', true', truly, last, cut, described, List.append_nil, show K.sent = [(indexOracle, I.word string, T)] by rw [made]] at steady ⊢
  generalize v : (twoAttempts _).evaluate h = V
  generalize u : (twoAttempts _).evaluate h = U
  obtain ⟨b, x, y, outcome, rfl, rfl, final, z⟩ := twoAttempts_alike u v
    (by simp only [evaluate_bind]; exact write_alike _ _ _ _ _ _ _ _ (calm false) (fun _ => rfl) (by simp [indexOracle]))
    fun b => (steady b _ (length_chain ..)).imp (And.imp_right fun d y e => d [] y ((evaluate_bind ..).symm.trans e)) fun k => by
      obtain ⟨x, y, outcome, kept, k⟩ := write_pasted (word := I.word string) tree (fun places lt => opens places fun i m => ⟨lt i m, by
        have := honest.fills.long i (by rw [shape]; exact lt i m); rwa [word, truly, shape] at this⟩) _ _ _ _ _ _ [] [] _ (calm b) (fun _ => rfl) (by simp [indexOracle]) (by simp [indexOracle]) k
      obtain ⟨u, v, z⟩ := (exists_and_left.1 k).imp_right exists_and_left.1
      exact ⟨x, y, outcome, kept, (evaluate_bind ..).trans u, (evaluate_bind ..).trans v, z⟩
  clear u v steady
  replace z := z []
  simp only [List.append_nil] at z
  have l : ([0, b.toUInt8] : Bytes).length = 2 ∧ top.length = 32 ∧ (littleEndian 32 0).length = 32 := ⟨rfl, wide, Serves.littleEndian_length ..⟩
  have retried : (([0, b.toUInt8] : Bytes).getD 1 0 == 1) = b := by cases b <;> rfl
  refine ⟨⟨?_, by rw [List.take_left' (by simp [l]), List.take_left' (by simp [l])], trivial⟩, fun client => ?_⟩
  · have a := (checkFiles_eq w wl string _ published.weights bare.1).trans (congrArg (Option.bind · _) one)
    have a' := (checkFiles_eq s sl string _ published.safeguard bare.2).trans (congrArg (Option.bind · _) two)
    obtain ⟨q, resolved, a⟩ := Option.bind_eq_some_iff.1 a
    obtain ⟨q', resolved', a'⟩ := Option.bind_eq_some_iff.1 a'
    let files : FlashProve.Compiler.ProofFiles := { (ProofStrings.src published).1 with weights := q.1, safeguardWeights := q'.1 }
    rw [Sealing.rewrite_eq (q := ({ files with batch := _ ++ x }, q.2, q'.2)) (Sealing.front_of honest.taken (by
      at_simp [FlashProve.Compiler.Protocol.resolve, ProofStrings.src, ← drawn, resolved, resolved']; rfl))]
    have k := by_at (h := h) (P := (Src.modes P.randomString model guard link link' batch).at (mode, own.tag)) (cs := (r.1.commitment, r.2.commitment)) (files := files) (kept := (q.2, q'.2))
      (go := fun s o d d' => recode (X.key (mode, own.tag) own.sealed).name (pasting own.word own.tree) ((X.key (mode, own.tag) own.sealed).rounds s o d d'))
      (q := (string, linkOf P.weights false (r.1.statement, r.1.sent.2.root, r.1.sample), linkOf P.safeguard true (r.2.statement, r.2.sent.2.root, r.2.sample)))
      (rest := x) (b := (out own.tag b outcome, y)) (by at_simp [front, ← drawn]; erw [a, a']; rfl) l (by
        rw [name]
        simp only [linkOf, KL.Paths.opened, Src.evaluate_bind, fileHashes_eq w.toShaped, (matched own.tag).configuration, (matched own.tag).label, described, name, ← sealed, runs, word, truly, List.append_nil]
        simp only [List.append_assoc] at z ⊢; exact z.1)
    simp only [Key.rewrite, Src.evaluate_bind, Src.evaluate_pure]
    rw [show VerifiableInference.DeterministicOracleAlgorithm.evaluate h _ = _ from k]; rfl
  · at_simp [HolographicProtocol.checkBatch, HolographicProtocol.checkBatchString, hs, hs', index, Option.elim, passes, one, two, described, List.append_assoc,
      FlashProve.Compiler.Reading.at_read_append h l.1, FlashProve.Compiler.Reading.at_read_append h l.2.1, FlashProve.Compiler.Reading.at_read_append h l.2.2,
      retried, true', truly, root, show P.held.index (p, own.tag) = none from rfl, Option.toList, List.map_cons, List.map_nil, List.append_nil]
    simp only [List.append_assoc] at z
    rw [z.2.1, z.2.2]

end Proofs.Keyed
