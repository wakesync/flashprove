-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WorkPaid.lean: under the rule that ends a search for work, the compiled committer and prover ask at most three times as often. -/
import KL.IndexLift
noncomputable section
namespace KL.Credit
open FlashProve FlashProve.Compiler VerifiableInference Counted
local notation "Alg" => DeterministicOracleAlgorithm
variable {α β : Type}
/-- Each query earns three, and pays what the rule asks for it; c is the credit. Q holds of every result. -/
def Paid : Alg α → ℕ → (α → Prop) → Prop
  | .done a, _, Q => Q a
  | .query x k, c, Q => ∃ m ≤ c + 3, FewAlg (endRule x) m Any ∧ ∀ d, Paid (k d) (c + 3 - m) Q
theorem Paid.mono {P Q : α → Prop} (imp : ∀ a, P a → Q a) : ∀ {x : Alg α} {c c'}, Paid x c P → c ≤ c' → Paid x c' Q
  | .done _, _, _, h, _ => imp _ h
  | .query .., _, _, ⟨m, a, b, h⟩, _ => ⟨m, by omega, b, fun d => Paid.mono imp (h d) (by omega)⟩
theorem seq {P : α → Prop} {Q : β → Prop} {f : α → Alg β} : ∀ {x : Alg α} {c}, Paid x c P → (∀ v, P v → Paid (f v) 0 Q) → Paid (x >>= f) c Q
  | .done _, _, h, k => (k _ h).mono (fun _ => id) (Nat.zero_le _)
  | .query .., _, ⟨m, a, b, h⟩, k => ⟨m, a, b, fun d => seq (h d) k⟩
theorem Paid.any {x : Alg α} {Q} (h : Paid x 0 Q) : Paid x 0 Any := h.mono (fun _ _ => trivial) le_rfl
theorem Paid.few {P Q} : ∀ {x : Alg α} {c n}, Paid x c P → FewAlg x n Q → FewAlg (x.underRule endRule) (3 * n + c) Q
  | .done _, _, _, _, h => h
  | .query .., _, _, ⟨m, a, b, h⟩, ⟨_, k⟩ => FewAlg.bind b (fun d _ => ((h d).few (k d)).mono (fun _ => id) (by omega)) (by omega)
theorem each {γ : Type} {f : γ → Alg β} {P : β → Prop} : ∀ {l : List γ}, (∀ a ∈ l, Paid (f a) 0 P) → Paid (l.mapM f) 0 fun r => ∀ b ∈ r, P b
  | [], _ => by rw [List.mapM_nil]; exact fun _ m => nomatch m
  | a :: l, h => by
    rw [List.mapM_cons]
    exact seq (h a List.mem_cons_self) fun _ v => seq (each fun b m => h b (List.mem_cons_of_mem _ m)) fun r w => List.forall_mem_cons.2 ⟨v, w⟩

/- Three lemmas on steps. -/
theorem step_bind {α β : Type} (f : α → DeterministicOracleAlgorithm β) : ∀ a : DeterministicOracleAlgorithm α, (a.bind f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => step_bind f (k d))
theorem step_ruled {α : Type} (rule : HashRule) : ∀ a : DeterministicOracleAlgorithm α, (a.underRule rule).asExperimentStep = a.asExperimentStep.underRule rule
  | .done _ => rfl
  | .query _ k => (step_bind _ _).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun d => step_ruled rule (k d)))
theorem few_none (bits state tries) : ∀ first, Few (nonePasses bits state tries first) tries Any := by
  induction tries with
  | zero => exact fun _ => trivial
  | succ n ih => intro first; rw [nonePasses]; refine Counted.step (few_hash _) (fun _ _ => ?_) (by omega); split; exacts [trivial, ih _]
theorem quiet : ∀ {a : RandomizedOracleAlgorithm α}, a.QueryBound 0 → (a.underRule endRule).QueryBound 0
  | .done _, _ => trivial
  | .sample .., h => fun d => quiet (h d)
theorem Paid.then {x : Alg α} {k : α → RandomizedOracleAlgorithm β} {n m P Q} (h : Paid x 0 P) (few : FewAlg x n Q) (next : ∀ a, ((k a).underRule endRule).QueryBound m) :
    ((x.asExperimentStep.bind k).underRule endRule).QueryBound (3 * n + m) := by
  rw [underRule_bind, ← step_ruled, add_comm]; exact QueryBound.bind' next _ (h.few few).queryBound
theorem after {x : RandomizedOracleAlgorithm α} {k : α → RandomizedOracleAlgorithm β} {m} (h : x.QueryBound 0) (next : ∀ a, ((k a).underRule endRule).QueryBound m) :
    ((x.bind k).underRule endRule).QueryBound m := by
  rw [underRule_bind]; exact QueryBound.bind' next _ (quiet h)
/-- The rule asks once, or as often as the last number tells. -/
theorem rule (x : Bytes) : FewAlg (endRule (bitsOf x)) 1 Any ∨ ∃ j ≤ 41, ∃ s, x = tagged 44 (s ++ littleEndian 8 (2 ^ j - 1)) ∧ FewAlg (endRule (bitsOf x)) (2 ^ j) Any := by
  unfold endRule; split; · exact .inl ⟨one_pos, fun _ => trivial⟩
  rename_i bits e
  have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
  refine .inr ⟨bits + 9, by omega, _, HashCore.bitsOfBytes_injective (of_decide_eq_true (List.find?_some e :)), FewAlg.bind (few_none ..) (fun b _ => ?_) (Nat.sub_le ..)⟩
  have : 0 < 2 ^ (bits + 9) := by positivity
  cases b; exacts [⟨by unfold lastNumber; omega, fun _ => trivial⟩, trivial]
def Clear (x : Bytes) : Prop := ∀ y, x ≠ tagged 44 y
theorem even {x : Bytes} (h : x.length % 2 = 0) : Clear x := fun y e => by
  rw [e, tagged] at h; split at h <;> simp at h <;> omega
theorem other {use : ℕ} (x : Bytes) (small : use < 44 := by decide) : Clear (tagged use x) := fun _ e => small.ne (HashCore.ZK.hInput_use (by omega) (by omega) e)
abbrev Whole (b : Bytes) : Prop := b.length = 32
theorem digest {x} (h : Clear x) : Paid (digestOf x) 0 Any := ⟨1, by omega, (rule x).resolve_right fun ⟨_, _, _, e, _⟩ => h _ e, fun _ => trivial⟩
theorem hashed {x} (h : Clear x) : Paid (hash x) 0 Whole := seq (digest h) fun _ _ => littleEndian_length ..
theorem ask {x} {f : Bytes → Alg β} {c Q} (m) (le : m ≤ c + 3) (h : FewAlg (endRule (bitsOf x)) m Any) (k : ∀ b, Paid (f b) (c + 3 - m) Q) : Paid (hash x >>= f) c Q := ⟨m, le, h, fun _ => k _⟩
theorem search (bits state) : ∀ tries first c, (∀ k, first % 2 ^ 64 < 2 ^ k → 2 * (first % 2 ^ 64) ≤ c + 2 ^ k) → Paid (Compiler.search bits state tries first) c Any
  | 0, _, _, _ => trivial
  | tries + 1, first, c, h => by
    have next (c') (d : Bytes) (k : ∀ k, first % 2 ^ 64 + 1 < 2 ^ k → 2 * (first % 2 ^ 64 + 1) ≤ c' + 2 ^ k) :
        Paid (if number d % 2 ^ bits = 0 then pure (some first) else Compiler.search bits state tries (first + 1)) c' Any := by
      split; · exact True.intro
      refine search bits state tries _ _ fun j lt => ?_
      have := k j; omega
    rw [Compiler.search]
    obtain one | ⟨j, le, s, e, many⟩ := rule (tagged 44 (state ++ littleEndian 8 first))
    · exact ask 1 (by omega) one fun d => next _ d fun k lt => by have := h k; omega
    have p : 0 < 2 ^ j := by positivity
    have q : 2 ^ j ≤ 2 ^ 41 := Nat.pow_le_pow_right (by decide) le
    have n : first % 256 ^ 8 = (2 ^ j - 1) % 256 ^ 8 := by
      rw [← HashCore.ofLE_le, ← HashCore.ofLE_le]; exact congrArg _ (List.append_inj' (tagged_inj (by decide) e) ((littleEndian_length ..).trans (littleEndian_length ..).symm)).2
    have := h j
    refine ask (2 ^ j) (by omega) many fun d => next _ d fun k lt => ?_
    have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) ((Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega))
    omega

/-! ## Trees -/

theorem flat : ∀ {l : List Bytes}, (∀ b ∈ l, Whole b) → l.flatten.length % 2 = 0
  | [], _ => rfl
  | a :: l, h => by
    have := flat fun b m => h b (List.mem_cons_of_mem _ m); have : a.length = 32 := h a List.mem_cons_self
    rw [List.flatten_cons, List.length_append]; omega
theorem leaf {r : LeafRule} (place salt) {content} (h : r = .whole → content.length % 2 = 0) : Paid (r.hash place salt content) 0 Whole := by
  cases r with
  | salted => exact hashed (other _)
  | whole => exact hashed (even (h rfl))
  | parts =>
    refine seq (each (P := Whole) fun _ _ => hashed ?_) fun _ k => hashed ?_ <;> split
    exacts [even (by omega), other _, even (flat k), other _]
theorem above : ∀ {l : List Bytes}, (∀ b ∈ l, Whole b) → Paid (levelAbove l) 0 fun r => ∀ b ∈ r, Whole b
  | [], h | [_], h => h
  | a :: b :: l, h => by
    simp only [List.forall_mem_cons] at h
    exact seq (hashed (even (by simp [h.1, h.2.1]))) fun _ v => seq (above h.2.2) fun _ w => List.forall_mem_cons.2 ⟨v, w⟩
theorem fours : ∀ {l : List Bytes}, (∀ b ∈ l, Whole b) → Paid (levelOfFours l) 0 fun r => ∀ b ∈ r, Whole b
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => fun _ m => nomatch m
  | a :: b :: c :: d :: l, h => by
    simp only [List.forall_mem_cons] at h
    exact seq (hashed (even (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]))) fun _ v => seq (fours h.2.2.2.2) fun _ w => List.forall_mem_cons.2 ⟨v, w⟩
theorem tall : ∀ n {l : List Bytes}, (∀ b ∈ l, Whole b) → Paid (levelsAbove n l) 0 Any ∧ Paid (rootAbove n l) 0 Any
  | 0, _, _ => ⟨trivial, trivial⟩
  | n + 1, _, h => ⟨seq (above h) fun _ v => seq (tall n v).1 fun _ _ => trivial, seq (above h) fun _ v => (tall n v).2⟩
theorem tree {s : TreeShape} {f : Compiler.Leaves} (h : s.rule = .whole → ∀ i, (f i).2.length % 2 = 0) : Paid (s.build f) 0 Any ∧ Paid (s.root f) 0 Any := by
  constructor <;> refine seq (each (P := Whole) fun i _ => leaf _ _ (h · i)) fun _ v => ?_ <;> split
  exacts [seq (fours v) fun _ w => seq (tall _ w).1 fun _ _ => trivial, seq (tall _ v).1 fun _ _ => trivial, seq (fours v) fun _ w => (tall _ w).2, (tall _ v).2]

/-! ## Strategies -/

variable {N : Type} [DecidableEq N]
theorem chained (s l d) : Paid (chain s l d) 0 Any := seq (hashed (other _)) fun _ _ => trivial
theorem flush (t : Transcript) : Paid t.flush 0 Any := by unfold Transcript.flush; split; exacts [trivial, chained ..]
theorem absorb (t : Transcript) (l d) : Paid (t.absorb l d) 0 Any := seq (flush t) fun _ _ => chained ..
theorem cell (s) (c : Cell) : Paid (c.value s) 0 Whole := by cases c <;> exact hashed (other _)
/-- Leaves that are hashed as they are have even length. -/
def Even : Strategy N α → Prop
  | .done _ => True
  | .message _ k | .answer _ _ _ k => Even k
  | .oracle _ s f k => (s.rule = .whole → ∀ i, (f i).2.length % 2 = 0) ∧ Even k
  | .coins _ k | .draw _ k => ∀ c, Even (k c)
  | .work _ k => ∀ c, Even (k c)
theorem run : ∀ (s : Strategy N α), Even s → ∀ t trees file, Paid (s.run t trees file) 0 Any
  | .done _, _, _, _, _ => trivial
  | .message _ k, h, _, _, _ => run k h ..
  | .oracle _ _ _ k, h, _, _, _ => seq (tree h.1).1 fun _ _ => seq (absorb ..) fun _ _ => run k h.2 ..
  | .coins _ k, h, _, _, _ => seq (flush _) fun _ _ => seq (each fun _ _ => cell ..) fun c _ => run (k c) (h c) ..
  | .draw _ k, h, _, _, _ => seq (flush _) fun _ _ => seq (each fun _ _ => cell ..) fun c _ => seq (absorb ..) fun _ _ => run (k c) (h c) ..
  | .answer _ _ m k, h, _, _, _ => seq (P := Any) (by cases m; exacts [flush _, absorb ..]) fun _ _ => run k h ..
  | .work _ k, h, _, _, _ => seq (flush _) fun _ _ => seq (search _ _ _ 0 0 fun _ _ => Nat.zero_le _) fun _ _ => seq (absorb ..) fun _ _ => run (k _) (h _) ..
omit [DecidableEq N] in
theorem Even.salted : ∀ {s : Strategy N α}, Even s → ∀ salts, Even (s.salted salts)
  | .done _, _, _ => trivial
  | .message _ k, h, _ | .answer _ _ _ k, h, _ => Even.salted (s := k) h _
  | .oracle .., h, _ => ⟨h.1, h.2.salted _⟩
  | .coins .., h, _ | .draw .., h, _ | .work .., h, _ => fun c => (h c).salted _
theorem follows_even {cfg z ms} {P : Iop.Prover ℕ α} (h : Follows cfg z ms P) (L : Iop.Layout) : ∀ i j k found, Even (P.dress L i j k found) := by
  induction h with
  | done => exact fun _ _ _ _ => trivial
  | skip _ _ _ ih => exact ih
  | message _ _ ih => exact ih
  | answer _ _ _ ih => exact fun _ _ _ _ => ih ..
  | oracle _ long _ ih => exact fun _ _ _ _ => ⟨fun _ i => by rw [long, width]; split <;> omega, ih ..⟩
  | toss _ _ ih =>
    intro i j k found; rw [Iop.Prover.dress]
    cases L.cells j <;> split
    exacts [fun c => ih c .., fun _ c => ih c .., fun c => ih c .., fun _ c => ih c ..]
theorem write {a : Attempts N α} (h : ∀ b, Even (a b).2) (retry label statement trees) : Paid (a.write retry label statement trees) 0 Any := by
  have one (b : Bool) : Paid (do pure ((a b).1, ← (a b).2.run (← chain (littleEndian 32 0) label (statement (a b).1)) trees [])) 0 Any :=
    seq (chained ..) fun _ _ => seq (run _ (h b) ..) fun _ _ => trivial
  refine seq (one false) fun _ _ => ?_
  split; exacts [one true, trivial]

/-! ## Committer and prover -/

section
variable {X : Type} (part : Committed N X)
omit [DecidableEq N]
theorem strung (pieces) : Paid (drawString pieces) 0 Any := (each fun _ _ => hashed (other _)).any
theorem files : Paid part.fileHashes 0 Any := seq (each fun _ _ => hashed (other _)) fun _ _ => trivial
theorem point (r) : Paid (part.point r) 0 Whole := seq (chained ..) fun _ _ => cell ..
theorem named (r) : Paid (part.commitment r) 0 Any := seq (files part) fun _ _ => digest (other _)
theorem commit (h : part.anchor.2.rule ≠ .whole) (pieces x r) : Paid (part.commit pieces x r) 0 Any :=
  seq (strung _) fun _ _ => seq (tree (absurd · h)).2 fun _ _ => seq (point ..) fun _ _ => seq (tree (LeafRule.noConfusion ·)).2 fun _ _ => named ..
end
def Orderly {X : Type} {part : Committed N X} (q : part.Prover) : Prop := part.anchor.2.rule ≠ .whole ∧ part.copy.2.rule ≠ .whole ∧ ∀ s r x b, Even (q.attempts s r x b).2
theorem release {X : Type} {part : Committed N X} {q : part.Prover} (h : Orderly q) (s) : Paid (part.release s q) 0 fun r => ∀ c, Paid (r.statement c) 0 Any :=
  seq (tree (absurd · h.1)).1 fun _ _ => seq (each fun _ _ => (tree (absurd · h.2.1)).1) fun _ _ => seq (each fun _ _ => hashed (other _)) fun _ v => seq (tall _ v).1 fun _ _ =>
    seq (point ..) fun _ _ => seq (tree (LeafRule.noConfusion ·)).1 fun _ _ => seq (named ..) fun _ _ => seq (files _) fun _ _ => seq (write (h.2.2 _ _ _) ..) fun _ _ _ =>
      seq (hashed (other _)) fun _ _ => seq (hashed (other _)) fun _ _ => trivial
variable {W G V : Type} {P : Protocol W G V} {c : P.Committers} (a : Orderly c.model) (b : ∀ part m, Orderly (c.safeguard part m))
include a b
theorem both : Paid (P.release c) 0 fun r => (∀ c, Paid (r.1.statement c) 0 Any) ∧ ∀ c, Paid (r.2.statement c) 0 Any := by
  refine seq (strung _) fun s _ => seq (release a _) fun _ v => seq (P := fun r => ∀ c, Paid (r.statement c) 0 Any) ?_ fun _ w => ⟨v, w⟩
  have (o : Option _) (f : ∀ part, o = some part → part.Prover) (b : ∀ part m, Orderly (f part m)) :
      Paid (o.pelim (pure {}) fun (part : Committed P.Name G) m => part.release s (f part m)) 0 fun r => ∀ c, Paid (r.statement c) 0 Any := by
    cases o; exacts [fun _ => trivial, release (b ..) _]
  exact this _ _ b
theorem prove {q : P.Prover} (h : ∀ s d d' b, Even (q.attempts s d d' b).2) (names) : Paid (P.prove c q names) 0 Any := by
  refine seq (each (P := Any) fun _ _ => seq (hashed (other _)) fun _ _ => seq (hashed (other _)) fun _ _ => seq (hashed (other _)) fun _ _ => seq (P := Any) ?_ fun _ _ => trivial) fun _ _ =>
    seq (P := Any) (seq (both a b) fun _ k => seq (each fun _ _ => hashed (other _)) fun _ v => seq (tall _ v).1 fun _ _ => seq (files _) fun _ _ => seq (k.1 _) fun _ _ => seq (k.2 _) fun _ _ =>
      seq (strung _) fun _ _ => seq (write (h _ _ _) ..) fun _ _ => trivial) fun _ _ => trivial
  split; exacts [(hashed (other _)).any, trivial]
end KL.Credit

namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference Counted Credit Guarded
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W : S.Witnesses} (yes : S.passes)
include yes
theorem orderly (mode x r) : Orderly ((S.laidStaff H W).committers mode x r).model ∧ ∀ part m, Orderly (((S.laidStaff H W).committers mode x r).safeguard part m) := by
  refine ⟨⟨nofun, nofun, fun s _ point b => Even.salted (s := .answer _ _ _ _) (follows_even (System.once_follows _ _ _ (sides yes).1 ..) ..) _⟩, ?_⟩
  rintro _ ⟨⟩
  exact ⟨nofun, nofun, fun s _ point b => Even.salted (s := .answer _ _ _ _) (follows_even (System.once_follows (S.at s).safe _ _ (sides yes).2 ..) ..) _⟩
theorem paid_prove (mode x r tape texts names) : Paid ((S.laidStaff H W).prove mode x r tape texts names) 0 Any :=
  prove (orderly yes mode x r).1 (orderly yes mode x r).2 (fun s d d' b => (follows_even ((S.at s).both_follows H (W.at s x) yes mode (W.load s x) r.1 tape.1 texts d.1 d'.1 b) ..).salted _) _
theorem ruledAsks (first : S.Mode) (batches queries bitChecks s w) :
    ((ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)).service s w).AsksAtMost (3 * S.toPair.sizes.start) (3 * S.toPair.batchEffort) 0 := by
  have none {α : Type} [Fintype α] [Nonempty α] first : (withSalts (CodeToy.uniform α) S.forest (2 ^ 35) first).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  refine ⟨fun _ => True, ?_, always_true _, fun state _ => ⟨fun mode requests => ⟨?_, always_true _⟩, fun _ ask => ⟨trivial, always_true _⟩⟩⟩
  · refine Credit.after (none _) fun r => Paid.then (m := 0) (P := Any) (Q := Any) (Credit.seq (Credit.both (orderly (W := W) yes first (w, s) r).1 (orderly yes first (w, s) r).2) fun _ _ => ?_)
      (Counted.step (m := DeterministicOracleAlgorithm) (few_both (W := W) yes first (w, s) r) (fun _ _ => ?_) le_rfl) fun _ => ?_
    exacts [trivial, trivial, trivial]
  · rw [show 3 * S.toPair.batchEffort = 3 * (S.toPair.batchEffort - 1) + (3 * 1 + 0) by have : 0 < S.toPair.batchEffort := Nat.succ_pos _; omega]
    refine Credit.after (none _) fun tape => Paid.then (paid_prove (W := W) yes mode (w, s) state.1 tape _ _) (few_prove (W := W) yes mode (w, s) state.1 tape _ _) fun _ =>
      Paid.then (hashed (other (use := 9) _)) (few_hash _) fun _ => ?_
    trivial
theorem scoredAsks (first : S.Mode) (batches queries bitChecks since s w) {a b} (start : S.toPair.sizes.start ≤ a) (turn : S.toPair.batchEffort ≤ b) :
    (((S.scoredService H W batches queries bitChecks since).service s w).underRule endRule).AsksAtMost (3 * a) (3 * b) 0 := by
  have change {I : Interface} {x : Service I} (f) : (x.underRule endRule).AsksAtMost (3 * S.toPair.sizes.start) (3 * S.toPair.batchEffort) 0 → ((x.onRequests f).underRule endRule).AsksAtMost (3 * a) (3 * b) 0 :=
    fun ⟨R, x, y, z⟩ => ⟨R, QueryBound.mono' _ (by omega) x, y, fun u v => ⟨fun m _ => ((z u v).1 m _).imp_left (QueryBound.mono' _ (by omega)), (z u v).2⟩⟩
  rw [scored_eq]; exact change _ (ruledAsks yes first batches queries bitChecks s w)
end KL.Spun
