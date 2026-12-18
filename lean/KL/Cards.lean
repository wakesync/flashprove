-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Cards.lean: the top statements for each line-up (KL/Lineup), in FlashProve's words.
All texts are fixed ahead of the hash function; the program runs only on those whose digest it holds (KL/KlvPin). The honest side is free. A prompt's words: class, eight of the seed, temperature, tokens. -/
import KL.CardsKit
namespace KL.Cards
export KL.Klv (pairOf)
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named)
/-- The next token of the branch that the weights name. -/
def next (f : Player → Spec.Tensors → List ℕ → ℕ) (w : List ℕ → ZMod HashCore.F128.p128) (tokens : List Token) : Option Token := (pair T laid)[laid.branch w]?.map (f · (laid.at .weight w w) tokens)
/-- Its vocabulary and logits. -/
def logits (w : List ℕ → ZMod HashCore.F128.p128) : Option (ℕ × (List ℕ → Row)) := (pair T laid)[laid.branch w]?.map fun S => (S.ends.vocabulary, S.logits (laid.at .weight w w))
variable (U : ServiceTypes) (proof : U.Package → ProofFiles) {Secrets : Type} {Tape : Unit → Type}
  (provers : Iop.Provers (T := (pairOf T laid).kinds U proof) (pairOf T laid).bitChecked Secrets Tape) (draws nextToken claims)
  (other : OtherFiles (Iop.laidOut (T := (pairOf T laid).kinds U proof) (pairOf T laid).bitChecked (pairOf T laid).laid provers draws) Tape) (provider : U.Provider)
  (bitChecking : BitChecking (provers.laidOut (T := (pairOf T laid).kinds U proof) (pairOf T laid).bitChecked (pairOf T laid).laid draws) other)
theorem own {c : ℕ} (zero : c % 7 = 0) {seed : List ℕ} (eight : seed.length = 8) (w) :
    (∀ words reply, (pairMeaning T laid).claim w ([c] ++ words) reply → ∀ i (hi : i < reply.length), next T laid Player.sampled w (words ++ reply.take i) = some reply[i]) ∧
    ∀ prompt reply, (pairMeaning T laid).claim w (c :: seed ++ [0] ++ prompt) reply → ∀ i (hi : i < reply.length), next T laid Player.greedy w (prompt ++ reply.take i) = some reply[i] := by
  refine ⟨fun _ _ ⟨_, m, h⟩ i hi => ?_, fun prompt _ ⟨_, m, h⟩ i hi => ?_⟩ <;> obtain ⟨S, m', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m) <;> rw [next, m'] <;> refine congrArg some ?_
  all_goals simp only [List.cons_append, List.nil_append, List.append_assoc] at h; simpa [Player.sampled_cold eight] using Player.claim_sampled (S := S) zero h i hi
theorem weights_fixed {T T' : Papers} (M M' : Meaning) (U proof) (f : T.model.frame = T'.model.frame) (c : T.model.code = T'.model.code) (r : T.model.rows = T'.model.rows) (t : T.model.tail = T'.model.tail)
    (h : M.Format = M'.Format) (x log) : (Guarded.weightsOf (T.guarded M) U proof x log).map (·.1) = (Guarded.weightsOf (T'.guarded M') U proof x log).map (·.1) :=
  System.extracted (S := (T.guarded M).model) (S' := (T'.guarded M').model) f c r t rfl h _ _
theorem safeguard_fixed {T T' : Papers} (M M' : Meaning) (U proof) (f : T.guard.frame = T'.guard.frame) (c : T.guard.code = T'.guard.code) (r : T.guard.rows = T'.guard.rows) (t : T.guard.tail = T'.guard.tail)
    (h : M.Shaped = M'.Shaped) (x log) : (Guarded.safeguardOf (T.guarded M) U proof x log).map (·.1) = (Guarded.safeguardOf (T'.guarded M') U proof x log).map (·.1) :=
  System.extracted (S := (T.guarded M).safe) (S' := (T'.guarded M').safe) f c r t rfl h _ _
theorem format_read {T T' : Papers} {laid laid'} (read : reading T laid false = reading T' laid' false) : (pairMeaning T laid).Format = (pairMeaning T' laid').Format ∧ laid.lineup.framed.core = laid'.lineup.framed.core ∧
    ∀ w, laid.branch w = laid'.branch w ∧ laid.at .weight w w = laid'.at .weight w w ∧ (logits T laid w).map (·.1) = (logits T' laid' w).map (·.1) := by
  obtain ⟨⟨-, -, -, -, o, w⟩, u⟩ := Layout.bytes_apart read
  simp only [Bool.false_eq_true, if_false] at o w u
  replace u := drawing_framed u
  have n : laid.laid.length = laid'.laid.length := by simpa [Layout.only] using congrArg List.length o
  have br : laid.branch (p := HashCore.F128.p128) = laid'.branch := funext fun x => by rw [Layout.branch, w trivial]; rfl
  have wt (x s : List ℕ → ZMod HashCore.F128.p128) : laid.at .weight x s = laid'.at .weight x s := by rw [Layout.at, tensors_only o, br]; rfl
  have each {α : Type} (g : _ → α) (d : ℕ) : (pair T laid)[d]?.map (fun S => g (S.branch.Format, S.ends.vocabulary)) = (pair T' laid')[d]?.map fun S => g (S.branch.Format, S.ends.vocabulary) := by
    rw [← List.getElem?_map, ← List.getElem?_map, pair, pairAt, Setup.members, n]
    exact congrArg (·[d]?) ((Lineup.framed_cards u g).trans (Lineup.same_weights fun y => g (y.1, y.2.1)))
  refine ⟨Whole.congr o (w trivial) fun x => ?_, u, fun x => ⟨congrFun br x, wt x x, by simp only [logits, Option.map_map, br]; exact each (·.2) _⟩⟩
  have := each (·.1) (laid'.branch x); simp only [Bridge.Branched, wt, br, List.getElem?_map]; revert this
  cases (pair T laid)[laid'.branch x]? <;> cases (pair T' laid')[laid'.branch x]? <;> simp +contextual
/-- One frame gives one vector, read as the same tensors, whichever function reads it. -/
theorem framed_read {T T' : Papers} {laid laid'} (U proof) (read : reading T laid false = reading T' laid' false) (model : T.model.frame = T'.model.frame) :
    (∀ c log, (Guarded.weightsOf (pairOf T laid) U proof c log).map (·.1) = (Guarded.weightsOf (pairOf T' laid') U proof c log).map (·.1)) ∧ (pairMeaning T laid).Format = (pairMeaning T' laid').Format ∧
    laid.lineup.framed.core = laid'.lineup.framed.core ∧ ∀ w, laid.branch w = laid'.branch w ∧ laid.at .weight w w = laid'.at .weight w w ∧ (logits T laid w).map (·.1) = (logits T' laid' w).map (·.1) :=
  let ⟨⟨c, r, t, _⟩, _⟩ := Layout.bytes_apart read; ⟨weights_fixed _ _ U proof model c r t (format_read read).1, format_read read⟩
theorem fixed_read {T T' : Papers} {laid laid'} (U proof) (read : reading T laid false = reading T' laid' false) (model : T.model.frame = T'.model.frame) (ending : laid.lineup.afar = laid'.lineup.afar) :
    ((∀ c log, (Guarded.weightsOf (pairOf T laid) U proof c log).map (·.1) = (Guarded.weightsOf (pairOf T' laid') U proof c log).map (·.1)) ∧
      laid.lineup.core = laid'.lineup.core ∧ (∀ w, logits T laid w = logits T' laid' w) ∧ next T laid Player.sampled = next T' laid' Player.sampled ∧ next T laid Player.greedy = next T' laid' Player.greedy) ∧
    (T.guard.frame = T'.guard.frame → reading T laid true = reading T' laid' true → (∀ c log, (Guarded.safeguardOf (pairOf T laid) U proof c log).map (·.1) = (Guarded.safeguardOf (pairOf T' laid') U proof c log).map (·.1)) ∧
      (Bridge.reach T laid = Bridge.reach T' laid' → (pairMeaning T laid).claim = (pairMeaning T' laid').claim ∧ (pairMeaning T laid).IsRight = (pairMeaning T' laid').IsRight)) := by
  obtain ⟨⟨c, r, t, -, o, w⟩, u⟩ := Layout.bytes_apart read
  simp only [Bool.false_eq_true, if_false] at c r t o w u
  have hm := (drawing_inj u).2; replace u := drawing_core u ending
  have n : laid.laid.length = laid'.laid.length := by simpa [Layout.only] using congrArg List.length o
  have br : laid.branch (p := HashCore.F128.p128) = laid'.branch := funext fun x => by rw [Layout.branch, w trivial]; rfl
  have wt (x s : List ℕ → ZMod HashCore.F128.p128) : laid.at .weight x s = laid'.at .weight x s := by rw [Layout.at, tensors_only o, br]; rfl
  have any {α : Type} {f : Player → α} (k : ∀ {x s r q}, (laid.lineup.members x ⟨laid.lineup.cards, s, r, false⟩ q).map f = (laid'.lineup.members x ⟨laid'.lineup.cards, s, r, false⟩ q).map f)
      (h : (laid'.members ⟨laid'.lineup.cards, T.slots / laid.lineup.cards, Bridge.reach T laid, false⟩ T.terms.toManner).map f = (pair T' laid').map f) (d : ℕ) : (pair T laid)[d]?.map f = (pair T' laid')[d]?.map f := by
    rw [← List.getElem?_map, ← List.getElem?_map, ← h, pair, pairAt, Setup.members, n]; exact congrArg (·[d]?) k
  have each {α : Type} (g : _ → α) := any (Lineup.core_cards u g)
  have part {α : Type} (f : Spec.Branch → α) (d : ℕ) (this : (pair T laid)[d]?.map (f ·.branch) = (pair T' laid')[d]?.map (f ·.branch)) (P : α → Prop) :
      (∃ b ∈ ((pair T laid).map (·.branch))[d]?, P (f b)) ↔ ∃ b ∈ ((pair T' laid').map (·.branch))[d]?, P (f b) := by
    rw [List.getElem?_map, List.getElem?_map]
    cases x : (pair T laid)[d]? <;> cases y : (pair T' laid')[d]? <;> simp_all
  have format : (pairMeaning T laid).Format = (pairMeaning T' laid').Format := Whole.congr o (w trivial) fun x => by
    simp only [Bridge.Branched, wt, br]; exact part (·.Format) _ (each (·.1) (Lineup.same_weights (·.1)) _) (· _)
  have same (x) : logits T laid x = logits T' laid' x := by simp only [logits, wt, br]; exact each (fun y => (y.2.1, y.2.2.1.1 _)) (Lineup.same_weights fun y => (y.2.1, y.2.2 _)) _
  refine ⟨⟨fun _ _ => weights_fixed _ _ U proof model c r t format _ _, u, same, funext₂ fun x _ => ?_, funext₂ fun x _ => ?_⟩, fun guard read => ?_⟩
  iterate 2
    have := each (·.2.2.1.2 (laid.at .weight x x)) (Lineup.same_samplers hm (· _)) (laid.branch x); unfold next; rw [← br, ← wt]
    generalize (pair T laid)[laid.branch x]? = A, (pair T' laid')[laid.branch x]? = B at this ⊢; clear * - this; cases A <;> cases B <;> simp_all [Player.sampled, Player.greedy]
  obtain ⟨⟨c, r, t, -, o, -⟩, q⟩ := Layout.bytes_apart read
  simp only [if_true] at o q
  replace q := (asked_inj q).1
  refine ⟨safeguard_fixed _ _ U proof guard c r t (Guards.congr o (.trans (by rw [guarding, pairAt, Setup.members, n, q]; exact guarding_core u) (congrArg (guardingAt _) (congrArg rawSizes o)))), fun far => ?_⟩
  constructor
  · funext x _ _; simp only [pairMeaning, meaning, Bridge.claim, wt, br]; exact propext (part (·.claim) _ (each (·.2.2.2.1) (by rw [q, far]; exact Lineup.same_claims (·.1)) _) (· _ _ _))
  funext x s _ _ _
  have : laid.at .guard x s = laid'.at .guard x s := by rw [Layout.at, tensors_only o, br]; rfl
  simp only [pairMeaning, meaning, Bridge.IsRight, wt, this, br]; exact propext (part (·.IsRight) _ (each (·.2.2.2.2) (by rw [q, far]; exact Lineup.same_claims (·.2)) _) (· _ _ _ _ _))
/-- **7b.** A frame fixes what is extracted, its format, tensors and vocabulary, unless the two readings have one digest. In bf16 the functions for short and long requests share it. -/
theorem stored {T T' : Papers} {laid laid'} (a : tied T laid) (b : tied T' laid') (U proof)
    (apart : hexDigest (reading T laid false) = hexDigest (reading T' laid' false) → reading T laid false = reading T' laid' false) (model : T.model.frame = T'.model.frame) :
    (∀ c log, (Guarded.weightsOf (pairOf T laid) U proof c log).map (·.1) = (Guarded.weightsOf (pairOf T' laid') U proof c log).map (·.1)) ∧ (pairMeaning T laid).Format = (pairMeaning T' laid').Format ∧
    laid.lineup.framed.core = laid'.lineup.framed.core ∧ ∀ w, laid.branch w = laid'.branch w ∧ laid.at .weight w w = laid'.at .weight w w ∧ (logits T laid w).map (·.1) = (logits T' laid' w).map (·.1) :=
  framed_read U proof (apart (Bridge.tied_eq a b false model)) model
/-- **7.** With the ending, which says whether the function is far, a frame also fixes how it is read. The claim also reads the manner (KL/Request), and the spans of the longest request. -/
theorem fixed {T T' : Papers} {laid laid'} (a : tied T laid) (b : tied T' laid') (U proof)
    (apart : ∀ guard, hexDigest (reading T laid guard) = hexDigest (reading T' laid' guard) → reading T laid guard = reading T' laid' guard) (model : T.model.frame = T'.model.frame) (ending : laid.lineup.afar = laid'.lineup.afar) :
    ((∀ c log, (Guarded.weightsOf (pairOf T laid) U proof c log).map (·.1) = (Guarded.weightsOf (pairOf T' laid') U proof c log).map (·.1)) ∧
      laid.lineup.core = laid'.lineup.core ∧ (∀ w, logits T laid w = logits T' laid' w) ∧ next T laid Player.sampled = next T' laid' Player.sampled ∧ next T laid Player.greedy = next T' laid' Player.greedy) ∧
    (T.guard.frame = T'.guard.frame → (∀ c log, (Guarded.safeguardOf (pairOf T laid) U proof c log).map (·.1) = (Guarded.safeguardOf (pairOf T' laid') U proof c log).map (·.1)) ∧
      (Bridge.reach T laid = Bridge.reach T' laid' → (pairMeaning T laid).claim = (pairMeaning T' laid').claim ∧ (pairMeaning T laid).IsRight = (pairMeaning T' laid').IsRight)) :=
  (fixed_read U proof (apart false (Bridge.tied_eq a b false model)) model ending).imp_right fun k g => k g (apart true (Bridge.tied_eq a b true g))
end KL.Cards
