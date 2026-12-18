-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NearWords.lean: how near each curve of a program lies to its real function, behind kld near; tables are no words and aren't held. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslMachine
namespace KL.Says.Words
open StatementLanguage (Architecture Operation Neurons Attention Curve)

/-- Real functions for curves, turns and scales of the inner program. The spec's function never reads them. `unheld` stands for any that no rule tests. -/
inductive Word | silu | relu2 | geluTanh | exp | sigmoid | rope | scaledRope | logPosition | inverseRoot | mamba | unheld
  deriving DecidableEq

/-- A table or the format's own curve is no word. -/
def curveWords : Curve → List Word
  | .silu => [.silu] | .reluSquared => [.relu2] | .geluTanh => [.geluTanh] | .table | .ofFormat => [] | _ => [.unheld]
def attentionWords (A : Attention) : List Word :=
  (match A.scoreCurve with | .exponential => [.exp] | .ofFormat => [] | _ => [.unheld]) ++
  (match A.position with | .rotary _ _ _ _ _ .none => [.rope] | .rotary .. => [.scaledRope] | .none | .table .. => [] | _ => [.unheld]) ++
  (match A.queryFactor with | none => [] | some f => if f.byStep then [] else if f.byHead ∨ f.power ∨ f.slope = .weight then [.unheld] else [.logPosition]) ++
  match A.scale with | some .scalar => [] | some (.inverseRoot _) => [.inverseRoot] | _ => [.unheld]
/-- The words in a part of a program. -/
def wordsOf : Operation → List Word
  | .attention A => attentionWords A
  | .dense n => curveWords n.curve
  | .experts E => (match E.router.curve with | .sigmoid => [.sigmoid] | .ofFormat => [] | _ => [.unheld]) ++ curveWords E.expert.curve
  | .pooledTiles P => curveWords P.tile.curve
  | .stateSpace _ => [.mamba]
  | _ => [.unheld]

/-- Each word of each part is near its function. The part is number k of block b in layer i. -/
def EachWord (a : Architecture) (Near : (i : ℕ) → (b : StatementLanguage.Block) → (k : ℕ) → Operation → Word → Prop) : Prop :=
  ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ q ∈ b.parts.zipIdx, ∀ word ∈ wordsOf q.1.operation, Near i b q.2 q.1.operation word

/-- **int, blocks of attention and neurons.** Units (nats in integers) are those of the tables. Tests of tables: silu within 1/8, less toward 0, as far as a gate's
sum reaches, and within a sixteenth of the argument, 1/32 of the first step and a grain, in straight pieces with slopes near SiLU's. exp: within 1/16 of its size and 1/4096; past 1,024 rows also small weights. sigmoid: within 1/128.
RoPE is exact: sines and cosines times the first entry, to the nearest integer, on the rows of the key. -/
def NearInts (N : Ints.Numbers) (a : Architecture) (rows i : ℕ) (b : StatementLanguage.Block) (k : ℕ) : Operation → Word → Prop :=
  let L := N.layer i; let H := L.half k; let X := Ints.rules.enter a N ⟨i, 1⟩ b
  let silu (n : Neurons) (experts : ℕ) (sum : Ints.Input → (List ℕ → ℤ) → ℤ) :=
    ∀ j < n.count, IsCloseSilu (H.curve (j / 128)) H.reach ∧ ∀ e < experts, ∀ s, |sum (X s) (H.gate e j)| ≤ H.reach
  fun
  | .dense n, .silu => silu n 1 (·.line a.width n.inputBias)
  | .experts E, .silu => silu E.expert E.router.experts fun x =>
      L.route.sum a.width E.expert.inputBias x (KL.Ints.largest (L.route.logit a.width x) (E.router.experts - 1))
  | .experts _, .sigmoid => ∃ bits, IsSigmoid bits L.route.curve
  | .attention A, .exp => IsExp L.heads.curve ∧ (1024 < rows → Ints.Full L.heads A.heads rows)
  | .attention A, .rope => ∀ base s t p x y, A.position = .rotary base s t p x y →
      ¬base.negative ∧ IsRotary (base.mantissa * 10 ^ base.exponent) rows (p / 2) (N.cos 0 0) (N.sin 0 0)
  | _, _ => False

/-- **int in chunks.** As above on the rows of a chunk. Where segments of keys are joined, a key's weight is within 1/15 of exp and 1/2000 of the
best key's, and one unit of the factors more. log_position is exact: the factor times the first entry, to the nearest integer, at each chunk. -/
def NearJoined (N : Joined.Numbers) (a : Architecture) (i : ℕ) (b : StatementLanguage.Block) (k : ℕ) : Operation → Word → Prop
  | .attention A, .logPosition => ∀ f ∈ A.queryFactor, ∀ s, f.slope = .value s →
      ¬s.negative ∧ IsWarmth (s.mantissa * 10 ^ s.exponent) ((a.context - 1 + f.offset) / f.step + 1) N.factor
  | .attention A, word => NearInts N.toNumbers a (Joined.chunk A) i b k (.attention A) word ∧
      (N.joins i → ∀ n ∈ [N.keys, Joined.chunk A], Joined.IsJoined (N.layer i).heads.curve (N.step i) (N.share i) n)
  | other, word => NearInts N.toNumbers a 0 i b k other word

open Super in
/-- **int, Nemotron's blocks.** The curves are fixed, and near their words up to where they turn level. relu2: within 1/3 and 1/16 of the argument.
Mamba2: silu as above, softplus within 1/32, decays within 1/64 and, carried along, 1/31. -/
def NearHybrid : Word → Prop
  | .exp => IsExp Attention.falling
  | .sigmoid => IsSigmoid 30 sigmoid.value
  | .relu2 => IsSquared (rectify 12 5) (255 * 2 ^ 12) ∧ IsSquared (rectify 13 6) (255 * 2 ^ 13)
  | .mamba => (∀ S ∈ [plainX, finerX, bcSilu, plainZ, finerZ], let reach := (2 ^ S.cut * S.most - 1).toNat; IsSilu S.value reach reach) ∧
      IsLogSoftplus logStep.value (2 ^ 25 - 1) ∧ IsDoubling 26 decaying.value (6 * 2 ^ 22 - 1) ∧ Walks ∧ Shortens
  | _ => False

open Bf16 in
/-- **bf16.** The curves are fixed. exp: within 0.4% down to 144 octaves under the best key. silu: within 1.34% from -8 up, 9.1% down to -99, and 0 below. sigmoid: within 1/128. -/
def NearFloats : Word → Prop
  | .exp => ∀ x : ℚ, 0 ≤ x ∧ x < 144 → 0.99636 ≤ decay x * (2 : ℝ) ^ (x : ℝ) ∧ decay x * (2 : ℝ) ^ (x : ℝ) ≤ 1.003744
  | .silu => (∀ x : ℚ, -25345 / 256 ≤ x ∧ x ≤ 2 ^ 132 → 1 / 2 ^ 136 < |x| → Off (if -8 ≤ x then 0.0134 else 0.091) x) ∧
      ∀ x < -25345 / 256, Bf16.silu x = 0
  | .sigmoid => ∀ t : ℚ, |Bf16.sigmoid t - 1 / (1 + Real.exp (-t))| ≤ 1 / 128
  | _ => False

/-- The tables of turns equal the numbers for these words, rounded to 16 bits. -/
def InTables (w : Bf16.Layer) (rows : ℕ) (A : Attention) (word : Word) : Prop := word ∈ [.rope, .scaledRope, .logPosition, .inverseRoot] ∧ let x := Words.of A; Fix.Turns x.position x.scale x.factor w rows
/-- **bf16, with its tables**, on the key's rows and all of the context but its last. -/
def NearExact (N : ℕ → Bf16.Layer) (a : Architecture) (rows i : ℕ) : Operation → Word → Prop
  | .attention _, .exp => NearFloats .exp
  | .attention A, word => InTables (N i) (max rows (a.context - 1)) A word
  | _, word => NearFloats word

/-- **bf16 with all kinds.** Attention and gated neurons as above. sigmoid of several experts: within 1/128. relu2: the square of a number within 1/256 of the argument and 2^-20, up to 2^15.
Mamba2: silu as above, softplus within 1/32 and 2^-16, powers of two within 1/64 in each octave. Nothing is said of the windows, which drop keys 16 to 24 octaves down, or of the rounding of keys and queries. -/
def NearMixed (N : ℕ → Bf16.Layer) (a : Architecture) (rows i : ℕ) : Operation → Word → Prop
  | _, .mamba => NearFloats .silu ∧ Blend.Follows
  | _, .relu2 => Blend.Follows
  | _, .sigmoid => NearFloats .sigmoid ∧ Blend.Follows
  | other, word => NearExact N a rows i other word

/-- **bf16 with rounded_scores.** The curves are fixed. exp: within 1/500 down to 168 octaves under the best key; no word bounds the rounding of a score's products. Where all keys are seen, log_position is rounded to 16 bits, and the scale is the constant 66856 / 2^16. -/
def NearRemote (N : ℕ → Bf16.Layer) (a : Architecture) (i : ℕ) : Operation → Word → Prop
  | _, .exp => Remote.Decays
  | .attention A, .logPosition => Bf16.heated A.queryFactor ∧ Remote.Heats
  | .attention A, word => if A.mask.span = .all then word = .inverseRoot ∧ A.scale = some (.inverseRoot 128) ∧ Remote.Scaled else InTables (N i) (a.context / 16) A word
  | _, word => NearFloats word

/-- **What the words are held to**, for one architecture or a frame. -/
def HeldTo (a : Architecture) (rows : ℕ) : Says.Numbers → Prop
  | .ints N => EachWord a (NearInts N a rows)
  | .joined N => EachWord a (NearJoined N a)
  | .hybrid _ => EachWord a fun _ _ _ _ => NearHybrid
  | .floats N => EachWord a fun i _ _ => NearExact N a rows i
  | .remote N => EachWord a fun i _ _ => NearRemote N a i
  | .mixed N => EachWord a fun i _ _ => NearMixed N a rows i

/-- **int in the class far.** As int in chunks, with segments of 2,048 keys past the first chunk. -/
def NearChunks (N : Menu.Chunks.Numbers) (a : Architecture) (i : ℕ) (b : StatementLanguage.Block) (k : ℕ) : Operation → Word → Prop
  | .attention A, .logPosition => ∀ f ∈ A.queryFactor, ∀ s, f.slope = .value s →
      ¬s.negative ∧ IsWarmth (s.mantissa * 10 ^ s.exponent) ((a.context - 1 + f.offset) / f.step + 1) N.factor
  | .attention A, word => NearInts N.toNumbers a 8192 i b k (.attention A) word ∧ Joined.IsJoined (N.layer i).heads.curve N.step N.share 2048
  | other, word => NearInts N.toNumbers a 0 i b k other word

/-- **The same for the families of a class.** In the third family only exp is a word. Past 1,024 rows small weights are near exp too, and past a chunk those of joined segments. In the class far Mamba2's decays are within 1/64 and 2^-22, its weights within 1/64 and 2^-11, and carried along 1/31. -/
def HeldToInClass (a : Architecture) (rows : ℕ) : Menu.Numbers → Prop
  | .ints N => EachWord a (NearInts N a rows)
  | .hybrid _ => EachWord a fun _ _ _ _ word => NearHybrid word ∧ (word = .exp → 1024 < rows → IsExpToTheTail Super.Attention.falling)
  | .broad N => EachWord a fun i _ _ _ word => word = .exp ∧ IsExp KL.Ints.power ∧
      (1024 < rows → Ints.Full (Menu.Broad.weighing N i) (2 * ((Menu.Broad.sizes a N i).p + 1)) rows)
  | .chunks N => EachWord a (NearChunks N a)
  | .distant _ => EachWord a fun _ _ _ _ word => NearHybrid word ∧ (word = .exp → IsExpToTheTail Super.Attention.falling ∧ Menu.Distant.Full rows) ∧ (word = .mamba → Menu.Distant.Lowered)

/-! ## Proofs -/

theorem layer_mem {a : Architecture} {i} (h : i < a.layers.length) : a.layers.getD i [] ∈ a.layers := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem plain_words {n : Neurons} {word} (h : Ints.plain n) (m : word ∈ curveWords n.curve) : word = .silu ∧ n.curve = .silu := by
  have := (of_decide_eq_true h).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e <;> simp_all [curveWords]

theorem nearInts {N : Ints.Numbers} {a : Architecture} {rows i b k o word} (takes : Ints.takes o)
    (h : Ints.Follows N rows a.width i k (Ints.rules.enter a N ⟨i, 1⟩ b) o) (m : word ∈ wordsOf o) : NearInts N a rows i b k o word := by
  cases o with
  | dense n => obtain ⟨rfl, e⟩ := plain_words takes m; exact h e
  | pooledTiles P => exact (h (plain_words (of_decide_eq_true takes).1 m).2).elim
  | experts E =>
    obtain ⟨-, plain, curve⟩ := of_decide_eq_true takes
    rcases List.mem_append.1 m with m | m
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at curve
      rcases curve with e | e <;> simp only [e, List.mem_singleton, List.not_mem_nil] at m
      subst m; exact h.2 e
    · obtain ⟨rfl, e⟩ := plain_words plain m; exact h.1 e
  | attention A =>
    obtain ⟨shape, -, -, curve, whole⟩ := of_decide_eq_true takes
    have factor : A.queryFactor = none := by rw [shape]
    have scale : A.scale = some .scalar := by rw [shape]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at curve
    simp only [wordsOf, attentionWords, factor, scale, List.append_nil, List.mem_append] at m
    rcases m with m | m
    · rcases curve with e | e <;> simp only [e, List.mem_singleton, List.not_mem_nil] at m
      subst m; exact h.1 e
    · split at m
      · cases List.mem_singleton.1 m; exact h.2
      next x y => exfalso; revert whole x; rw [y]; simp +contextual [Ints.whole]
      iterate 2 cases m
      next _ x y z =>
        exfalso; revert whole x y z; cases A.position <;> simp [Ints.whole]
  | _ => cases takes

theorem takes_of_ints {a : Architecture} (h : Ints.supports a) : ∀ layer ∈ a.layers, ∀ b ∈ layer, ∀ p ∈ b.parts, Ints.takes p.operation :=
  fun layer x b y p z => ((((of_decide_eq_true h).2.2 layer x).2 b y).2.2.2 p z).2

theorem heldInts {N : Ints.Numbers} {a : Architecture} {rows} (takes : ∀ layer ∈ a.layers, ∀ b ∈ layer, ∀ p ∈ b.parts, Ints.takes p.operation)
    (h : (Says.Numbers.ints N).Near a rows) : EachWord a (NearInts N a rows) :=
  fun i hi b m q x _ y => nearInts (takes _ (layer_mem hi) b m _ (List.fst_mem_of_mem_zipIdx x)) (h i hi b m q x) y

theorem heldJoined {N : Joined.Numbers} {a : Architecture} {rows} (s : Joined.supports a) (h : (Says.Numbers.joined N).Near a rows) :
    EachWord a (NearJoined N a) := by
  intro i hi b m q x word y
  obtain ⟨s₁, s₂⟩ := of_decide_eq_true s
  have p := List.fst_mem_of_mem_zipIdx x
  have plain : Ints.takes (Joined.plain q.1.operation) := takes_of_ints s₁ _ (List.mem_map_of_mem (layer_mem hi)) _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem p)
  have own := s₂ _ (layer_mem hi) b m _ p
  have h := h i hi b m q x
  generalize q.1.operation = o at *
  cases o with
  | attention A =>
    by_cases late : word = .logPosition
    · subst late; exact h.2.2
    have near : NearInts N.toNumbers a (Joined.chunk A) i b q.2 (.attention { A with queryFactor := none, mask := {} }) word := by
      refine nearInts plain h.1.2 ?_
      simp only [wordsOf, attentionWords, List.mem_append] at y ⊢
      rcases y with (y | y) | y
      · exact .inl (.inl y)
      · exfalso
        simp only [Joined.takes, Bool.and_eq_true] at own
        have own := own.2
        split at own
        · rw [of_decide_eq_true own] at y; cases y
        · rw [of_decide_eq_true own] at y; simp [Joined.heads] at y; exact late y
        · cases own
      · exact .inr y
    have : NearInts N.toNumbers a (Joined.chunk A) i b q.2 (.attention A) word := by cases word <;> exact near
    cases word <;> first | exact ⟨this, fun j => (h.2.1 j).1⟩ | exact (late rfl).elim
  | _ => exact nearInts (N := N.toNumbers) (a := a) (rows := 0) (i := i) (b := b) (k := q.2) plain h y

theorem hybrid_words {l : List Operation} (h : Hybrid.takes l) (f : Hybrid.Follows) : ∀ o ∈ l, ∀ word ∈ wordsOf o, NearHybrid word := by
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := f
  unfold Hybrid.takes at h
  split at h
  · simp only [List.forall_mem_singleton, wordsOf]; exact ⟨f₃, f₄, f₅, f₇⟩
  · rw [of_decide_eq_true h]; simp only [List.forall_mem_singleton]; exact List.forall_mem_singleton.2 f₂
  · obtain ⟨x, y⟩ := of_decide_eq_true h
    rw [x, y]; simpa [wordsOf, curveWords, Hybrid.squared, Hybrid.routed] using ⟨f₆, f₁, f₆⟩
  · cases h

theorem second_words {A c} {l : List Operation} (h : Floats.takes c [[.attention A], l]) (f : Floats.Follows) : ∀ o ∈ l, ∀ word ∈ wordsOf o,
    NearFloats word ∧ word ≠ .exp ∧ ∀ B, o ≠ .attention B := by
  unfold Floats.takes at h
  split at h
  · next e =>
    cases e
    obtain ⟨-, x, -, y⟩ := of_decide_eq_true h
    have silu : NearFloats .silu := ⟨f.2.1, f.2.2.1⟩
    refine List.forall_mem_cons.2 ⟨by rw [x]; simpa [wordsOf, curveWords, Floats.gated] using silu, fun o m => ?_⟩
    have := List.all_eq_true.1 y o m
    split at this
    · rw [of_decide_eq_true this]; simpa [wordsOf, curveWords, Floats.gated, Floats.routed] using ⟨f.2.2.2, silu⟩
    · cases this
  · cases h

theorem table_words {h k g chunk rows w word} {x : Words} (near : x.near chunk) (turns : ¬x.free → Fix.Turns x.position x.scale x.factor w rows) (y : word ∈ wordsOf (.attention (Floats.heads h k g x))) :
    word = .exp ∨ word ≠ .exp ∧ (word = .logPosition → x.factor ≠ none) ∧ InTables w rows (Floats.heads h k g x) word := by
  by_cases free : x.free
  · obtain ⟨a, b, c⟩ := (of_decide_eq_true near).2 free
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with a | a <;> simp_all [wordsOf, attentionWords, Floats.heads]
  have t := turns free; obtain ⟨a, _, b, -⟩ := id t
  refine (em _).imp_right fun n => ⟨n, and_assoc.1 ⟨?_, t⟩⟩
  obtain ⟨P, s, q, _⟩ := x; obtain ⟨a, c⟩ := Bool.and_eq_true_iff.1 a; clear t turns near
  simp only [wordsOf, attentionWords, Floats.heads, List.mem_append, List.mem_singleton, n, false_or] at y
  rcases y with (y | y) | y
  · rcases P with _ | ⟨_, _, _, _, _, _ | _⟩ | _ | _ <;> first | (cases a; done) | (cases y; done) | (cases List.mem_singleton.1 y; simp)
  · rcases q with _ | ⟨_ | _, _, _, _ | _, _ | _, _ | _⟩ <;> first | (cases c; done) | (simp at y; done) | (simp at y; simp [y])
  · rcases b with rfl | ⟨_, rfl, -⟩ <;> simp at y; simp [y]

theorem operation_mem {layer : List StatementLanguage.Block} {b : StatementLanguage.Block} {q : StatementLanguage.Part × ℕ} (m : b ∈ layer) (x : q ∈ b.parts.zipIdx) :
    ∃ l ∈ layer.map (·.parts.map (·.operation)), q.1.operation ∈ l :=
  ⟨_, List.mem_map_of_mem m, List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx x)⟩

/-- **Such numbers are near each word of a program that the format takes.** -/
theorem heldTo {N : Says.Numbers} {a : Architecture} {rows} (s : N.supports a) (law : N.Lawful a rows) (h : N.Near a rows) : HeldTo a rows N := by
  cases N with
  | ints N => exact heldInts (takes_of_ints s) h
  | joined N => exact heldJoined s h
  | hybrid N =>
    intro i hi b m q x
    exact hybrid_words ((of_decide_eq_true s).2 _ (layer_mem hi) b m).2 h _ (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx x))
  | floats N =>
    intro i hi b m q x word y
    have t := (of_decide_eq_true s).2 _ (layer_mem hi)
    have turns := law.2 i hi b m _ (List.fst_mem_of_mem_zipIdx x)
    obtain ⟨l, m, x⟩ := operation_mem m x
    generalize List.map _ (a.layers.getD i []) = o at t m
    have t' := t
    unfold Floats.takes at t'
    split at t'
    · rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · have e := List.mem_singleton.1 x; obtain ⟨u, v⟩ := (of_decide_eq_true t').1.1
        rw [e, u] at y ⊢
        rcases table_words v (turns _ e trivial) y with rfl | ⟨n, -, k⟩
        exacts [h.1, by cases word <;> first | exact k | exact (n rfl).elim]
      · obtain ⟨n, -, v⟩ := second_words t h _ x _ y
        generalize q.1.operation = o at v
        cases o <;> first | exact n | exact (v _ rfl).elim
    · cases t'
  | mixed N =>
    intro i hi b m q x word y
    have t := ((of_decide_eq_true s).2 _ (layer_mem hi)).2
    have turns := law.2 i hi b m _ (List.fst_mem_of_mem_zipIdx x)
    obtain ⟨l, m, x⟩ := operation_mem m x
    generalize List.map _ (a.layers.getD i []) = o, q.1.operation = p at *
    obtain ⟨f, g⟩ := h
    have lift (k : NearExact N a rows i p word) : NearMixed N a rows i p word := by cases word; exacts [k, g, k, k, ⟨f.2.2.2, g⟩, k, k, k, k, ⟨⟨f.2.1, f.2.2.1⟩, g⟩, k]
    have first {l} (t : Blend.mixes a.context l) (x : p ∈ l) : NearMixed N a rows i p word := by
      unfold Blend.mixes at t; split at t
      · cases List.mem_singleton.1 x; cases List.mem_singleton.1 y; exact ⟨⟨f.2.1, f.2.2.1⟩, g⟩
      unfold Floats.takes at t; split at t; swap; · cases t
      rename_i e; cases e; cases List.mem_singleton.1 x; obtain ⟨u, v⟩ := (of_decide_eq_true t).1.1
      refine lift ?_; rw [u] at y ⊢
      rcases table_words v (turns _ rfl trivial) y with rfl | ⟨n, -, k⟩
      exacts [f.1, by cases word <;> first | exact k | exact (n rfl).elim]
    unfold Blend.takes at t; split at t
    · exact first t (List.mem_singleton.1 m ▸ x)
    · obtain ⟨t, u⟩ := of_decide_eq_true t
      rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; · exact first t x
      rcases u with u | u
      · unfold Blend.picked at u; split at u; swap; · cases u
        obtain ⟨u, v⟩ := of_decide_eq_true u; rw [u, v] at x
        rcases x with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp [wordsOf, curveWords, Hybrid.squared, Hybrid.routed] at y
        exacts [y ▸ g, y.elim (· ▸ ⟨f.2.2.2, g⟩) (· ▸ g)]
      obtain ⟨n, -, v⟩ := second_words u f _ x _ y
      exact lift (by cases p <;> first | exact n | exact (v _ rfl).elim)
    · cases t
  | remote N =>
    intro i hi b m q x word y
    have t := (of_decide_eq_true s).2 _ (layer_mem hi)
    have turns := law.2 i hi b m _ (List.fst_mem_of_mem_zipIdx x)
    obtain ⟨l, m, x⟩ := operation_mem m x
    generalize List.map _ (a.layers.getD i []) = o at t m
    unfold Remote.takes at t
    split at t
    · next A more =>
      obtain ⟨e, t⟩ := of_decide_eq_true t
      rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · have u := List.mem_singleton.1 x; replace turns := turns _ u
        rw [u, e.1] at y ⊢; generalize Words.of A = x at *
        obtain ⟨z, hot, c, -⟩ | ⟨s, f, v⟩ := e.2
        · rw [z] at y ⊢; generalize x.factor = g at y hot c ⊢; replace c := (Bool.and_eq_true_iff.1 c).2
          have y : word = .exp ∨ word = .logPosition ∨ word = .inverseRoot := by
            rcases g with _ | ⟨_ | _, _, _, _ | _, _ | _, _ | _⟩ <;> first | (cases c; done) | (simp [wordsOf, attentionWords, Floats.heads, Words.far] at y; tauto)
          rcases y with rfl | rfl | rfl
          exacts [h.2.1, ⟨hot, h.2.2.2⟩, by simpa [NearRemote, Floats.heads, Words.far] using h.2.2.1]
        have far : x.span ≠ .all := by rw [s]; nofun
        rcases table_words v (turns far) y with rfl | ⟨n, l, k⟩
        exacts [h.2.1, by cases word <;> first | exact (if_neg far).mpr k | exact (n rfl).elim | exact (l rfl f).elim]
      · obtain ⟨n, u, v⟩ := second_words t h.1 _ x _ y
        generalize q.1.operation = o at v
        cases o <;> first | exact (v _ rfl).elim | (cases word <;> first | exact (u rfl).elim | exact n)
    · cases t

theorem heldToInClass {N : Menu.Numbers} {a : Architecture} {rows} (s : Menu.supports N a) (h : N.Near a rows) : HeldToInClass a rows N := by
  cases N with
  | ints N => exact heldInts (takes_of_ints (a := { a with logitGain := .one }) (of_decide_eq_true s).2) h.2
  | hybrid N =>
    intro i hi b m q x word y
    exact ⟨hybrid_words ((of_decide_eq_true s).2.2 _ (layer_mem hi) b m).2 h.1.2 _ (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx x)) word y, fun _ => h.2⟩
  | broad N =>
    intro i hi b m q x word y
    have t := List.all_eq_true.1 (of_decide_eq_true s).2.2 _ (layer_mem hi)
    unfold Menu.Broad.takes at t
    split at t
    · rw [(of_decide_eq_true t).1] at m
      have x := List.fst_mem_of_mem_zipIdx x
      rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> rw [List.mem_singleton.1 x] at y
      · exact ⟨List.mem_singleton.1 y, h.2.1.1.1, fun long => h.2.1.1.2 long i hi⟩
      · cases y
    · cases t
  | distant N =>
    intro i hi b m q x word y
    exact ⟨hybrid_words ((of_decide_eq_true s).2.2 _ (layer_mem hi) b m).2 h.1.1.2 _ (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx x)) word y, fun _ => h.2, fun _ => h.1.2⟩
  | chunks N =>
    intro i hi b m q x word y
    obtain ⟨s₁, s₂⟩ := of_decide_eq_true s
    have p := List.fst_mem_of_mem_zipIdx x
    have plain : Ints.takes (Menu.Chunks.plain q.1.operation) := takes_of_ints (of_decide_eq_true s₁).2 _ (List.mem_map_of_mem (layer_mem hi)) _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem p)
    have own := s₂ _ (layer_mem hi) b m _ p
    have h := h.2 i hi b m q x
    generalize q.1.operation = o at *
    cases o with
    | attention A =>
      by_cases late : word = .logPosition
      · subst late; exact fun f e => (h.2.2 f e).2
      obtain ⟨shape, -, -, curve, -⟩ := of_decide_eq_true plain
      have scale : A.scale = some .scalar := congrArg (·.scale) shape
      have kind : (A.position = .none ∨ A.position = .table false 1 (.modulo 8192)) ∧ (A.queryFactor = none ∨ A.queryFactor = some Menu.Chunks.late) := by
        have := (of_decide_eq_true own).2.2.2; split at this; exacts [⟨.inl ‹_›, by simpa using this⟩, ⟨.inr this.2.2, .inl this.1⟩]
      replace curve : A.scoreCurve = .exponential ∨ A.scoreCurve = .ofFormat := by simpa using curve
      obtain ⟨rfl, e⟩ : word = .exp ∧ A.scoreCurve = .exponential := by
        rcases kind.1 with p | p <;> rcases kind.2 with f | f <;> rcases curve with c | c <;> simp [wordsOf, attentionWords, p, f, c, scale, late, Menu.Chunks.late] at y ⊢ <;> exact y
      exact ⟨h.1.1 e, h.2.1.1⟩
    | _ => exact nearInts (N := N.toNumbers) (a := a) (rows := 0) (i := i) (b := b) (k := q.2) plain h y

end KL.Says.Words

namespace KL.Dsl.Machine
open KL.Says
/-- **What the public words of a program are held to.** Under fixed words the format computes with tables, which follow these words at the
bars of KL/SaysFixWords; the other words are held as always. -/
def HeldTo (program : StatementLanguage.Architecture) (rows : ℕ) : Machine → Prop
  | stock N => Words.HeldTo program rows N
  | worded F N => Words.HeldTo (F.plain program) rows N ∧ F.Follows program N ∧ Bears F N
  | ofClass N => Words.HeldToInClass program rows N

def Near (program : StatementLanguage.Architecture) (rows : ℕ) : Machine → Prop | stock N => N.Near program rows | worded F N => N.Near (F.plain program) rows | ofClass N => N.Near program rows
theorem Lawful.heldTo {machine : Machine} {program rows} (h : machine.Lawful program rows) (near : machine.Near program rows) : machine.HeldTo program rows := by
  cases machine with
  | stock N => exact Words.heldTo h.2.1 h.2.2 near
  | worded F N => exact ⟨Words.heldTo h.2.1 h.2.2.1 near, h.2.2.2⟩
  | ofClass N => exact Words.heldToInClass h.2.1 near
end KL.Dsl.Machine
