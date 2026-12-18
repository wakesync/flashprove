-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ArchSpecMet
import KL.FinalMemberServed
import KL.FinalSpecShut
import KL.FinalSpecVariant
import KL.ReadWire

/-! Members, variants and served requests, for one key. -/

namespace Proofs.Pair.Key
open KL KL.Final KL.Klv KL.Bridge KL.Ends KL.Eval
open KL.Dsl (Inputs)

theorem valid_iff {spec : Dsl.Spec} {M M' : LanguageModel} {sets sets'} (h : (eval spec M').Equivalent (eval spec M)) (ends : (eval spec M').vocab = spec.vocab ∧ (eval spec M').d_model ≤ spec.width)
    (members : List.Forall₂ (ConstraintSet.IsMember spec) sets spec.blocks) (same : List.Forall₂ (ConstraintSet.Alike spec.vocab spec.width) sets' sets) (r bits) :
    AllValid spec M sets r bits ↔ AllValid spec M' sets' r bits := by
  have back : List.Forall₂ (ConstraintSet.Alike spec.vocab spec.width) sets sets' := (same.imp fun _ _ k => ⟨k.1.symm, fun R r a b => ⟨(k.2 R r a b).1.symm, (k.2 R r a b).2.1.symm, (k.2 R r a b).2.2.symm⟩⟩).flip
  exact ⟨fun v => (validAlike same ends (Proof.validOfAlike h.symm (h.sizes.1.symm.trans ends.1) members v).1).1, fun v => (Proof.validOfAlike h ends.1 members (validAlike back ends v).1).1⟩

variable [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Inputs} (tie : x.Ties setup.schedules setup.layout text)
include read tie

theorem opens (w : setup.Weights) : ∃ M ∈ x.read.opened w.tensors, IsMember x.read M ∧ (eval x.read M).vocab = x.read.vocab ∧ (eval x.read M).d_model ≤ x.read.width := by
  obtain ⟨_, _, _, _, reads, -⟩ := Proof.gives setup read tie w
  obtain ⟨M, m, k, -⟩ := Proof.opensMember setup read tie reads
  exact ⟨M, m, k.member, k.ends.1, k.ends.2.2.2⟩

omit read tie in
theorem takes {spec own : Dsl.Spec} {sets : List ConstraintSet} {r : Eval.Request} {R : Run} {n c} (members : List.Forall₂ (·.Instantiates ·) sets spec.blocks) (plain : ∀ t ∈ spec.blocks, ∀ y ∈ t.items, ∃ n f, y.2 = .node n f)
    (score : r.score.number = some c) (fit : r.prompt ≠ [] ∧ r.reply ≠ [] ∧ (∀ u ∈ r.text, u < own.vocab) ∧ (∀ s ∈ own.start, r.prompt.head? = some s) ∧ r.seed < 2 ^ 256) (small : own.vocab ≤ 2 ^ 32) (mild : r.temperature ≤ 320)
    (short : r.text.length ≤ n - own.guards.asked - own.guards.ahead) : let z := toWire spec r (sets.flatMap (·.revealed R r)); own.Takes n (0 :: z.1.1.tail) z.1.2 := by
  obtain ⟨a, b, tokens, start, seed⟩ := fit
  obtain ⟨p, o, s, t, z⟩ := r
  unfold toWire; rw [score, wireBits_revealed members plain]; dsimp only at *; rw [if_pos seed]
  obtain ⟨u, p, rfl⟩ := List.exists_cons_of_ne_nil a
  have := List.length_pos_iff.2 b
  refine ⟨by simp [request], fun y m => ?_, ?_⟩
  · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_map, List.mem_cons] at m
    rcases m with ⟨_, -, rfl⟩ | rfl | m
    exacts [Nat.mod_lt _ (by norm_num), by omega, (tokens y (List.mem_append_left _ (List.mem_cons.2 m))).trans_le small]
  simp only [request, Ends.Request.length, Ends.Request.token, List.range_succ, List.range_zero, Eval.Request.text] at *
  simp at *
  exact ⟨by omega, mild, tokens, start, short⟩

/-- For all secrets: a valid request at each listed score, and a false one at exact scores. -/
theorem requests (w : setup.Weights) (s : setup.Safeguard) {c' words reply} (fit : setup.WellFormed (c' :: words) reply) {c} (listed : x.own.decoding.lists c) :
    ∃ words reply bits, setup.WellFormed (c :: words) reply ∧ x.Holds w.tensors s.alone (c :: words) reply bits ∧
      (c % 7 = 0 → ∃ other, setup.WellFormed (c :: words) other ∧ ∀ bits, ¬x.Holds w.tensors s.alone (c :: words) other bits) := by
  let _ : Lifetime := ⟨2 ^ 22, le_rfl, by norm_num⟩
  have lt : c < 42 := (of_decide_eq_true listed).1
  obtain ⟨-, k⟩ := theSpecsRelation setup read x tie w
  obtain ⟨y, cold, right, other, wrong⟩ := Arch.Proof.warm setup w fit (Nat.zero_le 320)
  have ok : setup.schedules.allows (c :: y.words) := (allows_iff tie (c :: y.words) [] nofun).2 ⟨listed, .trans (by simp [Ends.request, Arch.Request.words, List.ofFn_succ, cold]) (Nat.zero_le _)⟩
  obtain ⟨bits, is, -⟩ := Final.Proof.oneVerdict setup w s (right ⟨c, lt⟩).1
  rw [← tensors_alone setup tie s w]
  exact ⟨y.words, y.reply, bits, (right ⟨c, lt⟩).1, (k s _ _ _ (right ⟨c, lt⟩).1 nofun).1 ⟨ok, right ⟨c, lt⟩, is⟩,
    fun exact => ⟨other, (wrong c lt).1, fun _ z => (wrong c lt).2 exact ((k s _ _ _ (wrong c lt).1 nofun).2 z).2.1⟩⟩

omit read tie in
/-- What the check tests on the texts. -/
structure Plain (own text : Dsl.Spec) : Prop where
  nodes : ∀ t ∈ text.blocks, ∀ y ∈ t.items, ∃ n f, y.2 = .node n f
  sizes : text.vocab = own.vocab ∧ own.vocab ≤ 2 ^ 32 ∧ text.start = own.start ∧ text.decoding = own.decoding
  added : own.guards.asked + own.guards.ahead ≤ ((text.blocksIn 0).map (·.addedTokens)).sum + 1
  score : ∃ c, own.decoding.lists c

variable (plain : Plain x.own x.read)
include plain

theorem takes_of {M bits r} (s : setup.Safeguard) (ends : (eval x.read M).vocab = x.read.vocab) (valid : AllValid x.read M (x.read.blocksIn s.alone) r bits) {n}
    (short : r.text.length ≤ n - x.own.guards.asked - x.own.guards.ahead) : x.own.Takes n (0 :: (toWire x.read r bits).1.1.tail) (toWire x.read r bits).1.2 := by
  obtain ⟨_, _, _, sits⟩ := tie.sits
  obtain ⟨c, e, -, hot⟩ := listed_of_valid sits (plain.sizes.2.2.2 ▸ tie.scores.1.1.1) valid
  obtain ⟨⟨a, b, u, v, -, z⟩, -, rfl, -⟩ := valid
  exact takes ((safeguardsHoldMembers setup read tie s).imp fun _ _ => And.left) plain.nodes e ⟨a, b, plain.sizes.1 ▸ ends ▸ u, plain.sizes.2.2.1 ▸ v, z⟩ plain.sizes.2.1
    (hot.trans (plain.sizes.2.2.2 ▸ tie.scores.1.2)) short

/-- A key serves the valid requests that are short. -/
theorem serves (models : MembersAreCommitted setup x.read)
    (sets : ∀ {blocks}, List.Forall₂ (ConstraintSet.IsMember x.read) blocks x.read.blocks → ∃ s : setup.Safeguard, List.Forall₂ (ConstraintSet.Alike x.read.vocab x.read.width) (x.read.blocksIn s.alone) blocks)
    {M blocks r bits n} (member : IsMember x.read M) (members : List.Forall₂ (ConstraintSet.IsMember x.read) blocks x.read.blocks) (valid : AllValid x.read M blocks r bits)
    (short : r.text.length + (blocks.map (·.addedTokens)).sum < n) : x.own.Takes n (0 :: (toWire x.read r bits).1.1.tail) (toWire x.read r bits).1.2 := by
  obtain ⟨w, M', m, -, alike⟩ := models M member; obtain ⟨s, same⟩ := sets members
  obtain ⟨_, m', -, ends⟩ := opens setup read tie w; cases m.symm.trans m'
  have e : (x.read.blocksIn s.alone).map (·.addedTokens) = blocks.map (·.addedTokens) := by
    revert same; generalize x.read.blocksIn s.alone = l; clear * -; intro same; induction same <;> simp_all [ConstraintSet.Alike]
  have := plain.added; rw [← (blocks_zero (spec := x.read) (g := s.alone)).1, e] at this
  generalize (blocks.map (·.addedTokens)).sum = j at this short
  exact takes_of setup read tie plain s ends.1 ((valid_iff alike ends members same r bits).1 valid) (by generalize x.own.guards.asked = a, x.own.guards.ahead = b at *; omega)

omit read plain in
theorem long {p o} (k : setup.WellFormed p o) : (Request.ofWire (request p o)).text.length ≤ (x.key.field "length").number - x.own.guards.asked - x.own.guards.ahead := by
  rw [ofWire_text]; exact ((wellFormed_iff setup x tie p o).1 k).2.2.2.2.2.2.2

omit read tie plain in
theorem decoded {own : Dsl.Spec} {n c words other} (k : own.Takes n (c :: words) other) : let r := Request.ofWire (request (c :: words) other)
    r.prompt ≠ [] ∧ r.reply ≠ [] ∧ (∀ u ∈ r.text, u < own.vocab) ∧ (∀ s ∈ own.start, r.prompt.head? = some s) ∧ r.seed < 2 ^ 256 := by
  obtain ⟨-, small, a, b, -, u, v, -⟩ := k
  refine ⟨?_, ?_, ofWire_text _ ▸ u, ?_, ?_⟩
  all_goals simp only [Request.ofWire, request, Ends.Request.length, Ends.Request.token] at *
  · generalize (c :: words).length - 10 = j, List.drop 10 (c :: words) ++ other = l at a b ⊢
    exact List.length_pos_iff.1 (by rw [List.length_take]; omega)
  · exact List.length_pos_iff.1 (by rw [List.length_drop]; omega)
  · generalize (c :: words).length - 10 = j, List.drop 10 (c :: words) ++ other = l at a b v ⊢
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero a.ne'
    obtain _ | ⟨y, l⟩ := l; · cases b
    exact fun s m => congrArg some (v s m)
  have all : ∀ l : List ℕ, (∀ y ∈ l, y < 2 ^ 32) → l.foldr (fun word rest => word + 2 ^ 32 * rest) 0 < 2 ^ (32 * l.length) := fun l k => by
    induction l with
    | nil => exact one_pos
    | cons y l ih =>
      have := k y (.head _); have := ih fun z m => k z (.tail _ m)
      rw [List.foldr, List.length_cons, Nat.mul_succ, pow_add]; revert this; generalize List.foldr _ 0 l = p, 2 ^ (32 * l.length) = q; intro _; nlinarith
  exact (all _ fun y m => small y (List.mem_of_mem_take m)).trans_le (Nat.pow_le_pow_right two_pos (by have := List.length_take_le 8 (c :: words).tail; omega))

variable (w : setup.Weights) (s : setup.Safeguard) {c' words reply} (fit : setup.WellFormed (c' :: words) reply) {M} (m : M ∈ x.read.opened w.tensors)
include fit m

/-- A valid request that the key takes. -/
theorem some_valid : ∃ r bits, setup.WellFormed (0 :: (toWire x.read r bits).1.1.tail) (toWire x.read r bits).1.2 ∧ AllValid x.read M (x.read.blocksIn s.alone) r bits := by
  obtain ⟨_, m', -, ends, -⟩ := opens setup read tie w; cases m.symm.trans m'
  obtain ⟨c, listed⟩ := plain.score
  obtain ⟨words, reply, _, k, holds, -⟩ := requests setup read tie w s fit listed
  obtain ⟨-, _, m', -, ⟨bits, valid⟩, -⟩ := (Inputs.holds_all tie).1 holds
  cases m.symm.trans m'
  exact ⟨_, bits, (wellFormed_iff setup x tie _ _).2 (takes_of setup read tie plain s ends valid (long setup tie k)), valid⟩

/-- A false one. -/
theorem some_false {r bits} (valid : AllValid x.read M (x.read.blocksIn s.alone) r bits) (exact : r.score.sum_level = some 0) : ∃ r' bits₀ reply bits', AllValid x.read M (x.read.blocksIn s.alone) r' bits₀ ∧ r'.score = r.score ∧
    setup.WellFormed (0 :: (toWire x.read { r' with reply } bits').1.1.tail) (toWire x.read { r' with reply } bits').1.2 ∧ ∀ bits, ¬AllValid x.read M (x.read.blocksIn s.alone) { r' with reply } bits := by
  obtain ⟨_, m', member, ends, -⟩ := opens setup read tie w; cases m.symm.trans m'
  have members := safeguardsHoldMembers setup read tie s
  obtain ⟨_, _, _, sits⟩ := tie.sits
  obtain ⟨c, e, listed, -⟩ := listed_of_valid sits (plain.sizes.2.2.2 ▸ tie.scores.1.1.1) valid
  obtain ⟨lt, score⟩ := Score.number_some e
  have zero : c % 7 = 0 := by
    have := Nat.mod_lt c (show 0 < 7 by decide); rw [score] at exact; revert exact this; generalize c % 7 = j; intro exact this; interval_cases j <;> simp_all
  rw [plain.sizes.2.2.2] at listed
  obtain ⟨words, reply, _, -, holds, wrong⟩ := requests setup read tie w s fit listed
  obtain ⟨lists, _, m', -, ⟨bits₀, right⟩, -⟩ := (Inputs.holds_all tie).1 holds
  cases m.symm.trans m'
  obtain ⟨other, k, no⟩ := wrong zero
  have t := (wellFormed_iff setup x tie _ _).1 k
  have z := takes (R := eval x.read M) (members.imp fun _ _ => And.left) plain.nodes (c := c) (Score.number_wire lt) (decoded t) plain.sizes.2.1 t.2.2.2.2.1 (long setup tie k)
  have same : Request.ofWire (request (c :: words) other) = { Request.ofWire (request (c :: words) reply) with reply := other } := by
    have n : words.length - 9 = (words.drop 9).length := List.length_drop.symm
    simp only [Request.ofWire, request, List.length_cons, List.drop_succ_cons, Nat.reduceSubDiff, n, List.take_left, List.drop_left]
  refine ⟨_, bits₀, other, _, right, score.symm, same ▸ (wellFormed_iff setup x tie _ _).2 z, fun bits valid => no _ ((Inputs.holds_all tie).2 ⟨lists, M, m, ⟨member, members⟩, ⟨bits, same ▸ valid⟩, rfl⟩)⟩

omit fit m in
omit plain in
/-- The short and the long variant. -/
theorem variants {long : Final.Setup} {text'} {x' : Inputs} (tie' : x'.Ties long.schedules long.layout text') {a b} (wa : x.read.walk = .ok a) (wb : x'.read.walk = .ok b)
    (pairs : ¬a.afar ∧ b.afar ∧ a.framed.bytes = b.framed.bytes) :
    ∃ N, x.read.opened w.tensors = some (.bf16 N) ∧ x'.read.opened w.tensors = some (.bf16 (Bf16.variant N x'.read.context .rounded_scores)) := by
  obtain ⟨_, e, k, -⟩ := Dsl.Spec.derives_ok (Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec)
  cases wa.symm.trans e
  have core := Lineup.bytes_inj pairs.2.2
  obtain ⟨Z, m, e, n, P, rfl⟩ : ∃ Z m e n P, b = .far Z m e n P := by cases b <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases pairs.2.1
  obtain ⟨n', rfl⟩ : ∃ n', a = .exact Z m e n' := by cases a <;> first | exact absurd rfl pairs.1 | (cases core; done) | (cases core; exact ⟨_, rfl⟩)
  obtain ⟨b, e', j, U⟩ : ∃ b e j, setup.layout.lineup = .exact Z b e j := by
    revert k; generalize setup.layout.lineup = U; intro k
    cases U <;> first | (cases k; done) | (cases k; exact ⟨_, _, _, rfl⟩)
  have short := (Proof.walked tie).1 _ U
  cases wa.symm.trans short
  obtain ⟨_, e₂, k₂, -⟩ := Dsl.Spec.derives_ok (Dsl.ok_of (Option.isSome_iff_exists.1 tie'.walked.1).choose_spec)
  cases wb.symm.trans e₂
  obtain ⟨b', e', j', P', V⟩ : ∃ b e j P, long.layout.lineup = .far Z b e j P := by
    revert k₂; generalize long.layout.lineup = U; intro k
    cases U <;> first | (cases k; done) | (injection k with u; subst u; exact ⟨_, _, _, _, rfl⟩)
  obtain ⟨_, far⟩ := (Proof.walked tie').2 _ _ V
  injection wb.symm.trans far with u; injection u with _ u _ z y; subst z y
  obtain ⟨⟨_, n₀, F⟩, -⟩ := w.plain.2.2.1; obtain ⟨Q, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n₀)
  replace m : Q ∈ pair setup.schedules setup.layout := List.mem_of_getElem? m
  have fits := (of_decide_eq_true (Proof.suits read fun _ _ y => by rw [U] at y; cases y)).2.2
  have cards : (unshared setup.schedules setup.layout).cards = 8 := by unfold unshared; rw [U]; rfl
  simp only [pair, pairAt, Bridge.Setup.members] at m; rw [U] at m fits; cases List.mem_singleton.1 m
  obtain ⟨-, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits
  exact Dsl.Spec.opened_variant short wb (by rfl) (by show _ * b * _ * 32 = _; rw [cards]; ring) F formed

end Proofs.Pair.Key
