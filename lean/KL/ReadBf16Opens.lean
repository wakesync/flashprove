-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBf16Opens.lean: the frames in bf16 open to members that run as their programs. -/
import KL.ReadBf16Text
import KL.MemberBf16Bounds
import KL.MixPins
import KL.ReadOpens
import KL.Walk
namespace KL.Eval.Bf16
open StatementLanguage hiding Model Layer Decimal Position
open KL.Bf16 (Layer Frame)
open KL.Bf16.Mix (Sizes)
open Says Says.Floats
open KL.Ends (Lineup)
open Spec (Tensors)
open Dsl (Value)
variable {G : Dsl.Floats} {X : KL.Bf16.Whole} {K : Sizes} {w : Tensors} {model : Dsl.Model} (fit : Dsl.Model.Fitting model G) (z : X.Z = G.Z) (mix : G.mix = some K)
include fit mix
theorem mixed_facts : (G.Z.strict = (true, true, true) ∧ G.Z.alone = [] ∧ G.Z.bound = false ∧ G.long = false) ∧ K.scan.ok ∧ K.experts.ok := by
  have h := fit.limits; simp only [Dsl.Floats.limits, List.forall_mem_cons, decide_eq_true_eq, mix, Option.all_some, Option.isSome_some, Option.isNone_some, Bool.false_eq_true, imp_false, Bool.not_eq_true, forall_const] at h
  simp only [h, and_self, true_and, and_true]; cases e : G.long; rfl; simp [e, h] at h
include z
variable (F : (K.core X.Z).Format X w) (ok : X.Z.ok X.B)
include F ok
theorem picks {i} (hi : i < X.Z.layers) : let n := K.experts.count (KL.Bf16.numbers w i); max (X.Z.pinAt i 2) 1 ≤ n ∧ n ≤ if 0 < X.Z.pinAt i 3 ∧ X.Z.pinAt i 3 < K.chosen then X.Z.pinAt i 3 else K.chosen := by
  obtain ⟨-, s, e⟩ := mixed_facts fit mix; have P := Sizes.pinned F hi; have few : K.chosen ≤ 32 := e.1.2.2.1; have low := (fit.tidy.2 i (z ▸ hi)).2.2.2.1 K mix; rw [← z] at low
  obtain ⟨⟨a, b⟩, c⟩ := KL.Bf16.Mix.Experts.Fit.count ((KL.Bf16.Mix.Plan.fits (K := K.plan X.Z) ⟨ok, List.forall_mem_singleton.2 (KL.Bf16.Mix.Scan.forced s), List.forall_mem_singleton.2 (KL.Bf16.Mix.Experts.forced e)⟩
    (KL.Bf16.Mix.Core.unhoused (KL.Bf16.Mix.Core.unpinned F)) hi fun _ _ _ _ => rfl).2 _ (.tail _ (.head _))) e
  replace b : _ ≤ K.chosen := b; replace c (p) (h : p < K.chosen) := (c p h).1
  refine ⟨max_le (not_lt.1 fun l => ?_) a, ?_⟩
  · have := (c _ (by omega)).symm.trans (P.low (by omega) (by omega)); rw [if_neg (by omega)] at this; exact zero_ne_one this
  · split; swap; · exact b
    rename_i h; exact not_lt.1 fun l => by have := (c _ h.2).symm.trans (P.high h.1 h.2 (by omega)); rw [if_pos l] at this; exact one_ne_zero this
theorem mixed_instantiates (named : ∀ i < X.Z.layers, Blend.Named X K w i) (formed : Words.formed X.Z) (v : X.ends.vocabulary = G.vocab) : (readMixed X K w).Instantiates model := by
  obtain ⟨-, -, ⟨-, -, few⟩, -, deep, some⟩ := facts fit; obtain ⟨⟨strict, -, near, short⟩, -⟩ := mixed_facts fit mix; rw [← z] at deep some strict near
  have E : X.Format w := F.frame; have thin : X.Z.narrow := congrArg (·.2.2) strict
  have len : (Blend.program X K w).layers.length = X.Z.layers := by simp [Blend.program, Floats.shape]
  have t : Tidy (Blend.program X K w) (Blend.numbers X w) := tidy E ⟨ok, v.trans_le (by omega), deep, some⟩ rfl len fun i k m => Blend.own i (by revert k; decide)
  have has (i k) : G.has i k = (X.Z.kind i).testBit k := by simp only [Dsl.Floats.has, mix, Option.isSome_some, if_true, ← z]
  rw [readMixed, show X.Z.turns = G.context by simp [Dsl.Floats.context, short, ← z, near]]; nth_rw 2 [← short]
  refine fit.instantiates (ρ := chosen X w) rfl (by simp [Dsl.Floats.fields, scheme, schemeWith]) (key_mem fit z E ok).1 (by simp [network, len, z]) (fun i hi => ?_)
    (ends_admit fit z E ok v t ⟨rfl, rfl, by rw [thin]; exact propext ⟨fun _ => rfl, fun _ => rfl⟩⟩ fun k m => Blend.own 0 (by revert k; decide)) fun layer m b y => ?_
  · replace hi : i < X.Z.layers := by simpa [network, len] using hi
    obtain ⟨f, p, a⟩ : ∃ f ∈ G.mixers false (Strict.keyHeads X w) i, Admits (chosen X w) f (Sublayer.read (Strict.width X w) G.context false (Blend.numbers X w i) (Blend.parts X K w i 0)).written := by
      have k := (named i hi).1; rw [Blend.parts, Dsl.Floats.mixers, has, has, mix]; by_cases u : Blend.usual w i 0 <;> simp only [u, if_true, if_false] at k ⊢ <;> rw [if_pos k]
      · exact (first_admits fit z E ok formed hi).imp fun _ h => ⟨List.mem_append_left _ h.1, near ▸ h.2⟩
      · exact ⟨Dsl.Floats.mamba K, by simp, by simp [Sublayer.read, Sublayer.written, Mamba2.written, Mamba2.read, Blend.scan, Dsl.Floats.mamba, Dsl.Floats.nat, Dsl.Floats.norm, RMSNorm.written, Value.ints, Admits, FieldsAdmit, ItemsAdmit]⟩
    by_cases two : X.Z.hasGated i ∨ X.Z.hasMany i; swap
    · refine ⟨.list [f], List.mem_flatMap.2 ⟨f, p, List.mem_map_of_mem (a := []) (List.mem_append_right _ (by rw [if_pos (.inr (by rwa [has, has, ← not_or]))]; exact .head _))⟩, ?_⟩
      simpa [network, Blend.program, Floats.shape, block, two, Admits, ItemsAdmit, scheme, schemeWith, Function.comp_def] using a
    have k := (named i hi).2; rw [if_pos two] at k
    obtain ⟨g, q, b⟩ : ∃ g, [g] ∈ G.halves false i ∧ Admits (chosen X w) g (Sublayer.read (Strict.width X w) G.context false (Blend.numbers X w i) (Blend.parts X K w i 1)).written := by
      rw [Blend.parts]; split <;> rename_i u <;> simp only [u, if_true, if_false] at k; · exact second_admits fit z E ok hi ((has i 2).trans k)
      refine ⟨Dsl.Floats.many false (X.Z.pinAt i 2) (X.Z.pinAt i 3) K, by simp [Dsl.Floats.halves, (has i 3).trans k, mix, z], ?_⟩
      simpa [Sublayer.read, Sublayer.written, LatentMoE.written, LatentMoE.read, Hybrid.squared, Hybrid.routed, writtenRelu2MLP, Dsl.Floats.many, Dsl.Floats.squared, Dsl.Floats.sized, Dsl.Floats.nat, flag, Value.flag, Admits, FieldsAdmit] using picks fit z mix F ok hi
    refine ⟨.list [f, g], List.mem_flatMap.2 ⟨f, p, List.mem_map_of_mem q⟩, ?_⟩
    simpa [network, Blend.program, Floats.shape, block, two, Admits, ItemsAdmit, scheme, schemeWith, Function.comp_def] using ⟨a, b⟩
  · simp only [network, List.mem_mapIdx] at m; obtain ⟨i, hi, rfl⟩ := m; simp only [List.mem_mapIdx] at y; obtain ⟨j, hj, rfl⟩ := y
    refine List.forall_mem_singleton.2 ?_; rw [Blend.own 0 (key := "last/numbers") (by decide)]; refine norm_admits fit z E ok ?_
    simp only [Blend.program, Floats.shape, List.getElem_map, List.getElem_range, thin] at hj ⊢
    split at hj <;> rename_i two <;> simp only [two, if_true, if_false] <;> rcases j with _ | _ | _ <;> first | exact eq_true rfl | simp at hj
omit fit z mix F ok
/-- **The member that the weights open to**, on the line-up of the walk. -/
def _root_.KL.Ends.Lineup.openedFloats (V : Lineup) (w : Tensors) : Option (Network scheme) := let X Z b e : KL.Bf16.Whole := ⟨Z, { cards := 8, slots := 1, spans := 1 }, b, e, 1, { question := 0 }, false⟩; match V with
  | .exact Z b e _ => some (read (X Z b e) false w) | .far Z b e .. => some (read (X Z b e) true w) | .hybrid Z K b e _ => some (readMixed (X Z b e) K (K.filled Z w)) | _ => none
theorem opens_of {spec : Dsl.Spec} (one : spec.families = [model]) (free : spec.requires = []) (fit : Dsl.Model.Fitting model G) {N : Network scheme} {meant rows} (inst : N.Instantiates model) (bounds : InBounds N G.Z.width G.latent)
    (same : Same (N.run spec.depth) meant rows 32) (ends : (N.ends.vocab = G.vocab ∧ N.ends.context = G.context) ∧ N.layers.length = G.Z.layers ∧ N.ends.d_model ≤ G.Z.width) : Opens spec (.bf16 N) meant rows := by
  obtain ⟨⟨a, b⟩, c, d, e⟩ := fit.sized
  refine ⟨⟨model, one ▸ .head _, inst, Require.meets_nil (by rw [fit.plain.2.1, free]; rfl), by dsimp only; rw [d, e]; exact bounds⟩, same, ends.1.1.trans ?_, ends.1.2.trans ?_, ends.2.1.trans_le ?_, ends.2.2.trans ?_⟩ <;>
    simp [Dsl.Spec.vocab, Dsl.Spec.context, Dsl.Spec.depth, one, a, b, c, d]
section
variable {spec : Dsl.Spec} (one : spec.families = [model]) (free : spec.requires = []) (v : X.ends.vocabulary = G.vocab) (formed : Words.formed X.Z) {R rows : ℕ} (le : rows ≤ R ∧ rows ≤ spec.context)
include one fit
theorem told : spec.context = G.context := by simp [Dsl.Spec.context, one, fit.sized.1.2]
omit one
include z v ok
theorem roomy : (X.Z.ok X.B ∧ X.ends.lines ≤ 2 ^ 20 ∧ 0 < X.Z.layers ∧ 0 < X.Z.turns) ∧ X.Z.sources < 2 ^ 100 ∧ 0 < X.ends.lines := by
  obtain ⟨⟨few, -⟩, -, ⟨-, -, most⟩, -, deep, some⟩ := facts fit; have pos : 0 < G.vocab := by have h := fit.limits _ (.head _); exact (of_decide_eq_true h).1
  rw [← z] at few deep some; exact ⟨⟨ok, v.trans_le (by omega), deep, some⟩, by omega, pos.trans_eq v.symm⟩
include one free formed le
theorem opens_plain (F : X.Format w) (x : G.mix = none) {M : Numbers} (own : M = if G.long then .remote (Strict.numbers X w) else .floats (Strict.numbers X w)) (law : M.supports (Strict.program X w G.long) ∧ M.Lawful (Strict.program X w G.long) R) :
    Opens spec (.bf16 (read X G.long w)) (M.meaning (Strict.program X w G.long)) rows := by
  have c := told fit one; obtain ⟨k, few⟩ := roomy fit z ok v; have plain := z ▸ plain_rows fit; have long := z ▸ (facts fit).2.2.2.1.1; replace c : spec.context = contextOf X.Z G.long := by rw [c, z]; rfl
  refine opens_of one free fit (read_instantiates fit z F ok formed v x) (z ▸ read_inBounds k few formed F fun l => (lone (plain.2 (long l))).1) ?_
    ⟨⟨v, c.symm.trans (told fit one)⟩, by simp [read, network, Strict.program, twoBlocks, Floats.shape, z], z ▸ Strict.width_le X w⟩
  subst own; rw [c] at le; revert law long le; cases G.long <;> intro le long law
  exacts [exact_same F k formed plain law.1 law.2 le, far_same F k formed plain (long rfl) law.1 law.2 le.2]
theorem opens_mixed (F : (K.core X.Z).Format X w) (x : G.mix = some K) (every : ∀ i < X.Z.layers, Blend.Named X K w i) (law : (Numbers.mixed (Blend.numbers X w)).supports (Blend.program X K w) ∧ (Numbers.mixed (Blend.numbers X w)).Lawful (Blend.program X K w) R) :
    Opens spec (.bf16 (readMixed X K w)) ((Numbers.mixed (Blend.numbers X w)).meaning (Blend.program X K w)) rows := by
  have c := told fit one; obtain ⟨k, few⟩ := roomy fit z ok v; obtain ⟨⟨strict, all, near, l⟩, fine⟩ := mixed_facts fit x; rw [← z] at strict all near
  have e : G.context = X.Z.turns := by simp [Dsl.Floats.context, l, ← z, near]
  refine opens_of one free fit (mixed_instantiates fit z x F ok every formed v) ?_ (blend_same F.frame k formed (z ▸ plain_rows fit) near (fun i hi => counted_format F hi) law.1 law.2 ⟨le.1, e ▸ c ▸ le.2⟩)
    ⟨⟨v, e.symm⟩, by simp [readMixed, network, Blend.program, Floats.shape, z], z ▸ Strict.width_le X w⟩
  rw [← z]; exact readMixed_inBounds k few formed F fine (fun i hi => Blend.housed F ⟨ok, fine⟩ (congrArg (·.2.2) strict) (fun _ => by simp [Frame.hidden, all]) hi (every i hi)) (by unfold Dsl.Floats.latent; rw [x]; split; exacts [le_rfl, Nat.zero_le _])
end
theorem opened {Z b n P} (z : X.Z = Z) (v : X.ends.vocabulary = 8 * b * 1 * 32) : read X false w ∈ (Lineup.exact Z b 1 n).openedFloats w ∧ readMixed X K (K.filled Z w) ∈ (Lineup.hybrid Z K b 1 n).openedFloats w ∧ read X true w ∈ (Lineup.far Z b 1 n P).openedFloats w := by
  obtain ⟨a, c⟩ := read_alike (Y := ⟨Z, { cards := 8, slots := 1, spans := 1 }, b, 1, 1, { question := 0 }, false⟩) z v
  rw [a, c]; exact ⟨rfl, rfl, rfl⟩
/-- **One commitment, one network**: short and long requests differ in the two fields of a variant. -/
theorem read_variant (F : X.Format w) (formed : Words.formed X.Z) (plain : plainRows X.Z) (bound : X.Z.bound) (g : X.Z.groups) : read X true w = variant (read X false w) (16 * X.Z.turns) .rounded_scores := by
  have first (i) (hi : i < X.Z.layers) (a b n N) : Sublayer.read n a X.Z.bound N (Strict.parts X w true i 0) = Sublayer.read n b X.Z.bound N (Strict.parts X w false i 0) := by
    have free : (Words.at X.Z (KL.Bf16.numbers w i) i 1).free = false := by
      obtain ⟨-, e⟩ | ⟨-, ⟨c, -⟩ | ⟨-, ⟨-, c, -⟩, -⟩⟩ := Words.at_cases F hi formed 1; exacts [by rw [e]; rfl, absurd c (lone (plain.2 bound)).1, c]
    have word := (words_fine F formed plain hi).1
    simp only [Strict.parts, g, if_true, Sublayer.read, Attention.read, Words.of, Floats.heads, Position.read]; generalize Words.at .. = x at free word
    obtain ⟨P, _⟩ := x; cases P <;> first | rfl | (cases free; done) | simp [worded, Words.free] at word
  have second (i a b n N) : Sublayer.read n a X.Z.bound N (Strict.parts X w true i 1) = Sublayer.read n b X.Z.bound N (Strict.parts X w false i 1) := by
    simp only [Strict.parts, one_ne_zero, if_false, Strict.halves, Floats.halves]; split_ifs <;> rfl
  unfold read network variant; dsimp only; congr 1
  refine List.ext_getElem (by rw [List.length_mapIdx, List.length_mapIdx]; simp [Strict.program, twoBlocks, Floats.shape]) fun i h _ => ?_
  replace h : i < X.Z.layers := by simpa [Strict.program, twoBlocks, Floats.shape] using h
  simpa [Strict.program, twoBlocks, Floats.shape, block, Function.comp_def] using ⟨congrArg (Block.mk _) (first i h ..), congrArg (Block.mk _) (second i ..)⟩
/-- **The weights open to a member**, which runs as the program in them. -/
theorem opens_floats {spec : Dsl.Spec} {U V : Lineup} {three B q base S R rows} (one : spec.families = [model]) (free : model.requires ++ spec.requires = []) (walked : model.floats = .ok V) (key : U.bare.core = V.core) (cards : U.spread = false → B.cards = 8)
    (fits : Says.fits U three B q base S) {P own} (m : (P, own) ∈ (U.members three B q).zip (Says.readers U B q base)) (F : P.branch.Format w) (law : (own w).2.supports (own w).1 ∧ (own w).2.Lawful (own w).1 R) (le : rows ≤ R ∧ rows ≤ spec.context) :
    ∃ N ∈ V.openedFloats w, Opens spec (.bf16 N) ((own w).2.meaning (own w).1) rows := by
  obtain ⟨G, fit, rfl⟩ := Dsl.Model.floats_ok walked; replace free := (List.append_eq_nil_iff.1 free).2; have whole := (facts fit).2.2.1.2.1
  have voc {b e} (h : b * e = G.vocab / 256) : 8 * b * e * 32 = G.vocab := by rw [mul_assoc 8, h]; omega
  unfold Dsl.Floats.lineup at key ⊢
  rcases l : G.long with _ | _ <;> rcases x : G.mix with _ | K <;> simp only [l, x, Option.elim, if_true, if_false, Bool.false_eq_true] at key ⊢ <;> cases U <;> simp only [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing, reduceCtorEq, Lineup.exact.injEq, Lineup.far.injEq, Lineup.hybrid.injEq] at key
  · obtain ⟨rfl, v, -⟩ := key; cases List.mem_singleton.1 m; obtain ⟨ok, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits; replace v := voc v; rw [← cards rfl] at v
    have := opens_plain fit rfl ok one free v formed le F x (if_neg (by simp [l])).symm (l ▸ law); rw [l] at this
    exact ⟨_, (opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (P := { g := 0 }) (by rfl) (by exact v.trans (voc (mul_one _)).symm)).1, this⟩
  · obtain ⟨rfl, rfl, v, -⟩ := key; cases List.mem_singleton.1 m; obtain ⟨⟨⟨ok, -⟩, -, -, -, every⟩, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits; replace v := voc v; rw [← cards rfl] at v
    have := opens_mixed fit rfl ok one free v formed le (Sizes.whole every F) x (fun _ => Sizes.named every w) law
    exact ⟨_, (opened (P := { g := 0 }) (by rfl) (by exact v.trans (voc (mul_one _)).symm)).2.1, this⟩
  all_goals obtain ⟨rfl, v, -⟩ := key; cases List.mem_singleton.1 m; obtain ⟨ok, -, -, -, ⟨-, -, formed⟩, -⟩ := of_decide_eq_true fits
  swap; · have := (mixed_facts fit x).1.2.2.2; rw [l] at this; cases this
  have := opens_plain (X := Far.Whole.near ⟨_, _, _, _, _, 8, B.slots, B.spans, q, B.packed⟩) fit rfl ok.2.1.1 one free (voc v) formed le F x (if_pos l).symm (l ▸ law); rw [l] at this
  exact ⟨_, (opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by rfl) (by exact (voc v).trans (voc (mul_one _)).symm)).2.2, this⟩
end KL.Eval.Bf16
