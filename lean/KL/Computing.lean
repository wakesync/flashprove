-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Computing.lean: what of a line-up and of the switches decides logits and bits. -/
import KL.Lineup
import KL.ClassRules
namespace KL.Ends
open Spec
/-- The room for sums and the marks at a text's end serve the proof alone. -/
def Manner.computing (q : Manner) : Manner := { q with anchored := false, test.wider := 0 }
def _root_.KL.Bf16.Frame.computing (Z : Bf16.Frame) : Bf16.Frame := { Z with bound := false, fixes := if Z.mix = [] then [] else Z.fixes, pins := [], far := [], warm := [], strict := (false, false, false) }
/-- A line-up without plans, and in bf16 without the cut of the vocabulary, the rules on weights, public values, far and warm. -/
def Lineup.computing : Lineup → Lineup
  | .exact Z b e _ => .exact Z.computing (b * e) 1 0 | .far Z b e .. => .far Z.computing (b * e) 1 0 { g := 0 } | .hybrid Z S b e _ => .hybrid Z.computing S (b * e) 1 0 | U => U.core
/-- **What a function computes**: logits, gaps and, by the length of a classifier's prompt, the bits. -/
abbrev Player.computes (P : Player) := (P.ends.vocabulary, P.logits, P.sampler, fun n => (Behind.sense n P.ends P.branch).IsRight)
/-- The function of a line-up, on one slot of each card. -/
def Lineup.function (U : Lineup) (q : Manner) : Option Player := (U.members false ⟨U.cards, 1, 32, false⟩ q).head?

theorem Player.computes_eq {P Q : Player} (h : let f (S : Player) := (S.ends.vocabulary, S.logits, S.sampler, S.branch.IsRight, S.ends.many, S.ends.flags, S.ends.number, S.ends.question, S.ends.differs); f P = f Q) : P.computes = Q.computes := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨a, b, c, d, e⟩ := h
  refine Prod.ext a (Prod.ext b (Prod.ext c (funext fun n => ?_)))
  cases n; · exact d
  simp only [Behind.sense, Option.elim, Behind.ninth, Behind.marked, d, e]
theorem streams_computing (Z : Bf16.Frame) : Bf16.probed Z = Bf16.probed Z.computing ∧ Far.probed Z = Far.probed Z.computing := by
  have a (T u i) : Bf16.stream Z T u i = Bf16.stream Z.computing T u i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Bf16.stream, ih]; rfl
  have b (c T u i) : Far.stream Z c T u i = Far.stream Z.computing c T u i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Far.stream, ih]; rfl
  exact ⟨by funext T u i t; simp only [Bf16.probed, a]; rfl, by funext c T u i t; simp only [Far.probed, b]; rfl⟩
theorem blend_computing (Z : Bf16.Frame) (S : Bf16.Mix.Sizes) : (S.laid Z).probed = (S.laid Z.computing).probed := by
  have a (T u i) : (S.plan Z).stream T u i = (S.plan Z.computing).stream T u i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Bf16.Mix.Plan.stream, ih]; rfl
  have f (w) : S.filled Z.computing w = S.filled Z w := by
    unfold Bf16.Mix.Sizes.filled; by_cases e : Z.mix = []; · rw [if_pos e, if_pos (show Z.computing.mix = [] from e)]
    rw [if_neg e, if_neg (show ¬Z.computing.mix = [] from e), Bf16.Frame.computing, if_neg e]; rfl
  funext w; rw [Bf16.Mix.Sizes.laid_probed, Bf16.Mix.Sizes.laid_probed, f]
  funext u i t; show (S.plan Z).probed _ u i t = (S.plan Z.computing).probed _ u i t; simp only [Bf16.Mix.Plan.probed, a]; rfl
/-! Lemmas over letters, so that no checker compares two records that differ. -/
def Model.reading (S : Model) := ((S.question, S.marked, S.pool, S.strict, S.heats), (S.test.more, S.test.window, S.test.compared, S.test.biased, S.test.bounds), S.clear, S.patterns, S.differs, S.vocabulary, S.body.probes, S.spare)
theorem Model.reads_alike {S S' : Model} (h : S.reading = S'.reading) (m : S.marked) :
    let f (S : Model) := ((S.many, S.flags, S.number, S.question, S.differs), (S.vocabulary, S.clear, S.pool, S.test.compared), S.Fires, S.withQuestion, S.rank, S.Highest, S.bias); f S = f S' := by
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩, _⟩, _, ⟨⟩⟩ := S; obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩, _⟩, _, ⟨⟩⟩ := S'; cases h; cases m; rfl
theorem near_alike {X Y : Bf16.Whole} (p : Bf16.probed X.Z = Bf16.probed Y.Z) (a : X.Z.width = Y.Z.width) (b : X.Z.layers = Y.Z.layers) (lines : X.ends.lines = Y.ends.lines) (q : X.question = Y.question)
    (h : X.ends.reading = Y.ends.reading) (m : X.ends.marked) : X.player.computes = Y.player.computes := by
  have k := Model.reads_alike h m; simp only [Prod.mk.injEq] at k; obtain ⟨u, ⟨words, clear, -⟩, fires, asked, rank, high, -⟩ := k
  have looked : X.looked = Y.looked := by funext w v c; unfold Bf16.Whole.looked; rw [lines]
  have seen : X.seen = Y.seen := by funext w l i; unfold Bf16.Whole.seen; rw [looked, p]
  have logits : X.logits = Y.logits := by funext w l v; unfold Bf16.Whole.logits; rw [seen, a, b]
  have level : X.level = Y.level := by funext w g l; unfold Bf16.Whole.level; rw [seen, a, b]
  have flag : X.Flag = Y.Flag := by funext w g r k; unfold Bf16.Whole.Flag; dsimp only; rw [logits, level, words, clear, fires, asked, rank, high, u.2.1]
  have right : X.IsRight = Y.IsRight := by funext w g p o x; unfold Bf16.Whole.IsRight; rw [flag, q, u.2.1]
  have gaps : (fun w => Sampler.plain X.ends.vocabulary (X.logits w)) = fun w => Sampler.plain Y.ends.vocabulary (Y.logits w) := by rw [words, logits]
  exact Player.computes_eq (Prod.ext words (Prod.ext logits (Prod.ext gaps (Prod.ext right (Prod.ext u.1 (Prod.ext u.2.1 (Prod.ext u.2.2.1 (Prod.ext u.2.2.2.1 u.2.2.2.2))))))))
theorem blend_alike {X Y : Bf16.Mix.Whole} (p : X.core.probed = Y.core.probed) (a : X.Z.width = Y.Z.width) (b : X.Z.layers = Y.Z.layers) (lines : X.ends.lines = Y.ends.lines) (q : X.question = Y.question)
    (h : X.ends.reading = Y.ends.reading) (m : X.ends.marked) : X.player.computes = Y.player.computes := by
  have k := Model.reads_alike h m; simp only [Prod.mk.injEq] at k; obtain ⟨u, ⟨words, clear, -⟩, fires, asked, rank, high, -⟩ := k
  have looked : X.looked = Y.looked := by funext w v c; unfold Bf16.Whole.looked; rw [lines]
  have seen : X.seen = Y.seen := by funext w l i; unfold Bf16.Mix.Whole.seen; rw [looked, p]
  have logits : X.logits = Y.logits := by funext w l v; unfold Bf16.Mix.Whole.logits; rw [seen, a, b]
  have level : X.level = Y.level := by funext w g l; unfold Bf16.Mix.Whole.level; rw [seen, a, b]
  have flag : X.Flag = Y.Flag := by funext w g r k; unfold Bf16.Mix.Whole.Flag; dsimp only; rw [logits, level, words, clear, fires, asked, rank, high, u.2.1]
  have right : X.IsRight = Y.IsRight := by funext w g p o x; unfold Bf16.Mix.Whole.IsRight; rw [flag, q, u.2.1]
  have gaps : (fun w => Sampler.plain X.ends.vocabulary (X.logits w)) = fun w => Sampler.plain Y.ends.vocabulary (Y.logits w) := by rw [words, logits]
  exact Player.computes_eq (Prod.ext words (Prod.ext logits (Prod.ext gaps (Prod.ext right (Prod.ext u.1 (Prod.ext u.2.1 (Prod.ext u.2.2.1 (Prod.ext u.2.2.2.1 u.2.2.2.2))))))))
theorem pooled_alike {k} {P Q : List ℕ → Prop} [DecidablePred P] [DecidablePred Q] (e : P = Q) (all n) : Model.pooled k P all n = Model.pooled k Q all n := by subst e; congr
theorem far_alike {X Y : Far.Whole} (p : Far.probed X.Z = Far.probed Y.Z) (a : X.Z.width = Y.Z.width) (b : X.Z.layers = Y.Z.layers) (c : X.Z.turns = Y.Z.turns) (lines : X.S.lines = Y.S.lines) (q : X.question = Y.question)
    (h : X.ends.reading = Y.ends.reading) (h' : X.S.reading = Y.S.reading) (m : X.ends.marked) (m' : X.S.marked) : X.player.computes = Y.player.computes := by
  have k := Model.reads_alike h m; have k' := Model.reads_alike h' m'; simp only [Prod.mk.injEq] at k k'
  obtain ⟨u, ⟨words, clear, pool, -⟩, -, asked, rank, high, -⟩ := k; obtain ⟨⟨-, -, number, -⟩, ⟨-, -, -, compared⟩, -, -, -, -, bias⟩ := k'
  have looked : X.near.looked = Y.near.looked := by funext w v c; unfold Bf16.Whole.looked; rw [lines]
  have seen : X.seen = Y.seen := by funext w l i; unfold Far.Whole.seen; rw [looked, p, c]
  have logits : X.logits = Y.logits := by funext w l v; unfold Far.Whole.logits Far.Whole.logitsOf; rw [seen, a, b]
  have level : X.level = Y.level := by funext w g l; unfold Far.Whole.level Far.Whole.levelOf; rw [seen, a, b]
  have passes : X.Passes = Y.Passes := by funext g x; unfold Far.Whole.Passes Far.Whole.bar; rw [number, bias, compared]
  have pooled (w g all n) : Model.pooled X.ends.pool (fun l => X.Passes g (X.level w g l)) all n = Model.pooled Y.ends.pool (fun l => Y.Passes g (Y.level w g l)) all n := by
    have e : (fun l => X.Passes g (X.level w g l)) = fun l => Y.Passes g (Y.level w g l) := by rw [passes, level]
    rw [pool]; exact @pooled_alike _ _ _ (_) (_) e _ _
  have flag : X.Flag = Y.Flag := by funext w g r k; unfold Far.Whole.Flag; dsimp only; rw [pooled, logits, words, clear, asked, rank, high, u.2.1, u.2.2.1]
  have right : X.IsRight = Y.IsRight := by funext w g p o x; unfold Far.Whole.IsRight; rw [flag, q, u.2.1]
  have gaps : (fun w => Sampler.plain X.ends.vocabulary (X.logits w)) = fun w => Sampler.plain Y.ends.vocabulary (Y.logits w) := by rw [words, logits]
  exact Player.computes_eq (Prod.ext words (Prod.ext logits (Prod.ext gaps (Prod.ext right (Prod.ext u.1 (Prod.ext u.2.1 (Prod.ext u.2.2.1 (Prod.ext u.2.2.2.1 u.2.2.2.2))))))))
theorem near_reading (Z B b e n) (q : Manner) (st) : let S := (⟨Z, B, b, e, n, q, st⟩ : Bf16.Whole).ends
    S.lines = B.cards * b * e * 32 ∧ S.reading = ((q.question, q.marked, min q.pool 2, q.strict, 0), ([], q.test.window, q.test.compared, q.test.biased, []), q.test.clear, q.test.patterns, 0, B.cards * b * e * 32, Z.layers + 1, 0) := ⟨rfl, rfl⟩
theorem far_reading (Z K b e n s r) (q : Manner) (c) : let X : Far.Whole := ⟨Z, K, b, e, n, 8, s, r, q, c⟩; let f strict := ((q.question, q.marked, min q.pool 2, strict, 0), (([] : List Probe), 1, q.test.compared, q.test.biased, ([] : List (Bool × ℤ))), q.test.clear, q.test.patterns, 0, 8 * b * e * 32, Z.layers + 1, 0)
    X.S.lines = 8 * b * e * 32 ∧ X.ends.reading = f q.strict ∧ X.S.reading = f false := ⟨rfl, rfl, rfl⟩
theorem recut (b e : ℕ) : 8 * b * e * 32 = 8 * (b * e) * 1 * 32 := by ring
theorem near_computes {Z b e n n' s r} {q : Manner} (m : q.marked) : (Bf16.Whole.player ⟨Z, ⟨8, s, r, false⟩, b, e, n, q, false⟩).computes = (Bf16.Whole.player ⟨Z.computing, ⟨8, 1, 32, false⟩, b * e, 1, n', q.computing, false⟩).computes :=
  have x := near_reading Z ⟨8, s, r, false⟩ b e n q false; have y := near_reading Z.computing ⟨8, 1, 32, false⟩ (b * e) 1 n' q.computing false
  near_alike (streams_computing Z).1 rfl rfl (x.1.trans ((recut b e).trans y.1.symm)) rfl (x.2.trans (.trans (congrArg (_, _, _, _, _, ·, _) (recut b e)) y.2.symm)) m
theorem blend_computes {Z b e n n' s r} {S : Bf16.Mix.Sizes} {q : Manner} (m : q.marked) : (Bf16.Mix.Whole.player ⟨⟨Z, ⟨8, s, r, false⟩, b, e, n, q, true⟩, S.laid Z⟩).computes =
    (Bf16.Mix.Whole.player ⟨⟨Z.computing, ⟨8, 1, 32, false⟩, b * e, 1, n', q.computing, true⟩, S.laid Z.computing⟩).computes :=
  have x := near_reading Z ⟨8, s, r, false⟩ b e n q true; have y := near_reading Z.computing ⟨8, 1, 32, false⟩ (b * e) 1 n' q.computing true
  blend_alike (blend_computing Z S) rfl rfl (x.1.trans ((recut b e).trans y.1.symm)) rfl (x.2.trans (.trans (congrArg (_, _, _, _, _, ·, _) (recut b e)) y.2.symm)) m
theorem far_computes {Z K b e n c s r} {q : Manner} (m : q.marked) : (Far.Whole.player ⟨Z, K, b, e, n, 8, s, r, q, c⟩).computes = (Far.Whole.player ⟨Z.computing, { g := 0 }, b * e, 1, 0, 8, 1, 32, q.computing, false⟩).computes :=
  have x := far_reading Z K b e n s r q c; have y := far_reading Z.computing { g := 0 } (b * e) 1 0 1 32 q.computing false
  far_alike (streams_computing Z).2 rfl rfl rfl (x.1.trans ((recut b e).trans y.1.symm)) rfl (x.2.1.trans (.trans (congrArg (_, _, _, _, _, ·, _) (recut b e)) y.2.1.symm))
    (x.2.2.trans (.trans (congrArg (_, _, _, _, _, ·, _) (recut b e)) y.2.2.symm)) m m
def Model.seated (S T : Model) : Model :=
  { S with toBatch := T.toBatch, rows := T.rows, shut := T.shut, atOnce := T.atOnce, longest := T.longest, verdictBits := T.verdictBits, ownCut := T.ownCut, anchored := T.anchored, test.wider := T.test.wider }
theorem seated_computes (S T : Model) : (S.marked → (S.seated T).player.computes = S.player.computes) ∧ (S.seated T).Format = S.Format := by
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩, _⟩, _⟩ := S; obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩, _⟩, _⟩ := T
  exact ⟨fun m => by cases m; exact Player.computes_eq rfl, rfl⟩
theorem at_seated (S : Model) (B B' q) : S.at B q = (S.at B' q.computing).seated (S.at B q) := rfl
theorem model_computes (S : Model) {c s r} {q : Manner} (m : q.marked) : (S.at ⟨c, s, r, false⟩ q).player.computes = (S.at ⟨c, 1, 32, false⟩ q.computing).player.computes := by
  rw [at_seated S _ ⟨c, 1, 32, false⟩]; exact (seated_computes ..).1 m
theorem model_admits (S : Model) {B B' q} : (S.at B q).Format = (S.at B' q.computing).Format := by rw [at_seated S _ B']; exact (seated_computes ..).2
/-- **Sizes of batches, plans and the rest change nothing that is computed.** -/
theorem Lineup.computes {U : Lineup} {three s r} {q : Manner} (m : q.marked) : (U.members three ⟨U.cards, s, r, false⟩ q).map (·.computes) = (U.computing.function q.computing).toList.map (·.computes) := by
  cases U
  case exact Z b e n => exact congrArg ([·]) (show (Bf16.Whole.player ⟨Z, _, b, e, _, q, _⟩).computes = (Bf16.Whole.player ⟨_, _, _, _, _, _, _⟩).computes from near_computes m)
  case hybrid => exact congrArg ([·]) (blend_computes m)
  case far => exact congrArg ([·]) (far_computes m)
  case every S P n =>
    refine congrArg ([·]) (.trans (Player.computes_eq ?_) (model_computes (.ofTen S.1) (c := 8) (s := s) (r := r) m))
    have k := Lineup.every_same (S := S.1) (P := P) (n := n) (c := 1) (c' := 8) (s := s) (r := r) (q := q) |>.1
    simp only [Prod.mk.injEq] at k
    exact Prod.ext k.2.1 (Prod.ext k.2.2.1.1 (Prod.ext k.2.2.1.2 (Prod.ext k.2.2.2.2 (congrArg (·.1) (Model.reads_alike (S := (Model.ofEvery S.1 P n).at ⟨1, s, r, false⟩ q) (S' := (Model.ofTen S.1).at ⟨8, s, r, false⟩ q) (by simp only [Model.reading]; rfl) m)))))
  all_goals exact congrArg ([·]) (model_computes _ m)
/-- In integers they don't change the format of the weights either. -/
theorem Lineup.admits {U : Lineup} {three s r q} (whole : U.computing matches .ten _ | .menu ..) : (U.members three ⟨U.cards, s, r, false⟩ q).map (·.branch.Format) = (U.computing.function q.computing).toList.map (·.branch.Format) := by
  cases U
  case exact | far | hybrid => cases whole
  case every S P n => exact congrArg ([·]) ((congrArg (·.1) (Lineup.every_same (S := S.1) (P := P) (n := n) (c := 1) (c' := 8) (s := s) (r := r) (q := q)).1).trans (model_admits (.ofTen S.1)))
  all_goals exact congrArg ([·]) (model_admits _)
end KL.Ends
