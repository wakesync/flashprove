-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopOnceCompiled.lean: the compiler keeps soundness where the one-time proofs have an index too, and its indexers are honest. After KL/IopIndexedCompiled, whose limits hold. -/
import KL.IopOnce
import KL.IopIndexedServes
import KL.IopIndexedCompiled
import KL.FinalOnce
noncomputable section
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game AnyFiles Counted
open scoped ENNReal Classical
variable {Mode Tag W G V N O I : Type} [DecidableEq N] {modes : Modes (Mode × Tag) W G V} (X : Outer modes) (M : I → AnyFiles.Member N O V) (who : X.Proof → I)
  (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option G) (claim : W → List Token → List Token → Prop) (right : W → G → List Token → List Token → Mode × V → Prop)
/-- The members check as the verifier under keys does, and what they find is what the extractors find. -/
structure Plays : Prop where
  client : ∀ h c p o (π : X.Proof), Check.at h ((M (who π)).client c p o π.2.2) = Check.at h (X.check false c p o π)
  opened : ∀ h cs (π : X.Proof) y, Check.at h ((M (who π)).opened cs π.2.2 y) = Check.at h (X.readSome cs π y)
  finds : ∀ (π : X.Proof) c log, let m := M (who π); ∀ w ∈ m.model.extractor m.extract c log, ∃ v ∈ e c log, ∀ p o, m.claim w p o → claim v p o ∧
    ∀ c', ∀ g ∈ m.guard.extractor m.extract' c' log, ∃ s ∈ e' c' log, ∀ x, m.IsRight w g p o x → right v s p o (π.1.1, x)
theorem readSome_blind (c) (π : X.Proof) (x y z) : X.readSome c (π.1, π.2.1, { π.2.2.1 with safeguardCommitment := x, client := y }, π.2.2.2) z = X.readSome c π z := by
  simp only [readSome, batch, front, Paths.resolve, bind_assoc, pure_bind]; rfl
variable {X M who e e' claim right} {round total string : ℝ≥0∞} {fine more}
/-- **Many proofs, each with its mode, tags and seals**: the errors are those of the family. The bit check opens all slots, or some. -/
theorem Plays.sound [Inhabited O] (k : X.Plays M who e e' claim right) (R : Roster M round total fine more fun _ _ _ => True) (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂uniformRandomOracle ≤ string)
    {variants : List Token → List (List Token)} {n queries fields : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n) (few : ∀ q c files links, Few ((M q).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields) :
    let error (q t : ℕ) := q * round + t * (4 * round + total + 3 * (1 / 2 ^ 256)) + string + collisionErrorAt (10 + fields) (q + t * (queries + n * 35 + 2 ^ 32 * 34))
    (∀ next sample prove, SoundAdaptiveAtEachWith (X.system next sample prove) e claim variants error) ∧
    VerdictsSoundAdaptiveAtEach (X.bitCheck false) variants e e' right error ∧ VerdictsSoundAdaptiveAtEach (X.bitCheckSome false) variants e e' right error := by
  intro error
  have s := R.someSlots rare wide few narrow (F := X.Proof) (A := Commitment) (fun c _ => c) id who (·.2.2) (fun π r slot => (π.1, r, slot)) (shared := id) (check := fun c p o π => do pure (← (X.check false c.1 p o π).run).isSome)
    (read := fun c π y => do let r ← (X.readSome c π y).run; pure fun slot => some (π.1, if π.2.2.1.safeguardCommitment = c.2 then some (r.getD []) else none, slot))
    (e := e) (e' := fun c log => some (e' c log)) (IsRight := fun w g p o r => claim w p o ∧ ∀ l ∈ r.2.1, ∃ s ∈ g, ∀ x, (r.2.2, x) ∈ l → right w s p o (r.1.1, x))
    (fun _ _ _ _ _ => (evaluate_bind ..).trans (congrArg Option.isSome (k.client ..).symm)) (fun h c π y slot => (congrFun (evaluate_bind ..) slot).trans (by rw [k.opened]; rfl)) fun c log π p o r slot u => by
      obtain ⟨w, a, b, d⟩ := u rfl; obtain ⟨v, a', z⟩ := k.finds _ _ _ w a
      refine ⟨v, a', _, rfl, (z p o b).1, fun l m => ?_⟩
      obtain ⟨g, i, j⟩ := d l m; obtain ⟨t, i', j'⟩ := (z p o b).2 _ g i
      exact ⟨t, i', fun x y => j' x (j x y)⟩
  have bitChecks (every : Bool) (read) (same : ∀ h c (π : X.Proof) y, DeterministicOracleAlgorithm.evaluate h (read c π y) = fun slot =>
      (((Check.at h (X.readSome c π y)).filter fun l => !every || (l.map (·.1)).Perm (List.range (modes.at π.1).slots)).bind (·.lookup slot)).map (π.1.1, ·)) : VerdictsSoundAdaptiveAtEach { X.bitCheck false with read } variants e e' right error := by
    refine Among.follows s (A := { X.bitCheck false with read }) (fun c x => ((x.1.1, x.1.2.1, { x.1.2.2.1 with safeguardCommitment := c.2 }, x.1.2.2.2), x.2)) (fun c π => π.2.2.1.safeguardCommitment = c.2)
      (fun r => ((r.2.1.filter fun l => !every || (l.map (·.1)).Perm (List.range (modes.at r.1).slots)).bind (·.lookup r.2.2)).map (r.1.1, ·)) (fun h c π y => ⟨fun p o => (evaluate_bind ..).trans ?_, rfl, (same ..).trans (funext fun slot => ?_)⟩) ?_
    · by_cases z : π.2.2.1.safeguardCommitment = c.2; swap; · exact (decide_eq_false fun u => z u.2).trans (by rw [decide_eq_false z]; rfl)
      rw [decide_eq_true z, Bool.true_and]; dsimp only; rw [← z]
      exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans (.symm ((evaluate_bind ..).trans rfl))
    · refine .symm ((congrArg (Option.bind · _) (congrFun (evaluate_bind ..) slot)).trans ?_)
      have (r : Option (List (ℕ × V))) (k) : ((some (r.getD [])).filter k).bind (·.lookup slot) = (r.filter k).bind (·.lookup slot) := by
        cases r; swap; · rfl
        simp only [Option.getD_none, Option.filter]; split <;> rfl
      simp only [evaluate_pure, id, if_true, Option.bind_some, this]
      exact congrArg (fun x => ((Option.filter _ (Check.at h x)).bind _).map _) ((X.readSome_blind c π c.2 _ y).trans (X.readSome_blind c π _ [] y).symm)
    · rintro c c' log p o r u m w a _ ⟨⟩ z
      obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 m
      obtain ⟨l, n, y⟩ := Option.bind_eq_some_iff.1 n
      obtain ⟨t, i, z⟩ := z.2 l (Option.filter_eq_some_iff.1 n).1
      exact ⟨w, a, t, i, z x (mem_of_lookup y)⟩
  refine ⟨fun next sample prove => Among.replies s (A := X.system next sample prove) id (·, []) (fun _ _ _ _ _ => rfl) (fun h c x y slot => (congrArg Option.isSome (congrFun (evaluate_bind ..) slot)).trans rfl)
    (by rintro _ _ _ _ _ w a _ ⟨⟩ r; exact ⟨w, a, r.1⟩), bitChecks true _ fun h c π y => ?_, bitChecks false _ fun h c π y => ?_⟩ <;> refine (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) ?_)
  exacts [Final.Once.Proof.whole .., Final.Keyed.Proof.all_kept _]
end KL.Paths.Outer
namespace KL.OnceIndex
open FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open scoped ENNReal Classical
variable {N A : Type} [DecidableEq N] (J : Option (OnceIndex N)) (s : Iop.Scheme N A) (B : Iop.SchemeLayout N) (D : Layout)
/-- What the compiler asks of a one-time proof, with or without an index: regular rounds, and so many hashes for the proof, under its key, and for the link. -/
def Regular (round : ℝ≥0∞) (errors : Bool → Bool → List ℝ≥0∞) (plain keyed link : ℕ) : Prop := let part := (s.dress B).salted; Small 35 part.copy.2 ∧ match J with
  | none => s.Regular B round errors ∧ Cheap part plain ∧ Cheap (part.via ⟨B.linkLabel, s.rounds B true⟩) link
  | some J => (B.sealName ≠ J.name ∧ (J.size.tree D.rule).Regular ∧ Function.Injective fun tag => D.first tag) ∧ ∀ tag, ((J.held s tag).Regular B round errors ∧ Cheap (part.via ⟨B.linkLabel, (J.held s tag).rounds B true⟩) link) ∧
      ∀ answers string, (J.True (IndexedIop.sample tag) answers → ∀ second point answer, (J.keyed tag answers string second point answer).Avoids B.sealName) ∧ ∀ options, let rounds := ((J.under s tag answers).dress B).rounds string options
      rounds.Regular round (B.credit errors false options) 0 0 ∧ ∀ root sealRoot own t, Few (rounds.run t ([(part.anchor.1, part.anchor.2, root), (part.sealName, part.sealShape, sealRoot)] ++ [(J.name, J.size.tree D.rule, own)])) keyed Any
namespace Proof
variable (t : Tag × Bytes)
def Takes (J : OnceIndex N) (t : Tag × Bytes) : Prop := IndexedIop.sample t.1 = (t.2.drop 32).take 32 ∧ J.True ((t.2.drop 32).take 32) (t.2.drop 64)
def part : Committed N A := { (s.dress B).salted with
  configuration := J.elim B.configuration fun _ => D.first t.1, rounds := J.elim (s.dress B).rounds fun J string o => if Takes J t then ((J.under s t.1 (t.2.drop 64)).dress B).rounds string o else .reject }
def link : LinkProof N := ⟨B.linkLabel, J.elim (s.rounds B true) fun J => (J.held s t.1).rounds B true⟩
def keyOf (error : ℝ≥0∞) : Option (AnyFiles.Key N) := J.map fun J => ⟨J.name, J.size.tree D.rule, D.frame, t.1.1.take 32, t.2, error⟩
variable {J s B D}
theorem side {round errors a k l string tied error} {Parts : Oracle → Bytes → Prop} {fine : Prop} (r : Regular J s B D round errors a k l) (plain : fine → s.Ties string errors tied) (keyed : ∀ x ∈ J, fine → x.Ties s string errors Parts tied) : let K := keyOf J D t error; ∃ est,
    Side.Sound ⟨AnyFiles.bare (part J s B D t) string, ⟨B.linkLabel, fun _ => (link J s B t).rounds string⟩, s.Separates, fun a => tied (s.extract a), rootOf K, fun z => ∀ k ∈ K, Parts z k.sample⟩ round fine (B.credit errors false, B.credit errors true, est) := by
  intro K
  rcases J with _ | J
  · obtain ⟨est, x, y, z⟩ := IndexedIop.Proof.side r.2.1 plain
    exact ⟨est, x, y, fun ok a p u v w => ⟨fun _ _ _ => (z ok a p u v w).1 [] nofun nofun, (z ok a p u v w).2⟩⟩
  obtain ⟨-, ⟨apart, -⟩, r⟩ := r
  have g := (r t.1).1.1; have g' := (r t.1).2 (t.2.drop 64) string
  have one : (AnyFiles.bare (part (some J) s B D t) string).Regular round (B.credit errors false) := ⟨(g.3 false).1, (g.3 false).2.1, fun _ o => by
    show Rounds.Regular _ (if _ then _ else _) _ _ _; split; exacts [(g'.2 o).1, trivial], (g.3 false).2.2.2⟩
  have two := And.intro (g.3 true).1 (And.intro (g.3 true).2.1 (And.intro (fun _ : List Bytes => (g.3 true).2.2.1 string) (g.3 true).2.2.2))
  by_cases ok : fine; swap; · exact ⟨fun _ => _root_.True, one, two, (absurd · ok)⟩
  obtain ⟨E, ties⟩ := keyed J rfl ok t.1
  refine ⟨fun x => E x.tail ((x.headD []).take 32) ((x.headD []).drop 32), one, two, fun _ anchor point h p sep => ?_⟩
  have shown answer : E (sampled (point ++ answer) anchor).tail (((sampled (point ++ answer) anchor).headD []).take 32) (((sampled (point ++ answer) anchor).headD []).drop 32) = E anchor point answer := by simp [sampled, ← p]
  refine ⟨fun own holds parts options root answer copies u v w => ?_, fun options root answer copies u v w => ?_⟩
  · show Rounds.Enforces _ (if _ then (if _ then _ else _) else _) _ _
    split; swap; · trivial
    rename_i takes
    split; swap; · trivial
    intro found e
    obtain rfl : [[root ++ (point ++ answer)]] = found := Option.some.inj (Eq.trans (by simp [Compiler.answers, List.lookup_cons, beq_eq_false_iff_ne.2 (show B.sealName ≠ s.word.1 from g.sealName.1), AnyFiles.bare, part, Committed.salted, Iop.Scheme.dress]) e)
    have x : ((root ++ (point ++ answer)).drop 32).take 32 = point := by rw [List.drop_left' u, List.take_left' p]
    have y : (root ++ (point ++ answer)).drop 64 = answer := by rw [← List.append_assoc, List.drop_left' (by simp [u, p])]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, x, y]
    refine (Iop.Proof.enforcesDressed (g.cells _ _)).2 ((Iop.Proof.enforces_congr _ (g'.1 (takes.1 ▸ takes.2) ..) (o' := [(s.word.1, anchor), (J.name, own)]) fun n ne => ?_).2 ?_)
    · simp [List.lookup_cons, beq_eq_false_iff_ne.2 ne, K, keyOf, rootOf, AnyFiles.bare, part, Committed.salted, Iop.Scheme.dress]
    refine Iop.Proof.enforces_mono (fun i z => ⟨(shown answer).mpr z.1, fun n c x one two f => ?_⟩) _ ((ties anchor point answer copies _ h p sep v w).1 _ own (holds _ rfl) (takes.1 ▸ takes.2) (takes.1 ▸ parts _ rfl))
    exact (congrArg (tied · _ _) (Iop.Proof.extract_sampled s p ..)).mpr (z.2 n c x one two f)
  · refine (Iop.Proof.enforces_rounds (scheme := J.held s t.1) (linking := true) g.sealName.1 g.sealName.2 (g.cells _ _) u p errors).2 ?_
    refine Iop.Proof.enforces_mono (fun i z n c x one two f e => ?_) _ (ties anchor point answer copies _ h p sep v w).2
    exact (congrArg (tied · _ _) (Iop.Proof.extract_sampled s p ..)).mpr (z ((shown answer).mp e) n c x one two f)
theorem same {round errors a k l error} (r : Regular J s B D round errors a k l) {t t' : Tag × Bytes} {more L} (good : HashCore.Game.Good more L) (e : (part J s B D t).configuration = (part J s B D t').configuration)
    (u : ∀ k ∈ keyOf J D t error, k.Under L) (u' : ∀ k ∈ keyOf J D t' error, k.Under L) : J = none ∨ t = t' := by
  rcases J with _ | J; · exact .inl rfl
  obtain ⟨tag, x⟩ := t; obtain ⟨_, y⟩ := t'
  obtain rfl := r.2.1.2.2 e
  obtain ⟨-, d, n, id, a, a'⟩ := u _ rfl; obtain ⟨-, d', n', id', b, b'⟩ := u' _ rfl
  obtain rfl : n = n' := (HashCore.Dig.ofBytes_bytes n).symm.trans ((congrArg _ (id.trans id'.symm)).trans (HashCore.Dig.ofBytes_bytes n'))
  obtain rfl : d = d' := (HashCore.Dig.ofBytes_bytes d).symm.trans ((congrArg _ (List.append_cancel_left (tagged_inj (by omega) (good.inj a' b')))).trans (HashCore.Dig.ofBytes_bytes d'))
  exact .inr (congrArg (tag, ·) (tagged_inj (by omega) (good.inj a b)))
theorem checks (error h string) : let K := keyOf J D t error; let P := part J s B D t; let C := link J s B t
    ∃ Q : Prop, Check.at h (J.elim (pure ()) (·.take D t)) = (Check.at h (K.elim (pure ()) Key.check)).bind (fun _ => if Q then some () else none) ∧ ∀ c setup later names,
      Check.at h (Paths.Once.whole P C (heldBy P C K) string c setup later names) = if Q then Check.at h (Paths.Once.whole (s.dress B).salted ⟨B.linkLabel, s.rounds B true⟩ (J.map (·.key s B D t)) string c setup later names) else none := by
  intro K P C
  rcases J with _ | J; · exact ⟨_root_.True, by simp [K, keyOf], fun _ _ _ _ => (if_pos trivial).symm ▸ rfl⟩
  refine ⟨Takes J t, ?_, fun c setup later names => ?_⟩
  · simp only [K, keyOf, take, Option.map_some, Option.elim_some, Key.check, Check.at_bind, Check.at_liftM, Check.at_guard, Option.bind_some, Option.bind_assoc, idOf, evaluate_bind]
    exact Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => if_congr .rfl rfl rfl
  split <;> rename_i takes; swap; · exact Paths.Once.whole_reject fun _ => if_neg takes
  simp only [K, keyOf, heldBy, Option.map_some]
  rw [Paths.Once.whole_congr (K' := J.key s B D t) (by simp only [P, part, Option.elim_some, if_pos takes]; rfl), Paths.Once.whole_keyed, Paths.Once.whole_keyed _ (s.dress B).salted]
  rfl
theorem brief {round errors a k l error} (r : Regular J s B D round errors a k l) (files : B.publicFiles = []) : let K := keyOf J D t error; let P := part J s B D t
    Cheap (strip K P) a ∧ Cheap (P.via (link J s B t)) l ∧ ∀ x ∈ K, ∀ z o u v w, Few ((P.rounds z o).run w ([(P.anchor.1, P.anchor.2, u), (P.sealName, P.sealShape, v)] ++ [(x.name, x.shape, x.root)])) k Any := by
  intro K P
  rcases J with _ | J; · exact ⟨r.2.2.1, r.2.2.2, nofun⟩
  refine ⟨⟨by show B.publicFiles.length ≤ 2; simp [files], fun _ _ _ _ _ => failR⟩, (r.2.2 t.1).1.2, ?_⟩
  intro x m z o u v w; obtain rfl : _ = x := Option.some.inj m
  show Few ((ite _ _ _ : Rounds _ _).run _ _) _ _
  split; exacts [(((r.2.2 _).2 _ _).2 _).2 _ _ _ _, failR]
end Proof
/-- **The indexer's seal is taken, and its key fits the direct proof.** -/
theorem honest {J : OnceIndex N} (inlines : J.Inlines s) (names : B.sealName ≠ J.name ∧ B.sealName ≠ s.word.1) (plain : (∀ second k, (B.proof false second).marked k = false) ∧ (J.size.tree D.rule).Regular ∧ D.rule.1.saltLength = 0) (h : Hash) (string) :
    let made := (J.make D).evaluate h; made.sealed.length = 64 + J.answerLength ∧ Check.at h (J.take D (made.tag, made.sealed)) = some () ∧
      Paths.Once.Honest (s.dress B).salted h string (some (J.key s B D (made.tag, made.sealed))) (some (J.holding s B D made.tag)) made.word made.tree := by
  simp only [make, evaluate_bind, evaluate_pure]
  generalize e : (Paths.treeOf _ _).evaluate h = tree
  have a : tree.root.length = 32 := e ▸ TreeShape.length_root ..
  generalize u : (sampleOf D.frame tree.root).evaluate h = point
  have b : point.length = 32 := by rw [← u, sampleOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  have true' := inlines.answered point
  generalize J.answers point = answers at true' ⊢
  generalize v : (idOf D.frame (tree.root ++ point ++ answers)).evaluate h = id
  have d : id.length = 32 := by rw [← v, idOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  have tag : (id ++ point).takeD 64 0 = id ++ point := by rw [List.takeD_eq_take _ (by simp [b, d]), List.take_of_length_le (by simp [b, d])]
  have x : (tree.root ++ point ++ answers).take 32 = tree.root := by simp [a]
  have y : ((tree.root ++ point ++ answers).drop 32).take 32 = point := by simp [a, b]
  have z : (tree.root ++ point ++ answers).drop 64 = answers := List.drop_left' (by simp [a, b])
  have t : IndexedIop.sample ⟨(id ++ point).takeD 64 0, List.takeD_length ..⟩ = point := (congrArg (List.drop 32) tag).trans (List.drop_left' d)
  refine ⟨by simp [a, b, inlines.long _ _ true']; omega, ?_, _, rfl, ⟨rfl, rfl⟩, fun o => ?_, ⟨inlines.apart, names.1, names.2.symm⟩, ⟨plain.2.1, plain.2.2, fun _ _ => inlines.sized _⟩, x.trans (e ▸ TreeShape.build_root ..), e.symm⟩
  · simp only [take, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, x, y, z, u, v, t, tag, List.take_left' d, true', and_self, if_true]
    rw [if_pos (by simp [a, b]; omega), Option.bind_some]; exact if_pos ⟨List.drop_left' d, trivial⟩
  have ne : [B.sealName] ≠ [J.name] := fun e => names.1 (List.singleton_inj.1 e)
  simp only [key, holding, z]
  show Paths.inline _ _ (ite _ _ _) = ite _ _ _ ∧ Paths.Calm _ _ (ite _ _ _) _ ∧ (ite _ _ _ = _ ∨ ∃ _, ite _ _ _ = _)
  split; swap; · exact ⟨rfl, trivial, .inl rfl⟩
  refine ⟨?_, ⟨by rw [if_neg ne]; simpa using names.1.symm, fun _ => (inlines.reads ..).calm (plain.1 _)⟩, .inr ⟨_, rfl⟩⟩
  rw [Iop.Scheme.rounds, Paths.inline, if_neg ne]
  exact congrArg (Rounds.query _ _ _) (funext fun _ => (Paths.inline_dress J.name _ (plain.1 _) _ 0 0 0 0).trans (congrArg (Iop.Verifier.dress _ · 0 0 0) (inlines.same _ _ _ _ _ _ (t.symm ▸ true'))))
end KL.OnceIndex
namespace KL.IndexedIop.Onces
open FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open scoped ENNReal Classical
variable {Mode W G V : Type} {X : IndexedIop Mode W G V} (O : X.Onces) (L : X.Layout) (D : OnceLayout Mode) (U : ServiceTypes) (proof : U.Package → ProofFiles)
  {claim : Mode → W → List Token → List Token → Prop} {IsRight : Mode → W → G → List Token → List Token → V → Prop} {errors : Errors Mode} {S : X.RoundByRound claim IsRight errors} (T : O.RoundByRound S)
/-- **What the compiler asks beside Layout.Regular**: regular one-time proofs under their keys, first bytes that hold the ID, frames of their own, and three samples and these hashes within the bounds. -/
structure Regular (S : X.RoundByRound claim IsRight errors) (round total : ℝ≥0∞) (queries fields : ℕ) : Prop where
  batch : ∃ total queries, L.Regular U proof S round total queries fields
  sum : ∀ m, AnyFiles.most (L.model.credit errors.model false) + AnyFiles.most (L.model.credit errors.model true) + (AnyFiles.most (L.safeguard.credit errors.safeguard false) + AnyFiles.most (L.safeguard.credit errors.safeguard true)) +
    AnyFiles.most (fun options => ((L.batch m).online options).credit (errors.online m options)) + 3 * errors.index ≤ total
  place : ∃ find : Bytes → List HashCore.Dig, (∀ x, (find x).length ≤ fields) ∧ (∀ m rest, HashCore.Dig.ofBytes (m.2.1.take 32) ∈ find (firstInput "batch" ((L.batch m).configuration ++ rest))) ∧
    ∀ guard linking tag rest, (O guard).isSome → HashCore.Dig.ofBytes (tag.1.take 32) ∈ find (firstInput (label (some (guard, some linking))) ((D.side guard).first tag ++ rest))
  frames : ∀ guard, (O guard).isSome → (∀ mode, (D.side guard).frame ≠ L.frame mode) ∧ ((O (!guard)).isSome → (D.side guard).frame ≠ (D.side (!guard)).frame)
  calls : ∃ a b k l c, OnceIndex.Regular (O false) X.model L.model (D.side false) round errors.model a k l ∧ OnceIndex.Regular (O true) X.safeguard L.safeguard (D.side true) round errors.safeguard b k l ∧
    2 * (32 + L.randomString.length + a + b + Nat.clog 2 X.model.copies + Nat.clog 2 X.safeguard.copies) + 2 * l + 2 * k + c + 21 ≤ queries ∧ ∀ m answers string options data data' transcript roots root, (∀ e ∈ roots, Small 35 e.2.1) →
      Few (((X.keyed m answers string options data data').dress ((L.batch m).online options) 0 0 0).run transcript (roots ++ [(X.name, L.shape m.1, root)])) c Any
namespace Proof
open OnceIndex.Proof
def member (q : (Mode × Tag × Bytes) × (Bool → Tag × Bytes)) : AnyFiles.Member X.Name X.Outcome V :=
  { IndexedIop.Proof.member L S q.1 with
    model := part (O false) X.model L.model (D.side false) (q.2 false), guard := part (O true) X.safeguard L.safeguard (D.side true) (q.2 true)
    link := link (O false) X.model L.model (q.2 false), link' := link (O true) X.safeguard L.safeguard (q.2 true)
    onceKey b := OnceIndex.Proof.keyOf (O b) (D.side b) (q.2 b) errors.index, OnceParts b σ := T.Parts b (L.randomString.map (σ · |>.bytes)) }
def seat (π : (O.outer L D U proof).Proof) : (Mode × Tag × Bytes) × (Bool → Tag × Bytes) := let n := D.own π.1.1
  ((π.1.1, π.1.2, if π.2.1.length = n + O.stampLength false + O.stampLength true then π.2.1.take n else []), (O.stampAt n · π.2.1))
variable {O L D U proof} {round total : ℝ≥0∞} {queries fields : ℕ} (R : O.Regular L D U proof S round total queries fields)
include R
theorem roster : ∃ find, (∀ x, (find x).length ≤ fields) ∧ Roster (member O L D T) round total (fun σ => S.Good (L.randomString.map (σ · |>.bytes))) find fun _ _ _ => _root_.True := by
  obtain ⟨find, narrow, place, once⟩ := R.place; obtain ⟨_, _, B⟩ := R.batch; obtain ⟨a, b, k, l, c, x, y, -⟩ := R.calls
  have Q := IndexedIop.Proof.roster B place
  refine ⟨find, narrow, fun i σ b => ?_, fun i => Q.pieces i.1, fun i => Q.slots i.1, fun i => Q.words i.1, fun i σ b => ?_, fun i σ => ?_, fun i => Q.joins i.1, fun _ _ _ _ _ _ _ _ _ _ => trivial, fun i j σ b l L good _ _ e u v => ?_,
    fun i j σ b _ _ _ _ => ?_, fun i j => Q.tops i.1 j.1, fun i => Q.keys i.1, fun i j => Q.parts i.1 j.1, fun i b u m => ?_, fun i j b s _ _ _ _ u m u' m' f => ?_⟩
  · have := Q.labels i.1 σ b; cases b <;> exact ⟨fun l => by have := this.1 l; cases l <;> exact this, this.2⟩
  · have := Q.samples i.1 σ b; cases b <;> exact this
  · let s := L.randomString.map (σ · |>.bytes)
    obtain ⟨e, u⟩ := side (i.2 false) (error := errors.index) (Parts := T.Parts false s) x (S.model s) fun J m => T.model J m s
    obtain ⟨e', v⟩ := side (i.2 true) (error := errors.index) (Parts := T.Parts true s) y (S.safeguard s) fun J m => T.safeguard J m s
    refine ⟨fun | false => (_, _, e) | true => (_, _, e'), fun o => ((L.batch (i.1.1, i.1.2.1)).online o).credit (errors.online (i.1.1, i.1.2.1) o), fun | false => u | true => v, ⟨fun o x y => ?_, fun ok o x y word word' entries z u v w parts => ?_⟩, le_trans (add_le_add le_rfl ?_) (R.sum (i.1.1, i.1.2.1))⟩
    rotate_right
    · have one b : (member O L D T i).errs (some b) ≤ errors.index := by show Option.elim (OnceIndex.Proof.keyOf ..) _ _ ≤ _; unfold OnceIndex.Proof.keyOf; cases O b; exacts [zero_le, le_rfl]
      exact (add_le_add le_rfl (add_le_add (one _) (one _))).trans_eq (by show errors.index + _ = _; ring)
    all_goals simp only [AnyFiles.Member.top, member, IndexedIop.Proof.member]; split <;> try trivial
    · exact (B.online _ o).2 ..
    rename_i takes
    exact (Iop.Proof.enforcesDressed (B.online _ o).1).2 (S.online (i.1.1, i.1.2.1) _ ok _ o x y word word' z entries u v (w _ rfl) ((congrArg (X.True _ _ · _) takes.1).mpr takes.2) ((congrArg (S.Parts _ _ z) takes.1).mpr (parts _ rfl)))
  · cases b
    · obtain z | z := OnceIndex.Proof.same x good e u v <;> simp only [AnyFiles.Member.side, member, IndexedIop.Proof.member, part, link, OnceIndex.Proof.keyOf, z, Option.elim_none, Option.map_none] <;> rfl
    · obtain z | z := OnceIndex.Proof.same y good e u v <;> simp only [AnyFiles.Member.side, member, IndexedIop.Proof.member, part, link, OnceIndex.Proof.keyOf, z, Option.elim_none, Option.map_none] <;> rfl
  · cases b <;> exact fun _ => ⟨rfl, rfl⟩
  · obtain ⟨J, e, rfl⟩ := Option.map_eq_some_iff.1 m
    refine ⟨⟨?_, B.samples.2.1, fun σ => T.index b J e _⟩, fun σ l r _ => HashCore.Game.extra_mem (List.mem_append_right _ ?_), fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
    · cases b; exacts [by have := x.2; rw [e] at this; exact this.1.2.1, by have := y.2; rw [e] at this; exact this.1.2.1]
    have := once b l (i.2 b).1 r (by simp [e])
    cases b <;> simpa only [AnyFiles.Member.side, member, AnyFiles.bare, part, e, Option.elim_some] using this
  · obtain ⟨J, e, rfl⟩ := Option.map_eq_some_iff.1 m; have z := R.frames b (by simp [e])
    rcases s with _ | b'
    · cases m'; exact (z.1 _ f).elim
    obtain ⟨J', e', rfl⟩ := Option.map_eq_some_iff.1 m'
    obtain rfl | rfl := Bool.eq_or_eq_not b' b; swap; · exact (z.2 (by simp [e']) f).elim
    cases e.symm.trans e'; exact ⟨rfl, rfl, rfl⟩
theorem plays (h cs) (π : (O.outer L D U proof).Proof) : let M := member O L D T (seat O L D U proof π); let Y := O.outer L D U proof
    (∀ p o, Check.at h (M.client cs.1 p o π.2.2) = Check.at h (Y.check false cs.1 p o π)) ∧ ∀ y, Check.at h (M.opened cs π.2.2 y) = Check.at h (Y.readSome cs π y) := by
  obtain ⟨_, _, B⟩ := R.batch; have form := B.form; clear R B
  obtain ⟨⟨pieces, A, B, batch⟩, rule, frame⟩ := L
  obtain ⟨c, o, rfl⟩ : ∃ c o : _ → _, batch = fun m => ⟨id, c m, "batch", fun _ => [], List.tail, o m⟩ :=
    ⟨fun m => (batch m).configuration, fun m => (batch m).online, funext fun m => by obtain ⟨a, b, c, d⟩ := form m; rw [← a, ← b, ← c, ← d]⟩
  obtain ⟨⟨mode, tag⟩, sealed, files, links⟩ := π
  intro M Y
  have same cs : Check.at h (M.batch cs files links) = Check.at h (Y.batch cs ((mode, tag), sealed, files, links)) := by
    let s := (drawString pieces).evaluate h; let n := D.own mode; let u := if sealed.length = n + O.stampLength false + O.stampLength true then sealed.take n else []
    let L : X.Layout := ⟨⟨pieces, A, B, fun m => ⟨id, c m, "batch", fun _ => [], List.tail, o m⟩⟩, rule, frame⟩; let Z := (L.modes U proof).at (mode, tag)
    obtain ⟨P, a, a'⟩ := checks (J := O false) (s := X.model) (B := A) (D := D.side false) (O.stampAt n false sealed) errors.index h s
    obtain ⟨Q, b, b'⟩ := checks (J := O true) (s := X.safeguard) (B := B) (D := D.side true) (O.stampAt n true sealed) errors.index h s
    have x := Paths.resolved_at (h := h) M.protocol.toProtocol rfl M.protocol.links (heldBy M.model M.link (M.onceKey false), heldBy M.guard M.link' (M.onceKey true)) cs files links ⟨X.name, L.shape mode, u.take 32, M.rounds⟩
    have y := Paths.resolved_at (h := h) Z rfl ((L.modes U proof).linked (mode, tag)).links (Y.once mode sealed) cs files links (Y.inner.key (mode, tag) (Y.own mode sealed))
    refine ((congrArg _ (AnyFiles.Member.batch_some (m := M) rfl ..)).trans ((Check.at_bind ..).trans (congrArg (Option.bind _) (funext fun _ => x)))).trans (.symm ?_)
    rw [Paths.Outer.batch, Paths.Outer.front, bind_assoc, Check.at_bind]; simp only [bind_assoc]
    refine (congrArg (Option.bind _) (funext fun _ => (Check.at_bind ..).trans (congrArg (Option.bind _) (funext fun _ => y)))).trans ?_
    clear x y
    show (Check.at h (L.take (mode, tag) (sealed.take n))).bind (fun _ => (Check.at h (guard (sealed.length = n + O.stampLength false + O.stampLength true) >>= fun _ => O.takeAt D false (O.stampAt n false sealed) >>= fun _ => O.takeAt D true (O.stampAt n true sealed))).bind _) = (Check.at h M.front).bind _
    rw [Check.at_bind, Check.at_guard, AnyFiles.Member.front, Check.at_bind, show M.takes none = Key.check ⟨X.name, L.shape mode, frame mode, tag.1.take 32, u, errors.index⟩ from rfl]
    by_cases long : sealed.length = n + O.stampLength false + O.stampLength true; swap
    · rw [if_neg long, show u = [] from if_neg long]; simp [Key.check, Check.at_bind, Check.at_guard]
    have own : u = sealed.take n := if_pos long
    rw [if_pos long, Option.bind_some, Check.at_bind, ← own]
    erw [a, b]
    simp only [Layout.take, Key.check, Check.at_bind, Check.at_liftM, Check.at_guard, Option.bind_some, Option.bind_assoc, idOf, evaluate_bind]
    refine Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => Guarded.shuffle (a' ..) (b' ..) fun x y => ?_
    split <;> rename_i z
    · have e o d d' : M.rounds s o d d' = (Y.inner.key (mode, tag) u).rounds s o d d' := if_pos z
      rw [show Y.own mode sealed = u from own.symm, Paths.rest_eq, Paths.rest_eq]
      exact congrArg (fun r : Bytes → Bytes × Bytes → Bytes × Bytes → Rounds X.Name X.Outcome => Option.map Prod.snd (Check.at h (Paths.restWith M.configuration A.publicFiles "batch"
        (fun o d d' t (roots : List (X.Name × TreeShape × Bytes)) => (r o d d').run t (roots ++ [(X.name, L.shape mode, u.take 32)])) x y files.batch))) (funext₃ e)
    · have e o d d' : M.rounds s o d d' = .reject := if_neg z
      exact (congrArg _ (Paths.rest_reject fun o _ _ => congrArg (Rounds.run · _ _) (e ..))).trans rfl
  refine ⟨fun p o => ?_, fun y => ?_⟩
  · rw [AnyFiles.Member.client, Paths.Outer.check, Check.at_bind, Check.at_bind, same]; rfl
  · rw [AnyFiles.Member.opened, Paths.Outer.readSome, Check.at_bind, Check.at_bind, same]; rfl
theorem few (q c files links) : Few ((member O L D T q).batch c files links) queries Any := by
  obtain ⟨_, _, B⟩ := R.batch; obtain ⟨a, b, k, l, n, x, y, le, z⟩ := R.calls
  obtain ⟨u, v⟩ := B.labels; simp only [Prod.mk.injEq] at u v
  have x' := brief (q.2 false) (error := errors.index) x u.2.2.2; have y' := brief (q.2 true) (error := errors.index) y v.2.2.2
  refine few_le (AnyFiles.Member.Brief.few (k := k) (c := n) ⟨a, b, l, ⟨x'.1, y'.1⟩, ⟨x'.2.1, y'.2.1⟩, ⟨x.1, y.1⟩, ⟨x'.2.2, y'.2.2⟩, fun s o d d' t roots small => ?_, le_rfl⟩ ..) (le_trans (le_of_eq ?_) le)
  · show Few ((ite _ _ _ : Rounds _ _).run _ _) _ _
    split; exacts [z _ _ _ _ _ _ _ _ _ small, failR]
  show 2 * (32 + L.randomString.length + a + b + Nat.clog 2 X.model.copies + Nat.clog 2 X.safeguard.copies) + 2 * l + 12 + _ + _ + _ = _; omega
end Proof
/-- Rounds under the keys are unmarked, trees are regular and unsalted, the seal's name is the compiler's own, and a seal that is taken has the length that is packed. -/
structure Plain : Prop where
  model : ∀ J ∈ O false, (L.model.sealName ≠ J.name ∧ L.model.sealName ≠ X.model.word.1) ∧ (∀ second k, (L.model.proof false second).marked k = false) ∧ (J.size.tree (D.side false).rule).Regular ∧ (D.side false).rule.1.saltLength = 0
  safeguard : ∀ J ∈ O true, (L.safeguard.sealName ≠ J.name ∧ L.safeguard.sealName ≠ X.safeguard.word.1) ∧ (∀ second k, (L.safeguard.proof false second).marked k = false) ∧ (J.size.tree (D.side true).rule).Regular ∧ (D.side true).rule.1.saltLength = 0
  own : ∀ string mode sample answers, X.True string mode sample answers → 64 + answers.length = D.own mode
variable {O L D}
/-- **The indexers are honest**: so what passes the verifier that holds the one-time words passes, pasted, with the packed seals (Paths.Outer.bridges), and 4 and 5 are those of that verifier (Paths.Outer.holdsLinked, hidesLinked). -/
theorem honest (inlines : O.Inlines) (plain : O.Plain L D) (h : Hash) : let Y := O.outer L D U proof; Y.Honest h (Y.make.evaluate h) := by
  intro Y
  have made g : Y.make.evaluate h g = (O.makeAt D g).evaluate h := by cases g <;> simp only [Y, outer, evaluate_bind, evaluate_pure, cond_true, cond_false]
  have one g : ∀ J ∈ O g, let x := (J.make (D.side g)).evaluate h; x.sealed.length = 64 + J.answerLength ∧ Check.at h (J.take (D.side g) (x.tag, x.sealed)) = some () := fun J m => by
    cases g; exacts [let k := OnceIndex.honest _ L.model (D.side false) (inlines.1 J m) (plain.1 J m).1 (plain.1 J m).2 h []; ⟨k.1, k.2.1⟩, let k := OnceIndex.honest _ L.safeguard (D.side true) (inlines.2 J m) (plain.2 J m).1 (plain.2 J m).2 h []; ⟨k.1, k.2.1⟩]
  generalize e : Y.make.evaluate h = x at made
  refine ⟨fun m sealed taken => ?_, ?_, ?_⟩
  · have own : sealed.length = D.own m.1 := by
      simp only [Y, outer, Layout.sealing, Layout.take, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at taken
      obtain ⟨_, ⟨a, -⟩, _, -, ⟨-, b⟩, -⟩ := taken
      have := plain.own _ _ _ _ b; rw [List.length_drop] at this; omega
    have l g : (O.packed x g).length = O.stampLength g := by
      unfold packed stampLength; cases c : O g; · rfl
      have := (one g _ c).1; rw [Option.elim_some, Option.elim_some, List.length_append, (x g).tag.2, made, makeAt, c, Option.elim_some, this]; omega
    have at' g (has : (O g).isSome) : O.stampAt (D.own m.1) g (sealed ++ O.packed x false ++ O.packed x true) = ((x g).tag, (x g).sealed) := by
      have e : ((sealed ++ O.packed x false ++ O.packed x true).drop (D.own m.1 + bif g then O.stampLength false else 0)).take (O.stampLength g) = (x g).tag.1 ++ (x g).sealed := by
        refine .trans ?_ (show O.packed x g = _ by obtain ⟨_, c⟩ := Option.isSome_iff_exists.1 has; rw [packed, c]; rfl)
        cases g
        · rw [List.append_assoc, cond_false, Nat.add_zero, List.drop_left' own, List.take_left' (l _)]
        · rw [cond_true, List.drop_left' (by rw [List.length_append, own, l]), List.take_of_length_le (l _).le]
      simp only [stampAt, e, List.drop_left' (x g).tag.2]
      exact congrArg (·, _) (Subtype.ext ((List.takeD_eq_take _ (by simp [(x g).tag.2])).trans (List.take_left' (x g).tag.2)))
    have took g : Check.at h (O.takeAt D g (O.stampAt (D.own m.1) g (sealed ++ O.packed x false ++ O.packed x true))) = some () := by
      cases c : O g; · rw [takeAt, c]; rfl
      rw [at' g (by simp [c]), takeAt, c, made, makeAt, c]; exact (one g _ c).2
    refine ⟨by show List.take _ (_ ++ _ ++ _) = _; rw [List.append_assoc, List.take_left' own], Prod.ext ?_ ?_, ?_⟩
    · exact Option.map_congr fun J c => congrArg _ (at' false (by simp [c]))
    · exact Option.map_congr fun J c => congrArg _ (at' true (by simp [c]))
    · simp only [Y, outer, Check.at_bind, Check.at_guard, List.length_append, own, l, if_true, Option.bind_some, took]
  · simp only [Y, outer, keysAt, cond_false]
    cases c : O false; · rfl
    rw [made, makeAt, c]; exact (OnceIndex.honest _ L.model (D.side false) (inlines.1 _ c) (plain.1 _ c).1 (plain.1 _ c).2 h _).2.2
  · rintro _ ⟨⟩
    simp only [Y, outer, keysAt, cond_true]
    cases c : O true; · rfl
    rw [made, makeAt, c]; exact (OnceIndex.honest _ L.safeguard (D.side true) (inlines.2 _ c) (plain.2 _ c).1 (plain.2 _ c).2 h _).2.2
end KL.IndexedIop.Onces
