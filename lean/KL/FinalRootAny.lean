-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootAny.lean: sites under one root, where the prover picks the files of setups and twins after any queries. The root binds. -/
import KL.FinalRootKits
import KL.FinalOwnOnceAny
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Cards FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Bonded
variable (files : Bonded false)
def Rows : Type := {rows : Bond.Rows // clip files.half.shape rows = rows}
abbrev parts := Iop.Family.modes (T := files.kernel.kinds files.kernel.bareKinds id) files.kernel.strings files.kernel.spun
abbrev Coins : Type := (files.parts.safeguard.get rfl).Randomness
/-- **The root's commitment** under these files. -/
def commit (rows : files.Rows) (coins : files.Coins) : DeterministicOracleAlgorithm Commitment := ((files.parts.safeguard.get rfl).commit files.parts.randomString ⟨rows.1, rows.2, trivial⟩ coins).underRule endRule
/-- The told rows, at this stack and layout. -/
def extractor (commitment : Commitment) (log : QueryLog) : Option files.Rows := ((rowsUnder commitment log).bind fun told => told files.half files.layout none).map (⟨clip _ ·, clip_clip ..⟩)
/-- Published rows, as the rows under a commitment. -/
def published (rows : files.Rows) : Stacks := fun stack layout _ => let half := files.half
  if (stack.frame, stack.code, stack.rows, stack.tail, layout) = (half.frame, half.code, half.rows, half.tail, files.layout) then some rows.1 else none
end Bonded
variable {sites : ℕ}
/-- No frame under the commitment says «rows alone». -/
def Stacks.Named (told : Stacks) : Prop := ∀ stack layout text, (told stack layout text).isSome → ¬"root: rows alone".toUTF8.toList <+: stack.frame
/-- Files, rows and coins are published, and anyone may test the digests and commit again. -/
def opensAny (told : Commitment) (published : Σ files : Bonded false, files.Rows × files.Coins) : Test := do pure ((← published.1.tie) && decide ((← published.1.commit published.2.1 published.2.2) = told))
def withAnyTwin (error : ℕ → ℕ → ℝ≥0∞) (queries checks : ℕ) : ℝ≥0∞ := error (queries + 1) checks + errorOfABond (queries + 1) + 4 * collisionError queries
def errorAtAnySites (sites queries checks : ℕ) : ℝ≥0∞ := sites * withAnyTwin errorForAnyFiles queries checks

namespace Proof
open HashCore HashCore.Game in
theorem bindsBehind {P : Type} (gate : P → Test) (brief : ∀ p, Few (gate p) 176 Any) {S R : P → Type} (part : ∀ p, Committed ℕ (S p)) (pieces : P → List Compiler.Bytes) (tape : ∀ p, R p → (part p).Randomness) (extract : ∀ p, Oracle → Option (S p))
    (opens : ∀ p, (part p).Opens (extract p)) (plain : ∀ p, (part p).publicFiles = []) (few : ∀ p w t, Few ((part p).commit (pieces p) w t) (2 ^ 48) Any) {Shows : P → Commitment → QueryLog → Prop}
    (shows : ∀ p c l, AnyFiles.Told Tie.spelled (gate p) (part p).frame c l → Shows p c l) :
    BindsAtTied gate (fun p w t => ((part p).commit (pieces p) w (tape p t)).underRule endRule) (fun p c l => if Shows p c l then (part p).extractor (extract p) c l else none)
      fun q => 4 * collisionError (q + 2 ^ 49) + 1 / 2 ^ 250 := fun cq pq St committer hc opener ho => by
  let answer (x : Σ p, S p × R p) : DeterministicOracleAlgorithm (Bool × Commitment) := do pure (← gate x.1, ← (part x.1).commit (pieces x.1) x.2.1 (tape _ x.2.2))
  have := AnyFiles.game (Name := ℕ) ⟨AnyFiles.places Tie.spelled, 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ (k := 52) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (Tie.spelled_few x)))
    (Fine := fun _ => True) (string := 0) (B := 0) (by simp) id id (n := 1) (V := 176 + 2 ^ 48) (party := fun _ s => once (opener s)) (answer := fun _ => answer)
    (res := fun c log r => ∃ x ∈ r, x.2.1 = true ∧ x.2.2 = c ∧ (if Shows x.1.1 c log then (part x.1.1).extractor (extract x.1.1) c log else none) ≠ some x.1.2.1)
    (E := {won | won}) hc (fun _ s => once_bound _ _ (ho s)) (fun _ x => FewAlg.queryBound (Q := Any) (Counted.step (brief _) (fun _ _ => Counted.step (few ..) (fun _ _ => Counted.done trivial) (by omega)) (by omega)))
    fun h c s log sent H _ both _ ⟨_, m, yes, same, no⟩ => (no ?_).elim
  · refine (endRule_rare.prob (fun h k => ?_) _).trans (add_le_add (this.trans ?_) le_rfl)
    · simp only [once_eq, answer, bind, pure, through_run_bind, through_run_step, through_evaluate_bind, evaluate_underRule, k, PMF.pure_bind, ManyProofsKit.run_done, List.mem_singleton, exists_eq_left]; rfl
    · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc, mul_zero, zero_add, zero_add, zero_add]; gcongr <;> norm_num
  obtain ⟨⟨p, w, t⟩, mx, rfl⟩ := List.mem_map.1 m
  have ended := both c (.head _); have lg : Logged h H (Compiler.asks h (answer ⟨p, w, t⟩)) := fun z k => ended.logged z (List.mem_flatMap.2 ⟨_, mx, k⟩)
  simp only [answer, asks_bind, evaluate_bind, evaluate_pure, logged_append] at lg yes same ⊢
  obtain ⟨r, m, reads⟩ := commit_opens (opens p) ended.good lg.2.1
  rw [same] at m
  have e : (part p).input h r.bytes = tagged 7 ((part p).frame ++ r.bytes) := by simp [Committed.input, Committed.fileHashes, plain p]
  obtain ⟨L, s, l, early⟩ := ended.first
  rw [if_pos (shows _ _ _ ⟨h, L, H, ended.good, s, l, lg.1, yes, r.bytes, r.length_bytes, e ▸ early _ m⟩), ended.extractor _ _ (opens p).1 m
    (AnyFiles.last_mem (o := 32) (by decide) (by simp [e, unH_tagged, plain p, Dig.length_bytes])), digAt_input _ h r.length_bytes, Dig.ofBytes_bytes, reads]
theorem bindsAt_of {P : Type} {gate : P → Test} {S S' R : P → Type} {commit : ∀ p, S p → R p → _} {e e' ε} (w : ∀ p, S' p → S p) (found : ∀ p c l x, e p c l = some (w p x) → e' p c l = some x) (k : BindsAtTied gate commit e ε) :
    BindsAtTied gate (fun p x => commit p (w p x)) e' ε := fun m n St a ha b hb => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (k m n St a ha (fun s => (b s).bind fun y => .done ⟨y.1, w _ y.2.1, y.2.2⟩) fun s => queryBound_map _ _ _ (hb s))
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact Bond.ep_bind_le fun x => Bond.ep_bind_le fun y => ManyProofsKit.ep_pure_le fun bad => ⟨bad.1, bad.2.1, mt (found _ _ _ _) bad.2.2⟩
theorem toldAt_iff {b : Bonded false} {c l rows} : b.extractor c l = some rows ↔ ∃ told ∈ rowsUnder c l, told b.half b.layout none = some rows.1 :=
  ⟨fun m => let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 m; ⟨_, rfl, a.trans (congrArg some ((toldRows_areOne _ rfl _ a _ a).2.2.2.1.symm.trans (congrArg (·.1) e)))⟩,
    fun ⟨_, a, m⟩ => Option.map_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, a, m⟩, Subtype.ext rows.2⟩⟩
theorem steadyAny {c l l'} (same : rowsUnder c l = rowsUnder c l') (p : Picked) : p.safeguard c l = p.safeguard c l' := by
  let T := p.files.schedules
  have one {l l'} (same : rowsUnder c l = rowsUnder c l') (u : Tie.Under T p.files.layout p.part true c l) : Tie.Under T p.files.layout p.part true c l' ∧ Bond.rowsOf T.guard c l = Bond.rowsOf T.guard c l' := by
    have e := congrFun₃ (Option.some.inj same) T.guard (reading T p.files.layout true) p.part
    rw [if_pos ⟨u.1, (u.2.1 rfl).2⟩] at e
    obtain ⟨⟨_, -, m⟩, -⟩ := u.1
    have x : (Bond.rowsOf T.guard c l).isSome := by rw [Bond.rowsOf, Committed.extractor, m]; rfl
    split at e; swap; · rw [e] at x; cases x
    rename_i v; exact ⟨⟨v.1, fun _ => ⟨(u.2.1 rfl).1, v.2⟩, nofun⟩, e⟩
  unfold Picked.safeguard
  by_cases u : Tie.Under T p.files.layout p.part true c l
  · rw [if_pos u, if_pos (one same u).1]; exact steady _ (one same u).2
  · rw [if_neg u, if_neg fun v => u (one same.symm v).1]
/-- One value at each stack and layout that the weights' files name. -/
def Single (told : Stacks) : Prop := ∀ stack stack' layout layout' text text', ∀ rows ∈ told stack layout text, ∀ rows' ∈ told stack' layout' text',
  stack.frame = stack'.frame ∧ layout = layout' ∧ clip stack.shape rows = rows ∧ (stack.code = stack'.code ∧ stack.rows = stack'.rows ∧ stack.tail = stack'.tail → rows = rows')
theorem single {c l} : ∀ told ∈ rowsUnder c l, Single told := fun _ m _ _ _ _ _ _ _ a _ b => let k := toldRows_areOne _ m _ a _ b; ⟨k.1, k.2.1, k.2.2.2⟩
theorem single_published {b : Bonded false} {rows} : Single (b.published rows) := fun s _ _ _ _ _ _ x _ y => by
  obtain ⟨u, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 x; obtain ⟨v, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 y; simp only [Prod.mk.injEq] at u v
  exact ⟨u.1.trans v.1.symm, u.2.2.2.2.trans v.2.2.2.2.symm, by rw [Half.shape, u.2.1, u.2.2.1, u.2.2.2.1]; exact rows.2, fun _ => rfl⟩
theorem ofThePublished {b : Bonded false} {told rows} (m : Single told) (at' : told b.half b.layout none = some rows.1) {p w} (a : OfTheTold false told p w) : OfTheTold false (b.published rows) p w := by
  have form (b : Bonded false) : ∃ (Y : Layout) (n : ℕ) (x : Bytes), b.layout = Y.bytes .weight b.half.code b.half.rows b.half.tail n ++ x := by
    show ∃ _ _ _, ite _ _ _ = _; split; exacts [⟨_, _, [], (List.append_nil _).symm⟩, ⟨_, _, _, rfl⟩]
  have k {h : Half} {y t r} (u : r ∈ told h y t) (f : ∃ (Y : Layout) (n : ℕ) (x : Bytes), y = Y.bytes .weight h.code h.rows h.tail n ++ x) : r ∈ b.published rows h y t := by
    have e := m _ _ _ _ _ _ _ u _ at'; obtain ⟨_, _, _, f⟩ := f; obtain ⟨_, _, _, g⟩ := form b
    obtain ⟨⟨c, s, t, -⟩, -⟩ := Layout.bytes_apart (f.symm.trans (e.2.1.trans g))
    exact (if_pos (by rw [e.1, e.2.1, c, s, t])).trans (congrArg some (e.2.2.2 ⟨c, s, t⟩).symm)
  exact a.imp (fun ⟨r, u, v⟩ => ⟨r, k u ⟨_, _, _, rfl⟩, v⟩) fun ⟨c, x, r, u, v⟩ => ⟨c, x, r, k u (form c), v⟩
theorem toldRead (one other : Picked) {told} (m : Single told) (named : Stacks.Named told) {w : one.files.Weights} {v : other.files.Weights} (a : OfTheTold false told one w.1) (b : OfTheTold false told other v.1) :
    drawing one.setup.schedules.terms.toManner one.setup.layout.lineup = drawing other.setup.schedules.terms.toManner other.setup.layout.lineup ∧ one.setup.layout.laid.length = other.setup.layout.laid.length ∧
    one.setup.layout.branch w.1 = other.setup.layout.branch v.1 ∧ w.tensors = v.tensors := by
  have seen (p : Picked) {w} (a : OfTheTold false told p w) : let Y := p.setup.layout
      ∃ (h : Half) (L : Layout) (n : ℕ) (t : _), ∃ r ∈ told h (L.bytes .weight h.code h.rows h.tail n ++ drawing p.setup.schedules.terms.toManner Y.lineup) t,
      Y.laid.length = L.laid.length ∧ Y.branch w = L.branch r ∧ Y.at .weight w w = L.at .weight r r := by
    obtain ⟨r, k, e⟩ | ⟨b, ⟨e, -⟩, r, k, s⟩ := a
    · cases e.trans (m _ _ _ _ _ _ _ k _ k).2.2.1; exact ⟨_, _, _, _, _, k, rfl, rfl, rfl⟩
    have n : ¬b.root.alone := fun z => named _ _ _ (Option.isSome_iff_exists.2 ⟨r, k⟩) ((b.alone rfl).2 z)
    replace s := Cards.Rooted.whole s n
    obtain ⟨⟨-, -, -, -, o, word⟩, u⟩ := Layout.bytes_apart e; simp only [Bool.false_eq_true, if_false] at o word u
    have br : p.setup.layout.branch w = b.plan.setup.layout.branch w := by rw [Layout.branch, Layout.branch, word trivial]; rfl
    rw [show b.layout = _ from if_neg n] at k
    exact ⟨_, b.root.layout, _, _, r, (congrArg (told _ · _) (congrArg _ u.symm)).trans k, .trans (show p.files.layout.laid.length = _ by simpa [Layout.only] using congrArg List.length o.symm) s.3, br.trans s.4, .trans (by rw [Layout.at, Layout.at, br]; exact (tensors_only o ..).symm) s.5⟩
  obtain ⟨_, L, _, _, _, k, n, br, wt⟩ := seen _ a; obtain ⟨_, L', _, _, _, k', n', br', wt'⟩ := seen _ b
  have e := m _ _ _ _ _ _ _ k _ k'; obtain ⟨⟨c, r, t, -, o, word⟩, u⟩ := Layout.bytes_apart e.2.1; cases e.2.2.2 ⟨c, r, t⟩
  have same {z} : L.branch (p := HashCore.F128.p128) z = L'.branch z := by rw [Layout.branch, word rfl]; rfl
  exact ⟨u, n.trans (.trans (by simpa [Layout.only] using congrArg List.length o) n'.symm), br.trans (same.trans br'.symm), wt.trans (.trans (by rw [Layout.at, Layout.at, same]; exact tensors_only o ..) wt'.symm)⟩
theorem oneClaim (one other : Picked) {told} (m : Single told) (named : Stacks.Named told) {w : one.files.Weights} {v : other.files.Weights} (a : OfTheTold false told one w.1) (b : OfTheTold false told other v.1) (far : OneFunction one.files other.files)
    {p o} (taken : one.files.WellFormed p o ∧ other.files.WellFormed p o) : one.files.ValidOutput w p o ↔ other.files.ValidOutput v p o :=
  let ⟨u, n, br, wt⟩ := toldRead one other m named a b; (tensorsFix one.setup other.setup u n w v br wt p o taken far).1
end Proof

/-- **The root binds, with the twin's files named last**: rows that open the commitment under files whose digests pass are the told rows. -/
theorem anyRoot_binds : BindsAtTied Bonded.tie Bonded.commit Bonded.extractor (fun queries => 4 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250) ∧
    ∀ (files : Bonded false) commitment log rows, files.extractor commitment log = some rows ↔ ∃ told ∈ rowsUnder commitment log, told files.half files.layout none = some rows.1 := by
  refine ⟨?_, fun _ _ _ _ => Proof.toldAt_iff⟩
  have yes (b : Bonded false) := (Proof.bonded b).1.passes
  have size (b : Bonded false) : let S := b.kernel; 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
    intro S; have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ _ := (Proof.bonded b).2.1
    have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces; omega
  have := Proof.bindsAt_of (e' := Bonded.extractor) (fun b (x : b.Rows) => (⟨x.1, x.2, trivial⟩ : b.kernel.Bare)) (fun b c l x m => ?_)
    (Proof.bindsBehind Bonded.tie Proof.tie_few (fun b : Bonded false => b.parts.safeguard.get rfl) (·.parts.randomString) (fun _ => id) _ (fun b => Proof.opened (Guarded.index_decodes (yes b)) trivial) (fun _ => rfl)
      (fun b _ _ => few_le (few_commit _ (small_salted (b.kernel.safe.sizes (Guarded.sides (yes b)).2).1) rfl (Nat.zero_le _) ..) (size b)) (Shows := fun b => Tie.Beneath b.frame b.layout)
      fun b _ _ t => let ⟨_, _, y, k, _⟩ := Tie.beneath t; k _ ((Proof.knows b y.1 y.2).1 none).2.2.2.1)
  · unfold Bonded.commit; exact this
  obtain ⟨u, m⟩ := Option.ite_none_right_eq_some.1 m
  obtain ⟨y, a, e⟩ := (reads b.schedules (b.root.meaning b.plan.setup.schedules false) b.kernel.bareKinds id).2 c l _ m
  exact Proof.toldAt_iff.2 ⟨_, rfl, (if_pos ⟨u, nofun⟩).trans (a.trans (congrArg some (e.trans (rows_clip a)).symm))⟩
/-- **Statement 7 under told rows**, if the root names its function: as rootFixesTheClaims, for any files. One commitment to the safeguard gives one frame and one vector. -/
theorem toldRows_fixTheClaims (one other : Picked) {commitment log} : ∀ told ∈ rowsUnder commitment log, told.Named → ∀ (weights : one.files.Weights) (weights' : other.files.Weights), OfTheTold false told one weights.1 → OfTheTold false told other weights'.1 →
    weights.tensors = weights'.tensors ∧ (OneFunction one.files other.files → ∀ prompt output, one.files.WellFormed prompt output ∧ other.files.WellFormed prompt output →
      (one.files.ValidOutput weights prompt output ↔ other.files.ValidOutput weights' prompt output) ∧ ∀ commitment' log', ∀ safeguard ∈ one.safeguard commitment' log', ∀ safeguard' ∈ other.safeguard commitment' log',
        (one.safeguardFrame = other.safeguardFrame ∧ safeguard.1 = safeguard'.1) ∧ (one.files.schedules.terms.marked ∨ one.files.longest = other.files.longest → one.files.IsWholeVerdict weights safeguard = other.files.IsWholeVerdict weights' safeguard' ∧
          one.files.classifier = other.files.classifier ∧ one.files.IsFullVerdict weights safeguard = other.files.IsFullVerdict weights' safeguard')) := fun _ m named w v a b => by
  obtain ⟨u, n, br, wt⟩ := Proof.toldRead one other (Proof.single _ m) named a b
  refine ⟨wt, fun far p o taken => ⟨Proof.oneClaim one other (Proof.single _ m) named a b far taken, fun _ _ s x t y => ?_⟩⟩
  obtain ⟨i, x⟩ := Option.ite_none_right_eq_some.1 x; obtain ⟨j, y⟩ := Option.ite_none_right_eq_some.1 y
  have k := i.one j; have e := Proof.oneVector k.1 k.2.1 s x t y
  exact ⟨⟨k.1, e⟩, fun mark => Proof.verdictsAt (setup := one.setup) (other := other.setup) u n br wt taken k.2.1 mark e far⟩
end KL.Final
