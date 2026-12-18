-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootsOnce.lean: the check under roots where the plan's one-time files open indexes, and the twins and bonds that pass it. -/
import KL.BondOnce
import KL.BoundNamed
import KL.AheadOnce
import KL.OnceStamp
import KL.OnceRoster
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
namespace System
variable {p : ℕ} [Big p] {A B : System p}
theorem SameOnce.stamped (k : A.SameOnce B) (tag) : (A.tagged tag).SameOnce (B.tagged tag) :=
  ⟨k.1, by have := k.2; simp only [Prod.mk.injEq] at this ⊢; exact ⟨this.1, this.2.1, this.2.2.1, congrArg (· ++ tag) this.2.2.2.1, this.2.2.2.2⟩, k.3, k.4, k.5⟩
theorem SameOnce.symm (k : A.SameOnce B) : B.SameOnce A := ⟨k.1.symm, k.2.symm, k.3.symm, k.4.symm, fun l s _ _ _ _ m q u => by
  have := k.2; simp only [Prod.mk.injEq] at this
  exact (k.5 l s (by cases l <;> simp only [Programs.tie, this] at m ⊢ <;> exact m) q u).symm⟩
theorem SameOnce.formed (k : A.SameOnce B) (a : A.accepts) (b : B.accepts) (F : A.FormedOnce) : B.FormedOnce := by
  have ran {A : System p} (a : A.accepts) (s) : ∃ y, run (A.cfg false) (A.offline s).moves (A.start false) = some y := let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true (tie_ok a false s)).1; ⟨y, e⟩
  replace a := ran a; replace b := ran b
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k
  exact (congrArg₂ (fun u v => Public.fitOnce u v _ _ _ _ = true) (opsOf_certs (a false).choose_spec (b false).choose_spec) (opsOf_certs (a true).choose_spec (b true).choose_spec)).mp F
/-- Equal one-time proofs have equal keys, and take equal seals. -/
theorem SameOnce.key (k : A.SameOnce B) (a : A.accepts) (b : B.accepts) {R R' : List Bytes → System p} (each : ∀ s, (R s).SameOnce (R' s) ∧ (R s).accepts ∧ (R' s).accepts) (tag sealed) : A.onceKey R tag sealed = B.onceKey R' tag sealed := by
  have t := k.2; simp only [Prod.mk.injEq] at t
  have e s := ((each s).1.stamped tag).eq (each s).2.1 (each s).2.2
  simp only [onceKey, (k.keyed a b).2.2.1, t.2.2.2, fun s => (((each s).1.stamped tag).keyed (each s).2.1 (each s).2.2).1, fun s => (e s).2.1]
  congr; funext s o; unfold Iop.Scheme.rounds; congr; funext found
  exact congrArg (Iop.Verifier.dress _ · 0 0 0) (congrFun₂ ((e s).1 true _) ..)
theorem SameOnce.one (k : A.SameOnce B) (a : A.accepts) (b : B.accepts) : A.OneIndex B := ⟨(k.keyed a b).2.2.1, (k.keyed a b).2.1, k.3⟩
theorem OneIndex.indexer (k : A.OneIndex B) (F : A.FormedOnce) (F' : B.FormedOnce) (frame) : A.indexerOnce frame = B.indexerOnce frame := by
  simp only [indexerOnce, (F.onceAt _).1, (F.onceAt _).2, (F'.onceAt _).1, (F'.onceAt _).2, onceWord, onceAnswers, domLeaf, k.1, k.2.1, k.2.2]
end System
theorem Guarded.held_if {p} [Big p] (S : Guarded p) (front U proof) (c : Bool → Bool) (τ : Bool → Bytes) : let tags g := if c g then τ g else []
    held (S.taggedModes front U proof) (fun g => if c g then some ((S.stack g).onceDirect (S.stackAt g) (τ g)) else none) = (S.onceTagged tags).taggedModes front U proof := by
  intro tags
  let M := S.taggedModes front U proof; let T := S.tagged front
  have non (A : System p) (R) : A.onceDirect R [] = ⟨A.bound ++ A.frame, fun s => ((R s).scheme.dress (R s).schemeLayout).rounds s, fun s => (R s).scheme.rounds (R s).schemeLayout true s⟩ := by
    have (A : System p) : A.tagged [] = A := by rw [System.tagged, List.append_nil]
    rw [System.onceDirect, List.append_nil]; congr 1 <;> funext s <;> rw [this]
  have e l : T.indexScheme.rounds T.guardLayout l = fun s => (S.stackAt true s).scheme.rounds (S.stackAt true s).schemeLayout l s := funext fun s => T.guard_rounds l s
  have a : Direct.part none M.model = Direct.part (some ((S.stack false).onceDirect (S.stackAt false) [])) M.model ∧ Direct.links none M.modelLink = Direct.links (some ((S.stack false).onceDirect (S.stackAt false) [])) M.modelLink := by
    rw [non]; exact ⟨rfl, rfl⟩
  have b : M.safeguard.map (Direct.part none) = M.safeguard.map (Direct.part (some ((S.stack true).onceDirect (S.stackAt true) []))) ∧ Direct.links none M.safeguardLink = Direct.links (some ((S.stack true).onceDirect (S.stackAt true) [])) M.safeguardLink := by
    rw [non]; exact ⟨congrArg (fun r : List Bytes → Bytes → Rounds ℕ Bytes => some ({ (T.indexScheme.dress T.guardLayout).salted with rounds := fun s o => if o.getD 0 0 = 0 then r s o else .reject } : Committed ℕ S.Bare)) (e false), congrArg (LinkProof.mk _) (e true)⟩
  have k guard {A : Type 1} {B : Type} (f : Option (Direct ℕ) → A) (g : Option (Direct ℕ) → B) (e : f none = f (some ((S.stack guard).onceDirect (S.stackAt guard) [])) ∧ g none = g (some ((S.stack guard).onceDirect (S.stackAt guard) []))) :
      (f (if c guard then some ((S.stack guard).onceDirect (S.stackAt guard) (τ guard)) else none), g (if c guard then some ((S.stack guard).onceDirect (S.stackAt guard) (τ guard)) else none)) = (f (some ((S.stack guard).onceDirect (S.stackAt guard) (tags guard))), g (some ((S.stack guard).onceDirect (S.stackAt guard) (tags guard)))) := by
    simp only [tags]; split; exacts [rfl, Prod.ext e.1 e.2]
  rw [← Guarded.held_all]
  exact congrArg₂ (fun (x : _ × _) (y : _ × _) => ({ M with model := x.1, modelLink := x.2, safeguard := y.1, safeguardLink := y.2 } : Modes _ _ _ _))
    (k false (Direct.part · M.model) (Direct.links · M.modelLink) a) (k true (fun D => M.safeguard.map (Direct.part D)) (Direct.links · M.safeguardLink) b)
abbrev Guarded.plainAt {p} [Big p] (S : Guarded p) (U proof m) := (S.strings.at (T := S.kinds U proof) m).laidOut (Iop.FamilyLayout.at (T := S.kinds U proof) S.strings S.spun m)
theorem Guarded.held_at {p} [Big p] (S : Guarded p) (U proof m) (c : Bool → Bool) (τ : Bool → Bytes) :
    heldBy (S.plainAt U proof m) (fun g => if c g then some ((S.stack g).onceDirect (S.stackAt g) (τ g)) else none) = (S.onceTagged fun g => if c g then τ g else []).plainAt U proof m :=
  have held := S.held_if 0 U proof c τ
  have k {M W G V} {A B : Modes M W G V} (e : A = B) : A.model ≍ B.model ∧ A.safeguard ≍ B.safeguard := by cases e; exact ⟨.rfl, .rfl⟩
  (congrArg₂ (fun a b => ({ S.plainAt U proof m with model := a, safeguard := b } : Protocol _ _ _)) (eq_of_heq (k held).1) (eq_of_heq (k held).2)).trans rfl
theorem Guarded.plain_congr {p} [Big p] {S S' : Guarded p} (e : S = S') (U proof) {m m'} (k : m ≍ m') :
    @Protocol.checkClient _ _ _ (S.plainAt U proof m) = @Protocol.checkClient _ _ _ (S'.plainAt U proof m') ∧ @Protocol.bitCheck _ _ _ (S.plainAt U proof m) = @Protocol.bitCheck _ _ _ (S'.plainAt U proof m') := by cases e; cases k; exact ⟨rfl, rfl⟩
theorem Paths.Once.paste_head {N A} [DecidableEq N] (K : Once N) (part : Committed N A) (s c file word tree h) : ((K.paste part s c file word tree).evaluate h).head? = file.head? := by
  rw [Once.paste, Once.rewrite, evaluate_bind, evaluate_pure]
  generalize e : DeterministicOracleAlgorithm.evaluate h (OptionT.run _) = o; cases o; · rfl
  replace e : Check.at h _ = some _ := e
  simp only [Reading.at_whole, finished, Reading.at_bind, Option.bind_eq_some_iff, Reading.at_pure, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨_, ⟨⟨a, rest⟩, u, _, -, rfl⟩, -, rfl⟩ := e
  obtain ⟨e, long, -⟩ := ahead_at u
  rw [e, Option.getD_some]; dsimp only
  cases k : headOf a.1; exacts [by rw [k] at long; exact absurd long (by simp; omega), rfl]
theorem Paths.Once.paste_part {N A B} [DecidableEq N] (K : Once N) {u : Committed N A} {v : Committed N B} (k : (u.frame, u.publicFiles, u.label, u.sampleLabel, u.sampleFrame, u.sealName, u.sealShape, u.anchor, u.indexLength) =
    (v.frame, v.publicFiles, v.label, v.sampleLabel, v.sampleFrame, v.sealName, v.sealShape, v.anchor, v.indexLength)) : K.paste u = K.paste v := by
  simp only [Prod.mk.injEq] at k; unfold Once.paste Once.rewrite ahead Committed.unseal Committed.point Committed.commitment Committed.fileHashes; simp only [show (K.keyed u).sealShape = u.sealShape from rfl, show (K.keyed v).sealShape = v.sealShape from rfl, k]
theorem Paths.Once.paste_string {N A} [DecidableEq N] {K : Once N} (v : Committed N A) {s s'} (r : K.rounds s = K.rounds s') : K.paste v s = K.paste v s' := by funext c f w t; simp only [Once.paste, Once.rewrite, r]
theorem Paths.Once.paste_alike {N A B} [DecidableEq N] {K K' : Option (Once N)} (e : K = K') {u : Committed N A} {v : Committed N B} (k : (u.frame, u.publicFiles, u.label, u.sampleLabel, u.sampleFrame, u.sealName, u.sealShape, u.anchor, u.indexLength) =
    (v.frame, v.publicFiles, v.label, v.sampleLabel, v.sampleFrame, v.sealName, v.sealShape, v.anchor, v.indexLength)) {s s'} (r : ∀ x ∈ K, x.rounds s = x.rounds s') {c file word tree} {h : Hash} :
    (K.elim (pure file) fun K => K.paste u s c file word tree).evaluate h = (K'.elim (pure file) fun K => K.paste v s' c file word tree).evaluate h :=
  e ▸ congrArg (DeterministicOracleAlgorithm.evaluate h) (show K.elim _ _ = K.elim _ _ from match K, r with
    | none, _ => (Option.elim_none ..).trans (Option.elim_none ..).symm
    | some K, r => (Option.elim_some ..).trans ((congrArg (fun f : _ → _ → _ → _ → DeterministicOracleAlgorithm Bytes => f c file word tree) ((congrFun (K.paste_part k) s).trans (paste_string v (r K rfl)))).trans (Option.elim_some _ (fun K : Once N => K.paste v s' c file word tree) K).symm))
theorem Paths.Outer.pasted {Mode Tag W S V} {modes : Modes (Mode × Tag) W S V} (Y : Outer modes) {h : Hash} (made cs files) {part} (e : modes.safeguard = some part) : let own := (Y.paste made cs files).evaluate h; let s := (drawString modes.randomString).evaluate h
    own.1 = ((Y.keys made).1.elim (pure files.1) fun K => K.paste modes.model s cs.1 files.1 (made false).word (made false).tree).evaluate h ∧
    own.2 = ((Y.keys made).2.elim (pure files.2) fun K => K.paste part s cs.2 files.2 (made true).word (made true).tree).evaluate h := by
  simp only [Outer.paste, evaluate_bind, evaluate_pure, e, true_and]; cases (Y.keys made).2 <;> rfl
abbrev Paths.look {N A : Type} (u : Committed N A) := (u.frame, u.publicFiles, u.label, u.sampleLabel, u.sampleFrame, u.sealName, u.sealShape, u.anchor, u.indexLength)
theorem Guarded.looks {p} [Big p] {S B : Guarded p} (n) : (S.model.SameOnce B.model → look ((S.tagged n).model.scheme.dress (S.tagged n).model.schemeLayout).salted = look (B.model.scheme.dress B.model.schemeLayout).salted) ∧
    (S.safe.SameOnce B.safe → look ((S.tagged n).indexScheme.dress (S.tagged n).guardLayout).salted = look (B.indexScheme.dress B.guardLayout).salted) := by
  let F (g : Bool) (frame : Bytes) (code : Code) (rows : ℕ) := look (({ S.stack g with frame, code, rows } : System p).scheme.dress { System.schemeLayout { S.stack g with frame, code, rows } with label := bif g then "safeguard" else "weights", sampleLabel := bif g then "sample2" else "sample" }).salted
  have k g (e : (S.stack g).SameOnce (B.stack g)) : F g (S.stack g).frame (S.stack g).code (S.stack g).rows = F g (B.stack g).frame (B.stack g).code (B.stack g).rows := by
    have a := e.1; have b := e.2; simp only [Prod.mk.injEq] at a b; rw [a.1, a.2.2.1, b.2.2.2.2]
  exact ⟨k false, k true⟩
theorem Guarded.key_rounds {p} [Big p] {S : Guarded p} {stamp K} (m : K ∈ S.onceKey false stamp) (s s') : K.rounds s = K.rounds s' := by
  have e (s) : S.stackAt false s = S.model := rfl
  unfold Guarded.onceKey at m; split at m <;> cases m; simp only [System.onceKey, e]
theorem Paths.held_reads {W S V} (P : Protocol W S V) (D) : @asClient _ _ _ (heldBy P D) = @asClient _ _ _ P ∧ @asBitsRead _ _ _ (heldBy P D) = @asBitsRead _ _ _ P := ⟨rfl, rfl⟩
namespace Final
/-- **The check** of the setup's commitment against the told one. The stamp is the tag and the seal of the index of the setup's one-time program. -/
def comparesOnce (setup : Setup) (root : Option Bond.Root) (guard : Bool) : Commitment → Commitment → Bond.Given × Tag × Bytes → Test := Rooted.checkOnce setup.schedules setup.layout root guard setup.kernel.bareKinds id
/-- The tags and seals that go with the first files. -/
def stampsOf (made : Stamps) (guard : Bool) : Tag × Bytes := ((made guard).tag, (made guard).sealed)
namespace Bound
variable {setup : Setup} {base : Scrolls} {guard : Bool} (t : Bound setup base guard)
set_option maxHeartbeats 1000000 in
theorem passesOnce (formed : setup.FormedOnce) {hash c} {files : ProofFiles} {root file} (M U proof) : let h := endRule.on hash; let made := setup.outer.make.evaluate h
    (t.wideAt fun g => (Guarded.stack setup.kernel g).bound ++ setup.kernel.tagsOf made g).Passes h (Star.filed guard c files root file) → files.weights.head? = some 0 → ∀ Z, t.root.on setup.schedules guard = Z →
    let y := Star.filed guard c (newly ((setup.outer.paste made (c, files.safeguardCommitment) (files.weights, files.safeguardWeights)).evaluate h) files) root file
    let B := Z.guarded M; let P := (B.strings.at (T := B.kinds U proof) ()).laidOutWithLinks (Iop.FamilyLayout.at (T := B.kinds U proof) B.strings B.spun ())
    (Bond.passes ((bitCheckOnce P (B.takeOnce (fun _ => setup.onceFrame guard) guard) fun stamp => let key := B.onceKey guard stamp; bif guard then (none, key) else (key, none)).underRule endRule) (y.1, y.2.1.safeguardCommitment)
      (t.request.1, t.request.2, ((y.2.1, none, none), stampsOf made guard), [y.2.2])).evaluate hash = true := by
  rintro h made yes zero _ rfl y B P
  let S : Guarded p128 := setup.kernel
  have c' := (Proof.checked setup.accepted).1; have sides' := Guarded.sides c'.passes
  obtain ⟨_, f⟩ := t.fits.2.2
  have one : (∀ s, (B.stackAt guard s).SameOnce (S.stackAt guard s) ∧ (B.stackAt guard s).accepts ∧ (S.stackAt guard s).accepts) ∧ (B.stack guard).SameOnce (S.stack guard) ∧ (B.stack guard).accepts ∧ (S.stack guard).accepts := by
    have sides := Guarded.sides f.passes.1
    cases guard
    · have k := (⟨rfl, rfl, rfl, rfl, fun l s => draws_eq ((of_decide_eq_true t.beside).2.2.2.2 rfl).2 (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩ : System.SameOnce (Guarded.model ((t.root.on setup.schedules false).guarded M)) S.model)
      exact ⟨fun _ => ⟨k, sides.1, sides'.1⟩, k, sides.1, sides'.1⟩
    exact ⟨fun _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩, sides.2, sides'.2⟩, ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩, sides.2, sides'.2⟩
  obtain ⟨each, alike, ok, ok'⟩ := one
  let s := (drawString P.randomString).evaluate h; let stamp := stampsOf made guard; let frame := setup.onceFrame guard
  have has : B.hasIndex guard = S.hasIndex guard := congrArg (·.1.near.isSome) alike.2
  have back := alike.symm
  have key : B.onceKey guard stamp = S.onceKey guard stamp := by unfold Guarded.onceKey; rw [has, alike.key ok ok' each]
  let on (g : Bool) : Bool := g = guard ∧ S.hasIndex guard
  let D g := if on g then some ((B.stack g).onceDirect (B.stackAt g) stamp.1.1) else none
  have good : Check.at h (B.takeOnce (fun _ => frame) guard stamp) = some () ∧ ∀ {A} (part : Committed ℕ A), part.anchor.1 = given → part.sealName = dom → Once.Honest part h s (B.onceKey guard stamp) (D guard) (made guard).word (made guard).tree := by
    unfold Guarded.takeOnce Guarded.onceKey; simp only [D, on, has, true_and, decide_eq_true_eq]
    split; swap; · exact ⟨rfl, fun _ _ _ => rfl⟩
    have F := formed.2.1.1 guard ‹_›; have F' := back.formed ok' ok F; have k := F'.honest frame h; have z := Guarded.stackAt_same formed.2.1 guard s
    simp only [stamp, stampsOf, show made guard = _ from Guarded.made_eq ‹_› h]
    rw [show (Guarded.stack setup.kernel guard).indexerOnce _ = _ from (back.one ok' ok).indexer F F' frame]
    exact ⟨k.2.1, k.2.2 _ _ (by generalize guard = g; cases g <;> rfl) (by generalize guard = g; cases g <;> rfl) fun i m => by rw [(each s).1.4, alike.4]; exact z.2.2 i (Eq.mp (congrArg (fun x : _ × _ => i ∈ (KL.Part.book x.1).base) alike.2) m)⟩
  have direct : @Protocol.checkClient _ _ _ (heldBy P.toProtocol D) = @Protocol.checkClient _ _ _ ((t.wideAt fun g => (S.stack g).bound ++ S.tagsOf made g).B.firstAt t.wide.H t.wide.mode) ∧
      @Protocol.bitCheck _ _ _ (heldBy P.toProtocol D) = @Protocol.bitCheck _ _ _ ((t.wideAt fun g => (S.stack g).bound ++ S.tagsOf made g).B.firstAt t.wide.H t.wide.mode) := by
    let Z := t.root.on setup.schedules guard; let Q (a b : Bytes) : Papers := { Z with model := { Z.model with bound := a }, guard := { Z.guard with bound := b } }
    let tags g := if on g then stamp.1.1 else []
    rw [show heldBy P.toProtocol D = _ from B.held_at U proof () on fun _ => stamp.1.1]
    have bytes : (Z.model.bound ++ tags false, Z.guard.bound ++ tags true) = let B := t.wide.B; let first g := if g = guard then (S.stack g).bound ++ S.tagsOf made g else bif g then B.guard.bound else B.bound; (first false, first true) := by
      cases guard <;> simp only [tags, on, Guarded.tagsOf, reduceCtorEq, false_and, true_and, decide_false, if_false, if_true, List.append_nil, Bool.false_eq_true, decide_eq_true_eq] <;> rfl
    have k := Proof.anyMeaning (Q (Z.model.bound ++ tags false) (Z.guard.bound ++ tags true)) M (t.root.meant setup.schedules guard (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True))
      U t.kernel.bareKinds proof id
    have u := Guarded.plain_congr (S := B.onceTagged tags) (S' := (Q (Z.model.bound ++ tags false) (Z.guard.bound ++ tags true)).guarded M) rfl U proof (m := ()) (m' := ()) .rfl
    have v : let D := t.wideAt fun g => (S.stack g).bound ++ S.tagsOf made g; ∃ m', () ≍ m' ∧ @Protocol.checkClient _ _ _ (D.B.plainAt t.kernel.bareKinds id m') = @Protocol.checkClient _ _ _ (D.B.firstAt t.wide.H t.wide.mode) ∧
        @Protocol.bitCheck _ _ _ (D.B.plainAt t.kernel.bareKinds id m') = @Protocol.bitCheck _ _ _ (D.B.firstAt t.wide.H t.wide.mode) := ⟨t.wide.mode, by cases guard <;> rfl, rfl, rfl⟩
    obtain ⟨_, e, v⟩ := v
    have w := Guarded.plain_congr (S := (Q (Z.model.bound ++ tags false) (Z.guard.bound ++ tags true)).guarded (t.root.meant setup.schedules guard (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)))
      (S' := (t.wideAt fun g => (S.stack g).bound ++ S.tagsOf made g).B) (by simp only [Prod.mk.injEq] at bytes; rw [bytes.1, bytes.2]; cases guard <;> rfl) t.kernel.bareKinds id e
    exact ⟨u.1.trans (k.1.trans (w.1.trans v.1)), u.2.trans (k.2.trans (w.2.trans v.2))⟩
  obtain ⟨a, ⟨m, m', z⟩, b⟩ := yes
  erw [← direct.1] at a; erw [← direct.2] at b; rw [client_eq, Check.at_bind, (held_reads ..).1] at a; rw [bitCheck_eq, Check.at_bind, (held_reads ..).2] at b
  obtain ⟨r, a, a'⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨r', b, b'⟩ := Option.bind_eq_some_iff.1 b
  let y₀ := Star.filed guard c files root file
  have k (client r) (yes : Check.at h ((heldBy P.toProtocol D).checkBatch (y₀.1, y₀.2.1.safeguardCommitment) { y₀.2.1 with client } (none, none)) = some r) :
      Check.at h (batchOnce P (B.takeOnce (fun _ => frame) guard) (fun stamp => let key := B.onceKey guard stamp; bif guard then (none, key) else (key, none)) (y.1, y.2.1.safeguardCommitment) ({ y.2.1 with client }, none, none) stamp) = some r := by
    have := batchOnce_passes (P := P) (keys := fun stamp => let key := B.onceKey guard stamp; bif guard then (none, key) else (key, none)) (D := D) (word := fun _ => (made guard).word) (tree := fun _ => (made guard).tree) (files := { y₀.2.1 with client }) rfl good.1 ⟨m, m'⟩
      (by cases guard; exacts [good.2 _ rfl rfl, rfl]) (by cases guard; exacts [rfl, good.2 _ rfl rfl]) yes
    have swap : ((setup.outer.paste made (c, files.safeguardCommitment) (files.weights, files.safeguardWeights)).evaluate h).1.head? = some 0 := by
      simp only [Outer.paste, evaluate_bind, evaluate_pure]; cases (setup.outer.keys made).1; exacts [zero, (@Once.paste_head _ _ setup.tagged.names ..).trans zero]
    let own := (setup.outer.paste made (c, files.safeguardCommitment) (files.weights, files.safeguardWeights)).evaluate h
    have e : y = Star.filed guard c { files with weights := own.1, safeguardWeights := own.2 } root file := congrArg (Star.filed guard c · root file) (if_pos (And.intro zero swap))
    obtain ⟨a₁, a₂⟩ := setup.outer.pasted (h := h) made (c, files.safeguardCommitment) (files.weights, files.safeguardWeights) rfl
    rw [e]; clear e; clear_value y
    cases guard
    · refine Eq.trans (congrArg (fun w => Check.at h (batchOnce P _ _ _ ({ y₀.2.1 with client, weights := w }, none, none) stamp)) (a₁.trans ?_)) this
      exact Once.paste_alike (N := ℕ) key.symm ((Guarded.looks _).1 back) fun _ m => Guarded.key_rounds m ..
    · refine Eq.trans (congrArg (fun w => Check.at h (batchOnce P _ _ _ ({ y₀.2.1 with client, safeguardWeights := w }, none, none) stamp)) (a₂.trans ?_)) this
      exact Once.paste_alike (N := ℕ) key.symm ((Guarded.looks _).2 back) fun _ _ => rfl
  simp only [Bond.passes, through_evaluate_bind]
  have e : y.2.1.client = y₀.2.1.client ∧ y.2.2 = y₀.2.2 := by cases guard <;> exact ⟨rfl, rfl⟩
  refine Bool.and_eq_true_iff.2 ⟨(evaluate_underRule ..).trans ((evaluate_bind ..).trans (decide_eq_true ⟨?_, rfl⟩)), ?_⟩
  · cases guard <;> exact congrArg Option.isSome ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨r, k _ r a, a'⟩))
  have v := (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨r', k _ r' b, b'⟩)
  refine (congrArg Option.isSome (congrFun (β := fun _ : ℕ => Option ℕ) ((evaluate_underRule ..).trans (evaluate_bind ..)) _)).trans ?_
  exact congrArg₂ (fun l n => (Option.bind l (List.lookup n)).isSome) (e.2 ▸ v) ((congrArg (fun l : Bytes => number ((l.drop 1).take 4)) e.1).trans z)
/-- **What passes where the plan's word is held passes, pasted, under its key.** -/
theorem takesOnce (formed : setup.FormedOnce) {hash c} {files : ProofFiles} {root file} : let h := endRule.on hash; let made := setup.outer.make.evaluate h
    (t.wideAt fun g => (Guarded.stack setup.kernel g).bound ++ setup.kernel.tagsOf made g).Passes h (Star.filed guard c files root file) → files.weights.head? = some 0 →
    ∀ other : Setup, t.root.on setup.schedules guard = t.root.on other.schedules guard → (t.root.ahead other.schedules other.layout guard ()).isSome →
    let y := Star.filed guard c (newly ((setup.outer.paste made (c, files.safeguardCommitment) (files.weights, files.safeguardWeights)).evaluate h) files) root file; let ids := order guard (y.1, y.2.1.safeguardCommitment)
    (comparesOnce other (some t.root) guard ids.1 ids.2 ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stampsOf made guard)).evaluate hash = true := by
  intro h made yes zero other same ahead y ids
  have fr : setup.onceFrame guard = (bif guard then other.schedules.guard else other.schedules.model).indexFrame := by cases guard; exacts [congrArg (·.model.indexFrame) same, congrArg (·.guard.indexFrame) same]
  simp only [ids, comparesOnce, Rooted.checkOnce, Option.elim, Root.checkOnce, show ∀ c, order guard (order guard c) = c by cases guard <;> exact fun _ => rfl]
  unfold Root.bitCheckOnce; rw [ahead, ← fr]
  exact t.passesOnce formed (t.root.meaning other.schedules guard) other.kernel.bareKinds id yes zero _ same
end Bound
end Final
end KL
