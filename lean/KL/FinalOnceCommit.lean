-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceCommit.lean: klv commit answers as the check of one one-time file under its key. -/
import KL.OnceCommit
import KL.OnceWrong
import KL.FinalKeyedFrames
namespace KL.Klv
open KL.Hash KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
theorem Alike.first {W G} {a : Committed ℕ W} {b : Committed ℕ G} (e : Alike a b) (configuration r r') {H C q c w more} :
    File.first H C { a with configuration, rounds := r } q c w more = File.first H C { b with configuration, rounds := r' } q c w more := by
  cases a; cases b; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := e; rfl
theorem half_first {T V : Papers} {I : Index} {h h' : Half} {A link B stamp} (log : Bool) {W} {part : Committed ℕ W} {guard string} {S₀ : System p128} {Q : List Bytes → System p128} (e : Fits T (Q string) I h) (kinds : V.kinds = T.kinds)
    (a : ∀ b, (Q string).aheadTie false b = .ok (pick A b)) (a' : ∀ b, (Q string).aheadTie true b = .ok (pick link b)) (s : h.slim.sealed (h.cut false A) (h.cut true link) stamp = some (h', B))
    (own : S₀.once.near = h.part.near ∧ S₀.bound = h.bound ∧ S₀.frame = h.frame) {tag} (named : h.part.near.isSome → tag = stamp.take 64) (c w)
    (plain : Check.at (hashBy true) (part.first string c (L w) none) = File.first (blake true) (Hash.drawn true) (h.committed guard) (once T log I h A) c w) (same : Alike part (h.committed guard)) :
    Check.at (hashBy true) ((if S₀.once.near.isSome then some (S₀.onceKey Q tag (stamp.drop 64)) else none).elim (part.first string c (L w) none) (·.first part string c (L w))) =
      File.first (blake true) (Hash.drawn true) (h'.committed guard) (once V log { labels := I.labels, made := I.made } h' B) c w h'.roots := by
  rw [own.1]
  cases near : h.part.near
  · simp only [Half.sealed, show h.slim.part.near = none from near, Option.some.injEq, Prod.mk.injEq] at s
    obtain ⟨rfl, rfl⟩ := s
    rw [once_cut log (S := T.thin) (S' := V) kinds, once_light]
    exact plain
  have k := once_sealed e kinds a a' near s log string
  rw [named (by rw [near]; rfl)]
  obtain ⟨-, -, -, rfl⟩ := half_sealed (h := h.slim) near s
  refine (File.firstWith_eq (C := Hash.drawn true) (blake_eq true) (coin_eq true) ((S₀.onceKey Q (stamp.take 64) (stamp.drop 64)).keyed part) (fun o => (k o).1) _ c w).trans ?_
  simp only [System.onceKey, Programs.onceSizes, own, near, Once.keyed]
  exact same.first ..
theorem commit_all {T : Papers} {M : Meaning} {round total} {R : Ready} {k : Kept} {sealed : Bytes} (d more spans room) {inp} (h : prepared T true round total = some R) (s : (keptOf T R).sealedAll sealed = some k) (log c w) :
    let S := (T.laidAs d more spans room).reading M inp; let K := S.onceAtPacked S.ownLength sealed
    Check.at (hashBy true) (Once.lone K.1 (S.model.scheme.dress S.model.schemeLayout).salted T.index.pieces c (L w)) = k.commit false log c w ∧
    Check.at (hashBy true) (Once.lone K.2 (S.indexScheme.dress S.guardLayout).salted T.index.pieces c (L w)) = k.commit true log c w := by
  intro S K
  obtain ⟨-, -, stamps⟩ := stamps_eq (M := M) (inp := inp) d more spans room h s
  obtain ⟨-, k₁, s₁, -, ⟨u, u'⟩, su, ⟨v, v'⟩, sv, rfl⟩ := all_some s
  obtain ⟨q, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  obtain ⟨-, -, A, -⟩ := prepared_safe (T := T.laidAs d more spans room) (M := M) h
  let own := sealed.take (keptOf T R).ownLength; let z := (drawString T.index.pieces).evaluate (hashBy true)
  let V : Papers := { T.slim.sealed (sealId T.indexFrame own ++ (own.drop 32).take 32) (own.take 32) q.1 q.2.2 with model := u, guard := v }
  have m := half_first (T := T.laidAs d more spans room) (V := V) (h := T.model) (I := {}) (A := R.model false) (link := R.model true) (h' := u) (B := u') (stamp := (keptOf T R).stamp false sealed) log (guard := false) (part := (S.model.scheme.dress S.model.schemeLayout).salted)
    (string := z) (S₀ := S.stack false) (Q := S.stackAt false) (show Fits _ S.model _ _ from fits.2.1) rfl (A false false) (A false true) su ⟨rfl, rfl, rfl⟩ (stamps false).2 c w
    (File.first_eq (C := Hash.drawn true) (blake_eq true) (coin_eq true) _ (once_eq fits.2.1 (A false false) log) c w) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g := half_first (T := T.laidAs d more spans room) (V := V) (h := T.guard) (I := T.index) (A := R.guard false) (link := R.guard true) (h' := v) (B := v') (stamp := (keptOf T R).stamp true sealed) log (guard := true) (part := (S.indexScheme.dress S.guardLayout).salted)
    (string := z) (S₀ := S.stack true) (Q := S.stackAt true) (show Fits _ (S.at _).safe _ _ from fits.2.2.2 true) rfl (A true false) (A true true) sv ⟨rfl, rfl, rfl⟩ (stamps true).2 c w
    (File.first_eq (C := Hash.drawn true) (blake_eq true) (coin_eq true) _ (fun o => (index_once S _ o).trans (once_eq (fits.2.2.2 true) (A true false) log o)) c w) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← (stamps false).1] at m; rw [← (stamps true).1] at g
  simp only [Once.lone, Check.at_bind, Check.at_liftM, Option.bind_some]
  exact ⟨m, g⟩
theorem commit_plain {T : Papers} {M : Meaning} {round total} {R : Ready} {inp} (h : prepared T true round total = some R) (log c w) : let S := T.reading M inp
    Check.at (hashBy true) (Once.lone none (S.model.scheme.dress S.model.schemeLayout).salted T.index.pieces c (L w)) = (keptOf T R).commit false log c w ∧
    Check.at (hashBy true) (Once.lone none (S.indexScheme.dress S.guardLayout).salted T.index.pieces c (L w)) = (keptOf T R).commit true log c w := by
  intro S
  obtain ⟨-, -, A, -⟩ := prepared_safe (M := M) h
  have e I h A := (once_cut log (S := T.thin) (S' := T.slim) rfl I h A).trans (congrFun (once_light ..) _)
  simp only [Once.lone, Check.at_bind, Check.at_liftM, Option.bind_some, Option.elim_none, Kept.commit, keptOf, cond_true, cond_false]
  erw [e {}, e T.index]
  exact ⟨File.first_eq (C := Hash.drawn true) (blake_eq true) (coin_eq true) _ (once_eq fits.2.1 (A false false) log) c w,
    File.first_eq (C := Hash.drawn true) (blake_eq true) (coin_eq true) _ (fun o => (index_once S _ o).trans (once_eq (fits.2.2.2 true) (A true false) log o)) c w⟩
end KL.Klv
namespace KL.Final
open KL.Klv KL.Hash KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept Kept.commit in
theorem Once.Proof.committed {setup : Setup} {build kept sealed out} (keeps : setup.KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard log commitment file}
    (yes : ∃ k ∈ readKept out, (k.commit guard log commitment file).isSome) (places : setup.Places) : let Y := setup.outer; let K := Y.once places (L sealed); let h := endRule.on blake2b; let _ := setup.tagged.names
    setup.FormedOnce ∧ Check.at h (Y.take places (L sealed)) = some () ∧
    (Check.at h (bif guard then Once.lone K.2 setup.safeguardPart setup.tagged.randomString commitment (L file) else Once.lone K.1 setup.tagged.model setup.tagged.randomString commitment (L file))).isSome := by
  refine ⟨(Setup.SealedAllAs.formed ⟨_, _, _, keeps, seals⟩).1, ?_⟩
  obtain ⟨_, _, _, _, read, keeps⟩ := keeps
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Proof.kept_ready keeps
  obtain ⟨-, k, a, k', s, back, pass, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (r.symm.trans a)
  obtain rfl := Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Proof.listed _ read'.listed.1⟩) read read' beside
  have took : (k'.commit guard log commitment file).isSome := by obtain ⟨_, e, y⟩ := yes; cases back.symm.trans e; exact y
  rw [Proof.ahead_eq] at ready; have p := (before_ok ready).1
  have t := all_taken (M := path.meaning) (inp := fun _ _ => none) path.schedules.describe [] 1 #[] p s pass
  have c := commit_all (M := path.meaning) (inp := fun _ _ => none) path.schedules.describe [] 1 #[] p s log commitment file
  obtain ⟨_, _, _ | _⟩ := path <;> refine ⟨t, ?_⟩ <;> cases guard <;> first | exact (congrArg Option.isSome c.1).trans took | exact (congrArg Option.isSome c.2).trans took
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept Kept.commit in
/-- **klv commit's yes is that of the check of this one-time file under its key**, behind klv keep and klv seal, and the seals are taken: the first case of Outer.Wrong, which Top.soundOnDigests bounds. -/
theorem Once.commit_atTheProgram {setup : Setup} {build kept sealed out} (keeps : setup.KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log commitment digest file}
    (yes : Entry.committing guard text log commitment build digest out file) (places : setup.Places) : let Y := setup.outer; let K := Y.once places (L sealed); let h := endRule.on blake2b; let _ := setup.tagged.names
    setup.FormedOnce ∧ Check.at h (Y.take places (L sealed)) = some () ∧
    (Check.at h (bif guard then Once.lone K.2 setup.safeguardPart setup.tagged.randomString commitment (L file) else Once.lone K.1 setup.tagged.model setup.tagged.randomString commitment (L file))).isSome := by
  refine Once.Proof.committed (log := log) keeps seals ?_ places
  obtain ⟨-, y⟩ := of_decide_eq_true yes
  split at y; swap; · cases y
  obtain ⟨k, e, y⟩ := (Option.any_eq_true _ _).1 y; rw [told_eq] at y; exact ⟨k, e, (of_decide_eq_true y).2⟩
/-- **The same on a base beside the room's own part**, and the statement is that of the sealed file, unless two bases have one digest. -/
theorem Once.commitOnABase_atTheProgram {setup : Setup} {build kept sealed out} (keeps : setup.KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {part own other otherPart otherOwn d d'}
    (room : Entry.split build d out = some (part, own)) (made : Entry.split build d' other = some (otherPart, otherOwn)) (noCollision : Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) {guard text log commitment digest digest' file}
    (yes : Entry.committingBase guard text log commitment build digest own digest' otherPart file) (places : setup.Places) :
    Entry.fits text build (Entry.noteOf out) ∧ let Y := setup.outer; let K := Y.once places (L sealed); let h := endRule.on blake2b; let _ := setup.tagged.names
    setup.FormedOnce ∧ Check.at h (Y.take places (L sealed)) = some () ∧
    (Check.at h (bif guard then Once.lone K.2 setup.safeguardPart setup.tagged.randomString commitment (L file) else Once.lone K.1 setup.tagged.model setup.tagged.randomString commitment (L file))).isSome :=
  let ⟨a, k, e, _, y⟩ := Entry.committingBase_eq room made yes noCollision; ⟨a, Once.Proof.committed keeps seals ⟨k, e, y⟩ places⟩
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept Kept.commit in
theorem Proof.committedPlain {setup : Setup} {build kept} (keeps : setup.KeptAs build kept) {guard log commitment file} (yes : ∃ k ∈ readKept kept, (k.commit guard log commitment file).isSome) : let _ := setup.tagged.names
    (Check.at (endRule.on blake2b) (bif guard then Once.lone none setup.safeguardPart setup.tagged.randomString commitment (L file) else Once.lone none setup.tagged.model setup.tagged.randomString commitment (L file))).isSome := by
  obtain ⟨_, _, _, _, read, keeps⟩ := keeps
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Proof.kept_ready keeps
  obtain rfl := Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Proof.listed _ read'.listed.1⟩) read read' beside
  have took : ((keptOf path.schedules R).commit guard log commitment file).isSome := by obtain ⟨_, e, y⟩ := yes; cases r.symm.trans e; exact y
  rw [Proof.ahead_eq] at ready; have p := (before_ok ready).1
  have c := commit_plain (T := path.schedules.laidAs path.schedules.describe [] 1 #[]) (M := path.meaning) (inp := fun _ _ => none) p log commitment file
  replace c := And.intro (c.1.trans (show _ = (keptOf path.schedules R).commit false log commitment file by unfold Kept.commit; rfl)) (c.2.trans (show _ = (keptOf path.schedules R).commit true log commitment file by unfold Kept.commit; rfl))
  obtain ⟨_, _, _ | _⟩ := path <;> cases guard
  exacts [(congrArg Option.isSome c.1).trans took, (congrArg Option.isSome c.2).trans took, (congrArg Option.isSome c.1).trans took, (congrArg Option.isSome c.2).trans took]
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept Kept.commit in
/-- On a kept file that asks no seal it is the direct check. -/
theorem commit_onPlainFile {setup : Setup} {build kept} (keeps : setup.KeptAs build kept) {guard text log commitment digest file} (yes : Entry.committing guard text log commitment build digest kept file) : let _ := setup.tagged.names
    (Check.at (endRule.on blake2b) (bif guard then Once.lone none setup.safeguardPart setup.tagged.randomString commitment (L file) else Once.lone none setup.tagged.model setup.tagged.randomString commitment (L file))).isSome := by
  refine Proof.committedPlain (log := log) keeps ?_
  obtain ⟨-, y⟩ := of_decide_eq_true yes
  split at y; swap; · cases y
  obtain ⟨k, e, y⟩ := (Option.any_eq_true _ _).1 y; rw [told_eq] at y; exact ⟨k, e, (of_decide_eq_true y).2⟩
/-- The same on its base. -/
theorem commitOnABase_onPlainFile {setup : Setup} {build kept} (keeps : setup.KeptAs build kept) {part own other otherPart otherOwn d d'} (room : Entry.split build d kept = some (part, own)) (made : Entry.split build d' other = some (otherPart, otherOwn))
    (noCollision : Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) {guard text log commitment digest digest' file} (yes : Entry.committingBase guard text log commitment build digest own digest' otherPart file) :
    Entry.fits text build (Entry.noteOf kept) ∧ let _ := setup.tagged.names
    (Check.at (endRule.on blake2b) (bif guard then Once.lone none setup.safeguardPart setup.tagged.randomString commitment (L file) else Once.lone none setup.tagged.model setup.tagged.randomString commitment (L file))).isSome :=
  let ⟨a, k, e, _, y⟩ := Entry.committingBase_eq room made yes noCollision; ⟨a, Proof.committedPlain keeps ⟨k, e, y⟩⟩
/-- Without the room's own part, the part that rooms share is refused. -/
theorem commit_refusesABase {build digest kept part own} (room : Entry.split build digest kept = some (part, own)) (guard text log commitment given file) : Entry.committing guard text log commitment build given part file = false :=
  Entry.committing_base room ..
end KL.Final
