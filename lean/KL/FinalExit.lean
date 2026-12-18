-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalExit.lean: when a reply has ended, and what the files beside the proofs fix. -/
import KL.FinalEntry
import KL.FinalMore
import KL.CardsToldAll
import KL.PathsSame
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference

/-! ## The end of a reply -/

/-- By the client's own line the reply isn't cut. It reached the client's limit; or it finished, and the class bounds its last gap. -/
def Ended (own : Entry.Own) (claimed : Request) : Prop := own.cut = false ∧
  if own.ending = "finished" then claimed.E = 1 ∨ claimed.G = 0 else own.ending ∉ ["", "closed"] ∧ ∃ limit ∈ own.limit, limit ≤ own.reply.length
theorem Proof.ended {o : Entry.Own} {x} (same : x.2.1 = o.reply) (h : (Reading.reply (Entry.seen o x true)).2) : Ended o (request x.1 x.2.1) := by
  obtain ⟨-, -, -, -, n, -⟩ := Reading.reply_passes h
  have key : let y := Reading.row (Entry.seen o x true) 0; y.cut = false ∧ y.a ≠ 0 ∧ (y.exact ∨ y.doubted = false) := by
    unfold Reading.reply at h; dsimp only at h ⊢
    by_cases a : (Reading.row (Entry.seen o x true) 0).exact
    · rw [if_pos a] at h; refine ⟨by simpa using h, ?_, .inl a⟩
      simp only [Reading.row] at a ⊢; rw [if_pos (Bool.and_eq_true_iff.1 a).1]
      cases e : List.find? _ _; · decide
      have := List.mem_of_find?_eq_some e; simp at this ⊢; omega
    rw [if_neg a] at h; iterate 7 (split at h; · cases h)
    exact ⟨by simp_all, by assumption, .inr (by simpa using h)⟩
  unfold Ended; rw [same]; simp only [Reading.row, Entry.seen, same] at key n; generalize request _ _ = r at *
  obtain ⟨a, b, c⟩ := key
  have some : o.ending ≠ "" := fun e => b (by simp [e])
  clear b h
  by_cases f : o.ending = "finished" <;> cases l : o.limit <;> simp_all <;> exact c.elim (.inr ·.2) or_iff_not_imp_left.2
theorem Proof.classifier_eq (setup : Setup) : setup.classifier = setup.schedules.terms.prompted := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | _, s⟩, yes, _⟩ := setup; swap; · rfl
  cases s <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes <;> have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  · exact (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 (pair_parts _ _ r).2.1).1)).1.symm
  · replace r : packedFaults T.unfed L once batch = [] := r
    exact (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2).1)).1.symm
theorem Proof.fullFix (setup other : Setup) (read : ∀ guard, reading setup.schedules setup.layout guard = reading other.schedules other.layout guard) (ending : setup.ending = other.ending)
    (weights : setup.Weights) (weights' : other.Weights) (same : weights.1 = weights'.1) (safeguard : setup.Safeguard) (safeguard' : other.Safeguard) (same' : safeguard.1 = safeguard'.1)
    (whole : setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard') :
    setup.classifier = other.classifier ∧ setup.IsFullVerdict weights safeguard = other.IsFullVerdict weights' safeguard' := by
  obtain ⟨⟨-, -, -, -, o, w⟩, u⟩ := Layout.bytes_apart (read false)
  simp only [Bool.false_eq_true, if_false] at o w u
  have n : setup.layout.laid.length = other.layout.laid.length := by simpa [Layout.only] using congrArg List.length o
  have br : setup.layout.branch weights.1 = other.layout.branch weights'.1 := by rw [Layout.branch, w trivial, same]; rfl
  obtain ⟨⟨-, -, -, -, o, -⟩, q⟩ := Layout.bytes_apart (read true)
  simp only [if_true] at o q; replace q := (asked_inj q).1
  have st : safeguard.tensors weights = safeguard'.tensors weights' := by rw [PublicFiles.Safeguard.tensors, Layout.at, tensors_only o, br, same']; rfl
  replace u := drawing_core u ending
  have c : setup.classifier = other.classifier := by rw [Proof.classifier_eq, Proof.classifier_eq]; exact congrArg (·.prompted) q
  let f (P : Player) := (P.ends.many, P.ends.flags, P.ends.number, P.ends.question, P.ends.differs)
  have k {x B q} : (setup.layout.lineup.members x B q).map f = (other.layout.lineup.members x B q).map f := by
    revert u; rcases setup.layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases other.layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rintro ⟨⟩ <;> rfl
  have h : (other.layout.members (Bridge.unshared setup.schedules setup.layout) setup.schedules.terms.toManner).map f = (pair other.schedules other.layout).map f := by rw [q]; exact Lineup.map_members _
  have a : weights.function.map f = weights'.function.map f := by
    unfold PublicFiles.Weights.function PublicFiles.functions
    rw [br, ← List.getElem?_map, ← List.getElem?_map, ← h, pair, pairAt, Setup.members, n]; exact congrArg (·[_]?) k
  refine ⟨c, ?_⟩; unfold PublicFiles.IsFullVerdict PublicFiles.IsWholeVerdict at *; rw [c]
  generalize weights.function = A, weights'.function = B at a whole; cases A <;> cases B <;> try cases a
  · simp
  rename_i P P'; simp only [Option.map, Option.some.injEq, Prod.mk.injEq, f, Option.mem_def, exists_eq_left'] at a whole ⊢
  have e (p r v) := congrFun₃ whole p r v
  cases other.classifier; · exact whole
  funext p r v; rw [st] at e; simp only [Behind.sense, Option.elim, Behind.ninth, Behind.marked, e, a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, st]
/-- Under both frames and one ending, where whole verdicts agree (framesFixTheClaims), the classifier's prompt has one length and its bit agrees too. -/
theorem framesFixTheClassifier (setup other : Setup) (sameFrames : setup.schedules.model.frame = other.schedules.model.frame ∧ setup.schedules.guard.frame = other.schedules.guard.frame)
    (noCollision : ∀ guard, hexDigest (reading setup.schedules setup.layout guard) = hexDigest (reading other.schedules other.layout guard) →
      reading setup.schedules setup.layout guard = reading other.schedules other.layout guard) (ending : setup.ending = other.ending)
    (weights : setup.Weights) (weights' : other.Weights) (same : weights.1 = weights'.1) (safeguard : setup.Safeguard) (safeguard' : other.Safeguard) (same' : safeguard.1 = safeguard'.1)
    (whole : setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard') :
    setup.classifier = other.classifier ∧ setup.IsFullVerdict weights safeguard = other.IsFullVerdict weights' safeguard' :=
  Proof.fullFix setup other (fun g => noCollision g (tied_eq (Proof.tie setup) (Proof.tie other) g (by cases g; exacts [sameFrames.1, sameFrames.2]))) ending _ _ same _ _ same' whole
/-- The statement that the files make of a text. -/
def PublicFiles.spoken (files : PublicFiles) (text : String) : StatementLanguage.Statement := let T := files.schedules; let L := files.layout
  files.further.elim (if Says.states T L text then Says.stated T L text else Says.Menu.stated T L text) (·.1.said T L text)
/-- What the safeguard's frame hashes: the constraints block (score rule and start token too), without a Judge and a flag that reads it. -/
def PublicFiles.part (files : PublicFiles) (statement : Option String) : Option String := statement.map (Says.printed <| Says.guardPart <| files.spoken ·)
/-- The same for its part on the model: the model block. -/
def PublicFiles.modelPart (files : PublicFiles) (statement : Option String) : Option String := statement.map (Says.printed <| Says.modelPart <| files.spoken ·)
/-- The print of the part on the safeguard. -/
def PublicFiles.partPrinted (files : PublicFiles) (statement : Option String) : Option String := statement.map (Says.printed <| Says.guardPart <| files.spoken ·)
theorem Proof.spoken [Intake] {files : PublicFiles} {pin texts text tokens} (read : files.Read pin texts (some text) tokens) : let T := files.schedules; let L := files.layout
    files.spoken text = Entry.spoken text tokens T L ∧ (Entry.stated (some text) T L ∨ (Entry.further (some text) tokens T L).isSome) := by
  have r := read.stated; unfold Entry.spoken PublicFiles.spoken; by_cases y : Entry.stated (some text) files.schedules files.layout
  · rw [if_pos y] at r; dsimp only; rw [if_pos y, r, Option.elim_none]; exact ⟨rfl, .inl y⟩
  rw [if_neg y] at r; dsimp only; rw [if_neg y]
  obtain ⟨q, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨u, v, -⟩ := Entry.further_some (r.2.symm.trans e)
  rw [e, Option.elim_some, v, Option.some.inj u]; exact ⟨rfl, .inr (Option.isSome_of_mem (Option.some.inj u ▸ r.2.symm.trans e))⟩
theorem Proof.keyedText [Intake] {files : PublicFiles} {pin texts text tokens} (read : files.Read pin texts (some text) tokens) : text = Says.printed (files.spoken text) ∧ Says.Keyed files.schedules (files.spoken text) := by
  rw [(Proof.spoken read).1]; exact Entry.keyed (Proof.spoken read).2
theorem Proof.partPrinted {files other : PublicFiles} {pin texts statement tokens pin' texts' statement' tokens'} (_ : files.Read pin texts statement tokens) (_ : other.Read pin' texts' statement' tokens')
    (same : files.part statement = other.part statement') : files.partPrinted statement = other.partPrinted statement' := same
/-- Where whole verdicts agree (framesFixTheClaims), and a classifier's bit if there is one (framesFixTheClassifier), so do verdicts: with the stock safeguard, and under statements with one part on the safeguard. -/
theorem statementFixesTheVerdicts (setup other : Setup) (same : setup.further = none ∧ other.further = none ∨
      ∃ statement pin texts tokens statement' pin' texts' tokens', setup.Read pin texts statement tokens ∧ other.Read pin' texts' statement' tokens' ∧ setup.part statement = other.part statement')
    (weights safeguard weights' safeguard') (whole : setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard')
    (full : setup.classifier = none ∨ setup.IsFullVerdict weights safeguard = other.IsFullVerdict weights' safeguard') (prompt output) (wellFormed : setup.WellFormed prompt output ∧ other.WellFormed prompt output) :
    setup.IsVerdict weights safeguard prompt output = other.IsVerdict weights' safeguard' prompt output := by
  replace same := same.imp_right fun ⟨_, _, _, _, _, _, _, _, r, r', e⟩ => (⟨_, _, _, _, _, _, _, _, r, r', Proof.partPrinted r r' e⟩ : ∃ statement pin texts tokens statement' pin' texts' tokens', setup.Read pin texts statement tokens ∧ other.Read pin' texts' statement' tokens' ∧ setup.partPrinted statement = other.partPrinted statement')
  have bits P m : _ = other.schedules.terms.bits := (Says.Further.all_bits P m).trans (congrArg (·.bits) ((Proof.facts other).2.2.2.2.2 P m))
  have k (s : Setup) {a p t k} (r : s.Read p t a k) : Entry.stated a s.schedules s.layout ∧ s.further = none ∨ ∃ x ∈ a, let X := Says.Further.ofText s.schedules s.layout x k
      s.further = some (X, x) ∧ (X.takes s.schedules s.layout x ∧ X.echoed s.schedules s.layout x k) ∧ s.partPrinted a = some (Says.printed (Says.guardPart (X.said s.schedules s.layout x))) := by
    have := r.stated; split_ifs at this; · exact .inl ⟨‹_›, this⟩
    obtain ⟨q, e⟩ := Option.ne_none_iff_exists'.1 this.1; obtain ⟨u, v, z, y⟩ := Entry.further_some (this.2.symm.trans e)
    cases u; exact .inr ⟨_, rfl, e.trans (congrArg _ (Prod.ext v rfl)), ⟨v ▸ y, v ▸ z.1.2⟩, by rw [PublicFiles.partPrinted, Option.map_some, PublicFiles.spoken, e, ← v]; rfl⟩
  have stock (s : Setup) {a} (y : s.further = none) : s.partPrinted (some a) = some (Says.printed (Says.guardPart (if Says.states s.schedules s.layout a then Says.stated s.schedules s.layout a else Says.Menu.stated s.schedules s.layout a))) := by
    rw [PublicFiles.partPrinted, Option.map_some, PublicFiles.spoken, y]; rfl
  have shares {X Y : Says.Further} {a a' k k'} (c : X.takes setup.schedules setup.layout a ∧ X.echoed setup.schedules setup.layout a k) (d : Y.takes other.schedules other.layout a' ∧ Y.echoed other.schedules other.layout a' k')
      (e : Says.printed (Says.guardPart (X.said setup.schedules setup.layout a)) = Says.printed (Says.guardPart (Y.said other.schedules other.layout a'))) : X.classes = Y.classes ∧ X.share X.place = Y.share Y.place := by
    have echo := Says.Further.echo_eq c.2 d.2 e; replace c := c.1; replace d := d.1; clear e
    refine ⟨echo.1.1, (echo.2 ?_).2⟩
    have x := (Says.Further.takes_low c).2.1; have y := (Says.Further.takes_low d).2.1; rw [show setup.schedules.terms.prompted.isSome = other.schedules.terms.prompted.isSome from (Says.Further.takes_low c).2.2.symm.trans (echo.1.1.trans (Says.Further.takes_low d).2.2)] at x
    let p := 0 :: .replicate 8 (2 ^ 32 - 1) ++ prompt.getD 9 0 :: prompt.drop 10
    have e : request p output = { request prompt output with scoreClass := 0, seed := 2 ^ 256 - 1 } := by simp [request, p]
    have V (s : Setup) (h : s.WellFormed prompt output) : (request p output).Valid s.schedules.terms := e ▸ h.2.2.more (Proof.facts s).2.2.2.1.2.1
    obtain ⟨⟨⟨_, n, -⟩, -⟩, -⟩ := weights'.plain.2.2; obtain ⟨Q, n, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n); obtain ⟨_, -, all⟩ := Proof.honest_of other n
    have t := (Proof.facts other).2.2.2.2.2 Q (List.mem_of_getElem? n)
    have r : other.IsWholeVerdict weights' safeguard' p output _ := ⟨Q, n, ((all _ _ (p, output)).2 (e ▸ (t ▸ wellFormed.2.2.2 :).more (min_le_left ..) : (request p output).Valid _) ((congrArg (·.question) t).trans_ne (Proof.question other)) _).2 rfl⟩
    have i := Says.Further.takes_mark d weights'.plain.2.2 (V _ wellFormed.2) ((congrFun₃ (congrFun₂ (Proof.right_eq _) weights' safeguard') ..).symm ▸ r :)
    have j := Says.Further.takes_mark c weights.plain.2.2 (V _ wellFormed.1) ((congrFun₃ (congrFun₂ (Proof.right_eq _) weights safeguard) ..).symm ▸ (whole ▸ r :) :)
    have := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.ge_two_pow_of_testBit (i.2.2 (e ▸ rfl))).trans_lt j.1); have := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.ge_two_pow_of_testBit (j.2.2 (e ▸ rfl))).trans_lt i.1)
    omega
  by_cases plain : setup.classifier = none; swap
  · have small {v} : setup.IsFullVerdict weights safeguard prompt output v → setup.shown v = other.shown v := fun ⟨P, m, r⟩ => by
      obtain ⟨a, b⟩ | ⟨_, _, _, _, _, _, _, _, r, r', e⟩ := same
      · exact absurd (by rw [PublicFiles.classifier, a]; rfl) plain
      unfold PublicFiles.shown PublicFiles.classifier at *
      obtain ⟨u, a⟩ | ⟨_, ⟨⟩, a, c, z⟩ := k _ r; · exact absurd (by rw [a]; rfl) plain
      obtain ⟨w, b⟩ | ⟨_, ⟨⟩, b, d, z'⟩ := k _ r' <;> rw [a] at plain <;> rw [a, b]
      · obtain ⟨_, ⟨⟩, -⟩ := Option.map_eq_some_iff.1 (e.symm.trans z)
        exact absurd ((Says.Further.takes_top c.1).1 (Says.Further.shows_all (of_decide_eq_true w).1.2 (of_decide_eq_true w).2 c.1 (Option.some.inj ((stock _ b).symm.trans (e.symm.trans z)))).1.1) plain
      · exact congrFun (shares c d (Option.some.inj (z.symm.trans (e.trans z')))).2 _
    funext v; simp only [PublicFiles.IsVerdict, ← full.resolve_left plain, wellFormed.1.2.2.more (Proof.facts setup).2.2.2.1.2.1, wellFormed.2.2.2.more (Proof.facts other).2.2.2.1.2.1, implies_true, true_and]
    exact propext (exists_congr fun w => and_congr_right fun r => by rw [small r])
  have ⟨plain', shown⟩ : other.classifier = none ∧ ∀ P ∈ pair other.schedules other.layout, ∀ v < 2 ^ P.ends.flags, setup.shown v = other.shown v := by
    unfold PublicFiles.shown PublicFiles.classifier at *
    obtain ⟨a, b⟩ | ⟨_, _, _, _, _, _, _, _, r, r', e⟩ := same; · rw [a, b]; exact ⟨rfl, fun _ _ _ _ => rfl⟩
    obtain ⟨u, a⟩ | ⟨_, ⟨⟩, a, c, z⟩ := k _ r <;> obtain ⟨w, b⟩ | ⟨_, ⟨⟩, b, d, z'⟩ := k _ r' <;> rw [a] at plain <;> rw [a, b]
    · exact ⟨rfl, fun _ _ _ _ => rfl⟩
    · obtain ⟨_, ⟨⟩, -⟩ := Option.map_eq_some_iff.1 (e.trans z')
      have k := Says.Further.shows_all (of_decide_eq_true u).1.2 (of_decide_eq_true u).2 d.1 (Option.some.inj ((stock _ a).symm.trans (e.trans z')))
      exact ⟨(Says.Further.takes_top d.1).1 k.1.1, fun P m v lt => (k.2 v (lt.trans_eq (congrArg _ ((bits P m).trans k.1.2)))).symm⟩
    · obtain ⟨_, ⟨⟩, -⟩ := Option.map_eq_some_iff.1 (e.symm.trans z)
      exact ⟨rfl, fun P m => have s := (of_decide_eq_true w).1.2; (Says.Further.stocked (s P m)).1 ▸ (Says.Further.shows_all s (of_decide_eq_true w).2 c.1 (Option.some.inj ((stock _ b).symm.trans (e.symm.trans z)))).2⟩
    have k := shares c d (Option.some.inj (z.symm.trans (e.trans z')))
    exact ⟨(Says.Further.takes_top d.1).1 (k.1.symm.trans ((Says.Further.takes_top c.1).2 plain)), fun _ _ _ _ => congrFun k.2 _⟩
  have small {v} : other.IsWholeVerdict weights' safeguard' prompt output v → setup.shown v = other.shown v := fun ⟨P, m, r⟩ =>
    let ⟨_, _, all⟩ := Proof.honest_of other m; have t := (Proof.facts other).2.2.2.2.2 P (List.mem_of_getElem? m); have k := all weights'.tensors (safeguard'.tensors weights') (prompt, output)
    shown P (List.mem_of_getElem? m) v <| (k.2 ((t ▸ wellFormed.2.2.2 :).more (min_le_left ..)) ((congrArg (·.question) t).trans_ne (Proof.question other)) v).1 r ▸ k.1
  funext v; simp only [PublicFiles.IsVerdict, PublicFiles.full_eq _ plain, PublicFiles.full_eq _ plain', whole, wellFormed.1.2.2.more (Proof.facts setup).2.2.2.1.2.1, wellFormed.2.2.2.more (Proof.facts other).2.2.2.1.2.1, implies_true, true_and]
  exact propext (exists_congr fun w => and_congr_right fun r => by rw [small r])
theorem Proof.weighedText [Intake] {files : PublicFiles} {pin texts text tokens} (read : files.Read pin texts (some text) tokens) : Says.Names (Says.modelFrame files.schedules files.layout) (Says.modelPart (files.spoken text)) := by
  rw [(Proof.spoken read).1]; exact Entry.weighed (Proof.spoken read).2
theorem Proof.weighing [Intake] {files : PublicFiles} {pin texts statement tokens} (read : files.Read pin texts statement tokens) : ∀ x ∈ files.modelPart statement, Says.Last (Says.modelFrame files.schedules files.layout) x := by
  cases statement; · exact nofun
  have k := Proof.weighedText read; rw [PublicFiles.modelPart, Option.map_some]; generalize files.spoken _ = S at k ⊢
  exact fun _ m => Option.some.inj m ▸ k.2
/-- What frame and program name: the safeguard's frame the statement's part, the batch's program the whole text; without a statement, nothing. -/
theorem Proof.naming [Intake] {files : PublicFiles} {pin texts statement tokens} (read : files.Read pin texts statement tokens) : let T := files.schedules
    ((files.part statement = none → ¬", states ".toUTF8.toList <:+: T.guard.frame) ∧ ∀ x ∈ files.part statement, Says.Last T.guard.frame x) ∧ T.states = statement.elim [] (Says.digest ·.toUTF8.toList) := by
  cases statement
  · have k := read.stated; split_ifs at k with y; swap; · exact absurd k.2 k.1
    exact ⟨⟨fun _ => (of_decide_eq_true y).1 _ (.tail _ (.head _)), nofun⟩, (of_decide_eq_true y).2.2.2⟩
  have k := Proof.keyedText read; rw [PublicFiles.part, Option.map_some, Option.elim_some]; generalize files.spoken _ = S at k ⊢
  exact ⟨⟨nofun, fun _ m => Option.some.inj m ▸ k.2.2.2.2⟩, k.2.2.1.trans (by rw [← k.1])⟩
/-- **The weights' frame fixes the model block, the safeguard's frame the constraints block and what it says, and the batch's program the whole text**, short of collisions. Batch, lengths, a Judge with its flag and what clients learn stand under no commitment of the served key: the text, its digest or the pin is told ahead. -/
theorem frameFixesTheStatement {files other : PublicFiles} {pin texts text tokens pin' texts' text' tokens'} (read : files.Read pin texts (some text) tokens) (read' : other.Read pin' texts' (some text') tokens') :
    let said := files.spoken text; let said' := other.spoken text'
    let Apart (one another : String) := Says.digest one.toUTF8.toList = Says.digest another.toUTF8.toList → one = another
    (files.schedules.model.frame = other.schedules.model.frame → Apart (Dsl.modelText text) (Dsl.modelText text') → Dsl.modelText text = Dsl.modelText text') ∧
    (files.schedules.guard.frame = other.schedules.guard.frame → Apart (Dsl.guardText text) (Dsl.guardText text') → Dsl.guardText text = Dsl.guardText text' ∧ Says.guardPart said = Says.guardPart said') ∧
    (files.schedules.states = other.schedules.states → Apart text text' → text = text' ∧ Says.aside said = Says.aside said') := by
  have a := Proof.keyedText read; have b := Proof.keyedText read'; have c := (Proof.naming read).2; have d := (Proof.naming read').2
  have u := Proof.weighedText read; have v := Proof.weighedText read'
  dsimp only; rw [Option.elim_some] at c d; generalize files.spoken text = S, other.spoken text' = S' at a b u v ⊢; clear read read'; obtain ⟨rfl, a⟩ := a; obtain ⟨rfl, b⟩ := b
  refine ⟨fun same apart => apart (u.2.digest (by rw [Says.modelFrame, same]; exact v.2)), fun same apart => ?_, fun same apart => ?_⟩
  · have e := apart (a.2.2.2.digest (by rw [same]; exact b.2.2.2)); exact ⟨e, a.2.2.1.guards b.2.2.1 e⟩
  · have e := apart (c.symm.trans (same.trans d)); exact ⟨e, a.1.one b.1 e⟩
/-- The index's frame fixes the index: the pieces of the string, the definitions of the rows, their code and, for files that a key can serve, the rows at each string. -/
theorem frameFixesTheIndex (setup other : Setup) (named : indexTied setup.schedules ∧ indexTied other.schedules) (sameFrame : setup.schedules.indexFrame = other.schedules.indexFrame)
    (noCollision : (hexDigest (indexBytes setup.schedules) = hexDigest (indexBytes other.schedules) → indexBytes setup.schedules = indexBytes other.schedules) ∧
      (digests (dataOf setup.schedules) = digests (dataOf other.schedules) → dataOf setup.schedules = dataOf other.schedules)) :
    setup.schedules.index.pieces = other.schedules.index.pieces ∧ frontOf setup.schedules = frontOf other.schedules ∧ setup.schedules.index.words = other.schedules.index.words ∧
    (setup.Formed ∧ setup.Unlisted → other.Formed ∧ other.Unlisted → setup.toPublicFiles.SameIndex other) :=
  let ⟨a, b, c, _⟩ := front_fixed (index_bytes named.1 named.2 sameFrame noCollision.1) noCollision.2
  ⟨c, a, b, fun u v => (PublicFiles.sameIndex_of_frame (.of setup.accepted u.1 u.2) (.of other.accepted v.1 v.2) ⟨named.1, named.2⟩ sameFrame noCollision).2⟩
/-- The bytes that a proof hashes first fix its program's files, kinds of matrices and tapes, and for a batch the digest of its statement and its index's frame. The parts are the weights' one-time proof and link, the safeguard's, and the batch. -/
theorem firstBytesFixThePrograms {files other : PublicFiles} {pin texts statement tokens pin' texts' statement' tokens'} (read : files.Read pin texts statement tokens) (read' : other.Read pin' texts' statement' tokens')
    (part) (within : part < 3) (sameBytes : hashedFirst files.schedules part = hashedFirst other.schedules part) :
    let bytes texts (schedules : Papers) := firstBytes texts part schedules.kinds (programsOf schedules part) (tapesAt schedules part) (keyedAt schedules part)
    let Apart one another := digests one = digests another → one = another
    (hexDigest (bytes texts files.schedules) = hexDigest (bytes texts' other.schedules) → bytes texts files.schedules = bytes texts' other.schedules) →
    Apart ((rolesOf part).map texts).reduceOption ((rolesOf part).map texts').reduceOption → Apart (tapesAt files.schedules part).eraseDups (tapesAt other.schedules part).eraseDups →
    (∀ role ∈ rolesOf part, texts role = texts' role) ∧ drawnKinds files.schedules.kinds (programsOf files.schedules part) = drawnKinds other.schedules.kinds (programsOf other.schedules part) ∧
      tapesAt files.schedules part = tapesAt other.schedules part ∧ keyedAt files.schedules part = keyedAt other.schedules part :=
  have tied {x T} (h : Entry.hashed x T) : firstTied x T := by simpa [Entry.hashed, told, dbgTrace] using h
  first_fixed (tied read.listed.2) (tied read'.listed.2) within sameBytes
end KL.Final
