-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceEntry.lean: behind klv keep and klv seal, the two steps of klv pair, on receipts and on openings, answer as the verifier under the keys of batch and one-time programs. After KL/FinalKeyedEntry. -/
import KL.FinalKeyedEntry
import KL.FinalOnceSystem
import KL.OnceAll
namespace KL.Final
open KL.Klv KL.Ends KL.Main KL.Hash KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The tag of the batch's seal, which is the first of the packed ones. -/
def PublicFiles.OnceTags (files : PublicFiles) (sealed : Bytes) (tag : Tag) : Prop := files.Tags (sealed.take files.kernel.ownLength) tag
namespace Once
noncomputable def bitsReadOfSome (files : PublicFiles) (commitments : Commitment × Commitment) (proof : files.KeyedProof) (evidence : List Bytes) : ℕ → Option (files.Places × ℕ) :=
  (files.onceBitCheckSome.read commitments (files.onceBitCheckSome.shared proof) evidence).evaluate blake2b
/-- **The answer is that of the Lean verifier under the keys**, and of its bit check, on all slots or on some. -/
def Answer [reads : SlotsRead] (files : PublicFiles) (tag : Tag) (sealed : ByteArray) (commitment safeguardCommitment : Commitment) (bytes : ByteArray) (shared : Shared) (links : Links)
    (clients : List Client) (evidence : List ByteArray) (answer : Entry.Said) : Prop := match files.readPlaces bytes with
  | some chosen => let proof file : files.KeyedProof := ((chosen, tag), L sealed, shared.files safeguardCommitment file, links.files)
    answer.1 = clients.map (fun (prompt, output, file) => onceVerifier files commitment prompt output (proof file)) ∧
    (fun slot => (answer.2.bind (·.lookup slot)).map (chosen, ·)) = (bif reads.all then onceBitsRead else bitsReadOfSome) files (commitment, safeguardCommitment) (proof .empty) (evidence.map L)
  | none => answer = Entry.no clients
namespace Proof
open Final.Proof
variable {T : Papers} {M : Meaning} {round total R k k₁ sealed} {tag : Tag} (d more spans room) {inp} (hin : inp = T.terms.packedInputs (F := ZMod HashCore.F128.p128) spans room T.own)
  (h : prepared T true round total = some R) (s : (keptOf T R).sealedAll (L sealed) = some k) (s₁ : (keptOf T R).sealed ((L sealed).take (keptOf T R).ownLength) = some k₁)
  (named : let own := (L sealed).take (keptOf T R).ownLength; tag.1 = sealId T.indexFrame own ++ (own.drop 32).take 32)
  (few : ∀ i ∉ T.lists.map (·.1), List.lookup i more = none) (yes : Entry.sealsPass (keptOf T R) sealed) (U proof)
theorem read_at {Mode W S V} {modes : Modes (Mode × Tag) W S V} (Y : Outer modes) (h cs) (π : Y.Proof) (evidence : List Bytes) : let said (x : Check _) slot := ((Check.at (endRule.on h) x).bind (List.lookup slot)).map (π.1.1, ·)
    (((Y.bitCheck false).underRule endRule).read cs π evidence).evaluate h = said (Y.read cs π evidence) ∧ (((Y.bitCheckSome false).underRule endRule).read cs π evidence).evaluate h = said (Y.readSome cs π evidence) :=
  ⟨(evaluate_underRule ..).trans (evaluate_bind ..), (evaluate_underRule ..).trans (evaluate_bind ..)⟩
theorem own_eq (a : ByteArray) (n) : L (a.extract 0 n) = (L a).take n := by simp [L]
include s₁ yes in
theorem own_checked : Seal.check T.kinds T.slim.index T.slim.part T.data (Public.front R.batch.1.ops) T.indexFrame (sealed.extract 0 (keptOf T R).ownLength) := by
  obtain ⟨_, _, _, -, -, ⟨-, -, z, -⟩, -⟩ := sealed_some s₁
  have front : (keptOf T R).batch.1.ops = R.batch.1.ops := if_pos (by rw [show _ = _ from z]; rfl)
  simp only [Entry.sealsPass, told_eq, Bool.and_eq_true, Option.isSome_iff_exists, Option.filter_eq_some_iff] at yes
  exact front ▸ yes.2.choose_spec.2
include s yes in
theorem own_long : 64 ≤ ((L sealed).take (keptOf T R).ownLength).length := by
  obtain ⟨-, _, s₁, -⟩ := all_some s
  obtain ⟨_, _, _, -, long, -⟩ := Seal.check_ok (own_checked s₁ yes)
  rw [← own_eq, Quick.Run.L_length]; omega
include h s₁ named few yes in
theorem own_taken : let S := (T.laidAs d more spans room).reading M inp; let own := (L sealed).take (keptOf T R).ownLength
    32 ≤ own.length ∧ Check.at (hashBy true) ((S.sealing T.describe.length T.indexFrame U proof).take ((), tag) own) = some () := by
  have c := own_checked s₁ yes; rw [← own_eq] at s₁ named ⊢
  exact seal_taken d more spans room h s₁ named few c U proof
/-- The batch's steps have the form. -/
def BatchFits (T : Papers) (R : Ready) : Prop := let mine (A : Ahead) := A.checks.filter (!·.shared T.pair.config)
  Public.fit R.batch.1.ops R.batch.2.ops (mine R.batch.1) (mine R.batch.2) T.part.book.base (T.lists.map (·.1))
include s in
theorem batch_fits : BatchFits T R := by obtain ⟨-, _, s₁, -⟩ := all_some s; obtain ⟨_, _, _, -, fit, -⟩ := sealed_some s₁; exact fit
theorem formed {files : PublicFiles} {R} (ready : files.ahead () = some R) (fit : BatchFits files.schedules R) (once : (keptOf files.schedules R).formedOnce) : files.FormedOnce ∧ files.Unlisted := by
  have apart := of_decide_eq_true (of_decide_eq_true once).1.2
  have near guard : files.kernel.hasIndex guard = ((keptOf files.schedules R).half guard).part.near.isSome := by obtain ⟨_, _, _ | _⟩ := files <;> cases guard <;> rfl
  refine ⟨⟨Keyed.Proof.formed ready (checks := fun b => (pick R.batch b).checks.filter (!·.shared files.schedules.pair.config)) (fun _ => List.Subset.refl _) fit, ?_,
    fun a => apart.1 fun g => near g ▸ a g, fun g a => by have := apart.2 g (near g ▸ a); cases g <;> exact this⟩, .of_fit ready fit⟩
  rw [ahead_eq] at ready
  have k := formed_once (M := files.meaning) (inp := fun _ _ => none) files.schedules.describe [] 1 #[] (before_ok ready).1 once
  obtain ⟨_, _, _ | _⟩ := files <;> exact ⟨fun g => by cases g <;> exact k.1 _, k.2⟩
theorem own_length {files : PublicFiles} {R k sealed} (h : prepared files.schedules true round total = some R) (s : (keptOf files.schedules R).sealedAll sealed = some k) : files.kernel.ownLength = (keptOf files.schedules R).ownLength := by
  have := (stamps_eq (M := files.meaning) (inp := fun _ _ => none) files.schedules.describe [] 1 #[] h s).1
  obtain ⟨_, _, _ | _⟩ := files <;> exact this
theorem tagged {files : PublicFiles} {R k sealed} (ready : files.ahead () = some R) (s : (keptOf files.schedules R).sealedAll (L sealed) = some k) (yes : Entry.sealsPass (keptOf files.schedules R) sealed) :
    ∃ tag, files.OnceTags (L sealed) tag := by
  have long := own_long s yes; rw [ahead_eq] at ready; rw [← own_length (before_ok ready).1 s] at long
  exact ⟨⟨_, by rw [List.length_append, idOf, evaluate_bind, evaluate_hash, HashCore.Dig.length_bytes, List.length_take, List.length_drop]; omega⟩, rfl⟩
include h s named few yes hin
theorem laid_answers [r : SlotsRead] {d' b} (first : d = T.describe ++ b ∧ d' = k.papers.describe ++ b) (log c c') (f : Shared) (later : Links) (all evidence) : let S := (T.laidAs d more spans room).reading M inp; let X := S.outer (bif · then T.guard.indexFrame else T.model.indexFrame) T.describe.length T.indexFrame U proof
    let V := k.papers.laidAs d' more spans room; let π x : X.Proof := (((), tag), L sealed, f.files c' x, later.files)
    let found := ((k.heads log c c' f later false).map k.papers.rooted).bind fun q => File.batch (blake true) (Hash.drawn true) V.describe q.1 q.2 (online V true log k.batch) f.batch
    clients V true found all = all.map (fun x => (Check.at (hashBy true) (X.check false c x.1 x.2.1 (π x.2.2))).isSome) ∧
    readingsBy V found evidence = Check.at (hashBy true) (bif r.all then X.read (c, c') (π .empty) (evidence.map L) else X.readSome (c, c') (π .empty) (evidence.map L)) := by
  intro S X V π found
  obtain ⟨own, -⟩ := stamps_eq (M := M) (inp := inp) d more spans room h s
  have t' := all_taken (M := M) (inp := inp) d more spans room h s yes
  have z := s; obtain ⟨-, k₁, s₁, -, ⟨u, _⟩, su, ⟨v, _⟩, sv, rfl⟩ := all_some z
  have t := own_taken (M := M) (inp := inp) d more spans room h s₁ named few yes U proof
  have e x := found_all (M := M) d more spans room h s hin log named few U proof c c' f later _ first t.1 x (by rw [← own] at t; exact t.2) t'
  obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  obtain ⟨_, _, _, rfl⟩ := half_shape su; obtain ⟨_, _, _, rfl⟩ := half_shape sv
  refine ⟨List.map_map.trans (List.map_congr_left fun x _ => congrArg Option.isSome ?_), ?_⟩
  · rw [Outer.check, Check.at_bind]
    refine (congrArg (Option.bind · _) (e x.2.2).symm).trans ((Option.bind_map ..).trans (congrArg _ (funext fun q => ?_)))
    exact (File.asClient_eq (pieces := T.index.pieces) (rounds := turns (S.tagged T.describe.length) ((), tag)) (masks' := 16 * volume T.maskShape) (blake_eq true) ..).symm
  unfold readingsBy; cases r.all <;> simp only [cond, Outer.read, Outer.readSome, Check.at_bind] <;>
    refine (congrArg (Option.bind · _) (e .empty).symm).trans ((Option.bind_map ..).trans (congrArg _ (funext fun q => ?_)))
  · exact (File.readSome_eq (pieces := T.index.pieces) (rounds := turns (S.tagged T.describe.length) ((), tag)) (masks := 16 * volume T.maskShape) (blake_eq true) ..).symm.trans (Check.at_bind ..)
  · exact (File.asBitsRead_eq (pieces := T.index.pieces) (rounds := turns (S.tagged T.describe.length) ((), tag)) (masks := 16 * volume T.maskShape) (blake_eq true) ..).symm
omit hin h s named few yes
theorem sealed_answers [r : SlotsRead] (files : PublicFiles) (h : files.ahead () = some R) (s : (keptOf files.schedules R).sealedAll (L sealed) = some k) (named : files.OnceTags (L sealed) tag)
    (yes : Entry.sealsPass (keptOf files.schedules R) sealed) (lists : files.shared = !files.schedules.lists.isEmpty)
    (log c c') (f : Shared) (links : Links) (proof) (places : Option ByteArray) (kind : files.shared = places.isSome) (all evidence) :
    Answer files tag sealed c c' (places.getD .empty) { f with batch := proof } links all evidence
      (onSealed log (some (k, k.heads log c c' f links (k.papers.lists.isEmpty ∧ links = (none, none)))) proof places all evidence) := by
  rw [ahead_eq] at h; replace h := (before_ok h).1
  replace named : let own := (L sealed).take (keptOf files.schedules R).ownLength; tag.1 = sealId files.schedules.indexFrame own ++ (own.drop 32).take 32 := by
    rw [← own_length h s]; exact named.trans (congrArg (· ++ _) (idOf_eq ..))
  have heads : k.heads log c c' f links (k.papers.lists.isEmpty ∧ links = (none, none)) = k.heads log c c' { f with batch := proof } links false := by
    by_cases p : k.papers.lists.isEmpty ∧ links = (none, none); swap; · rw [decide_eq_false p]; rfl
    rw [decide_eq_true p, p.2]; simp only [Kept.heads, if_true, Bool.false_eq_true, if_false, Cards.Packed.unlinked (q := Klv.once _ log _ _ _) fun _ k => if_neg k]
  have same : k.papers.lists = files.schedules.lists ∧ ∀ b, k.papers.Fits b ↔ files.schedules.Fits b := by obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁; exact ⟨rfl, fun _ => .rfl⟩
  have fit : k.papers.lists.isEmpty = places.isNone := by rw [same.1]; revert lists; rw [kind]; cases places <;> cases files.schedules.lists.isEmpty <;> simp
  have both {files : PublicFiles} {a : Entry.Said} {π : ByteArray → files.KeyedProof} (q : files.onceBitCheck.shared (π .empty) = π .empty ∧ files.onceBitCheckSome.shared (π .empty) = π .empty)
      {u : Client → Check Unit} {v w} (x : a.1 = all.map fun x => (Check.at (hashBy true) (u x)).isSome) (y : a.2 = Check.at (hashBy true) (bif r.all then v else w))
      (eu : ∀ x, u x = files.outer.check false c x.1 x.2.1 (π x.2.2)) (ev : v = files.outer.read (c, c') (π .empty) (evidence.map L) ∧ w = files.outer.readSome (c, c') (π .empty) (evidence.map L)) :
      a.1 = all.map (fun (prompt, output, file) => onceVerifier files c prompt output (π file)) ∧
      (fun slot => (a.2.bind (·.lookup slot)).map ((π .empty).1.1, ·)) = (bif r.all then onceBitsRead else bitsReadOfSome) files (c, c') (π .empty) (evidence.map L) := by
    refine ⟨x.trans (List.map_congr_left fun x _ => ?_), ?_⟩
    · show _ = onceVerifier files c x.1 x.2.1 (π x.2.2); rw [eu, onceVerifier, PublicFiles.onceVerify, evaluate_underRule, evaluate_bind]; rfl
    rw [y, ev.1, ev.2]; have k := read_at files.outer blake2b (c, c') (π .empty) (evidence.map L)
    cases r.all <;> simp only [cond, onceBitsRead, bitsReadOfSome, q]; exacts [k.2.symm, k.1.symm]
  rw [heads]; simp only [onSealed, onOpened, Option.map_some, Option.filter_some, fit, decide_true, if_true, told_eq]
  obtain ⟨files, X, _ | _⟩ := files <;> cases places <;> cases kind
  · let path : PublicFiles := ⟨files, X, false⟩
    have := laid_answers (M := path.meaning) files.schedules.describe [] 1 #[] one_span h s named (fun _ _ => rfl) yes path.kernel.bareKinds id (b := []) ⟨(List.append_nil _).symm, (List.append_nil _).symm⟩ log c c' { f with batch := proof } links all evidence
    exact both (files := path) (π := fun x => ((_, tag), L sealed, Shared.files { f with batch := proof } c' x, links.files)) ⟨rfl, rfl⟩ this.1 this.2 (fun _ => rfl) ⟨rfl, rfl⟩
  rename_i b; let path : PublicFiles := ⟨files, X, true⟩
  unfold Answer; dsimp only [PublicFiles.readPlaces, Option.getD_some, Papers.pick, Option.all_some]
  have none (g : ℕ × Bool × Array ℕ → Datum) : ∀ i ∉ files.schedules.lists.map (·.1), (files.schedules.lists.map fun q => (q.1, g q)).lookup i = none := fun i m =>
    List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q u => by simpa using fun e : i = q.1 => m (e ▸ List.mem_map_of_mem u))
  by_cases g : files.schedules.Fits b
  · have := laid_answers (M := path.meaning) (files.schedules.under b).describe (let e := Papers.entries b; files.schedules.lists.map fun q => (q.1, .pick (if q.2.1 then e.mapIdx fun j x => j % files.schedules.spans - x else e))) files.schedules.spans (files.schedules.under b).room rfl h s named
      (none _) yes path.kernel.bareKinds id (b := L b) ⟨rfl, rfl⟩ log c c' { f with batch := proof } links all evidence
    rw [dif_pos g, if_pos (decide_eq_true ((same.2 b).2 g))]
    obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
    have z := both (files := path) (a := (_, _)) (π := fun x => ((⟨b, g⟩, tag), L sealed, Shared.files { f with batch := proof } c' x, links.files)) ⟨rfl, rfl⟩ this.1 this.2 (fun _ => rfl) ⟨rfl, rfl⟩
    exact z
  · rw [dif_neg g, if_neg (by simpa [same.2] using g)]; exact Prod.ext List.map_map (readingsBy_none ..)
end Proof
attribute [local irreducible] keepOn onKept Klv.opened unheld Entry.noteOf Entry.label Entry.checked blake readKept readThin writeThin writeKept onSealed onSealedHeld Kept.sealed Kept.sealedAll Entry.sealsPass in
/-- **Behind one's own keep and seal, and hold after them, the steps of klv pair are those of the Lean verifier under the keys** at the setup that keep read, with the seal and its tag, if the file is this build's, a statement given a second time has the same label,
and places come just with shared slots. It says no to all in the other cases, on files with other digests, and on a held file under other commitments. -/
theorem sealedAndHeld_eq_verifier [SlotsRead] {pin texts certificates oneTimeNames batchNames statement tokens build kept sealed out}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) :
    ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.FormedOnce ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧ ∀ log commitment safeguardCommitment shared links,
      let Answers (run : Option String → ByteArray → Option ByteArray → List Client → List ByteArray → Entry.Said) := ∀ given batchProof places clients evidence,
        if Entry.fits given build (Entry.noteOf out) ∧ setup.shared = places.isSome then
          Answer setup tag sealed commitment safeguardCommitment (places.getD .empty) { shared with batch := batchProof } links clients evidence (run given batchProof places clients evidence)
        else run given batchProof places clients evidence = Entry.no clients
      let onOut file given := onSealed log (Entry.opening given log commitment safeguardCommitment shared links build (blake false out) file)
      Answers (onOut out) ∧ (∀ other, L (blake false other) ≠ L (blake false out) → onOut other = fun _ _ _ clients _ => Entry.no clients) ∧
      ∀ given logAtHold, ∀ held ∈ Entry.holding given logAtHold commitment safeguardCommitment shared links build (blake false out) out,
        let onHeld file ids given := onSealedHeld log (Entry.held given (Prod.fst ids) (Prod.snd ids) build (blake false held) file)
        Answers (onHeld held (commitment, safeguardCommitment)) ∧ ∀ other ids, L (blake false other) ≠ L (blake false held) ∨
          other = held ∧ ids.map digestBytes digestBytes ≠ (digestBytes commitment, digestBytes safeguardCommitment) → onHeld other ids = fun _ _ _ clients _ => Entry.no clients := by
  obtain ⟨path, read, beside, R, ready, kept', sh⟩ := Final.Proof.kept_ready keeps
  obtain ⟨-, k, a, k', s, back, yes, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (kept'.symm.trans a)
  obtain ⟨tag, named⟩ := Proof.tagged ready s yes
  refine ⟨⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listed _ read.listed.1⟩, read, beside, (Proof.formed ready (Proof.batch_fits s) (all_formed s)).1, tag, named, ?_⟩
  intro log c c' f links Answers onOut
  have lists : k'.papers.lists = path.schedules.lists := by obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁; rfl
  have main {run : Option String → ByteArray → Option ByteArray → List Client → List ByteArray → Entry.Said}
      (h : ∀ given, run given = onSealed log (if Entry.fits given build (Entry.noteOf out) then some (k', k'.heads log c c' f links (k'.papers.lists.isEmpty ∧ links = (none, none))) else none)) : Answers run := by
    intro given proof places all evidence
    rw [h]; split <;> rename_i g
    · rw [if_pos g.1]; exact Proof.sealed_answers (tag := tag) path ready s named yes sh log c c' f links proof places g.2 all evidence
    split; swap; · unfold onSealed; rfl
    unfold onSealed onOpened
    rw [Option.map_some, Option.filter_some, if_neg fun u => g ⟨‹_›, by revert u; rw [show _ = _ from sh, lists]; cases places <;> cases path.schedules.lists.isEmpty <;> simp⟩]; rfl
  have opens given : Entry.opening given log c c' f links build (blake false out) out = if Entry.fits given build (Entry.noteOf out) then some (k', k'.heads log c c' f links (k'.papers.lists.isEmpty ∧ links = (none, none))) else none := by
    unfold Entry.opening Klv.opened; rw [if_pos rfl, back]; rfl
  refine ⟨main fun given => congrArg _ (opens given), fun other ne => ?_, fun given log' held m => ?_⟩
  · funext given proof places all evidence
    simp only [onOut]; unfold Entry.opening Klv.opened onSealed; rw [if_neg ne]; split <;> rfl
  rw [Final.Proof.quiet _ log' log] at m
  obtain ⟨m, note⟩ := Option.filter_eq_some_iff.1 m; replace note := of_decide_eq_true note
  rw [opens] at m; split at m; swap; · cases m
  simp only [hold, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
  obtain ⟨heads, g, r, w⟩ := m; rw [w] at r
  refine ⟨main fun given' => ?_, fun other ids ne => ?_⟩
  · simp only [Entry.held, note]; unfold unheld; rw [if_pos rfl, r, Option.filter_some, g]; erw [if_pos (decide_eq_true rfl)]
    split; exacts [Final.Proof.held_sealed, by unfold onSealedHeld onSealed; rfl]
  · funext given' proof places all evidence
    simp only [Entry.held]; unfold unheld onSealedHeld
    rcases ne with ne | ⟨rfl, ne⟩
    · rw [if_neg ne]; split <;> rfl
    · split; swap; · rfl
      rw [if_pos rfl, r, Option.filter_some, if_neg fun u => ne (of_decide_eq_true u).symm]; rfl
end Once
end KL.Final
