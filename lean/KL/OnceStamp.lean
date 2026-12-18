-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceStamp.lean: files whose one-time programs hash the tags of their indexes, for one setup and for rooms, under any bytes; what passes there passes, pasted, under the keys of these indexes. -/
import KL.FinalOnceSystem
import KL.FinalKeyedSealedRooms
import KL.PathsOuterRecast
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped Classical
/-- The indexes of the model's and the safeguard's one-time program. -/
abbrev Stamps : Type := Bool → Paths.Indexed Tag
def Names.stamped {Mode : Type} (x : Names Mode) (tags : Bool → Bytes) : Names Mode := { x with bound := x.bound ++ tags false, guardBound := x.guardBound ++ tags true }
namespace Paths
variable {Mode W S : Type}
def Sealing.over {Tag V} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (a : Committed modes.Name W) (b : Option (Committed modes.Name S)) (c d) : Sealing { modes with model := a, safeguard := b, modelLink := c, safeguardLink := d } :=
  ⟨fun m sealed => let K := X.key m sealed; ⟨K.name, K.shape, K.root, K.rounds⟩, X.take, X.make⟩
theorem Outer.bridgesOver {Tag V} {modes : Modes (Mode × Tag) W S V} {Y : Outer modes} {h made} (honest : Y.Honest h made) {a b c d} (e : let H := held modes (Y.direct made); (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (a, b, c, d)) :
    Y.Bridges (Y.inner.over a b c d) (Y.stamp made) h := by cases e; exact Outer.bridges honest
theorem Sealing.behindLinked_asks {Tag V M R Z P : Type} {A B : Z → Type} {modes : ∀ x, Modes (Mode × Tag) (A x) (B x) V} {X : ∀ x, Sealing (modes x)} {N z} {named : M ≃ Mode × Tag} (kept : Z → List ProofFiles → P) {a b}
    (few : ∀ x, ((X x).stamped (N x) named R (z x)).Asks a b) : (Sealing.behindLinked named R X N z kept).Asks a b := Recast.Asks.behind fun x => (few x).withLinks _
namespace Outer
variable {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (Fit : Mode → ClientRequest → Prop) (score : Mode → ClientRequest → Option ℕ) (slots : Mode → ℕ) (IsVerdict : Mode → List Token → List Token → ℕ → Prop) (hash : Hash)
def verify (commitment : Commitment) (prompt output : List Token) (proof : Y.Proof) : DeterministicOracleAlgorithm Bool :=
  DeterministicOracleAlgorithm.underRule endRule do pure (← (Y.check false commitment prompt output proof).run).isSome
theorem readSome_ofAll {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} {Y : Outer modes} {h c π y v} (k : Check.at h (Y.read c π y) = some v) : Check.at h (Y.readSome c π y) = some v := by
  rw [read, Check.at_bind] at k; rw [readSome, Check.at_bind]
  obtain ⟨b, e, k⟩ := Option.bind_eq_some_iff.1 k
  change Check.at h (Protocol.bitCheckRest ..) = _ at k
  simp only [Protocol.bitCheckRest, Check.at_bind, Check.at_guard, Check.at_pure, Check.at_mapM, Option.bind_eq_some_iff, e, Option.some.injEq, exists_eq_left'] at k ⊢
  obtain ⟨l, r, _, p, rfl⟩ := k
  have p : (l.map (·.1)).Perm (List.range (modes.at π.1).slots) := by simpa using p
  exact ⟨(), if_pos (by rw [← (mem_of_mapM r).1]; simpa using p.length_eq.le), r⟩
theorem readSome_one {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} (sealing : Outer modes) {hash commitments proof evidence verdicts}
    (all : Check.at hash (sealing.read commitments proof evidence) = some verdicts) {i : ℕ} {report} (own : evidence[i]? = some report) :
    ∃ verdict ∈ verdicts[i]?, Check.at hash (sealing.readSome commitments proof [report]) = some [verdict] := by
  replace all := readSome_ofAll all
  simp only [readSome, Check.at_bind, Check.at_guard, Check.at_mapM, Option.bind_eq_some_iff] at all ⊢
  obtain ⟨batch, a, _, few, read⟩ := all
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 own
  have k : ∃ v ∈ verdicts[i]?, Check.at hash ((modes.at proof.1).slotRead batch evidence[i]) = some v := by
    clear few own; induction evidence generalizing verdicts i with
    | nil => cases lt
    | cons x l ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
      obtain ⟨v, e, rest, r, rfl⟩ := read
      cases i; exacts [⟨v, rfl, e⟩, ih r (Nat.lt_of_succ_lt_succ lt)]
  obtain ⟨v, m, e⟩ := k
  refine ⟨v, m, batch, a, (), if_pos ?_, by simp [e]⟩
  have : evidence.length ≤ (modes.batch proof.1).slots := by by_contra n; rw [if_neg n] at few; cases few
  exact (Nat.succ_le_of_lt (Nat.zero_lt_of_lt lt)).trans this
/-- The opening at this slot passes alone and shows these bits. -/
def OpensAt (commitments : Commitment × Commitment) (shared : Y.Proof) (evidence : List Bytes) (slot bits : ℕ) : Prop := ∃ opening ∈ evidence[slot]?, Check.at (endRule.on hash) (Y.readSome commitments shared [opening]) = some [(slot, bits)]
/-- As Sealing.Batches. -/
def Batches (first : ProofFiles) (view : ServiceView (sealedProofs Mode Tag ℕ)) : Prop := let commitments := (view.commitment, first.safeguardCommitment); let bitCheck := (Y.bitCheck false).underRule endRule
  ∀ index places file packages, view.batches[index]? = some (places, file, packages) → let proof := Y.inner.proofOf first places file.1; let shared := file.2.1
    ∃ evidence reports, let readings := (bitCheck.read commitments (bitCheck.shared (proof shared)) evidence).evaluate hash
      (∀ part, (index, (), part) ∈ view.parts → part = some (shared, evidence, reports)) ∧ (∀ slot < slots places, (readings slot).isSome ∧ ∃ bits, Y.OpensAt hash commitments (proof shared) evidence slot bits) ∧
      ∀ member slot own, (member, slot, own) ∈ packages → if Fit places member then
        ∃ client ∈ own, ∃ scoreClass ∈ score places member, let prompt := scoreClass :: member.prompt; let mine := proof { shared with client }
          (Y.verify commitments.1 prompt member.output mine).evaluate hash = true ∧ (bitCheck.check commitments prompt member.output mine).evaluate hash = true ∧
          bitCheck.shared mine = bitCheck.shared (proof shared) ∧ ∃ verdict, readings (bitCheck.slot mine) = some (places, verdict) ∧ IsVerdict places prompt member.output verdict ∧
            bitCheck.slot mine = slot ∧ Y.OpensAt hash commitments (bitCheck.shared mine) evidence slot verdict ∧ ∃ report ∈ reports[slot]?, IsVerdict places prompt member.output report
      else own = none
variable {Y Fit score slots IsVerdict hash} {relation : Mode → List Token → List Token → Prop} {right : Mode → List Token → List Token → ℕ → Prop}
/-- From checks under the rule to verifier and bit check. -/
theorem delivered {c first} {y : Shown (sealedProofs Mode Tag ℕ)} {bitCheck} (k : Y.Passes relation right slots (endRule.on hash) c first y bitCheck) :
    let A := (Y.bitCheck false).underRule endRule; let proof := Y.inner.proofOf first y.1 y.2.1.1; let shared := y.2.1.2.1; let cs := (c, first.safeguardCommitment); let read := (A.read cs (A.shared (proof shared)) bitCheck.2.1).evaluate hash
    bitCheck.1 = shared ∧ (∀ slot < slots y.1, (read slot).isSome ∧ ∃ bits, Y.OpensAt hash cs (proof shared) bitCheck.2.1 slot bits) ∧ ∀ request slot own, (request, slot, own) ∈ y.2.2 → if relation y.1 request.prompt request.output then ∃ client ∈ own, let π := proof { shared with client }
      (Y.verify c request.prompt request.output π).evaluate hash = true ∧ (A.check cs request.prompt request.output π).evaluate hash = true ∧
      A.shared π = A.shared (proof shared) ∧ ∃ reading ∈ read (A.slot π), right y.1 request.prompt request.output reading.2 ∧ reading.1 = y.1 ∧ A.slot π = slot ∧ Y.OpensAt hash cs (A.shared π) bitCheck.2.1 slot reading.2 ∧
        ∃ report ∈ bitCheck.2.2[slot]?, right y.1 request.prompt request.output report
    else own = none := by
  obtain ⟨m, ⟨own, files, rest⟩, packages⟩ := y
  obtain ⟨e, empty, same, v, read, all⟩ := k
  dsimp only at *
  have held (client) : let x := besideSetup (first.weights, first.safeguardWeights) { files with client }; let y := besideSetup (first.weights, first.safeguardWeights) files
      ({ x.1 with client := [] }, x.2) = y ∧ x.1.client = client ∧ x.1.safeguardCommitment = first.safeguardCommitment := by
    unfold besideSetup; rw [← empty, ← same]; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  have shared client : (Y.bitCheck false).shared (Y.inner.proofOf first m own { files with client }) = Y.inner.proofOf first m own files := congrArg (fun z => ((m, own.1), own.2, z)) (held client).1
  have reads (slot) (lt : slot < slots m) : (((Y.bitCheck false).underRule endRule).read (c, first.safeguardCommitment) ((Y.bitCheck false).shared (Y.inner.proofOf first m own files)) bitCheck.2.1).evaluate hash slot = some (m, v slot) := by
    refine (congrFun ((evaluate_underRule ..).trans (evaluate_bind ..)) slot).trans ?_
    erw [shared files.client, show DeterministicOracleAlgorithm.evaluate _ _ = _ from read]
    refine congrArg (Option.map _) (show List.lookup slot ((List.range (slots m)).map _) = some _ from ?_)
    have := List.mem_range.2 lt; clear * - this; revert this; induction List.range _ <;> simp_all [List.lookup_cons]; rename_i ih; rintro (rfl | h); simp; split <;> simp_all
  have opens (slot) (lt : slot < slots m) : Y.OpensAt hash (c, first.safeguardCommitment) (Y.inner.proofOf first m own files) bitCheck.2.1 slot (v slot) := by
    have long : slot < bitCheck.2.1.length := by
      have := readSome_ofAll read
      simp only [readSome, Check.at_bind, Check.at_guard, Check.at_mapM, Option.bind_eq_some_iff] at this
      obtain ⟨_, -, _, -, z⟩ := this
      rw [← (mem_of_mapM z).1]; simpa using lt
    obtain ⟨_, z, one⟩ := readSome_one Y read (List.getElem?_eq_getElem long)
    obtain rfl : (slot, v slot) = _ := by simpa [lt] using z
    exact ⟨_, List.getElem?_eq_getElem long, one⟩
  refine ⟨e, fun slot lt => ⟨by erw [reads slot lt]; rfl, _, opens slot lt⟩, fun request slot mine mem => ?_⟩
  have g := all _ _ _ mem
  split <;> rename_i rel
  · rw [if_pos rel] at g; obtain ⟨⟨lt, told⟩, u, client, o, n, yes⟩ := g
    have yes' := congrArg Option.isSome yes
    refine ⟨client, o, (evaluate_underRule ..).trans ((Klv.some_eq ..).trans yes'), (evaluate_underRule ..).trans ((evaluate_bind ..).trans (decide_eq_true ⟨yes', (held client).2.2⟩)), (shared _).trans (shared _).symm, (m, v slot), ?_, u, rfl,
      (congrArg (fun l : Bytes => number ((l.drop 1).take 4)) (held client).2.1).trans n, by erw [shared client]; exact opens slot lt, told rfl⟩
    exact (congrArg _ ((congrArg (fun l : Bytes => number ((l.drop 1).take 4)) (held client).2.1).trans n)).trans (reads slot lt)
  · rwa [if_neg rel] at g
theorem batches {first} {view : ServiceView (sealedProofs Mode Tag ℕ)} {tag : Mode → ClientRequest → ClientRequest} (scored : ∀ m r, tag m r = withClass ((score m r).getD 0) r)
    (claimed : ∀ m r, let c := (score m r).getD 0; if Fit m r then score m r = some c ∧ relation m (c :: r.prompt) r.output else ¬relation m (c :: r.prompt) r.output) (right' : ∀ m p o v, right m p o v → IsVerdict m p o v)
    (k : Y.AllPass relation right slots (endRule.on hash) first (view.onRequests tag)) : Y.Batches Fit score slots IsVerdict hash first view := by
  intro i places file packages e
  obtain ⟨⟨_, evidence, reports⟩, a, parts⟩ := k i _ (List.getElem?_map.trans (congrArg _ e))
  obtain ⟨rfl, b, c⟩ := delivered a
  refine ⟨evidence, reports, parts, b, fun member slot own m => ?_⟩
  have g := c _ slot own (List.mem_map_of_mem m); have z := claimed places member
  dsimp only at g z; rw [scored] at g
  split <;> rename_i fit
  · rw [if_pos fit] at z; erw [if_pos z.2] at g
    obtain ⟨client, o, u, v, x, ⟨_, y⟩, r, s, ⟨⟩, t, t', q, a, b⟩ := g
    exact ⟨client, o, _, z.1, u, v, x, y, r, right' _ _ _ _ s, t, t', q, a, right' _ _ _ _ b⟩
  · rw [if_neg fit] at z; erw [if_neg z] at g; exact g
end Outer
end Paths
namespace Spun
open Paths
variable (S : Spun p128) (x : Names S.Mode) (n : ℕ) (frame : Bytes) (frames : Bool → Bytes)
def ownNames : Names S.Mode := ⟨S.bound, S.guard.bound, S.frame, S.guardFrame, S.describe⟩
def outerAt : Outer (S.modesAt x n) := (S.named x).outer frames n frame S.bareKinds id
variable {S}
theorem formedOnceNamed (F : S.FormedOnce) : (S.named x).FormedOnce := ⟨fun | false => F.1 false | true => F.1 true, F.2⟩
theorem heldAt (made) : let H := held (S.modesAt x n) ((S.outerAt x n frame frames).direct made); let M := S.modesAt (x.stamped (S.tagsOf made)) n
    (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (M.model, M.safeguard, M.modelLink, M.safeguardLink) := by
  have k {W G} {A B : Modes (S.Mode × Tag) W G ℕ} (e : A = B) : (A.model, A.safeguard, A.modelLink, A.safeguardLink) ≍ (B.model, B.safeguard, B.modelLink, B.safeguardLink) := by cases e; rfl
  exact eq_of_heq (k ((S.named x).held_eq n S.bareKinds id made))
theorem bridged (F : S.FormedOnce) (h) : let Y := S.outerAt x n frame frames; let made := Y.make.evaluate h; Y.Bridges (S.sealingAt (x.stamped (S.tagsOf made)) n frame) (Y.stamp made) h :=
  Outer.bridgesOver (Y := S.outerAt x n frame frames) (Guarded.FormedOnce.honest frames n frame S.bareKinds id (formedOnceNamed x F) h) (heldAt x n frame frames _)
theorem cheapOnce (F : S.FormedOnce) (yes : S.passes) (calls : S.calls ≤ 2 ^ 48) : let Y := S.outerAt x n frame frames
    Y.make.asExperimentStep.QueryBound (2 ^ 42) ∧ ∀ made cs files, ((Y.stamp made).paste cs files).asExperimentStep.QueryBound (2 ^ 49) :=
  have : S.index.pieces.length ≤ 2 ^ 47 := by have : S.asks + 2 * S.index.counts.sum ≤ _ := calls; rw [Index.length_pieces]; omega
  ⟨((formedOnceNamed x F).few_make frames).queryBound, fun _ _ _ => (few_le ((formedOnceNamed x F).few_paste frames n frame S.bareKinds id (Pair.passes_named _ _ yes) ..) (show S.index.pieces.length + _ ≤ _ by omega)).queryBound⟩
end Spun
/-- A first step, the bytes under which the provers then run, and what it adds to their files. -/
structure Stamping (Seal Mode : Type) where
  Made : Type
  run : RandomizedOracleAlgorithm Made
  bytes : Made → Seal
  stamp : Made → Paths.Stamp Mode
namespace Final
open Paths
def Seal.stamped (bytes : Seal) (tags : Bool → Bytes) : Seal := { bytes with oneTime := bytes.oneTime ++ tags false, safeguardOneTime := bytes.safeguardOneTime ++ tags true }
namespace PublicFiles
variable (files : PublicFiles) (bytes : Seal)
/-- The bytes that the files hold. -/
def own : Seal := let T := files.schedules; ⟨T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩
/-- The bytes with the tags of these indexes behind the first bytes of the one-time programs. -/
def stamped (made : Stamps) : Seal := bytes.stamped (files.kernel.tagsOf made)
/-- The verifier under keys of the sealed files, over the places of the files. -/
def outerUnder : Outer (files.modesUnder bytes) := files.kernel.outerAt (files.names bytes) bytes.batch.length bytes.indexFrame (files.sealed bytes).onceFrame
/-- **The first step** makes the indexes of the one-time programs, whose tags go behind their first bytes; for sealed files it makes the bytes before. -/
def stamping : Stamping Seal files.Places := ⟨Stamps, files.outer.make.asExperimentStep, files.stamped files.own, files.outer.stamp⟩
def stampingAfter (sealer : RandomizedOracleAlgorithm Seal) : Stamping Seal files.Places :=
  ⟨Seal × Stamps, sealer.bind fun bytes => (files.outerUnder bytes).make.asExperimentStep.bind fun made => .done (bytes, made), fun x => files.stamped x.1 x.2, fun x => (files.outerUnder x.1).stamp x.2⟩
theorem names_stamped (tags) : files.names (bytes.stamped tags) = (files.names bytes).stamped tags := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
theorem names_own : files.names files.own = files.kernel.ownNames := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
theorem opens_stamped (made s w h cs) : (files.sealed (files.stamped bytes made)).Opens s w h cs ↔ (files.sealed bytes).Opens s w h cs := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
variable {files} (formed : files.FormedOnce) (h : Hash)
include formed
theorem bridgedUnder : let Y := files.outerUnder bytes; let made := Y.make.evaluate h; Y.Bridges (files.sealingUnder (files.stamped bytes made)) (Y.stamp made) h := by
  intro Y made
  have k x (e : x = (files.names bytes).stamped (files.kernel.tagsOf made)) : Y.Bridges (files.kernel.sealingAt x bytes.batch.length bytes.indexFrame) (Y.stamp made) h := e ▸ Spun.bridged _ _ _ _ formed.2.1 h
  exact k _ (names_stamped ..)
theorem bridged : let made := files.outer.make.evaluate h; files.outer.Bridges (files.sealingUnder (files.stamped files.own made)) (files.outer.stamp made) h := by
  intro made
  have k x (e : x = files.kernel.ownNames.stamped (files.kernel.tagsOf made)) : files.outer.Bridges (files.kernel.sealingAt x files.schedules.describe.length files.indexFrame) (files.outer.stamp made) h :=
    e ▸ Spun.bridged files.kernel.ownNames _ _ files.onceFrame formed.2.1 h
  exact k _ ((names_stamped ..).trans (congrArg (Names.stamped · _) files.names_own))
theorem cheapUnder (yes : files.Accepted) : (files.outerUnder bytes).make.asExperimentStep.QueryBound (2 ^ 42) ∧ ∀ made cs x, (((files.outerUnder bytes).stamp made).paste cs x).asExperimentStep.QueryBound (2 ^ 49) :=
  Spun.cheapOnce _ _ _ _ formed.2.1 (Proof.checked yes).1.passes (Proof.checked yes).2.1
theorem cheap (yes : files.Accepted) : files.outer.make.asExperimentStep.QueryBound (2 ^ 42) ∧ ∀ made cs x, ((files.outer.stamp made).paste cs x).asExperimentStep.QueryBound (2 ^ 49) :=
  Spun.cheapOnce files.kernel.ownNames files.schedules.describe.length files.indexFrame files.onceFrame formed.2.1 (Proof.checked yes).1.passes (Proof.checked yes).2.1
end PublicFiles
namespace Rooms
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
def Seal.stamped {rooms : Rooms kinds} (bytes : rooms.Seal) (tags : Bool → Bytes) : rooms.Seal := { bytes with oneTime := bytes.oneTime ++ tags false, safeguardOneTime := bytes.safeguardOneTime ++ tags true }
/-- The bytes that the files hold. -/
def own : rooms.Seal := let T room := (rooms.files room).schedules
  ⟨(T 0).model.frame, (T 0).guard.frame, (T 0).model.bound, (T 0).guard.bound, fun room => (T room).describe, fun room => (T room).states, fun room => (T room).indexFrame, none⟩
def stamped (bytes : rooms.Seal) (made : Stamps) : rooms.Seal := bytes.stamped ((rooms.setup 0).kernel.tagsOf made)
section
variable (N : ∀ room, Names (rooms.setup room).Places) (n : rooms.Room → ℕ) (frame : rooms.Room → Bytes) (frames : Bool → Bytes)
def modesBy : Modes (rooms.Places × Tag) rooms.Weights rooms.Safeguard ℕ :=
  { (rooms.setup 0).kernel.modesAt (N 0) (n 0) with Name := ℕ, Proof := ProofFiles, batch m := ((rooms.setup m.1.1).kernel.modesAt (N m.1.1) (n m.1.1)).batch (m.1.2, m.2) }
def sealingBy : Sealing (rooms.modesBy N n) := let X room := (rooms.setup room).kernel.sealingAt (N room) (n room) (frame room)
  ⟨fun m sealed => let own := (X m.1.1).key (m.1.2, m.2) sealed; ⟨own.name, own.shape, own.root, own.rounds⟩, fun m => (X m.1.1).take (m.1.2, m.2), fun places => (X places.1).make places.2⟩
def outerBy : Outer (rooms.modesBy N n) := let first := (rooms.setup 0).kernel.named (N 0); let own (places : rooms.Places) := (rooms.setup places.1).kernel.ownLength
  { inner := rooms.sealingBy N n frame, own m sealed := sealed.take (own m), once m := first.onceAtPacked (own m), take m := first.takePacked frames (own m)
    make := first.makeOnce frames, pack _ sealed made := sealed ++ first.stampsOf made false ++ first.stampsOf made true, keys := first.keysOf, direct := first.directOf }
end
/-- The verifier under keys of the sealed files of all rooms. -/
def outerUnder (bytes : rooms.Seal) : Outer (rooms.modesUnder bytes) := rooms.outerBy (fun room => (rooms.setup room).names (bytes.at room)) (bytes.batch · |>.length) bytes.indexFrame (rooms.sealed bytes 0).onceFrame
def stamping : Stamping rooms.Seal rooms.Places := ⟨Stamps, rooms.outer.make.asExperimentStep, rooms.stamped rooms.own, rooms.outer.stamp⟩
def stampingAfter (sealer : RandomizedOracleAlgorithm rooms.Seal) : Stamping rooms.Seal rooms.Places :=
  ⟨rooms.Seal × Stamps, sealer.bind fun bytes => (rooms.outerUnder bytes).make.asExperimentStep.bind fun made => .done (bytes, made), fun x => rooms.stamped x.1 x.2, fun x => (rooms.outerUnder x.1).stamp x.2⟩
variable {rooms} (formed : rooms.FormedOnce) (h : Hash)
theorem opens_stamped (bytes made s w cs) : (rooms.sealed (rooms.stamped bytes made) 0).Opens s w h cs ↔ (rooms.sealed bytes 0).Opens s w h cs := (rooms.setup 0).opens_stamped (bytes.at 0) made ..
include formed
theorem bridgedBy (N N' n frame frames) (same : ∀ room, (N' room).describe = (N room).describe) : let Y := rooms.outerBy N n frame frames; let made := Y.make.evaluate h
    N' 0 = (N 0).stamped ((rooms.setup 0).kernel.tagsOf made) → Y.Bridges (rooms.sealingBy N' n frame) (Y.stamp made) h := by
  intro Y made first
  have F := (formed.2 0).1.2.1
  have k := Guarded.FormedOnce.honest frames (n 0) (frame 0) (rooms.setup 0).kernel.bareKinds id (Spun.formedOnceNamed (N 0) F) h
  have honest : Y.Honest h made := ⟨fun m _ yes => (Spun.formedOnceNamed (N 0) F).packs _ h (Guarded.unseals_length yes), k.2, k.3⟩
  let M := (rooms.setup 0).kernel.modesAt (N' 0) (n 0)
  have b := Outer.bridgesOver honest (a := M.model) (b := M.safeguard) (c := M.modelLink) (d := M.safeguardLink) (by
    have k x (e : x = (N 0).stamped ((rooms.setup 0).kernel.tagsOf made)) : let H := held (rooms.modesBy N n) (Y.direct made); let A : Modes _ _ _ _ := { rooms.modesBy N n with model := ((rooms.setup 0).kernel.modesAt x (n 0)).model, safeguard := ((rooms.setup 0).kernel.modesAt x (n 0)).safeguard, modelLink := ((rooms.setup 0).kernel.modesAt x (n 0)).modelLink, safeguardLink := ((rooms.setup 0).kernel.modesAt x (n 0)).safeguardLink }
      (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (A.model, A.safeguard, A.modelLink, A.safeguardLink) := by subst e; exact Spun.heldAt (N 0) (n 0) (frame 0) frames made
    exact k _ first)
  let G (d : ∀ room, (rooms.setup room).Places → Bytes) := Y.Bridges ((rooms.sealingBy (fun room => { N room with describe := d room }) n frame).over M.model M.safeguard M.modelLink M.safeguardLink) (Y.stamp made) h
  exact (congrArg G (funext same)).mpr b
theorem bridgedUnder (bytes) : let Y := rooms.outerUnder bytes; let made := Y.make.evaluate h; Y.Bridges (rooms.sealingUnder (rooms.stamped bytes made)) (Y.stamp made) h :=
  bridgedBy formed h _ (fun room => (rooms.setup room).names ((rooms.stamped bytes _).at room)) _ _ _ (fun room => congrArg (·.describe) ((rooms.setup room).names_stamped (bytes.at room) _)) ((rooms.setup 0).names_stamped (bytes.at 0) _)
omit formed h in
theorem outer_eq : (⟨_, rooms.outer⟩ : Σ modes : Modes (rooms.Places × Tag) rooms.Weights rooms.Safeguard ℕ, Outer modes) =
    ⟨_, rooms.outerBy (fun room => (rooms.setup room).kernel.ownNames) (fun room => (rooms.files room).schedules.describe.length) (fun room => (rooms.setup room).indexFrame) (rooms.setup 0).onceFrame⟩ := by
  unfold outer outerBy sealing sealingBy tagged modesBy; rfl
theorem bridged : let made := rooms.outer.make.evaluate h; rooms.outer.Bridges (rooms.sealingUnder (rooms.stamped rooms.own made)) (rooms.outer.stamp made) h := by
  have own (files : PublicFiles) (a b c d) : (files.names { files.own with frame := a, safeguardFrame := b, oneTime := c, safeguardOneTime := d }).describe = files.kernel.describe := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
  have k made := bridgedBy formed h (fun room => (rooms.setup room).kernel.ownNames) (fun room => (rooms.setup room).names ((rooms.stamped rooms.own made).at room)) (fun room => (rooms.files room).schedules.describe.length) (fun room => (rooms.setup room).indexFrame) (rooms.setup 0).onceFrame fun room => own ..
  exact (congrArg (fun Y : Σ modes : Modes (rooms.Places × Tag) rooms.Weights rooms.Safeguard ℕ, Outer modes => let made := Y.2.make.evaluate h; Y.2.Bridges (rooms.sealingUnder (rooms.stamped rooms.own made)) (Y.2.stamp made) h) outer_eq).mpr
    (k _ (((rooms.setup 0).names_stamped (rooms.setup 0).own _).trans (congrArg (Names.stamped · _) (rooms.setup 0).names_own)))
theorem cheapUnder (bytes) : (rooms.outerUnder bytes).make.asExperimentStep.QueryBound (2 ^ 42) ∧ ∀ made cs x, (((rooms.outerUnder bytes).stamp made).paste cs x).asExperimentStep.QueryBound (2 ^ 49) :=
  PublicFiles.cheapUnder (bytes.at 0) (formed.2 0).1 (rooms.setup 0).accepted
theorem cheap : rooms.outer.make.asExperimentStep.QueryBound (2 ^ 42) ∧ ∀ made cs x, ((rooms.outer.stamp made).paste cs x).asExperimentStep.QueryBound (2 ^ 49) :=
  PublicFiles.cheap (formed.2 0).1 (rooms.setup 0).accepted
end Rooms
end Final
end KL
