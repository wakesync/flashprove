-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalCommitKey.lean: each commitment has a commit key. Commit, checks and extractor read it alone, and frame and first bytes fix it. -/
import KL.CommitKey
import KL.FinalAny
import KL.FinalRooms
namespace KL.Cards
open KL.Klv KL.Bridge KL.Ends
/-- The readings fix the safeguard's format. After fixed_read. -/
theorem shaped_read {T T' : Papers} {laid laid'} (read : reading T laid false = reading T' laid' false) (ending : laid.lineup.afar = laid'.lineup.afar) (read' : reading T laid true = reading T' laid' true) :
    (pairMeaning T laid).Shaped = (pairMeaning T' laid').Shaped := by
  obtain ⟨⟨-, -, -, -, o, -⟩, u⟩ := Layout.bytes_apart read
  simp only [Bool.false_eq_true, if_false] at o u
  have n : laid.laid.length = laid'.laid.length := by simpa [Layout.only] using congrArg List.length o
  obtain ⟨⟨-, -, -, -, o, -⟩, q⟩ := Layout.bytes_apart read'
  simp only [if_true] at o q
  exact Guards.congr o (.trans (by rw [guarding, pairAt, Setup.members, n, (asked_inj q).1]; exact guarding_core (drawing_core u ending)) (congrArg (guardingAt _) (congrArg rawSizes o)))
end KL.Cards
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
noncomputable section
def PublicFiles.modelKey (files : PublicFiles) : CommitKey := .of files.schedules files.meaning false
def PublicFiles.safeguardKey (files : PublicFiles) : CommitKey := .of files.schedules files.meaning true
theorem Proof.keyed (setup : Setup) : (setup.schedules.guarded setup.meaning).passes := by
  have := (checked setup.accepted).1.passes; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> exact this
theorem Proof.commit_at {S} {part part' : Committed ℕ S} (e : part = part') {pieces s r r₁ r' h} (same : r ≍ r₁) (leaf : part'.leaf ((drawString pieces).evaluate h) s r₁ = part'.leaf [] s r')
    (answer : part'.answer ((drawString pieces).evaluate h) s r₁ = part'.answer [] s r') : (part.commit pieces s r).evaluate h = (part'.commit [] s r').evaluate h := by
  subst e; cases same
  have z : (drawString []).evaluate h = [] := rfl
  have sealed : part.sealLeaf ((drawString pieces).evaluate h) s r = part.sealLeaf [] s r' := by funext _ _ _; simp only [Committed.sealLeaf, answer]
  simp only [Committed.commit, evaluate_bind, z, leaf, sealed]

/-- **The model's commitment reads its key alone.** The compiled parts are those of the key; so are the commitment, the checks of the one-time file and of links at any public string, and the extractor. -/
theorem modelReadsItsKey (setup : Setup) : let part : CommitKey.Part setup.Weights := setup.modelKey.model
    (setup.protocols.model = part.committed ∧ setup.protocols.modelLink = part.link) ∧ setup.extractor = part.extractor ∧
    (∀ hash weights (randomness : (List ℕ → ZMod p128) × Salts), (setup.commit weights randomness).evaluate hash = ((part.commit weights randomness).underRule endRule).evaluate hash) ∧
    ∀ string linking commitment file, (setup.protocols.model.via setup.protocols.modelLink linking).first string commitment file none = part.check linking commitment file := by
  have k := CommitKey.of_model (Proof.keyed setup)
  have a : setup.protocols.model = setup.modelKey.model.committed := congrArg (·.committed) k
  have b : setup.protocols.modelLink = setup.modelKey.model.link := congrArg (·.link) k
  refine ⟨⟨a, b⟩, congrArg (·.extractor) k, fun h w r => ?_, fun s l c f => by rw [a, b]; exact (CommitKey.model_deaf _).check ..⟩
  rw [PublicFiles.commit, evaluate_underRule, evaluate_underRule]; exact Proof.commit_at a (r₁ := r) (.trans (b := r) .rfl .rfl) rfl rfl
/-- **So does the safeguard's.** The committer's last rows may be chosen by the string; the commitment is the key's with the rows so chosen. -/
theorem safeguardReadsItsKey (setup : Setup) : let part : CommitKey.Part setup.Safeguard := setup.safeguardKey.safeguard
    (setup.safeguardPart = part.committed ∧ setup.protocols.safeguardLink = part.link) ∧ setup.safeguardExtractor = part.extractor ∧
    (∀ hash safeguard (tail : List ℕ → ZMod p128) (rows : List Bytes → List ℕ → ZMod p128) (salts : Salts), (setup.commitSafeguard safeguard ((tail, rows), salts)).evaluate hash =
      ((part.commit safeguard ((tail, fun _ => rows ((drawString setup.protocols.randomString).evaluate (endRule.on hash))), salts)).underRule endRule).evaluate hash) ∧
    ∀ string linking commitment file, (setup.safeguardPart.via setup.protocols.safeguardLink linking).first string commitment file none = part.check linking commitment file := by
  have k := CommitKey.of_safeguard (Proof.keyed setup) (Proof.unfed setup)
  have a : setup.safeguardPart = setup.safeguardKey.safeguard.committed := congrArg (·.committed) k
  have b : setup.protocols.safeguardLink = setup.safeguardKey.safeguard.link := congrArg (·.link) k
  refine ⟨⟨a, b⟩, congrArg (·.extractor) k, fun h w τ r x => ?_, fun s l c f => by rw [a, b]; exact (CommitKey.safeguard_deaf _).check ..⟩
  rw [PublicFiles.commitSafeguard, evaluate_underRule, evaluate_underRule]; exact Proof.commit_at a (r₁ := ((τ, r), x)) (.trans (b := ((τ, r), x)) .rfl .rfl) rfl rfl
theorem Proof.key_ext {T T' : Papers} {M M' : Meaning} (g : Bool) (h : (CommitKey.of T M g).half = (CommitKey.of T' M' g).half) (k : (CommitKey.of T M g).kinds = (CommitKey.of T' M' g).kinds) (s : g → T.index.spare = T'.index.spare)
    (f : (g = false → M.Format = M'.Format) ∧ (g → M.Shaped = M'.Shaped)) : CommitKey.of T M g = .of T' M' g := by
  cases g <;> simp only [CommitKey.of] at h k ⊢; exacts [by rw [k, h, f.1 rfl], by rw [k, h, s rfl, f.2 rfl]]
theorem Proof.key_parts (T : Papers) (M : Meaning) (g : Bool) : (CommitKey.of T M g).half = (bif g then T.guard else T.model) ∧ (CommitKey.of T M g).kinds = drawnKinds T.kinds (Bridge.movesOf (bif g then T.guard else T.model)) ∧
    (CommitKey.of T M g).spare = bif g then T.index.spare else 0 := by cases g <;> exact ⟨rfl, rfl, rfl⟩
/-- **All rooms have one pair of commit keys**, whatever their indexes, slots and lengths. -/
theorem Rooms.oneKey {shared} (rooms : Rooms shared) (room) : (rooms.setup room).modelKey = (rooms.setup 0).modelKey ∧ (rooms.setup room).safeguardKey = (rooms.setup 0).safeguardKey := by
  have h := rooms.alike room; have k := (h.secrets (rooms.settings room) (shared room) (shared (0 : rooms.Room))).2; have d := Papers.once_kinds h.programs h.matrices
  have one (g : Bool) : CommitKey.of (rooms.files room).schedules (PublicFiles.meaning ⟨_, _, shared room⟩) g = .of (rooms.files 0).schedules (PublicFiles.meaning ⟨_, _, shared (0 : rooms.Room)⟩) g :=
    Final.Proof.key_ext g (by rw [(Final.Proof.key_parts ..).1, (Final.Proof.key_parts ..).1, h.programs.1, h.programs.2.1]) (by rw [(Final.Proof.key_parts ..).2.1, (Final.Proof.key_parts ..).2.1, h.programs.1, h.programs.2.1]; cases g; exacts [d.1, d.2])
      (fun _ => (congrArg (·.spare) h.programs.2.2 :)) ⟨fun _ => k.1, fun _ => k.2⟩
  exact ⟨one false, one true⟩
/-- **Frame and first bytes fix the key** (modelKey, safeguardKey), short of a collision: programs, data, code, sizes and kinds of matrices; and without further settings the format too (for the safeguard: beside one reading of the weights and one ending). -/
theorem bytesFixTheKey {setup other : Setup} {pin texts statement tokens pin' texts' statement' tokens'} (read : setup.Read pin texts statement tokens) (read' : other.Read pin' texts' statement' tokens') (guard : Bool) :
    let key (files : PublicFiles) := CommitKey.of files.schedules files.meaning guard; let part := guard.toNat
    let bytes texts (schedules : Papers) := firstBytes texts part schedules.kinds (programsOf schedules part) (tapesAt schedules part) (keyedAt schedules part)
    let Apart one another := hexDigest one = hexDigest another → one = another; let Each one another := digests one = digests another → one = another
    (key setup).half.frame = (key other).half.frame → (key setup).half.bound = (key other).half.bound → Apart (reading setup.schedules setup.layout guard) (reading other.schedules other.layout guard) →
    Apart (bytes texts setup.schedules) (bytes texts' other.schedules) → Each ((rolesOf part).map texts).reduceOption ((rolesOf part).map texts').reduceOption → Each (tapesAt setup.schedules part).eraseDups (tapesAt other.schedules part).eraseDups →
    ((key setup).half = (key other).half ∧ (key setup).kinds = (key other).kinds ∧ (key setup).spare = (key other).spare) ∧
    (setup.further = none → other.further = none → (guard → reading setup.schedules setup.layout false = reading other.schedules other.layout false ∧ setup.ending = other.ending) → key setup = key other) := by
  intro key part bytes _ _
  simp only [key, Proof.key_parts]
  intro frame bound a b c d
  replace a := a (tied_eq (Proof.tie setup) (Proof.tie other) guard (by cases guard <;> exact frame))
  have k := first_fixed (Proof.first read) (Proof.first read') (part := part) (by cases guard <;> decide) (by cases guard <;> exact bound) b c d
  obtain ⟨⟨s1, s2, s3, -, o, -⟩, q⟩ := Layout.bytes_apart a
  let H (T : Papers) := bif guard then T.guard else T.model
  have h : H setup.schedules = H other.schedules := by
    have := congrArg (fun h : Half => { h with frame := (H other.schedules).frame, bound := (H other.schedules).bound }) (half_eq read.read.1 read'.read.1 guard k.1 (by cases guard <;> exact k.2.2.2) (by cases guard <;> exact k.2.2.1) (Prod.ext s1 (Prod.ext s2 s3)))
    refine .trans ?_ (this.trans (by cases guard <;> rfl)); rw [← show (H setup.schedules).frame = _ from frame, ← show (H setup.schedules).bound = _ from bound]; cases guard <;> rfl
  have kinds : drawnKinds setup.schedules.kinds (Bridge.movesOf (H setup.schedules)) = drawnKinds other.schedules.kinds (Bridge.movesOf (H other.schedules)) := by cases guard <;> exact k.2.1
  have spare (e : guard = true) : setup.schedules.index.spare = other.schedules.index.spare := by subst e; exact (asked_inj q).2
  refine ⟨⟨h, kinds, by cases guard; exacts [rfl, spare rfl]⟩, fun x y r => ?_⟩
  have m (s : Setup) (e : s.further = none) : s.meaning = pairMeaning s.schedules s.layout := by rw [PublicFiles.meaning, e]
  refine Proof.key_ext guard (by rw [(Proof.key_parts ..).1, (Proof.key_parts ..).1]; exact h) (by rw [(Proof.key_parts ..).2.1, (Proof.key_parts ..).2.1]; exact kinds) spare ?_
  rw [m _ x, m _ y]; exact ⟨fun e => (Cards.format_read (e ▸ a)).1, fun e => Cards.shaped_read (r e).1 (r e).2 (e ▸ a)⟩
end
end KL.Final
