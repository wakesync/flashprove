-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartValue.lean: three makers of world I with one experiment.
- makerI (keeps the randomness) at the letters startLetters; makerV (keeps a Value: trees cut to their leaves, provers, log); makerS (the same with all salts of the
  commitments drawn afresh, and keeps labels, randomness and salts beside).
- draftLaw_cut: a draft reads the copies inside their leaves. start_value, start_salted: the two equalities of start laws; experiment_salted: so makerI and makerS
  have one experiment.
-/
import Hide.Twin2.MakerI
import Hide.Twin2.ViewBridge
import Hide.Twin2.RenderHeld
import Hide.Twin2.RunBlind
import Hide.Twin2.HeldSalts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {Name Secret Weights Safeguard Verdict : Type}

/-! ## 1. One commitment: the trimmed Held gives the same -/

section
variable [DecidableEq Name] (ω : At → Digest) (secret : ℕ) {part : Committed Name Secret} (hashes : Bytes) {held : Held Name}

theorem heldA_log_trim (like : Like part held) : (labRun ω (heldA secret part hashes held.trim)).2 = (labRun ω (heldA secret part hashes held)).2 := by
  have copy : ∀ j ∈ List.range part.copies, ∀ place < part.copy.2.leaves, (held.trim.copy (j + 1)).2.2 place = (held.copy (j + 1)).2.2 place := fun j m place h => by
    have le : j + 1 ≤ part.copies := List.mem_range.1 m
    simp only [Held.trim, if_pos (And.intro (Nat.le_add_left 1 j) (like.copies ▸ le))]
    exact if_pos (by rw [like.copy _ (Nat.le_add_left ..) le]; exact h)
  have anchor : ∀ place < part.anchor.2.leaves, held.trim.anchor.2.2 place = held.anchor.2.2 place := fun place h => if_pos (by rw [like.anchor]; exact h)
  have roots : ∀ (l : ℕ → Leaves), (((List.range part.copies).map fun j => (labRun ω (buildA (At.copy secret (j + 1)) 0 part.copy.2 (l j))).1).zipIdx.mapM
      fun tree => ask (At.root secret (tree.2 + 1)) (tagged 21 tree.1.root)) =
      (((List.range part.copies).map fun j => (TL.of ω (At.copy secret (j + 1)) 0).root part.copy.2).zipIdx.mapM fun root => ask (At.root secret (root.2 + 1)) (tagged 21 root.1)) := fun l => by
    simp only [List.zipIdx_map, List.mapM_map, labRun_build]; rfl
  simp only [heldA, labRun_bind, labRun_mapM (l := List.range part.copies), roots]
  simp only [labRun_build, TL.log_inside _ _ anchor, List.flatMap_congr fun j m => congrArg (lift (At.copy secret (j + 1)) 0) (TL.log_inside (TL.of ω (At.copy secret (j + 1)) 0) _ (copy j m)),
    labRun_pure]
  rw [(write_blind ω (At.proof secret) held.trim.attempts true part.label _ _ _).2.2]
  rfl

/-- The first attempt is regular, finds its numbers and is kept. -/
structure Played (held : Held Name) : Prop where
  regular : (held.attempts false).2.Regular ([held.anchor, held.sealed].map fun o => (o.1, o.2.1)) 0
  finds : HashCore.Hide.Twin2.Finds ω (At.proof secret false) (heldPlay ω secret held).moves 0
  kept : (heldPlay ω secret held).result.2 = true

def cutBare (leaves : ℕ) (b : Bare) : Bare := { b with trees := fun copy => (b.trees copy).map (cutTree leaves) }

theorem heldA_cut_trim (like : Like part held) (played : Played ω secret held.trim) :
    cutBare part.copy.2.leaves (bare (labRun ω (heldA secret part hashes held.trim)).1) = cutBare part.copy.2.leaves (bare (labRun ω (heldA secret part hashes held)).1) := by
  have same := heldPlay_trim ω secret (held := held) played.regular
  have a := (held_replay ω secret hashes like.trim played.finds played.kept).1
  have b := (held_replay ω secret hashes like (same ▸ played.finds) (same ▸ played.kept)).1
  rw [same, heldProof_trim ω secret hashes like played.regular] at a
  have w := a.weights.trans b.weights.symm
  simp only [cutBare, bare, Bare.mk.injEq]
  refine ⟨a.commitment.trans b.commitment.symm, w, funext fun c => (a.names c).trans (b.names c).symm, funext fun c => by rw [a.statement, b.statement, w],
    funext fun c => ?_, funext fun c => (a.data c).trans (b.data c).symm⟩
  simp only [heldA, labRun_bind, labRun_pure, labRun_mapM (l := List.range part.copies), List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : c - 1 < part.copies
  · simp only [List.getElem?_range h, Option.map_some, Option.getD_some]
    refine congrArg (fun t => [t]) (cut_build ω _ 0 _ fun place lt => ?_)
    have le : c - 1 + 1 ≤ part.copies := h
    simp only [Held.trim, if_pos (And.intro (Nat.le_add_left 1 (c - 1)) (like.copies ▸ le))]
    exact if_pos (by rw [like.copy _ (Nat.le_add_left ..) le]; exact lt)
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl
end

/-! ## 2. Both commitments -/

section
variable (protocol : Protocol Weights Safeguard Verdict)

/-- bothA over a list of Held. -/
def bothHeld (helds : List (Held protocol.Name)) (hashes : Bytes × Bytes) : Addr At (Release protocol.Name × Release protocol.Name) := do
  pure (← helds[0]?.elim (pure {}) (heldA 0 protocol.model hashes.1), ← protocol.safeguard.elim (pure {}) fun part => helds[1]?.elim (pure {}) (heldA 1 part hashes.2))

def anchorShapes (secret : ℕ) : TreeShape := if secret = 0 then protocol.model.anchor.2 else (protocol.safeguard.map (·.anchor.2)).getD protocol.model.anchor.2

/-- The trees, opened inside their leaves only. -/
def cutKept (kept : Kept) : Kept :=
  { kept with
    model := cutBare (copyShape protocol 0).leaves kept.model
    safeguard :=
      { kept.safeguard with
        trees := fun number => if kept.model.trees number = [] then kept.safeguard.trees number else (kept.safeguard.trees number).map (cutTree (copyShape protocol 1).leaves) } }

theorem both_trim (committers : protocol.Committers) (string : List Bytes) (hashes : Bytes × Bytes) (ω : At → Digest) :
    let helds := (committers.held string (coinsOf (anchorShapes protocol) ω)).map Held.trim
    (labRun ω (bothA protocol committers string hashes)).2 = (labRun ω (bothHeld protocol helds hashes)).2 ∧
    ((∀ entry ∈ helds.zipIdx, Played ω entry.2 entry.1) → cutKept protocol (keptOf (labRun ω (bothA protocol committers string hashes)).1 string hashes) =
      cutKept protocol (keptOf (labRun ω (bothHeld protocol helds hashes)).1 string hashes)) := by
  obtain ⟨model, safeguard⟩ := committers
  have m := release_held ω 0 protocol.model hashes.1 string model (shape := anchorShapes protocol) rfl
  have one : ∀ (h : Held protocol.Name) copy, (bare (labRun ω (heldA 0 protocol.model hashes.1 h)).1).trees copy ≠ [] := fun h copy => by
    simp only [heldA, labRun_bind, labRun_pure, bare, List.map_cons]; exact List.cons_ne_nil _ _
  simp only [bothA, bothHeld, Protocol.Committers.held, labRun_bind, labRun_pure, m, List.map_cons, List.getElem?_cons_zero, Option.elim_some, List.getElem?_cons_succ,
    heldA_log_trim ω 0 hashes.1 (like_held ..), cutKept, keptOf, if_neg (one _ _), List.zipIdx_cons, List.forall_mem_cons]
  have shapes : ∀ part, protocol.safeguard = some part → anchorShapes protocol 1 = part.anchor.2 ∧ copyShape protocol 1 = part.copy.2 := fun part e => by
    simp [anchorShapes, copyShape, e]
  generalize anchorShapes protocol = shape at shapes ⊢
  generalize copyShape protocol 1 = shape' at shapes ⊢
  revert safeguard shapes
  generalize protocol.safeguard = o
  intro safeguard shapes
  cases o with
  | none => exact ⟨rfl, fun played => by rw [show (copyShape protocol 0).leaves = protocol.model.copy.2.leaves from rfl, heldA_cut_trim ω 0 hashes.1 (like_held ..) played.1]; rfl⟩
  | some part =>
    have s := release_held ω 1 part hashes.2 string (safeguard part rfl) (shape := shape) (shapes part rfl).1
    simp only [Option.pelim_some, Option.elim_some, List.map_cons, List.getElem?_cons_zero, s, heldA_log_trim ω 1 hashes.2 (like_held ..), true_and, (shapes part rfl).2]
    intro played
    have c := heldA_cut_trim ω 1 hashes.2 (like_held part string (safeguard part rfl) _) (played.2 _ List.mem_cons_self)
    rw [show (copyShape protocol 0).leaves = protocol.model.copy.2.leaves from rfl, heldA_cut_trim ω 0 hashes.1 (like_held ..) played.1]
    exact congrArg (fun b => Kept.mk _ b _ _) c.symm

/-- Names files, statements and data of the copies 1 to n only. -/
def rangedBare (n : ℕ) (b : Bare) : Bare :=
  { b with
    namesFile := fun c => if 1 ≤ c ∧ c ≤ n then b.namesFile c else []
    statement := fun c => if 1 ≤ c ∧ c ≤ n then b.statement c else pure []
    data := fun c => if 1 ≤ c ∧ c ≤ n then b.data c else ([], []) }

def ranged (n : ℕ) (kept : Kept) : Kept := { kept with model := rangedBare n kept.model, safeguard := rangedBare n kept.safeguard }

omit protocol in
theorem published_ranged (n : ℕ) (kept : Kept) : published n (ranged n kept) = published n kept :=
  congrArg (Prod.mk _) (List.map_congr_left fun c m => by
    have := List.mem_range'_1.1 m
    simp only [ranged, rangedBare, if_pos (show 1 ≤ c ∧ c ≤ n by omega)])

/-- The trees of a batch, cut, open alike where the moves stay inside. -/
theorem cut_alike {other : Protocol Weights Safeguard Verdict} (same : ∀ s, (copyShape other s).leaves = (copyShape protocol s).leaves) (kept : Kept) (copy : ℕ) {moves : List (Move protocol.Name)}
    (inside : ∀ secret, ∀ place ∈ copyOpened protocol moves secret, place < (copyShape protocol secret).leaves) {names places marked found} (m : .answer names places marked found ∈ moves) :
    OpenAlike (((cutKept other kept).model.trees copy).map ((copyNames protocol).1, ·) ++ ((cutKept other kept).safeguard.trees copy).map ((copyNames protocol).2, ·))
      ((kept.model.trees copy).map ((copyNames protocol).1, ·) ++ (kept.safeguard.trees copy).map ((copyNames protocol).2, ·)) names places := fun name n => by
  have opens : ∀ p ∈ places, p ∈ FlashProve.Compiler.opened moves name := fun p mp => List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, m, by simpa [n] using mp⟩)
  have first : ∀ (a : protocol.Name) (l : List Tree) (rest : List (protocol.Name × Tree)), (l.map (a, ·) ++ rest).lookup name =
      if name = a ∧ l ≠ [] then l.head? else rest.lookup name := fun a l rest => by
    induction l with
    | nil => simp
    | cons t l ih =>
      by_cases e : name = a
      · simp [e]
      · simp [List.lookup_cons, beq_false_of_ne e, e] at ih ⊢; exact ih
  have cut : ∀ (k : ℕ) (l : List Tree), (∀ p ∈ places, p < k) → (l.map (cutTree k)).head?.map (·.opening places) = l.head?.map (·.opening places) := fun k l h => by
    cases l with
    | nil => rfl
    | cons t l => exact congrArg some (if_pos h)
  have last := fun a l => (congrArg (List.lookup name) (List.append_nil _).symm).trans (first a l [])
  simp only [first, last, cutKept, cutBare, ne_eq, List.map_eq_nil_iff, same]
  by_cases e : name = (copyNames protocol).1 ∧ ¬ kept.model.trees copy = []
  · rw [if_pos e, if_pos e]
    exact cut _ _ fun p mp => inside 0 p (show p ∈ FlashProve.Compiler.opened moves (copyNames protocol).1 from e.1 ▸ opens p mp)
  · rw [if_neg e, if_neg e]
    by_cases z : kept.model.trees copy = []
    · rw [if_pos z]
    · simp only [if_neg z, List.map_eq_nil_iff]
      split_ifs with h
      · exact cut _ _ fun p mp => inside 1 p (by
          have ne : ¬ (copyNames protocol).2 = (copyNames protocol).1 := fun q => e ⟨h.1.trans q, z⟩
          simp only [copyOpened, one_ne_zero, if_false, openedSecond, if_neg ne]; exact h.1 ▸ opens p mp)
      · rfl
end

/-! ## 3. The makers -/

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

def Value.cut (other : Protocol T.Weights Safeguard Verdict) (value : Value protocol Tape) : Value protocol Tape := { value with kept := ranged other.model.copies (cutKept other value.kept) }

theorem draftLaw_trees (S v side) (value : Value protocol Tape) (batch : Batch T.Mode) {other : Protocol T.Weights Safeguard Verdict}
    (same : ∀ s, (copyShape other s).leaves = (copyShape (protocol batch.mode) s).leaves) :
    draftLaw honest S v side { value with kept := cutKept other value.kept } batch = draftLaw honest S v side value batch := by
  refine congrArg (PMF.bind _) (funext fun seated => congrArg (PMF.bind _) (funext fun told => congrArg (PMF.bind _) (funext fun drawn => congrArg (PMF.map · _) (funext fun ω => ?_))))
  have log : ∀ st, (draftRun batch.mode (cutKept other value.kept) seated.1 drawn ω st).2 = (draftRun batch.mode value.kept seated.1 drawn ω st).2 := fun st => by
    simp only [draftRun, draftA, labRun_bind, labRun_pure]
    rw [(write_blind ω _ _ false _ _ _ _).2.2]; rfl
  have ok : DraftOk S v batch.mode (cutKept other value.kept) seated.1 drawn ω ↔ DraftOk S v batch.mode value.kept seated.1 drawn ω := by
    simp only [DraftOk, log]; rfl
  refine if_ctx_congr (and_congr ok Iff.rfl) (fun h => ?_) fun _ => rfl
  have run : ∀ st, draftRun batch.mode (cutKept other value.kept) seated.1 drawn ω st = draftRun batch.mode value.kept seated.1 drawn ω st := fun st => by
    simp only [draftRun, draftA, labRun_bind, labRun_pure]
    erw [write_inside ω (fun _ => Bd.proof) _ _ _ [] h.1.2.2.2.1 fun _ _ _ _ m => cut_alike _ same value.kept seated.1.copy h.1.2.2.2.2.1 m]
    rfl
  simp only [draftFiled, run]
  rfl

theorem draftLaw_ranged (S v side) (value : Value protocol Tape) (batch : Batch T.Mode) :
    draftLaw honest S v side { value with kept := ranged (protocol batch.mode).model.copies value.kept } batch = draftLaw honest S v side value batch := by
  refine congrArg (PMF.bind _) (funext fun seated => congrArg (PMF.bind _) (funext fun told => congrArg (PMF.bind _) (funext fun drawn => congrArg (PMF.map · _) (funext fun ω => ?_))))
  by_cases inside : 1 ≤ seated.1.copy ∧ seated.1.copy ≤ (protocol batch.mode).model.copies
  · have play : draftPlay (protocol batch.mode) (ranged (protocol batch.mode).model.copies value.kept) seated.1 ω = draftPlay (protocol batch.mode) value.kept seated.1 ω := by
      simp only [draftPlay, ranged, rangedBare, if_pos inside]
    have run : ∀ st, draftRun batch.mode (ranged (protocol batch.mode).model.copies value.kept) seated.1 drawn ω st = draftRun batch.mode value.kept seated.1 drawn ω st := fun st => by
      simp only [draftRun, draftA, ranged, rangedBare, if_pos inside]
    have heads : statementsOf (ranged (protocol batch.mode).model.copies value.kept) seated.1.copy = statementsOf value.kept seated.1.copy := by
      simp only [statementsOf, ranged, rangedBare, if_pos inside]
    have cls : draftClass (protocol batch.mode) (ranged (protocol batch.mode).model.copies value.kept) seated.1 ω = draftClass (protocol batch.mode) value.kept seated.1 ω :=
      funext fun a => by cases a <;> simp only [draftClass, play]
    simp only [DraftOk, draftFiled, play, run, heads, cls]
  · rw [if_neg fun h => inside ⟨h.1.1, h.1.2.1⟩, if_neg fun h => inside ⟨h.1.1, h.1.2.1⟩]

/-- **A draft reads the copies 1 to "copies", inside their leaves.** -/
theorem draftLaw_cut (S v side) (value : Value protocol Tape) (batch : Batch T.Mode) {other : Protocol T.Weights Safeguard Verdict}
    (same : ∀ s, (copyShape other s).leaves = (copyShape (protocol batch.mode) s).leaves) (copies : other.model.copies = (protocol batch.mode).model.copies) :
    draftLaw honest S v side (value.cut other) batch = draftLaw honest S v side value batch := by
  rw [Value.cut, copies]
  exact (draftLaw_ranged honest S v side { value with kept := cutKept other value.kept } batch).trans (draftLaw_trees honest S v side value batch same)

/-- What the start and all drafts read of the randomness, at the coins of the labels. -/
abbrev Holds' : Type := List (Held (protocol honest.first).Name) × ∀ mode, Tape mode → List (List Token × List Token) → (protocol mode).Prover

def coinsAt (ω : At → Digest) : ℕ → SetupCoins := coinsOf (anchorShapes (protocol honest.first)) ω

def heldOf (secrets : Secrets) (string : List Bytes) (ω : At → Digest) (randomness : T.Randomness) : Holds' honest :=
  ((honest.held honest.first secrets string (coinsAt honest ω) randomness).map Held.trim, (honest.strategy · secrets randomness))

def classOf (ω : At → Digest) (helds : List (Held (protocol honest.first).Name)) : At → Class := startClass (helds[·]?) fun secret => tossesAt ω (At.proof secret false)

/-- The start as a file, from what is held. -/
def startFiledV (string : List Bytes) (ω : At → Digest) (x : Holds' honest) (hashes : Bytes × Bytes) : Filed (Commitment × List ProofFiles × Value protocol Tape) :=
  let out := labRun ω (bothHeld (protocol honest.first) x.1 hashes)
  let kept := ranged (protocol honest.first).model.copies (cutKept (protocol honest.first) (keptOf out.1 string hashes))
  { result := ((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2, ⟨kept, x.2, out.2⟩)
    now := logEntries (out.2.filter fun e => classOf honest ω x.1 e.1 = .now)
    shut := logEntries (out.2.filter fun e => ¬ classOf honest ω x.1 e.1 = .now) }

variable (S : Finset At) (S' : T.Mode → Finset Bd) (v : BitString → Option Digest) (ok : (At → Digest) → List (Held (protocol honest.first).Name) → Prop)
  (secrets : Secrets) (string : List Bytes) (side : Side protocol Report)

def fileV (ω : At → Digest) (x : Holds' honest) : Option (Alg (Filed (Commitment × List ProofFiles × Value protocol Tape))) :=
  if ok ω x.1 then some ((preOf (protocol honest.first)).withValues v >>= fun hashes => pure (startFiledV honest string ω x hashes)) else none

/-- **The cut of the start**: each first attempt is regular, finds its numbers and is kept. -/
def startOk (ω : At → Digest) (helds : List (Held (protocol honest.first).Name)) : Prop := ∀ entry ∈ helds.zipIdx, Played ω entry.2 entry.1

/-- The letters of makerI: cut and classes read the trimmed Held. -/
def startLetters : Letters T := ⟨S, S', v, fun r ω => ok ω (heldOf honest secrets string ω r).1, fun r ω => classOf honest ω (heldOf honest secrets string ω r).1⟩

def makerV : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report where
  Kept := Value protocol Tape
  start := (lawOf honest.sample).bind fun r => (labLaw S).map fun ω => fileV honest v ok string ω (heldOf honest secrets string ω r)
  draft value batch := draftLaw honest S' v side value batch

/-- The salts of both commitments. -/
abbrev Salts2 : Type := (HeldKey → Bytes) × (HeldKey → Bytes)

def saltsLaw (keys : List HeldKey) : PMF Salts2 := (draws (lawOf (drawBytes 32)) keys).bind fun a => (draws (lawOf (drawBytes 32)) keys).map (a, ·)

def saltBoth (keys : List HeldKey) (σ : Salts2) (x : Holds' honest) : Holds' honest := ((x.1.modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2), x.2)

variable (keys : List HeldKey)

/-- The maker with fresh salts. It keeps labels, randomness and salts beside the value. -/
def makerS : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report where
  Kept := ((At → Digest) × T.Randomness × Salts2) × Value protocol Tape
  start := (labLaw S).bind fun ω => (lawOf honest.sample).bind fun r => (saltsLaw keys).bind fun σ =>
    mapFile (fun x => (x.1, x.2.1, (ω, r, σ), x.2.2)) (PMF.pure (fileV honest v ok string ω (saltBoth honest keys σ (heldOf honest secrets string ω r))))
  draft k batch := draftLaw honest S' v side k.2 batch

theorem start_value (played : ∀ ω helds, ok ω helds → ∀ entry ∈ helds.zipIdx, Played ω entry.2 entry.1) :
    mapFile (fun x => (x.1, x.2.1, (valueOf honest secrets x.2.2).cut (protocol honest.first))) (honest.makerI (startLetters honest S S' v ok secrets string) secrets string side).start =
      (makerV honest S S' v ok secrets string side).start := by
  refine (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun r => (PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun ω => ?_))))
  simp only [Function.comp, startLetters, fileV]
  split_ifs with h
  · refine congrArg some ((DOA.bind_assoc _ _ _).trans (congrArg _ (funext fun hashes => congrArg DeterministicOracleAlgorithm.done ?_)))
    obtain ⟨log, kept⟩ := both_trim (protocol honest.first) (honest.committers honest.first secrets r) string hashes ω
    have kept := kept (played ω _ h)
    simp only [startFiled, startFiledV, startRun, valueOf, Value.cut, log, kept, published_ranged]
    rw [show published _ (keptOf _ string hashes) = published _ (cutKept (protocol honest.first) (keptOf _ string hashes)) from rfl, kept]
    rfl
  · rfl

theorem start_salted {admits sizes} (form : honest.Form admits sizes) (nodup : keys.Nodup) :
    mapFile (fun x => (x.1, x.2.1, x.2.2.2)) (makerS honest S S' v ok secrets string side keys).start = (makerV honest S S' v ok secrets string side).start := by
  have back : ∀ (a : (At → Digest) × T.Randomness × Salts2) (o : Option (Alg (Filed (Commitment × List ProofFiles × Value protocol Tape)))),
      mapFile (fun x => (x.1, x.2.1, x.2.2.2)) (mapFile (fun x => (x.1, x.2.1, a, x.2.2)) (PMF.pure o)) = PMF.pure o := fun a o => by
    simp only [mapFile, PMF.pure_map]
    cases o with
    | none => rfl
    | some p => exact congrArg (PMF.pure ∘ some) ((DOA.bind_assoc _ _ p).trans (DOA.bind_done p))
  have stable : ∀ ω, ((lawOf honest.sample).map (heldOf honest secrets string ω)).bind (fun x => (saltsLaw keys).map fun σ => saltBoth honest keys σ x) =
      (lawOf honest.sample).map (heldOf honest secrets string ω) := fun ω => by
    have each := fun i => held_stable (p := (lawOf honest.sample).map (heldOf honest secrets string ω)) i nodup fun replace r =>
      FreshIn.stable (form.saltsOffline secrets string (coinsAt honest ω) i replace r)
    refine Eq.trans (congrArg (PMF.bind _) (funext fun x => ?_)) ((each 0).then (each 1)).law
    simp only [saltsLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl
  simp only [makerS, makerV]
  rw [show ∀ (f : T.Randomness → (At → Digest) → Option (Alg (Filed (Commitment × List ProofFiles × Value protocol Tape)))),
    ((lawOf honest.sample).bind fun r => (labLaw S).map (f r)) = (labLaw S).bind fun ω => (lawOf honest.sample).map (f · ω) from fun f => PMF.bind_comm _ _ _]
  refine (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun ω => ?_))
  have := congrArg (PMF.map (fileV honest v ok string ω)) (stable ω)
  rw [PMF.map_comp, PMF.bind_map, PMF.map_bind] at this
  refine Eq.trans ((PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun r => (PMF.map_bind _ _ _).trans ?_))) this
  rw [Function.comp, PMF.map_comp]
  exact congrArg (PMF.bind _) (funext fun σ => back _ _)

/-- **makerI and the maker with fresh salts have one experiment.** -/
theorem experiment_salted {admits sizes} (form : honest.Form admits sizes) (nodup : keys.Nodup) (played : ∀ ω helds, ok ω helds → ∀ entry ∈ helds.zipIdx, Played ω entry.2 entry.1)
    {verdictOf : Report → Option Verdict} (drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report verdictOf) (programmed table slotsOf slots scheduler adversary n) :
    (draftedI drafter programmed (honest.makerI (startLetters honest S S' v ok secrets string) secrets string side) table slotsOf slots).experiment scheduler adversary n =
      (draftedI drafter programmed (makerS honest S S' v ok secrets string side keys) table slotsOf slots).experiment scheduler adversary n := by
  refine (draftedI_image drafter programmed (M' := honest.makerI (startLetters honest S S' v ok secrets string) secrets string side) (M := makerV honest S S' v ok secrets string side)
    (fun k => (valueOf honest secrets k).cut (protocol honest.first)) (start_value honest S S' v ok secrets string side played) (fun k b => ?_) ..).trans
    (draftedI_image drafter programmed (M' := makerS honest S S' v ok secrets string side keys) (M := makerV honest S S' v ok secrets string side) (·.2) (start_salted honest S S' v ok secrets string side keys form nodup) (fun _ _ => rfl) ..).symm
  have one := form.oneRelease b.mode secrets k.randomness
  exact (draftLaw_cut honest S' v side _ b (fun s => (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => (copyShape x.1 s).leaves) one).symm)
    (congrArg (·.1.model.copies) one).symm).symm

end FlashProve.Compiler.Twin2
