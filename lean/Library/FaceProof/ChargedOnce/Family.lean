-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Family.lean: one family for all modes and the links; what the proof of a batch at a mode shows and costs there.
-/
import Face.ChargedOnce
import FaceProof.TieLinks.Side
import FaceProof.IopSound

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Mode Weights Safeguard Verdict : Type} {modes : Modes Mode Weights Safeguard Verdict} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard}
  {goal : ∀ mode, (modes.at mode).Goal} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields : ℕ} {h : Hash} {L H : Log}

/-- sealed_stable, with the place of the reply asked of sealed requests only. -/
theorem sealed_stable_of {X : Bytes → List Dig} {form : PromptForm} {Fits : List Token → Prop} {slots n : ℕ} {root : Dig} (good : Good X H) (s : L <:+ H) (m : root ∈ seen X L)
    (six : ∀ salt reply prompt e, salt.length = 40 → e.masks.length = n → Fits prompt → reply ∈ X (sealInput form salt reply prompt e)) :
    sealedAt form Fits slots n H root = sealedAt form Fits slots n L root := by
  have : SealedAt form Fits slots n H root = SealedAt form Fits slots n L root := by
    funext slot e
    refine propext (exists_congr fun prompt => and_congr_right fun w => and_congr_right fun lm => exists₄_congr fun v y salt reply =>
      and_congr_right fun l => ?_)
    rw [good.down_stable s m]
    refine and_congr_right fun d => ?_
    rw [good.pre_stable s (down_seen m d)]
    refine and_congr_right fun p => ?_
    rw [good.pre_stable s (seen_place (pre_some p) (name_mem y))]
    refine and_congr_right fun q => ?_
    unfold behind
    rw [good.pre_stable s (seen_place (pre_some q) (extra_mem (six _ _ _ _ l lm w.1.2.1))),
      good.pre_stable s (seen_place (pre_some p) (digAt_mem y (i := 2) (by omega)))]
  funext slot
  simp only [sealedAt, this]

/-- The mode whose batch the input starts. -/
def Modes.modeOf (modes : Modes Mode Weights Safeguard Verdict) (x : Bytes) : Option Mode :=
  if e : ∃ mode st, st.length = 32 * modes.model.publicFiles.length + 258 ∧ x = firstInput (modes.batch mode).label ((modes.batch mode).configuration ++ st) then some e.choose else none

/-- The places of the three first steps of a commitment. -/
def Committed.sidePlaces {Name Secret : Type} (part : Committed Name Secret) (link : LinkProof Name) (x : Bytes) : List (String × List Dig) :=
  [(part.label, [digAt x (part.at + 2), digAt x (part.at + 34)]), (part.sampleLabel, [digAt x part.pointAt]),
    (link.label, [digAt x ((part.via link).at + 2), digAt x ((part.via link).at + 34)])]

namespace Modes.RoundByRound
variable {S : modes.RoundByRound extract extract' goal round string charge}

def tied (S : modes.RoundByRound extract extract' goal round string charge) (string : List Bytes) (anchor : Oracle) (data : Bytes × Bytes) (copy : Oracle) : Prop :=
  ∃ weights ∈ extract anchor, S.Fixes string data copy weights

def tied' (S : modes.RoundByRound extract extract' goal round string charge) (string : List Bytes) (anchor : Oracle) (data : Bytes × Bytes) (copy : Oracle) : Prop :=
  S.FixesSafeguard string data copy (extract' anchor)

/-- What the model's one-time proof establishes. -/
abbrev est (S : modes.RoundByRound extract extract' goal round string charge) (string : List Bytes) (anchor : Oracle) : Prop :=
  (S.Finds → (extract anchor).isSome) ∧ S.model.established.choose string anchor

theorem own {s} (fine : S.Good s) (a p) (k : modes.model.anchor.2.Holds a) (l : p.length = 32) (sep : S.Separates a p) :
    modes.model.EstablishesAt s S.modelErrors (S.est s) (S.tied s) a p := fun options root answer copies lr la lc => by
  by_cases f : S.Finds → (extract (sampled (p ++ answer) a)).isSome
  · exact Iop.Proof.rounds_mono (fun _ y => ⟨⟨f, y.1⟩, y.2⟩) _ ((S.model.established.choose_spec s fine a p k l sep).1 options root answer copies lr la lc)
  · exact Iop.Proof.rounds_mono (fun _ y => (f fun _ => y.1).elim) _ ((Classical.not_imp.1 f).1 s fine a p k l sep options root answer copies lr la lc)

theorem ties {s} (fine : S.Good s) (a p) (k : modes.model.anchor.2.Holds a) (l : p.length = 32) (sep : S.Separates a p) :
    (modes.model.via modes.modelLink).TiesAt s S.linkErrors (fun a data copy => S.model.established.choose s a → S.tied s a data copy) a p :=
  (S.model.established.choose_spec s fine a p k l sep).2

theorem own' {s part} (e : part ∈ modes.safeguard) (fine : S.Good s) (a p) (k : part.anchor.2.Holds a) (l : p.length = 32) (sep : S.SeparatesSafeguard a p) :
    part.EstablishesAt s S.safeguardErrors ((S.safeguard part e).established.choose s) (S.tied' s) a p :=
  ((S.safeguard part e).established.choose_spec s fine a p k l sep).1

theorem ties' {s part} (e : part ∈ modes.safeguard) (fine : S.Good s) (a p) (k : part.anchor.2.Holds a) (l : p.length = 32) (sep : S.SeparatesSafeguard a p) :
    (part.via modes.safeguardLink).TiesAt s S.safeguardLinkErrors (fun a data copy => (S.safeguard part e).established.choose s a → S.tied' s a data copy) a p :=
  ((S.safeguard part e).established.choose_spec s fine a p k l sep).2

namespace Regular
variable (K : S.Regular fields)

def maskLength (mode : Mode) (options : Bytes) : ℕ := (K.seals.choose_spec.2 mode options).choose

def sidePlaces (_ : S.Regular fields) (x : Bytes) : List (String × List Dig) :=
  modes.model.sidePlaces modes.modelLink x ++ modes.safeguard.toList.flatMap fun part => part.sidePlaces modes.safeguardLink x

def places (x : Bytes) : List Dig :=
  if use x = 7 then [digAt x modes.model.rootAt, digAt x (modes.safeguard.elim 0 (·.rootAt))]
  else if use x = 9 then [digAt x 4]
  else if use x = 6 then (K.seals.choose (x.drop 40)).map fun o => digAt x (40 + o)
  else (modes.modeOf x).elim (byLabel (K.sidePlaces x) [] x) fun mode => [32, 64, 98, 194, 226].map fun o => digAt x ((modes.at mode).at + o)

theorem few (x : Bytes) : (K.places x).length ≤ max 5 fields := by
  unfold places
  split_ifs
  · simp
  · simp
  · rw [List.length_map]; exact (K.seals.choose_spec.1 _).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    cases modes.modeOf x with
    | some _ => exact le_rfl
    | none =>
      refine byLabel_all (p := fun l : List Dig => l.length ≤ 5) (by simp) ?_ x
      simp only [sidePlaces, Committed.sidePlaces, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons]
      simp

def outcomeClaim (mode : Mode) (string : List Bytes) (options : Bytes) (data data' : Bytes × Bytes) (copy copy' : Oracle) (slots : ℕ → Sealed)
    (outcome : (modes.batch mode).Outcome) : Prop :=
  (modes.batch mode).maskLength outcome = K.maskLength mode options ∧ ∀ weights found, S.Fixes string data copy weights →
    (modes.safeguard.isSome → S.FixesSafeguard string data' copy' found) → ∀ slot < (modes.batch mode).slots, goal mode weights found outcome slot (slots slot)

def batchAt (mode : Mode) (string : List Bytes) (L : Log) (options : Bytes) (head names root head' names' : Dig) : Spot modes.Name :=
  let data' := modes.safeguard.elim ([], []) fun _ => dataAt L head' names'
  let copy' := modes.safeguard.elim [] fun part => part.namedAt L names'
  ⟨_, K.outcomeClaim mode string options (dataAt L head names) data' (modes.model.namedAt L names) copy'
      (sealedAt (modes.batch mode).prompts (modes.Passes mode) (modes.batch mode).slots (K.maskLength mode options) L root),
    (modes.batch mode).rounds string options (dataAt L head names) data',
    (modes.model.copy.1, modes.model.namedAt L names) :: modes.safeguard.toList.map fun part => (part.copy.1, copy'), S.batchErrors mode options⟩

def batchSpot (mode : Mode) (string : List Bytes) (L : Log) (x : Bytes) : Spot modes.Name :=
  K.batchAt mode string L ((x.drop ((modes.at mode).at + 96)).take 2) (digAt x ((modes.at mode).at + 32)) (digAt x ((modes.at mode).at + 64))
    (digAt x ((modes.at mode).at + 98)) (digAt x ((modes.at mode).at + 194)) (digAt x ((modes.at mode).at + 226))

def sites (_ : S.Regular fields) (string : List Bytes) (L : Log) (x : Bytes) : List (String × Spot modes.Name) :=
  ((modes.model.label, modes.model.spotOf string S.modelErrors (fun a cps ix => S.est string a ∧ modes.model.tiesClaim (S.tied string) a cps ix) L x) ::
    (S.model.sites (charge .sample) string L x).tail) ++ modes.safeguard.attach.toList.flatMap fun part => (S.safeguard part.1 part.2).sites (charge .sample) string L x

def family : Family modes.Name where
  X := K.places
  bound := round
  start g τ := (modes.modeOf (site τ)).elim (byLabel (K.sites (stringAt g modes.randomString) τ (site τ)) ⟨Unit, fun _ => True, .reject, [], []⟩ (site τ))
    fun mode => K.batchSpot mode (stringAt g modes.randomString) τ (site τ)
  string g g' e := by simp only [stringAt_congr e]

theorem nine (y : Bytes) (u : use y = 9) : digAt y 4 ∈ K.places y := by simp [places, u]
theorem seven (y : Bytes) (u : use y = 7) : digAt y modes.model.rootAt ∈ K.places y := by simp [places, u]
theorem seven' {part} (e : part ∈ modes.safeguard) (y : Bytes) (u : use y = 7) : digAt y part.rootAt ∈ K.places y := by
  simp [places, u, show modes.safeguard = some part from e]

theorem six (mode : Mode) (options salt : Bytes) (reply : Dig) (prompt : List Token) (e : Sealed) (l : salt.length = 40) (m : e.masks.length = K.maskLength mode options)
    (passes : modes.Passes mode prompt) : reply ∈ K.places (sealInput (modes.batch mode).prompts salt reply prompt e) := by
  have u : use (sealInput (modes.batch mode).prompts salt reply prompt e) = 6 := use_tagged (by omega) _
  rw [places, u, if_neg (by omega), if_neg (by omega), if_pos rfl]
  obtain ⟨t, q, -⟩ := hInput_eq 6 (salt ++ e.masks ++ (modes.batch mode).prompts.head prompt ++ reply.bytes ++ wordBytes ((modes.batch mode).prompts.text prompt) ++ wordBytes e.output)
  rw [sealInput, tagged_eq, q]
  simp only [List.append_assoc]
  rw [List.drop_left' l]
  refine List.mem_map.2 ⟨_, List.append_assoc _ _ _ ▸ (K.seals.choose_spec.2 mode options).choose_spec.2 e.masks prompt _ m passes, ?_⟩
  rw [← List.append_assoc, ← List.append_assoc]
  exact Game.digAt_eq _ _ reply (by simp [l, m, maskLength])

include K in
theorem string_eq : (drawString modes.randomString).evaluate h = stringAt (short (fn h)) modes.randomString := by
  rw [drawString, evaluate_mapM]
  refine List.map_congr_left fun piece m => ?_
  have := K.pieces piece m
  have := length_hInput 11 piece
  rw [evaluate_hash, short_eq (by rw [tagged_eq]; omega)]
  rfl

include K in
theorem words_sealed {mode textOnly outcome slot masks mask prompt output} (holds : (modes.batch mode).holds textOnly outcome slot masks mask prompt output) :
    Words (modes.batch mode).prompts (modes.Passes mode) prompt output :=
  ⟨(K.words mode).1, ⟨_, _, _, _, _, _, holds⟩, (K.words mode).2 _ _ _ _ _ _ _ holds⟩

include K in
theorem modeOf_batch (mode : Mode) {st : Bytes} (ls : st.length = 32 * modes.model.publicFiles.length + 258) :
    modes.modeOf (firstInput (modes.batch mode).label ((modes.batch mode).configuration ++ st)) = some mode := by
  have e : ∃ other st', st'.length = 32 * modes.model.publicFiles.length + 258 ∧ firstInput (modes.batch mode).label ((modes.batch mode).configuration ++ st) =
    firstInput (modes.batch other).label ((modes.batch other).configuration ++ st') := ⟨mode, st, ls, rfl⟩
  rw [Modes.modeOf, dif_pos e]
  obtain ⟨st', ls', q⟩ := e.choose_spec
  generalize e.choose = other at q
  have l : (modes.batch mode).label = (modes.batch other).label := eq_of_starts (K.label mode) (K.label other) (q ▸ starts_first _ _)
  rw [l] at q
  have q := List.append_cancel_left (tagged_inj (by omega) q)
  exact congrArg some (K.apart _ _ l (List.append_inj' q (ls.trans ls'.symm)).1).symm

/-- The labels of the one-time steps. -/
abbrev sideLabels (modes : Modes Mode Weights Safeguard Verdict) : List String :=
  modes.model.label :: modes.model.sampleLabel :: modes.modelLink.label :: modes.safeguard.toList.flatMap fun part => [part.label, part.sampleLabel, modes.safeguardLink.label]

include K in
theorem shortSide : ∀ label ∈ sideLabels modes, ShortLabel label := by
  simp only [List.forall_mem_cons, List.forall_mem_flatMap, List.not_mem_nil, false_imp_iff, implies_true, and_true, Option.mem_toList]
  exact ⟨K.model.2.2.2 _ (by simp), K.model.2.2.2 _ (by simp), S.model.regular.2.2.2 _ List.mem_cons_self, fun part e =>
    ⟨(K.safeguard _ e).2.2.2 _ (by simp), (K.safeguard _ e).2.2.2 _ (by simp), (S.safeguard part e).regular.2.2.2 _ List.mem_cons_self⟩⟩

include K in
theorem modeOf_side {label} (m : label ∈ sideLabels modes) (st : Bytes) : modes.modeOf (firstInput label st) = none :=
  dif_neg fun ⟨mode, _, _, q⟩ => (List.nodup_cons.1 (K.labels mode)).1 (eq_of_starts (K.shortSide _ m) (K.label mode) (q ▸ starts_first _ _) ▸ m)

include K in
theorem byLabel_side {α : Type*} (some : Mode) {l : List (String × α)} (e : l.map (·.1) = sideLabels modes) {label a d st} (m : (label, a) ∈ l) (f : Mode → α) :
    (modes.modeOf (firstInput label st)).elim (byLabel l d (firstInput label st)) f = a := by
  rw [K.modeOf_side (e ▸ List.mem_map_of_mem (f := (·.1)) m)]
  exact byLabel_at st (e ▸ (List.nodup_cons.1 (K.labels some)).2) (fun _ q => K.shortSide _ (e ▸ List.mem_map_of_mem (f := (·.1)) q)) m

theorem start (some : Mode) {label st d a} (m : (label, a) ∈ K.sites (stringAt (short (fn h)) modes.randomString) ((firstInput label st, d) :: L) (firstInput label st)) :
    K.family.start (short (fn h)) ((firstInput label st, d) :: L) = a := by
  have flat : ∀ (o : Option (Committed modes.Name Safeguard)) (f : _ → List String), (o.attach.toList.flatMap fun p => f p.1) = o.toList.flatMap f := by
    rintro (_ | _) f <;> simp
  refine K.byLabel_side some ?_ m _
  unfold sites Committed.LinkSound.sites
  simp only [List.tail_cons, List.map_cons, List.map_append, List.map_nil, List.map_flatMap, flat modes.safeguard fun p => [p.label, p.sampleLabel, modes.safeguardLink.label]]
  rfl

theorem placed (some : Mode) {label st ps} (m : (label, ps) ∈ K.sidePlaces (firstInput label st)) : K.family.X (firstInput label st) = ps := by
  show K.places _ = _
  rw [places, use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine K.byLabel_side some ?_ m _
  simp only [sidePlaces, Committed.sidePlaces, List.map_cons, List.map_append, List.map_nil, List.map_flatMap]
  rfl

/-- The three first steps of the model's commitment. -/
theorem sided (some : Mode) : Sided K.family h modes.model modes.modelLink (stringAt (short (fn h)) modes.randomString) (charge .sample) S.Separates S.modelErrors S.linkErrors
    (S.est (stringAt (short (fn h)) modes.randomString)) (S.model.established.choose (stringAt (short (fn h)) modes.randomString))
    (S.tied (stringAt (short (fn h)) modes.randomString)) :=
  ⟨K.model, S.model.regular, K.sample, S.sample.1, fun _ => And.right, fun _ _ _ => K.start some (List.mem_append_left _ (.head _)),
    fun _ _ _ => K.start some (List.mem_append_left _ (.tail _ (.tail _ (.head _)))), fun _ _ _ => K.start some (List.mem_append_left _ (.tail _ (.head _))), fun
      | false, st => by
        have := K.placed some (st := st) (List.mem_append_left _ (.head _))
        exact ⟨this ▸ .head _, this ▸ .tail _ (.head _)⟩
      | true, st => by
        have := K.placed some (st := st) (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
        exact ⟨this ▸ .head _, this ▸ .tail _ (.head _)⟩,
    fun st => K.placed some (st := st) (List.mem_append_left _ (.tail _ (.head _))) ▸ .head _⟩

/-- And of the safeguard's. -/
theorem sided' (some : Mode) {part} (e : part ∈ modes.safeguard) : Sided K.family h part modes.safeguardLink (stringAt (short (fn h)) modes.randomString) (charge .sample)
    S.SeparatesSafeguard S.safeguardErrors S.safeguardLinkErrors ((S.safeguard part e).established.choose (stringAt (short (fn h)) modes.randomString))
    ((S.safeguard part e).established.choose (stringAt (short (fn h)) modes.randomString)) (S.tied' (stringAt (short (fn h)) modes.randomString)) :=
  have site := fun {string L x a} (m : a ∈ (S.safeguard part e).sites (charge .sample) string L x) => (show a ∈ K.sites string L x from
    List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨part, e⟩, by simpa using e, m⟩))
  have place := fun {x a} (m : a ∈ part.sidePlaces modes.safeguardLink x) => (show a ∈ K.sidePlaces x from
    List.mem_append_right _ (List.mem_flatMap.2 ⟨part, by simpa using e, m⟩))
  ⟨K.safeguard part e, (S.safeguard part e).regular, K.sample, S.sample.2 part e, fun _ => id, fun _ _ _ => K.start some (site (.head _)),
    fun _ _ _ => K.start some (site (.tail _ (.tail _ (.head _)))), fun _ _ _ => K.start some (site (.tail _ (.head _))), fun
      | false, st => by
        have := K.placed some (st := st) (place (.head _))
        exact ⟨this ▸ .head _, this ▸ .tail _ (.head _)⟩
      | true, st => by
        have := K.placed some (st := st) (place (.tail _ (.tail _ (.head _))))
        exact ⟨this ▸ .head _, this ▸ .tail _ (.head _)⟩,
    fun st => K.placed some (st := st) (place (.tail _ (.head _))) ▸ .head _⟩

/-- **The first step of a batch at a mode** starts that mode's proof, at what the final log holds under its digests. -/
theorem batch_start (good : Game.Good K.places H) (mode : Mode) {fh c a options root free : Bytes} {head names head' names' d : Dig} (lh : fh.length = 32 * modes.model.publicFiles.length)
    (lc : c.length = 32) (la : a.length = 32) (lo : options.length = 2) (ls : root.length = 32) (lf : free.length = 32) {st}
    (hst : st = (modes.batch mode).configuration ++ fh ++ (c ++ head.bytes ++ names.bytes) ++ options ++ root ++ free ++ (a ++ head'.bytes ++ names'.bytes))
    (s : (firstInput (modes.batch mode).label st, d) :: L <:+ H) : K.family.start (short (fn h)) ((firstInput (modes.batch mode).label st, d) :: L) =
      K.batchAt mode (stringAt (short (fn h)) modes.randomString) H options head names (Dig.ofBytes root) head' names' := by
  have ld := Dig.length_bytes
  have md : modes.modeOf (firstInput (modes.batch mode).label st) = some mode := by
    rw [hst]; simp only [List.append_assoc]; exact K.modeOf_batch mode (by simp [lh, lc, la, lo, ls, lf, ld])
  generalize hcf : (modes.batch mode).configuration = cf at hst
  have lat : (modes.at mode).at = 36 + (labelBytes (modes.batch mode).label).length + (cf.length + fh.length) := by rw [lh, ← hcf]; rfl
  have x0 : ((firstInput (modes.batch mode).label st).drop ((modes.at mode).at + 96)).take 2 = options := by
    rw [show st = (cf ++ fh ++ c ++ head.bytes ++ names.bytes) ++ (options ++ (root ++ free ++ (a ++ head'.bytes ++ names'.bytes))) by simp [hst]]
    exact first_take _ _ _ _ (by simp [lat, lc, ld]; omega) lo
  have x1 : digAt (firstInput (modes.batch mode).label st) ((modes.at mode).at + 32) = head := by
    rw [show st = (cf ++ fh ++ c) ++ (head.bytes ++ (names.bytes ++ options ++ root ++ free ++ (a ++ head'.bytes ++ names'.bytes))) by simp [hst],
      first_digAt _ _ _ _ (by simp [lat, lc]; omega) (ld _), Dig.ofBytes_bytes]
  have x2 : digAt (firstInput (modes.batch mode).label st) ((modes.at mode).at + 64) = names := by
    rw [show st = (cf ++ fh ++ c ++ head.bytes) ++ (names.bytes ++ (options ++ root ++ free ++ (a ++ head'.bytes ++ names'.bytes))) by simp [hst],
      first_digAt _ _ _ _ (by simp [lat, lc, ld]; omega) (ld _), Dig.ofBytes_bytes]
  have x3 : digAt (firstInput (modes.batch mode).label st) ((modes.at mode).at + 98) = Dig.ofBytes root := by
    rw [show st = (cf ++ fh ++ c ++ head.bytes ++ names.bytes ++ options) ++ (root ++ (free ++ (a ++ head'.bytes ++ names'.bytes))) by simp [hst],
      first_digAt _ _ _ _ (by simp [lat, lc, ld, lo]; omega) ls]
  have x4 : digAt (firstInput (modes.batch mode).label st) ((modes.at mode).at + 194) = head' := by
    rw [show st = (cf ++ fh ++ c ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ a) ++ (head'.bytes ++ names'.bytes) by simp [hst],
      first_digAt _ _ _ _ (by simp [lat, lc, ld, lo, ls, lf, la]; omega) (ld _), Dig.ofBytes_bytes]
  have x5 : digAt (firstInput (modes.batch mode).label st) ((modes.at mode).at + 226) = names' := by
    rw [show st = (cf ++ fh ++ c ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ a ++ head'.bytes) ++ (names'.bytes ++ []) by simp [hst],
      first_digAt _ _ _ _ (by simp [lat, lc, ld, lo, ls, lf, la]; omega) (ld _), Dig.ofBytes_bytes]
  have m : ∀ o ∈ [32, 64, 98, 194, 226], digAt (firstInput (modes.batch mode).label st) ((modes.at mode).at + o) ∈
      seen K.places ((firstInput (modes.batch mode).label st, d) :: L) := fun o mo => seen_place List.mem_cons_self (extra_mem (by
    rw [places, use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), md]
    exact List.mem_map_of_mem mo))
  simp only [List.forall_mem_cons, x1, x2, x3, x4, x5] at m
  show (modes.modeOf (firstInput (modes.batch mode).label st)).elim _ _ = _
  rw [md, Option.elim_some]
  show K.batchSpot mode _ _ (firstInput (modes.batch mode).label st) = _
  rw [batchSpot, x0, x1, x2, x3, x4, x5, batchAt, batchAt, dataAt_stable good s m.1 m.2.1, dataAt_stable good s m.2.2.2.1 m.2.2.2.2.1,
    namedAt_stable good s m.2.1 K.model.2.1 K.nine, sealed_stable_of good s m.2.2.1 (K.six mode options)]
  cases e : modes.safeguard with
  | none => rfl
  | some part => simp only [Option.elim_some, namedAt_stable good s m.2.2.2.2.1 (K.safeguard part e).2.1 K.nine]

end Regular
end Modes.RoundByRound
end FlashProve.Compiler
