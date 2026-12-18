-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkImage.lean: world I with links (MakerL) has the experiment of the salted maker ahead (makerAS).
-/
import Hide.Twin2.MakerL
import Hide.Twin2.ImageL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

/-! ## 1. Draws read on a list -/

section draws
variable {X Y : Type}

def onList (l : List ℕ) (g : ℕ → X) (n : ℕ) : Option X := if n ∈ l then some (g n) else none

theorem regroupS {A B C W R Z O : Type} (a : PMF A) (b : PMF B) (c : PMF C) (q : PMF W) (p : PMF R) (s : PMF Z) (F : A × B × C → W → R → Z → PMF O) :
    ((both a (both b c)).bind fun z => q.bind fun ω => p.bind fun r => s.bind fun σ₀ => F z ω r σ₀) =
      (both q b).bind fun ω => (p.bind fun r => a.map (r, ·)).bind fun x => s.bind fun σ₀ => c.bind fun σ => F (x.2, ω.2, σ) ω.1 x.1 σ₀ := by
  simp only [both, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  rw [PMF.bind_comm a, PMF.bind_comm q]
  refine congrArg _ (funext fun w => ?_)
  rw [PMF.bind_comm a]
  conv_lhs => enter [2, σ]; rw [PMF.bind_comm a]
  rw [PMF.bind_comm c]
  refine congrArg _ (funext fun ω => ?_)
  conv_lhs => enter [2, σ]; rw [PMF.bind_comm a]
  rw [PMF.bind_comm c]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.bind_comm c]
  exact congrArg _ (funext fun f => PMF.bind_comm ..)

theorem mapFile_bind {α β G : Type} (κ : α → β) (p : PMF G) (f : G → FileLaw α) : mapFile κ (p.bind f) = p.bind fun a => mapFile κ (f a) := PMF.map_bind _ _ _

theorem mapFile_pure {α β γ : Type} (f : α → β) (g : β → γ) (o : Option (Alg (Filed α))) : mapFile g (mapFile f (PMF.pure o)) = mapFile (g ∘ f) (PMF.pure o) := by
  simp only [mapFile, PMF.pure_map]
  cases o with
  | none => rfl
  | some p => exact congrArg (PMF.pure ∘ some) (DOA.bind_assoc _ _ p)

theorem withAhead_three {A B C W R Z G K V D P : Type} (a : PMF A) (b : PMF B) (c : PMF C) (q : PMF W) (p : PMF R) (s : PMF Z) (pair : A × B × C → G) (tag : W → R → Z → V → K)
    (o : W → R → Z → Option (Alg (Filed (D × P × V)))) :
    withAhead (q.bind fun ω => p.bind fun r => s.bind fun σ => mapFile (fun x => (x.1, x.2.1, tag ω r σ x.2.2)) (PMF.pure (o ω r σ))) ((both a (both b c)).map pair) =
      (both q b).bind fun ω => (p.bind fun r => a.map (r, ·)).bind fun x => s.bind fun σ₀ => c.bind fun σ =>
        mapFile (fun r => (r.1, r.2.1, tag ω.1 x.1 σ₀ r.2.2, pair (x.2, ω.2, σ))) (PMF.pure (o ω.1 x.1 σ₀)) := by
  have := regroupS a b c q p s fun z ω r σ₀ => (mapFile (fun r' : D × P × V => ((r'.1, r'.2.1, tag ω r σ₀ r'.2.2, pair z) : D × P × K × G)) (PMF.pure (o ω r σ₀)) : FileLaw (D × P × K × G))
  rw [← this]
  simp only [withAhead, PMF.bind_map, mapFile_bind, mapFile_pure, Function.comp_def]

end draws

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes)
  (side : Side (T := livesTypes later) protocol Report) (keys : List HeldKey)

theorem coinsAt_after (n fresh) : coinsAt (honest.afterLink later n fresh) = coinsAt honest := funext fun ω => congrArg (coinsOf · ω) (anchorShapes_via _ _ _)

theorem kept_trim {Name : Type} [DecidableEq Name] (l : List (Held Name)) (ω : At → Digest) :
    (∀ entry ∈ (l.map Held.trim).zipIdx, (heldPlay ω entry.2 entry.1).result.2 = true) ↔ ∀ entry ∈ l.zipIdx, (entry.1.play (tossesAt ω (At.proof entry.2 false))).result.2 = true := by
  rw [List.zipIdx_map, List.forall_mem_map]
  refine forall₂_congr fun e _ => ?_
  rw [show (heldPlay ω (Prod.map Held.trim id e).2 (Prod.map Held.trim id e).1).result = (e.1.play (tossesAt ω (At.proof e.2 false))).result from (play_blind _ _ _ _ [] [] [] rfl).2.1]

/-! ## 2. From the randomness to the values -/

/-- The data of the links from their draws. -/
def dataR (ω₀ : At → Digest) (r : T.Randomness) (o : ℕ → Option (LinkDraw later)) : AheadV honest := fun n => (o n).map fun x =>
  (joinL linkOwn ω₀ x.2, linkHolds honest later secrets string n x.1 (coinsAt honest (joinL linkOwn ω₀ x.2)) r)

def toValue (k : KeptI (livesTypes later) × (ℕ → LinkDraw later)) : ValueL later × AheadV honest :=
  ((valueOf (honest.lives later links) secrets k.1).cut (protocol honest.first), dataR honest later secrets string k.1.labels k.1.randomness.2 (onList (List.range' 1 links) k.2))

theorem dataOf_family (ω₀ w) (x : T.Randomness × (ℕ → later.Fresh)) : dataOf honest ω₀ w (familyHolds honest later secrets string links (coinsBy honest ω₀ w) x).2 =
    dataR honest later secrets string ω₀ x.1 (onList (List.range' 1 links) fun n => (x.2 n, w n)) := funext fun n => by
  simp only [dataOf, familyHolds, dataR, onList]
  by_cases m : n ∈ List.range' 1 links
  · have : n ≠ 0 := by have := (List.mem_range'_1.1 m).1; omega
    simp only [if_pos m, Option.map_some, coinsBy, if_neg this]
  · simp only [if_neg m, Option.map_none]

theorem start_toValue (v S S') : mapFile (fun r => (r.1, r.2.1, toValue honest later links secrets string r.2.2)) (startAR honest later links v secrets string S S') =
    (makerAV honest later links v secrets string S S' side).start := by
  refine (mapFile_bind _ _ _).trans (congrArg _ (funext fun ω => (mapFile_bind _ _ _).trans (congrArg _ (funext fun x => Eq.trans (mapFile_pure _ _ _) ?_))))
  simp only [startV, mapFile, PMF.pure_map, fileV]
  refine congrArg PMF.pure ?_
  have iff : ((lettersL honest later links v secrets string S S').ok (none, x.1) ω.1 ∧
      linksOk honest (dataOf honest ω.1 ω.2 (familyHolds honest later secrets string links (coinsBy honest ω.1 ω.2) x).2)) ↔
      startOk honest ω.1 (familyHolds honest later secrets string links (coinsBy honest ω.1 ω.2) x).1.1 ∧
        linksOk honest (dataOf honest ω.1 ω.2 (familyHolds honest later secrets string links (coinsBy honest ω.1 ω.2) x).2) := Iff.rfl
  split_ifs with a h h
  rotate_left
  · exact (h (iff.1 a)).elim
  · exact (a (iff.2 h)).elim
  · rfl
  refine congrArg some ((DOA.bind_assoc _ _ _).trans (Eq.trans ?_ (DOA.bind_assoc _ _ _).symm))
  refine congrArg _ (funext fun hashes => ?_)
  refine congrArg DeterministicOracleAlgorithm.done ?_
  obtain ⟨log, kept⟩ := both_trim (protocol honest.first) (honest.committers honest.first secrets x.1) string hashes ω.1
  have kept := kept h.1
  have run : (startRun (honest.lives later links) secrets string (none, x.1) hashes ω.1).2 = _ := log
  have kept' : cutKept (protocol honest.first) (keptOf (startRun (honest.lives later links) secrets string (none, x.1) hashes ω.1).1 string hashes) = _ := kept
  have files : published (protocol (honest.lives later links).first).model.copies (keptOf (startRun (honest.lives later links) secrets string (none, x.1) hashes ω.1).1 string hashes) =
      published (protocol honest.first).model.copies (cutKept (protocol honest.first) (keptOf (startRun (honest.lives later links) secrets string (none, x.1) hashes ω.1).1 string hashes)) := rfl
  simp only [Function.comp, startFiled, startFiledV, toValue, valueOf, Value.cut, published_ranged, dataOf_family, run, files, kept']
  rfl

theorem link_toValue (k : KeptI (livesTypes later) × (ℕ → LinkDraw later)) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) :
    mapFile (fun r => (r.1, toValue honest later links secrets string r.2)) (linkAhead (linkOf honest later secrets string) k n) =
      linkV honest later unasked string (toValue honest later links secrets string k) n := by
  obtain ⟨k, g⟩ := k
  have mem : n ∈ List.range' 1 links := List.mem_range'_1.2 ⟨one, by omega⟩
  have here : (toValue honest later links secrets string (k, g)).2 n = some (joinL linkOwn k.labels (g n).2,
      linkHolds honest later secrets string n (g n).1 (coinsAt honest (joinL linkOwn k.labels (g n).2)) k.randomness.2) := by simp only [toValue, dataR, onList, if_pos mem, Option.map_some]
  simp only [linkAhead, linkV, mapFile, PMF.pure_map, here, Option.bind_some, fileLV, linkAt]
  refine congrArg PMF.pure ?_
  have coins : coinsAt (honest.afterLink later n (g n).1) (joinL linkOwn k.labels (g n).2) = coinsAt honest (joinL linkOwn k.labels (g n).2) := congrFun (coinsAt_after honest later n _) _
  have holds : (heldOf (honest.afterLink later n (g n).1) secrets string (joinL linkOwn k.labels (g n).2) k.randomness.2).1 =
      (linkHolds honest later secrets string n (g n).1 (coinsAt honest (joinL linkOwn k.labels (g n).2)) k.randomness.2).1 := by rw [heldOf, coins]; rfl
  have iff : (linkLetters honest later secrets string).ok n (g n).1 k.randomness.2 (linkLabels later k (g n)) ↔ startOk honest (joinL linkOwn k.labels (g n).2)
      (linkHolds honest later secrets string n (g n).1 (coinsAt honest (joinL linkOwn k.labels (g n).2)) k.randomness.2).1 := Iff.of_eq (congrArg (startOk honest (joinL linkOwn k.labels (g n).2)) holds)
  split_ifs with a h h
  rotate_left
  · exact (h (iff.1 a)).elim
  · exact (a (iff.2 h)).elim
  · rfl
  refine congrArg some (((DOA.bind_assoc _ _ _).trans (DOA.bind_assoc _ _ _)).trans (Eq.trans ?_ (DOA.bind_assoc _ _ _).symm))
  refine congrArg _ (funext fun hashes => ?_)
  refine congrArg DeterministicOracleAlgorithm.done ?_
  obtain ⟨log, kept⟩ := both_trim (later.after honest.first) ((honest.afterLink later n (g n).1).committers honest.first secrets k.randomness.2) string hashes (joinL linkOwn k.labels (g n).2)
  have kept := kept a
  change _ = (labRun _ (bothHeld _ (heldOf (honest.afterLink later n (g n).1) secrets string (joinL linkOwn k.labels (g n).2) k.randomness.2).1 hashes)).2 at log
  change _ = cutKept _ (keptOf (labRun _ (bothHeld _ (heldOf (honest.afterLink later n (g n).1) secrets string (joinL linkOwn k.labels (g n).2) k.randomness.2).1 hashes)).1 string hashes) at kept
  rw [holds] at log kept
  have cut : cutKept (later.after honest.first) = cutKept (protocol honest.first) := funext fun kept => congrArg (fun f : ℕ → TreeShape => ({ kept with
      model := cutBare (f 0).leaves kept.model
      safeguard := { kept.safeguard with
        trees := fun number => if kept.model.trees number = [] then kept.safeguard.trees number else (kept.safeguard.trees number).map (cutTree (f 1).leaves) } } : Kept)) (copyShape_via _ _ _)
  rw [cut] at kept
  have provers : (fun mode => (honest.lives later links).strategy mode secrets (some (g n).1, k.randomness.2)) = (later.strategy · secrets k.randomness.2 (g n).1) :=
    funext fun mode => funext fun tape => funext fun texts => if_pos (one.trans le)
  have cls : (linkLetters honest later secrets string).cls n (g n).1 k.randomness.2 (linkLabels later k (g n)) = classOf honest (joinL linkOwn k.labels (g n).2)
      (linkHolds honest later secrets string n (g n).1 (coinsAt honest (joinL linkOwn k.labels (g n).2)) k.randomness.2).1 := congrArg (classOf honest (joinL linkOwn k.labels (g n).2)) holds
  have run : (linkRun honest later secrets string k n (g n) hashes).2 = _ := log
  have kept' : cutKept (protocol honest.first) (keptOf (linkRun honest later secrets string k n (g n) hashes).1 string hashes) = _ := kept
  have files : (published (later.after honest.first).model.copies (keptOf (linkRun honest later secrets string k n (g n) hashes).1 string hashes)).2 =
      (published (protocol honest.first).model.copies (cutKept (protocol honest.first) (keptOf (linkRun honest later secrets string k n (g n) hashes).1 string hashes))).2 := rfl
  simp only [linkFiled, linkFiledV, toValue, valueOf, Value.cut, published_ranged, cls, run, files, kept', provers]
  have data : ∀ o, dataR honest later secrets string (linkLabels later k (g n)) k.randomness.2 o = dataR honest later secrets string k.labels k.randomness.2 o := fun o => funext fun m => by
    simp only [dataR, linkLabels, join_join]
  simp only [data]
  rfl

/-! ## 3. From the salted maker to the values -/

def ofSalted (k : KeptS later × (ℕ → LinkDrawS later)) : ValueL later × AheadV honest :=
  (k.1.2.2, fun n => (onList (List.range' 1 links) k.2 n).map (linkData honest later secrets string keys k.1.1 n))

variable (v : BitString → Option Digest) (S : Finset At) (S' : T.Mode → Finset Bd)

theorem dataOf_salted (ω₀ w) (x : T.Randomness × (ℕ → later.Fresh)) (σ₀ σ) : dataOf honest ω₀ w (familySalted honest later secrets string links (coinsBy honest ω₀ w) keys x σ₀ σ).2 =
    fun n => (onList (List.range' 1 links) (fun n => ((x.2 n, w n, σ n) : LinkDrawS later)) n).map (linkData honest later secrets string keys (ω₀, x.1, σ₀) n) := funext fun n => by
  simp only [dataOf, familySalted, onList]
  by_cases m : n ∈ List.range' 1 links
  · have : n ≠ 0 := by have := (List.mem_range'_1.1 m).1; omega
    simp only [if_pos m, Option.map_some, coinsBy, if_neg this, linkData]
  · simp only [if_neg m, Option.map_none]

theorem start_ofSalted {admits sizes} (form : honest.FormLinks later links admits sizes) (nodup : keys.Nodup) :
    mapFile (fun r => (r.1, r.2.1, ofSalted honest later links secrets string keys r.2.2)) (startAS honest later links v secrets string S keys) =
      (makerAV honest later links v secrets string S S' side).start := by
  refine (mapFile_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun ω => ?_))
  have := congrArg (PMF.bind · (startV honest later links v string ω.1 ω.2))
    (family_salted honest later secrets string links (coinsBy honest ω.1 ω.2) keys form nodup (coinsBy_same honest ω.1 ω.2))
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def] at this
  refine Eq.trans ?_ this.symm
  refine (mapFile_bind _ _ _).trans (congrArg _ (funext fun x => (mapFile_bind _ _ _).trans (congrArg _ (funext fun σ₀ => (mapFile_bind _ _ _).trans (congrArg _ (funext fun σ => ?_))))))
  unfold startV
  refine Eq.trans (congrArg (mapFile _) (mapFile_pure _ _ _)) (Eq.trans (mapFile_pure _ _ _) (congrArg (mapFile · _) (funext fun r => ?_)))
  simp only [Function.comp, ofSalted, dataOf_salted]

theorem link_ofSalted (k : KeptS later × (ℕ → LinkDrawS later)) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) :
    mapFile (fun r => (r.1, ofSalted honest later links secrets string keys r.2)) (linkAhead (linkAtS honest later v secrets string keys) k n) =
      linkV honest later v string (ofSalted honest later links secrets string keys k) n := by
  have mem : n ∈ List.range' 1 links := List.mem_range'_1.2 ⟨one, by omega⟩
  rw [linkAhead, mapFile_pure, linkV]
  simp only [ofSalted, onList, if_pos mem, Option.map_some, Option.bind_some, linkAtS, mapFile, PMF.pure_map]
  cases fileLV honest later v string _ with
  | none => rfl
  | some p => exact congrArg (PMF.pure ∘ some) (DOA.bind_assoc _ _ p)

/-- **World I with links has the experiment of the salted maker ahead.** -/
theorem worldL_salted (budget : LinkBudget) {admits} (small : honest.Small admits sizes) (form : honest.FormLinks later budget.links admits sizes) (nodup : keys.Nodup) (table scheduler adversary n) :
    ((worldL honest later sizes secrets string budget table side).experiment scheduler adversary n).run =
      ((worldOver honest later budget table (makerAS honest later budget.links unasked secrets string (releaseBox honest sizes) (batchBox sizes) side keys)
        (linkAhead (linkAtS honest later unasked secrets string keys))).experiment scheduler adversary n).run := by
  refine (draftedI_imageL _ _ (M := makerAV honest later budget.links unasked secrets string (releaseBox honest sizes) (batchBox sizes) side)
      (toValue honest later budget.links secrets string) (fun _ => True) (link := linkV honest later unasked string) budget
      (start_toValue honest later budget.links secrets string side _ _ _) (fun _ _ _ _ _ _ => trivial) (fun k _ b => ?_) (fun k _ n one le => link_toValue honest later budget.links secrets string k one le)
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) ..).trans
    (draftedI_imageL _ _ (M' := makerAS honest later budget.links unasked secrets string (releaseBox honest sizes) (batchBox sizes) side keys)
      (M := makerAV honest later budget.links unasked secrets string (releaseBox honest sizes) (batchBox sizes) side)
      (ofSalted honest later budget.links secrets string keys) (fun _ => True) (link := linkV honest later unasked string) budget
      (start_ofSalted honest later budget.links secrets string side keys unasked _ _ form nodup) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => rfl)
      (fun k _ n one le => link_ofSalted honest later budget.links secrets string keys unasked k one le) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) ..).symm
  have one := small.oneRelease b.mode secrets k.1.randomness.2
  exact (draftLaw_cut (T := livesTypes later) (honest.lives later budget.links) _ _ side _ b
    (fun s => (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => (copyShape x.1 s).leaves) one).symm) (congrArg (·.1.model.copies) one).symm).symm

/-! ## 4. The salted maker ahead and late -/

/-- The law of the links' draws with their salts. -/
def aheadDrawsS : PMF (ℕ → LinkDrawS later) :=
  (both (draws (lawOf later.draw) (List.range' 1 links)) (both (draws (labLaw S) (List.range' 1 links)) (draws (saltsLaw keys) (List.range' 1 links)))).map fun z n => (z.1 n, z.2.1 n, z.2.2 n)

theorem aheadS_fresh {m : ℕ} (one : 1 ≤ m) (le : m ≤ links) : FreshAt (fun _ => linkDrawsS later S keys) (aheadDrawsS later links keys S) m := by
  have mem : m ∈ List.range' 1 links := List.mem_range'_1.2 ⟨one, by omega⟩
  have st := ((draws_stable (lawOf later.draw) mem).fst (both (draws (labLaw S) (List.range' 1 links)) (draws (saltsLaw keys) (List.range' 1 links)))).then
    (Stable.snd _ (((draws_stable (labLaw S) mem).fst _).then (Stable.snd _ (draws_stable (saltsLaw keys) mem))))
  refine (stable_map st (fun z n => (z.1 n, z.2.1 n, z.2.2 n)) (r' := fun g => (linkDrawsS later S keys).map (Function.update g m)) fun z => ?_).law
  simp only [redraw, linkDrawsS, both, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg (PMF.map · _) (funext fun c => funext fun n => ?_)))
  by_cases e : n = m
  · subst e; simp
  · simp [e]

/-- The late start with the draws, in the order of startAS. -/
theorem withAheadS_eq : withAhead (makerSL honest later links v secrets string S S' side keys).start (aheadDrawsS later links keys S) =
    (labelsLaw links S).bind fun ω => (aheadLaw honest later links).bind fun x => (saltsLaw keys).bind fun σ₀ => (draws (saltsLaw keys) (List.range' 1 links)).bind fun σ =>
      mapFile (fun r => (r.1, r.2.1, ((ω.1, x.1, σ₀), 0, r.2.2), fun n => (x.2 n, ω.2 n, σ n)))
        (PMF.pure (fileV (honest.lives later links) v (startOk honest) string ω.1 (saltBoth honest keys σ₀ (setupHolds honest secrets string (coinsAt honest ω.1) x.1)))) :=
  withAhead_three (draws (lawOf later.draw) (List.range' 1 links)) (draws (labLaw S) (List.range' 1 links)) (draws (saltsLaw keys) (List.range' 1 links)) (labLaw S) (lawOf honest.sample) (saltsLaw keys)
    (fun z n => (z.1 n, z.2.1 n, z.2.2 n)) (fun ω r σ x => (((ω, r, σ), 0, x) : KeptS later))
    fun ω r σ₀ => fileV (honest.lives later links) v (startOk honest) string ω (saltBoth honest keys σ₀ (setupHolds honest secrets string (coinsAt honest ω) r))

theorem startAS_under : UnderA (startAS honest later links v secrets string S keys) (withAhead (makerSL honest later links v secrets string S S' side keys).start (aheadDrawsS later links keys S)) := by
  refine UnderA.trans ?_ (le_of_eq_underA (withAheadS_eq honest later links secrets string side keys v S S').symm)
  refine Twin.UnderA.bind _ fun ω _ => Twin.UnderA.bind _ fun x _ => Twin.UnderA.bind _ fun σ₀ _ => Twin.UnderA.bind _ fun σ _ => ?_
  unfold startV
  refine UnderA.trans (le_of_eq_underA (mapFile_pure _ _ _)) ?_
  simp only [fileV]
  split_ifs with a b
  · exact UnderA.refl _
  · exact (b a.1).elim
  all_goals simp only [mapFile, PMF.pure_map, Option.map_none]; exact UnderA.abort _

end FlashProve.Compiler.Twin2
