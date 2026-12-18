-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkShown.lean: what a link with fresh salts makes public (its own entries and those of anchors and seals shown again), from labels, salts and the offline view;
and the value after a link on its shelf (GoodSL).
-/
import Hide.Twin2.LinkImage

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict : Type}

theorem link_split (L : List (Entry At)) (cls : At → Class) (base : ∀ a, ¬ linkOwn a → ¬ linkRow a → cls a = .now) :
    (L.filter (fun e => linkOwn e.1 ∧ cls e.1 = .now) ++ L.filter (fun e => linkRow e.1 ∧ cls e.1 = .now) ++ L.filter fun e => ¬ linkOwn e.1 ∧ ¬ linkRow e.1).Perm (L.filter fun e => cls e.1 = .now) := by
  induction L with
  | nil => exact .nil
  | cons e L ih =>
    have apart : ¬ (linkOwn e.1 ∧ linkRow e.1) := by cases e.1 <;> simp [linkOwn, linkRow]
    by_cases o : linkOwn e.1 <;> by_cases r : linkRow e.1 <;> by_cases c : cls e.1 = .now <;>
      simp only [List.filter_cons, o, r, c, false_and, and_self, not_true_eq_false, not_false_eq_true, and_false, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
    · exact (apart ⟨o, r⟩).elim
    · exact (apart ⟨o, r⟩).elim
    · exact ih.cons _
    · exact ih
    · exact (List.perm_middle.append_right _).trans (ih.cons _)
    · exact ih
    · exact List.perm_middle.trans (ih.cons _)
    · exact (c (base _ o r)).elim

section one
variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (hashes : Bytes) (σ : HeldKey → Bytes) (o : Offline Name)

/-- shownNow without the point's two entries and the commitment. -/
def shownLink : Entries :=
  ((TL.of ω (At.anchor secret) 0).now part.anchor.2 (leavesAt o.moves part.anchor.1 fun p => σ (.anchor p)) (FlashProve.Compiler.opened o.moves part.anchor.1)).map (·.2) ++
    logEntries (upperAt ω secret part).2 ++
    (if (openedSecond o.moves part.anchor.1 part.sealName).Nonempty then
      ((TL.of ω (At.seal secret) 0).log part.sealShape (leavesAt o.moves part.sealName fun _ => σ .sealed)).map (·.2) else []) ++ (shownProof ω secret part hashes σ o).2

theorem base_filter (H : Held Name) : ((heldLog ω secret part hashes H).filter fun e => ¬ linkOwn e.1 ∧ ¬ linkRow e.1) = (labRun ω (pointA secret part (rootAt ω secret part))).2 ++
    [(.commitment secret, HashCore.Hide.Twin2.bits (tagged 7 (part.frame ++ hashes ++ HashCore.Hide.Twin2.sealAt ω secret part)), ω (.commitment secret))] := by
  have none : ∀ {l : List (Entry At)}, (∀ e ∈ l, linkOwn e.1 ∨ linkRow e.1) → (l.filter fun e => ¬ linkOwn e.1 ∧ ¬ linkRow e.1) = [] := fun h =>
    List.filter_eq_nil_iff.2 fun e m => by simpa [← not_or] using h e m
  have lifted : ∀ {i : Ad → At} {k l}, (∀ a, linkOwn (i a) ∨ linkRow (i a)) → ∀ e ∈ lift i k l, linkOwn e.1 ∨ linkRow e.1 := fun h e m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact h _
  simp only [heldLog, List.filter_append]
  rw [none (lifted (i := At.anchor secret) fun _ => .inr trivial), none (l := List.flatMap _ _) fun e m => by obtain ⟨j, -, m⟩ := List.mem_flatMap.1 m; exact lifted (i := At.copy secret (j + 1)) (fun _ => .inl trivial) e m,
    none (l := (upperAt ω secret part).2) fun e m => by rcases upper_in ω secret e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact .inl trivial,
    none (lifted (i := At.seal secret) fun _ => .inr trivial), none (l := (heldProof ω secret part hashes H).2) fun e m => by
      obtain ⟨l, e', -, -⟩ := attempt_addresses (Name := Name) ω (At.proof secret false) _ _ _ _ _ _ le_rfl
      obtain ⟨a, -, q⟩ := List.mem_map.1 (e' ▸ List.mem_map_of_mem (f := Prod.fst) m)
      rw [← q]; exact .inl trivial,
    none (l := treeLogs _ _ _ _) fun e m => by rw [treeLogs_eq] at m; obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; exact lifted (i := At.proof secret false) (fun _ => .inl trivial) e m,
    (List.filter_eq_self (l := (labRun ω (pointA secret part _)).2)).2 fun e m => by rcases List.mem_pair.1 m with rfl | rfl <;> simp [linkOwn, linkRow]]
  simp [linkOwn, linkRow]

variable {part} {keys : List HeldKey} {held : Held Name} {oracles : ℕ}

theorem link_shown_one (like : Like part held) (ready : Ready held oracles) (covers : Covers keys part.copies oracles) (played : Played ω secret (saltHeld keys σ held))
    {helds : ℕ → Option (Held Name)} (here : helds secret = some (saltHeld keys σ held)) :
    let log := (labRun ω (heldA secret part hashes (saltHeld keys σ held))).2
    let cls := startClass helds fun s => tossesAt ω (At.proof s false)
    (logEntries (log.filter fun e => linkOwn e.1 ∧ cls e.1 = .now) ++ logEntries (log.filter fun e => linkRow e.1 ∧ cls e.1 = .now)).Perm
      (shownLink ω secret part hashes σ (held.offline (tossesAt ω (At.proof secret false)))) := by
  intro log cls
  have now := now_shown ω secret hashes σ like ready covers played here
  have split := (link_split log cls fun a o r => by cases a <;> first | rfl | exact (o trivial).elim | exact (r trivial).elim).map (·.2)
  have base := (((held_replay ω secret hashes (Like.salt σ like) played.finds played.kept).2.filter fun e => ¬ linkOwn e.1 ∧ ¬ linkRow e.1).map (·.2))
  rw [base_filter] at base
  simp only [List.map_append] at split base
  refine (List.perm_append_right_iff _).1 (((List.Perm.append_left _ base.symm).trans (split.trans now)).trans ?_)
  simp only [shownNow, shownLink, logEntries, List.map_cons, List.map_nil]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  ac_rfl

end one

section both
variable (protocol : Protocol Weights Safeguard Verdict) (string : List Bytes) (ω : At → Digest) (σ : Salts2) (o : List (Offline protocol.Name)) (hashes : Bytes × Bytes)

def linkNowJ : Entries := o[0]?.elim [] (shownLink ω 0 protocol.model hashes.1 σ.1) ++ protocol.safeguard.elim [] fun part => o[1]?.elim [] (shownLink ω 1 part hashes.2 σ.2)

/-- **What a link shows.** -/
theorem link_shown (committers : protocol.Committers) {keys oracles} (covers : Covers keys protocol.model.copies oracles) :
    let coins := coinsOf (anchorShapes protocol) ω
    let helds := committers.held string coins
    let salted := ((helds.map Held.trim).modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2)
    let o := helds.zipIdx.map fun h => h.1.offline (coins h.2).tosses
    let log := (labRun ω (bothHeld protocol salted hashes)).2
    let cls := startClass (salted[·]?) fun s => tossesAt ω (At.proof s false)
    (∀ held ∈ helds, Fit protocol oracles held) → (∀ entry ∈ salted.zipIdx, Played ω entry.2 entry.1) →
      (logEntries (log.filter fun e => linkOwn e.1 ∧ cls e.1 = .now) ++ logEntries (log.filter fun e => linkRow e.1 ∧ cls e.1 = .now)).Perm (linkNowJ protocol ω σ (cutAt (fun _ _ => ∅) o) hashes) := by
  obtain ⟨model, safeguard⟩ := committers
  have one : ∀ {Secret : Type} {part : Committed protocol.Name Secret} (s h σ) (prover : part.Prover) coins, Fit protocol oracles (prover.held string coins) →
      Played ω s (saltHeld keys σ (prover.held string coins).trim) → coins.tosses = tossesAt ω (At.proof s false) →
      ∀ helds : ℕ → Option (Held protocol.Name), helds s = some (saltHeld keys σ (prover.held string coins).trim) →
      let log := (labRun ω (heldA s part h (saltHeld keys σ (prover.held string coins).trim))).2
      let cls := startClass helds fun s => tossesAt ω (At.proof s false)
      (logEntries (log.filter fun e => linkOwn e.1 ∧ cls e.1 = .now) ++ logEntries (log.filter fun e => linkRow e.1 ∧ cls e.1 = .now)).Perm
        (shownLink ω s part h σ (((prover.held string coins).offline coins.tosses).at fun _ => ∅)) := fun {_ part} s h σ prover coins fit played e helds here => by
    have n : part.copies = protocol.model.copies := fit.copies
    rw [e, ← offline_trim fit.toReady]
    exact link_shown_one ω s h σ (like_held part string prover coins).trim fit.toReady.trim (n ▸ covers) played here
  simp only [Protocol.Committers.held, bothHeld, linkNowJ]
  have tosses : ∀ s, (coinsOf (anchorShapes protocol) ω s).tosses = tossesAt ω (At.proof s false) := fun _ => rfl
  generalize coinsOf (anchorShapes protocol) ω = coins at tosses ⊢
  revert safeguard
  generalize protocol.safeguard = guard
  intro safeguard fit played
  cases guard with
  | none =>
    simp only [Option.pelim_none, List.modify_nil, Option.elim_none, List.map_cons, List.map_nil, List.modify_zero_cons, List.modify_succ_cons, List.getElem?_cons_zero,
      Option.elim_some, labRun_bind, labRun_pure, List.zipIdx_cons, List.zipIdx_nil, cutAt, List.append_nil, List.forall_mem_cons] at fit played ⊢
    exact one 0 hashes.1 σ.1 model (coins 0) fit.1 played.1 (tosses 0) _ rfl
  | some part =>
    simp only [Option.pelim_some, List.map_cons, List.map_nil, List.modify_zero_cons, List.modify_succ_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.elim_some, labRun_bind, labRun_pure, List.zipIdx_cons, List.zipIdx_nil, cutAt, List.append_nil, List.forall_mem_cons, zero_add] at fit played ⊢
    let H : ℕ → Option (Held protocol.Name) := fun x => [saltHeld keys σ.1 (model.held string (coins 0)).trim, saltHeld keys σ.2 ((safeguard part rfl).held string (coins 1)).trim][x]?
    refine List.Perm.trans ?_ ((one 0 hashes.1 σ.1 model (coins 0) fit.1 played.1 (tosses 0) H rfl).append (one 1 hashes.2 σ.2 (safeguard part rfl) (coins 1) fit.2.1 played.2.1 (tosses 1) H rfl))
    simp only [H, List.filter_append, logEntries, List.map_append]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    ac_rfl

end both

/-! ## The link of the salted maker -/

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (v : BitString → Option Digest) (secrets : Secrets) (string : List Bytes) (keys : List HeldKey)

theorem cutKept_after (mode : T.Mode) : cutKept (later.after mode) = cutKept (protocol mode) := funext fun kept => congrArg (fun f : ℕ → TreeShape => ({ kept with
    model := cutBare (f 0).leaves kept.model
    safeguard := { kept.safeguard with
      trees := fun number => if kept.model.trees number = [] then kept.safeguard.trees number else (kept.safeguard.trees number).map (cutTree (f 1).leaves) } } : Kept)) (copyShape_via _ _ _)

/-- The value after a link at this draw is on its shelf. -/
def LinkGood (k : KeptS later) (x : LinkDrawS later) : Prop :=
  x.1 ∈ (lawOf later.draw).support ∧ (honest.afterLink later k.2.1 x.1).KeptOffline honest.first secrets string (coinsAt honest (joinL linkOwn k.1.1 x.2.1)) k.1.2.1 ∧
    Shelved (honest.atLink later k.2.1) (k.2.2.after later) (shelfOf (joinL linkOwn k.1.1 x.2.1) (joinS linkOwnS k.1.2.2 x.2.2) (noTrees k.2.2.kept)) secrets string
      (coinsAt honest (joinL linkOwn k.1.1 x.2.1)) (k.1.2.1, x.1)

/-- The value of the setup is on its shelf. -/
def SetupGood (k : KeptS later) : Prop :=
  Shelved (honest.lives later links) k.2.2 (shelfOf k.1.1 k.1.2.2 (noTrees k.2.2.kept)) secrets string (coinsAt honest k.1.1) (none, k.1.2.1)

/-- **What holds of all that the salted maker keeps.** -/
def GoodSL (k : KeptS later) : Prop :=
  k.1.2.1 ∈ (lawOf honest.sample).support ∧ honest.KeptOffline honest.first secrets string (coinsAt honest k.1.1) k.1.2.1 ∧
    (k.2.1 = 0 ∧ SetupGood honest later links secrets string k ∨ 1 ≤ k.2.1 ∧ k.2.1 ≤ links ∧ ∃ x, LinkGood honest later secrets string k x)

variable {links} {admits sizes} (form : honest.FormLinks later links admits sizes) (starts : honest.Starts secrets string) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
include form starts covers

/-- **A link at its draws**: kept, its files and public entries from the view, the value on its shelf. -/
theorem link_render {tag : (At → Digest) × T.Randomness × Salts2} (drawn : tag.2.1 ∈ (lawOf honest.sample).support) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) {x : LinkDrawS later}
    (fresh : x.1 ∈ (lawOf later.draw).support) (hashes : Bytes × Bytes) :
    let d := linkData honest later secrets string keys tag n x
    let f := linkFiledV honest later string d.1 d.2 hashes
    let o := cutAt (fun _ _ => ∅) ((honest.afterLink later n x.1).offline honest.first secrets string (coinsAt honest d.1) tag.2.1)
    startOk honest d.1 d.2.1 → noTrees f.result.2.kept = keptJ (later.after honest.first) string d.1 (joinS linkOwnS tag.2.2 x.2.2) o hashes ∧
      (f.now ++ f.again).Perm (linkNowJ (later.after honest.first) d.1 (joinS linkOwnS tag.2.2 x.2.2) o hashes) ∧ LinkGood honest later secrets string (tag, n, f.result.2) x := by
  intro d f o ok
  have small := (form.after n ⟨one, le⟩).toSmall
  have mem : (tag.2.1, x.1) ∈ (lawOf (honest.atLink later n).sample).support := by
    rw [lawOf_atLink]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, drawn, (PMF.mem_support_map_iff _ _ _).2 ⟨_, fresh, rfl⟩⟩
  have fit := fit_of (honest.atLink later n) string secrets small starts mem (coinsAt honest d.1)
  have shapes : coinsOf (anchorShapes (later.after honest.first)) d.1 = coinsAt honest d.1 := congrArg (coinsOf · d.1) (anchorShapes_via _ _ _)
  have both := both_shown (later.after honest.first) string d.1 (joinS linkOwnS tag.2.2 x.2.2) hashes ((honest.afterLink later n x.1).committers honest.first secrets tag.2.1) covers
  have link := link_shown (later.after honest.first) string d.1 (joinS linkOwnS tag.2.2 x.2.2) hashes ((honest.afterLink later n x.1).committers honest.first secrets tag.2.1) covers
  rw [shapes, cutKept_after] at both
  rw [shapes] at link
  obtain ⟨kept, files, -, copies⟩ := both fit ok
  have all := fun mode c a (b : c ≤ (later.after mode).model.copies) => (congrArg (fun y : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => OnShelf y.1 string y.2 (coinsAt honest d.1) _ _ _ c)
    (small.oneRelease mode secrets (tag.2.1, x.1))).mpr (copies c a ((congrArg (·.1.model.copies) (small.oneRelease mode secrets (tag.2.1, x.1)) :) ▸ b))
  exact ⟨files, link fit ok, fresh, kept, rfl, rfl, rfl, fun mode c a b => (all mode c a b).1, fun mode c a b => (all mode c a b).2.1, fun mode c a b => (all mode c a b).2.2⟩

/-- A link keeps the tag, sets the life and puts the value on its shelf. -/
theorem link_good {k : KeptS later} (drawn : k.1.2.1 ∈ (lawOf honest.sample).support) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) {x : LinkDrawS later} (fresh : x.1 ∈ (lawOf later.draw).support)
    {program} (e : linkAtS honest later v secrets string keys k n x = some program) : ∃ g : Bytes × Bytes → Filed (List ProofFiles × KeptS later),
      program = ((preOf (later.after honest.first)).withValues v).bind (fun hashes => .done (g hashes)) ∧
      ∀ hashes, (g hashes).result.2.1 = k.1 ∧ (g hashes).result.2.2.1 = n ∧ LinkGood honest later secrets string (g hashes).result.2 x := by
  simp only [linkAtS, fileLV] at e
  split_ifs at e with ok
  · exact ⟨_, (Option.some.inj e).symm.trans (DOA.bind_assoc _ _ _), fun hashes => ⟨rfl, rfl, (link_render honest later secrets string keys form starts covers drawn one le fresh hashes ok).2.2⟩⟩
  · cases e

omit form in
/-- **The setup at its draws**: kept, files and public entries from the view, the value on its shelf. -/
theorem setup_render (small : honest.Small admits sizes) {r : T.Randomness} (drawn : r ∈ (lawOf honest.sample).support) (ω : At → Digest) (σ : Salts2) (hashes : Bytes × Bytes) :
    let x := saltBoth honest keys σ (setupHolds honest secrets string (coinsAt honest ω) r)
    let f := startFiledV (honest.lives later links) string ω x hashes
    let o := cutAt (fun _ _ => ∅) (honest.offline honest.first secrets string (coinsAt honest ω) r)
    startOk honest ω x.1 → honest.KeptOffline honest.first secrets string (coinsAt honest ω) r ∧ noTrees f.result.2.2.kept = keptJ (protocol honest.first) string ω σ o hashes ∧
      f.now.Perm (nowJ (protocol honest.first) ω σ o hashes) ∧ SetupGood honest later links secrets string ((ω, r, σ), 0, f.result.2.2) := by
  intro x f o ok
  obtain ⟨kept, files, now, copies⟩ := both_shown (protocol honest.first) string ω σ hashes (honest.committers honest.first secrets r) covers (fit_of honest string secrets small starts drawn _) ok
  have all := fun mode c a (b : c ≤ (protocol mode).model.copies) => (congrArg (fun y : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => OnShelf y.1 string y.2 (coinsAt honest ω) _ _ _ c)
    (small.oneRelease mode secrets r)).mpr (copies c a ((congrArg (·.1.model.copies) (small.oneRelease mode secrets r) :) ▸ b))
  exact ⟨kept, files, now, rfl, rfl, rfl, fun mode c a b => (all mode c a b).1, fun mode c a b => (all mode c a b).2.1, fun mode c a b => (all mode c a b).2.2⟩

end FlashProve.Compiler.Twin2
