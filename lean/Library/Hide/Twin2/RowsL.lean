-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsL.lean: questions against the rows with links: anchors, seals and the copies of all lives, at the salted maker ahead. About definitions, not programs.
-/
import Hide.Twin2.RowsGhostL
import Hide.Twin2.RowsLooseL
import Hide.Twin2.LinkImage
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
local notation "Alg" => DeterministicOracleAlgorithm
variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (secrets : Secrets) (string : List Bytes) (keys : List HeldKey)

omit honest later links secrets string keys in
theorem shown_empty (y : Loc) (s : TreeShape) : ¬ y.Shown s ∅ := by cases y <;> simp [Loc.Shown]

omit honest later links secrets keys in
theorem after_rows {Weights : Type} (P : LinkedProtocol Weights Safeguard Verdict) (c : P.Committers) (p : LinkProver P.Name × LinkProver P.Name) {setup coins : ℕ → SetupCoins}
    (same : ∀ i, (coins i).root = (setup i).root ∧ (coins i).point = (setup i).point) :
    ((P.committersAfter c (p.map some some)).held string coins).map (fun h => (h.anchor, h.sealed)) = (c.held string setup).map fun h => (h.anchor, h.sealed) := by
  obtain ⟨P, links⟩ := P
  obtain ⟨model, safeguard⟩ := c
  refine congrArg₂ List.cons (by simp only [Committed.Prover.held, same]; rfl) ?_
  dsimp only [LinkedProtocol.committersAfter, Protocol.via, Prod.map]
  revert safeguard
  generalize links.safeguard = link
  generalize P.safeguard = guard
  intro safeguard
  cases guard with
  | none => rfl
  | some part => exact congrArg (· :: []) (by simp only [Committed.Prover.held, same]; rfl)

omit honest later links secrets string keys in
theorem nine_preOf {Weights : Type} (P : Protocol Weights Safeguard Verdict) : Nine (preOf P) := by
  have many : ∀ l : List Bytes, Nine (l.mapM fun file => hash (tagged 9 file)) := fun l => by
    induction l with
    | nil => trivial
    | cons a l ih => rw [List.mapM_cons]; exact Nine.bind (fun x => Nine.bind (k := fun y => .done (x :: y)) (fun _ => trivial) ih) ⟨⟨_, rfl⟩, fun _ => trivial⟩
  have one : ∀ {Secret : Type} (part : Committed P.Name Secret), Nine part.fileHashes := fun part => Nine.bind (k := fun y : List Bytes => .done y.flatten) (fun _ => trivial) (many _)
  refine Nine.bind (fun a => Nine.bind (k := fun b => .done (a, b)) (fun _ => trivial) ?_) (one _)
  cases P.safeguard; exacts [trivial, one _]

omit honest later links secrets string keys in
/-- An entry at the address of an anchor, a seal or a copy is an entry of that row tree. -/
theorem rel_row {Weights : Type} {P : Protocol Weights Safeguard Verdict} {string keys} {cm : P.Committers} {ω σ O} (fit : ∀ held ∈ relBase P string cm ω, Fit P O held ∧ Salted held.anchor ∧ Salted held.sealed)
    (covers : Covers keys P.model.copies O) (ok : relOk P string keys cm ω σ) (hashes) {e} (m : e ∈ (relOut P string keys cm ω σ hashes).2) (at_ : linkRow e.1 ∨ ∃ s c a, e.1 = .copy s c a) :
    ∃ t, RowIn P t ∧ ∃ y ∈ (tl fun l => ω (trAddr t l)).log (rowShape P t) (fun p => (toSalts σ (t, p), relContent P string cm ω t p)), e = (trAddr t y.1, y.2) := by
  rw [relOut, both_log] at m
  obtain ⟨s, -, m⟩ := List.mem_flatMap.1 m
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun n : partAt P s = none => by simp [n] at m
  obtain ⟨h, b⟩ := Option.ne_none_iff_exists'.1 fun n : (relBase P string cm ω)[s]? = none => by simp [hp, relHelds_get, n] at m
  obtain ⟨p', hp', like⟩ := like_at _ _ _ b
  cases Option.mem_unique hp' hp
  obtain ⟨here, like', pl, -, -⟩ := rel_at (fun h m => (fit h m).1) ok hashes b hp like
  simp only [hp, here, Option.elim_some] at m
  replace m := (held_replay ω s _ like' pl.finds pl.kept).2.subset m
  have lt : s < (copiesOf P).length := by
    have e := congrArg List.length (held_copies P cm string (coinsOf (anchorShapes P) ω) 0)
    rw [List.length_map] at e; exact e ▸ (List.getElem?_eq_some_iff.1 b).1
  have f := fit h (List.mem_of_getElem? b)
  have n : p.2.copies = P.model.copies := like.copies.symm.trans f.1.copies
  simp only [heldLog, List.mem_append, List.mem_flatMap, List.mem_singleton, List.mem_range] at m
  rcases m with (((((m | ⟨j, lj, m⟩) | m) | m) | m) | rfl) | m
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    obtain ⟨-, -, -, -, ky⟩ := rel_form fit covers (t := (s, .anchor)) ⟨lt, .inl rfl⟩
    refine ⟨(s, .anchor), ⟨lt, .inl rfl⟩, y, ?_, rfl⟩
    rw [(shape_at hp).1] at ky ⊢
    rwa [log_salts _ _ (leaf' := (saltHeld keys (saltsFor σ s) h.trim).anchor.2.2) fun q lt => ?_]
    obtain ⟨key, mk, ek⟩ := ky q lt
    obtain rfl : key = .anchor q := by cases key <;> cases ek; rfl
    have shp : h.anchor.2.1 = p.2.anchor.2 := congrArg (·.2.1) like.anchor
    simp only [relContent, b, Option.elim_some, toSalts, trKey, Option.map_some, Option.getD_some, trLeaves, saltHeld, saltedAt, Held.trim, shp, lt, mk, if_true, true_and, and_true]
    exact ⟨by split_ifs <;> rfl, fun w => by rw [if_pos (by exact w)]⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    refine ⟨(s, .copy (j + 1)), ⟨lt, .inr (.inr ⟨_, by omega, by omega, rfl⟩)⟩, y, ?_, rfl⟩
    rw [TL.log_inside _ _ (copy_salted _ like (n ▸ covers) (by omega) lj (f.1.salted _ (by omega) (like.copies ▸ lj)))] at hy
    rw [(shape_at hp).2.2]
    simp only [relContent, b, Option.elim_some, trLeaves, toSalts, trKey, Option.map_some, Option.getD_some]
    exact hy
  · rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> simp [q, linkRow] at at_
  · simp only [pointA, chainA, cellA, labRun_bind, labRun_ask, labRun_pure, List.append_nil, List.mem_append, List.mem_singleton] at m
    rcases m with rfl | rfl <;> simp [linkRow] at at_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    refine ⟨(s, .seal), ⟨lt, .inr (.inl rfl)⟩, y, ?_, rfl⟩
    rw [(shape_at hp).2.1]
    rwa [log_salts _ _ (leaf' := (saltHeld keys (saltsFor σ s) h.trim).sealed.2.2) fun q lt => ?_]
    obtain rfl : q = 0 := Nat.lt_one_iff.1 lt
    simp only [relContent, b, Option.elim_some, toSalts, trKey, if_true, Option.map_some, Option.getD_some, trLeaves, saltHeld, covers.sealed, Held.trim, implies_true, and_self]
  · simp [linkRow] at at_
  · rcases m with m | m
    · obtain ⟨a, q, -⟩ := attempt_states ω _ _ _ _ _ _ e m; simp [q, linkRow] at at_
    · rw [treeLogs_eq] at m
      obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      simp [linkRow] at at_

abbrev LifeL : Type := Option ℕ × Bytes × Bytes

def valueL (g : GhostL later) (c : LifeL) : ValueL later :=
  ⟨relKept _ string keys (relAt honest later secrets honest.first g.1 c.1).2 (g.W c.1) (g.Z c.1) c.2, c.1.elim (honest.strategy · secrets g.1.1) fun n => (later.strategy · secrets g.1.1 (g.1.2 n)),
    (relOut _ string keys (relAt honest later secrets honest.first g.1 c.1).2 (g.W c.1) (g.Z c.1) c.2).2⟩
def keptL (g : GhostL later) (c : LifeL) : KeptS later × (ℕ → LinkDrawS later) :=
  (((g.W none, g.1.1, g.salts none), c.1.getD 0, valueL honest later secrets string keys g c), fun n => (g.1.2 n, fun a => g.2.2 (some n, a), g.salts (some n)))
def okL (g : GhostL later) (j : Option ℕ) : Prop := relOk _ string keys (relAt honest later secrets honest.first g.1 j).2 (g.W j) (g.Z j)
def classL (g : GhostL later) (j : Option ℕ) : At → Class := relClass _ string keys (relAt honest later secrets honest.first g.1 j).2 (g.W j) (g.Z j)
def linkFileL (g : GhostL later) (n : ℕ) (hashes : Bytes × Bytes) : Filed (List ProofFiles × LifeL) :=
  let value := valueL honest later secrets string keys g (some n, hashes); let cls := classL honest later secrets string keys g (some n)
  ⟨((published (protocol honest.first).model.copies value.kept).2, some n, hashes), logEntries (value.log.filter fun e => linkOwn e.1 ∧ cls e.1 = .now),
    logEntries (value.log.filter fun e => linkOwn e.1 ∧ ¬ cls e.1 = .now), logEntries (value.log.filter fun e => linkRow e.1 ∧ cls e.1 = .now)⟩

/-- **c₁**: the input of an entry of a row tree of some life, read off what the maker ahead keeps. -/
def isRowL (k : (KeptS later × (ℕ → LinkDrawS later)) × Entries) (x : BitString) : Prop :=
  rowL honest later links secrets string (ghostOf (k.1.1.1.2.1, fun n => (k.1.2 n).1) k.1.1.1.1 (fun n => (k.1.2 n).2.1) k.1.1.1.2.2 fun n => (k.1.2 n).2.2) x

structure GoodRows (c : LifeL) (l : List NoteL) (g : GhostL later) : Prop where
  drawn : DrawnL honest links g.1
  long : LongL links keys g
  life : ∀ n, c.1 = some n → n ∈ Set.Icc 1 links
  ok : okL honest later secrets string keys g c.1
  noted : ∀ t, noteRel honest later secrets string g c.1 t ⊆ openedL l t

variable {honest later links secrets string keys} {l : List NoteL} {g g' : GhostL later}

theorem link_data (g : GhostL later) (n : ℕ) : linkData honest later secrets string keys (g.W none, g.1.1, g.salts none) n (g.1.2 n, fun a => g.2.2 (some n, a), g.salts (some n)) =
    (g.W (some n), relHelds _ string keys (relAt honest later secrets honest.first g.1 (some n)).2 (g.W (some n)) (g.Z (some n)), (later.strategy · secrets g.1.1 (g.1.2 n))) := by
  simp only [linkData, saltBoth, linkHolds, relHelds, relBase, relAt, coinsAt, LinkStrategies.after, anchorShapes_via]; rfl

theorem cutKept_via {Weights : Type} (p : Protocol Weights Safeguard Verdict) (a b) : cutKept (p.via a b) = cutKept p := funext fun _ => by simp only [cutKept, copyShape_via]

theorem TwL.note (h : TwL honest links l g g') (j) : noteRel honest later secrets string g' j = noteRel honest later secrets string g j := funext fun t => by
  rw [noteRel, noteRel, h.fst, (h.rel (secrets := secrets) j).note.1]

theorem TwL.ok (h : TwL honest links l g g') {j} (ok : okL honest later secrets string keys g j) : okL honest later secrets string keys g' j := by
  unfold okL; rw [h.fst]; exact (h.rel j).ok ok

variable {admits sizes} (small : honest.Small admits sizes) (form : honest.FormLinks later links admits sizes) (starts : honest.Starts secrets string)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
include small form starts covers

theorem TwL.files (h : TwL honest links l g g') {c : LifeL} (drawn : DrawnL honest links g.1) (life : ∀ n, c.1 = some n → n ∈ Set.Icc 1 links) (ok : okL honest later secrets string keys g c.1)
    (noted : ∀ t, noteRel honest later secrets string g c.1 t ⊆ openedL l t) : noTrees (valueL honest later secrets string keys g' c).kept = noTrees (valueL honest later secrets string keys g c).kept ∧
    ∀ e, (e ∈ (valueL honest later secrets string keys g' c).log ∧ classL honest later secrets string keys g' c.1 e.1 = .now) ↔
      (e ∈ (valueL honest later secrets string keys g c).log ∧ classL honest later secrets string keys g c.1 e.1 = .now) := by
  unfold valueL classL; rw [h.fst]
  exact (h.rel c.1).files (fun x m => (rel_fit small form starts drawn life _ x m).1) ((rel_shape ..).2.2 ▸ covers) ok
    (fun s => ⟨(if_pos ⟨rfl, .inl rfl⟩).symm.subset.trans (noted (none, s, .anchor)), (if_pos ⟨rfl, .inr rfl⟩).symm.subset.trans (noted (none, s, .seal))⟩) c.2

theorem formL {x} (drawn : DrawnL (later := later) honest links x) {t} (m : t ∈ treesL honest links) : (∀ n, t.1 = some n → n ∈ Set.Icc 1 links) ∧ t.2.1 ≤ 1 ∧ (rowShape (protocol honest.first) t.2).rule.saltLength ≠ 0 ∧
    (rowShape (protocol honest.first) t.2).leaves ≤ 2 ^ 40 ∧ (∀ n, (rowShape (protocol honest.first) t.2).rule = .parts n → 2 ≤ n) ∧ ∀ p < (rowShape (protocol honest.first) t.2).leaves, ∃ k ∈ keys, keyTr k = (t.2.2, p) :=
  ⟨fun n e => by rcases (mem_treesL.1 m).2 with q | ⟨_, a, q, -⟩ <;> rw [e] at q <;> cases q; exact a,
    rel_form (rel_fit (j := none) small form starts drawn nofun default) covers (mem_treesL.1 m).1⟩

theorem laidL {c} (good : GoodRows honest later links secrets string keys c l g) (mode) {k} (one : 1 ≤ k) (le : k ≤ (protocol mode).model.copies) : ∃ helds : List (Held (protocol mode).Name),
    helds.map (fun h => ((h.copy k).1, (h.copy k).2.1)) = copiesOf (protocol mode) ∧ ∀ g', g'.1 = g.1 → coinsOf (anchorShapes (relAt honest later secrets honest.first g.1 c.1).1) (g'.W c.1) =
      coinsOf (anchorShapes (relAt honest later secrets honest.first g.1 c.1).1) (g.W c.1) → okL honest later secrets string keys g' c.1 → let value := valueL honest later secrets string keys g' c
      Laid (protocol mode) value.kept value.log (shelfOf (g'.W c.1) (g'.Z c.1) value.kept) helds k := by
  have same := rel_one small form good.life (x := g.1) (secrets := secrets) mode
  have copies : (protocol mode).model.copies = (protocol honest.first).model.copies := (congrArg (·.1.model.copies) (small.oneRelease mode secrets g.1.1) :)
  have on : ∀ g' : GhostL later, g'.1 = g.1 → okL honest later secrets string keys g' c.1 → let value := valueL honest later secrets string keys g' c
      OnShelf (relAt honest later secrets mode g.1 c.1).1 string (relAt honest later secrets mode g.1 c.1).2 (coinsOf (anchorShapes (relAt honest later secrets honest.first g.1 c.1).1) (g'.W c.1)) value.kept
        (shelfOf (g'.W c.1) (g'.Z c.1) value.kept) value.log k := fun g' e ok => by
    unfold okL at ok; unfold valueL; rw [e] at ok ⊢
    exact (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => OnShelf x.1 string x.2 _ _ _ _ k) same).mpr
      ((both_shown _ string _ _ c.2 _ ((rel_shape ..).2.2 ▸ covers) (fun x m => (rel_fit small form starts good.drawn good.life _ x m).1) ok).2.2.2 k one ((rel_shape ..).2.2 ▸ copies ▸ le))
  obtain ⟨_ | n, hashes⟩ := c
  · exact ⟨_, held_copies _ (honest.committers mode secrets g.1.1) string (coinsOf (anchorShapes (protocol honest.first)) (g.W none)) k, fun g' e q ok => by have := (on g' e ok).2; rw [q] at this; exact this⟩
  · refine ⟨_, (held_copies _ ((honest.afterLink later n (g.1.2 n)).committers mode secrets g.1.1) string (coinsOf (anchorShapes (later.after honest.first)) (g.W (some n))) k).trans (copiesOf_via ..), fun g' e q ok => ?_⟩
    have := (on g' e ok).2
    rw [q] at this
    exact ⟨treesAt_via (protocol mode) _ _ ▸ this.1, this.2⟩

theorem leaves_salt {x} (drawn : DrawnL (later := later) honest links x) {t} (m : t ∈ treesL honest links) (g : GhostL later) {p} (lt : p < (rowShape (protocol honest.first) t.2).leaves) :
    toSalts (g.salts t.1) (t.2, p) = g.2.1 (t, p) := by
  obtain ⟨-, le, -, -, -, ky⟩ := formL small form starts covers drawn m
  obtain ⟨k, -, e⟩ := ky p lt
  obtain ⟨j, s, t⟩ := t
  obtain rfl | rfl : s = 0 ∨ s = 1 := by dsimp only at le; omega
  all_goals simp only [toSalts, trKey_iff.2 e, Option.map_some, Option.getD_some, saltsFor, GhostL.salts, ofSalts]; simp [e]

/-- What a release opens of anchors and seals is in its log, class now. -/
theorem shows_rel {j hashes} (drawn : DrawnL honest links g.1) (life : ∀ n, j = some n → n ∈ Set.Icc 1 links) (ok : okL honest later secrets string keys g j) {t} (m : t ∈ treesL honest links) {y}
    (hy : y ∈ (tl fun l => g.2.2 (addrL t l)).log (rowShape (protocol honest.first) t.2) (leavesL honest later secrets string g t))
    (sh : y.1.Shown (rowShape (protocol honest.first) t.2) (noteRel honest later secrets string g j t)) :
    ∃ a, linkRow a ∧ (a, y.2) ∈ (valueL honest later secrets string keys g (j, hashes)).log ∧ classL honest later secrets string keys g j a = .now := by
  unfold noteRel at sh
  split_ifs at sh with c
  swap
  · exact absurd sh (shown_empty _ _)
  obtain ⟨j', s, t⟩ := t
  obtain ⟨rfl, c⟩ := c
  have row : RowIn (relAt honest later secrets honest.first g.1 j).1 (s, t) := ⟨(rel_shape ..).2.1 ▸ (mem_treesL.1 m).1.1, c.imp_right .inl⟩
  have own : lifeOf j t = none := by rcases c with rfl | rfl <;> rfl
  have content : relContent _ string (relAt honest later secrets honest.first g.1 j).2 (g.W j) (s, t) = relContent _ string (relAt honest later secrets honest.first g.1 none).2 (g.W none) (s, t) := by
    cases j with
    | none => rfl
    | some n =>
      have base := congrArg (·[s]?) (after_rows string ⟨protocol honest.first, later.links honest.first⟩ (honest.committers honest.first secrets g.1.1) (later.provers honest.first secrets g.1.1 n (g.1.2 n))
        (setup := coinsOf (anchorShapes (protocol honest.first)) (g.W none)) (coins := coinsOf (anchorShapes (later.after honest.first)) (g.W (some n)))
        fun i => by simp only [LinkStrategies.after, anchorShapes_via, GhostL.W, coinsOf_join, and_self])
      simp only [List.getElem?_map] at base
      funext p
      have el : ∀ (ω : At → Digest) (o : Option (Held (protocol honest.first).Name)), (o.elim [] fun h => (trLeaves h (tossesAt ω (At.proof s false)) t p).2) =
          (o.map fun h => (h.anchor, h.sealed)).elim [] fun h => if t = .anchor then (h.1.2.2 p).2 else (h.2.2.2 p).2 := fun ω o => by
        cases o with
        | none => rfl
        | some h => rcases c with rfl | rfl <;> simp [trLeaves]
      exact (el _ _).trans ((congrArg (Option.elim · _ _) base).trans (el _ _).symm)
  refine ⟨trAddr (s, t) y.1, by rcases c with rfl | rfl <;> trivial, rel_shows (rel_fit small form starts drawn life _) ((rel_shape ..).2.2 ▸ covers) ok hashes row c y (List.mem_filter.2 ⟨?_, decide_eq_true ((rel_shape ..).1 ▸ sh)⟩)⟩
  simp only [W_tr, Z_tr, own, content, (rel_shape ..).1]
  exact hy

theorem row_life {j hashes e} (drawn : DrawnL honest links g.1) (life : ∀ n, j = some n → n ∈ Set.Icc 1 links) (ok : okL honest later secrets string keys g j)
    (m : e ∈ (valueL honest later secrets string keys g (j, hashes)).log) (at_ : j = none ∧ linkRow e.1 ∨ ∃ s c a, e.1 = .copy s c a) : rowL honest later links secrets string g e.2.1 := by
  obtain ⟨t, row, y, hy, rfl⟩ := rel_row (rel_fit small form starts drawn life _) ((rel_shape ..).2.2 ▸ covers) ok hashes m (at_.imp_left And.right)
  have own : lifeOf j t.2 = j ∧ (j = none ∨ ∃ c, t.2 = .copy c) := by
    obtain ⟨s, t⟩ := t
    rcases at_ with ⟨rfl, -⟩ | ⟨_, _, _, q⟩
    · exact ⟨by cases t <;> rfl, .inl rfl⟩
    · cases t <;> cases q; exact ⟨rfl, .inr ⟨_, rfl⟩⟩
  refine ⟨(j, t), mem_treesL.2 ⟨⟨(rel_shape ..).2.1 ▸ row.1, (rel_shape ..).2.2 ▸ row.2⟩, ?_⟩, y, ?_, rfl⟩
  · cases j with
    | none => exact .inl rfl
    | some n => exact .inr ⟨n, life n rfl, rfl, own.2.resolve_left nofun⟩
  · simp only [W_tr, Z_tr, own.1, (rel_shape ..).1] at hy; exact hy

section
variable {k : KeptS later × (ℕ → LinkDrawS later)} (hidden : Entries) (drawn : DrawnL (later := later) honest links (k.1.1.2.1, fun n => (k.2 n).1)) {hashes e}
include drawn

theorem rowStart (ok : startOk honest k.1.1.1 (saltBoth honest keys k.1.1.2.2 (setupHolds honest secrets string (coinsAt honest k.1.1.1) k.1.1.2.1)).1)
    (m : e ∈ (labRun k.1.1.1 (bothHeld (protocol honest.first) (saltBoth honest keys k.1.1.2.2 (setupHolds honest secrets string (coinsAt honest k.1.1.1) k.1.1.2.1)).1 hashes)).2)
    (at_ : linkRow e.1 ∨ ∃ s c a, e.1 = .copy s c a) : isRowL honest later links secrets string (k, hidden) e.2.1 := by
  have z : (ghostOf (k.1.1.2.1, fun n => (k.2 n).1) k.1.1.1 (fun n => (k.2 n).2.1) k.1.1.2.2 fun n => (k.2 n).2.2).Z none = k.1.1.2.2 := salts_ghostOf ..
  exact row_life small form starts covers (j := none) (hashes := hashes) drawn nofun (by unfold okL; rw [z]; exact ok) (by unfold valueL; rw [z]; exact m) (at_.imp_left (⟨rfl, ·⟩))

theorem rowLink {n} (life : n ∈ Set.Icc 1 links) (ok : startOk honest (linkData honest later secrets string keys k.1.1 n (k.2 n)).1 (linkData honest later secrets string keys k.1.1 n (k.2 n)).2.1)
    (m : e ∈ (labRun (linkData honest later secrets string keys k.1.1 n (k.2 n)).1 (bothHeld (later.after honest.first) (linkData honest later secrets string keys k.1.1 n (k.2 n)).2.1 hashes)).2)
    (at_ : ∃ s c a, e.1 = .copy s c a) : isRowL honest later links secrets string (k, hidden) e.2.1 := by
  have d := link_data (honest := honest) (secrets := secrets) (string := string) (keys := keys) (ghostOf (k.1.1.2.1, fun n => (k.2 n).1) k.1.1.1 (fun n => (k.2 n).2.1) k.1.1.2.2 fun n => (k.2 n).2.2) n
  simp only [salts_ghostOf] at d
  rw [show linkData honest later secrets string keys k.1.1 n (k.2 n) = _ from d] at ok m
  exact row_life small form starts covers (j := some n) (hashes := hashes) drawn (fun _ e => by cases e; exact life) ok m (.inr at_)
end

omit small form starts covers

variable (honest later links secrets string keys) (S : Finset At) (v : BitString → Option Digest) (table : Table) (S' : T.Mode → Finset Bd) (side : Side (T := livesTypes later) protocol Report)

def LinksKept (g : GhostL later) : Prop := ∀ n ∈ List.range' 1 links, ∀ entry ∈ (relHelds _ string keys (relAt honest later secrets honest.first g.1 (some n)).2 (g.W (some n)) (g.Z (some n))).zipIdx,
  (heldPlay (g.W (some n)) entry.2 entry.1).result.2 = true

def startOfL (y : GhostL later × (Bytes × Bytes) × Table × List BitString) : Option (Commitment × List ProofFiles × (PubL (Σ mode, (protocol mode).Outcome) Report × LifeL × List NoteL) × GhostL later) :=
  let value := valueL honest later secrets string keys y.1 (none, y.2.1)
  let now := logEntries (value.log.filter fun e => classL honest later secrets string keys y.1 none e.1 = .now)
  if (okL honest later secrets string keys y.1 none ∧ LinksKept honest later links secrets string keys y.1) ∧ Functional (now ++ []) then
    some ((published (protocol honest.first).model.copies value.kept).1, (published (protocol honest.first).model.copies value.kept).2,
      (⟨add y.2.2.1 (now ++ []), [], [], [], y.2.2.2, [], False⟩, (none, y.2.1), [noteRel honest later secrets string y.1 none]), y.1) else none

theorem start_imageL (programmed) : (looseStart programmed (makerAS honest later links v secrets string S S' side keys) table).map (Option.map fun y => (y.1, y.2.1, y.2.2.1.erase, y.2.2.2.1)) =
    ((ghostLawL honest later links keys S (runL ((preOf (protocol honest.first)).withValues v) table)).map (startOfL honest later links secrets string keys)).map
      (Option.map fun y => (y.1, y.2.1, y.2.2.1.1.erase, keptL honest later secrets string keys y.2.2.2 y.2.2.1.2.1)) := by
  rw [loose_start]
  show ((fileB table (startAS honest later links v secrets string S keys)).map (Option.map (afterStart (Outcome := Σ mode, (protocol mode).Outcome) (Report := Report) programmed))).map
    (Option.map fun y => (y.1, y.2.1, y.2.2.1.erase, y.2.2.2.1)) = _
  simp only [startAS, fileB_bind, ghostLawL, both, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_def, PMF.map_bind, PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm (runL _ _)]
  refine congrArg _ (funext fun ω => ?_)
  rw [PMF.bind_comm (runL _ _)]
  refine congrArg _ (funext fun σ₀ => ?_)
  rw [PMF.bind_comm (runL _ _)]
  refine congrArg _ (funext fun σ => ?_)
  have kept : linksOk honest (dataOf honest ω.1 ω.2 (familySalted honest later secrets string links (coinsBy honest ω.1 ω.2) keys x σ₀ σ).2) ↔ LinksKept honest later links secrets string keys (ghostOf x ω.1 ω.2 σ₀ σ) := by
    have d := fun n => link_data (honest := honest) (secrets := secrets) (string := string) (keys := keys) (ghostOf x ω.1 ω.2 σ₀ σ) n
    simp only [salts_ghostOf] at d
    rw [dataOf_salted]
    refine forall_congr' fun n => ?_
    unfold onList
    dsimp only
    split_ifs with m
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', m, true_imp_iff]
      exact (congrArg (fun y : (At → Digest) × Holds' honest => ∀ entry ∈ y.2.1.zipIdx, (heldPlay y.1 entry.2 entry.1).result.2 = true) (d n)).to_iff
    · simp [m]
  have z : (ghostOf x ω.1 ω.2 σ₀ σ).Z none = σ₀ := salts_ghostOf ..
  simp only [startV, mapFile_pure, startOfL, ← kept, keptL, valueL, okL, classL, z, salts_ghostOf]
  simp only [mapFile, PMF.pure_map, fileV, fileB, fileO, obind, PMF.pure_bind]
  split_ifs with ok
  · simp only [Option.map_some, Option.elim]
    erw [DOA.bind_assoc, runL_done]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Option.bind_some]
    refine congrArg _ (funext fun r => congrArg _ ?_)
    split_ifs with a b b
    · simp only [Option.map_some, z, salts_ghostOf]; rfl
    · exact (b ⟨ok, a⟩).elim
    · exact (a b.2).elim
    · rfl
  · simp only [Option.map_none, Option.elim, PMF.pure_map, PMF.pure_bind, Option.bind_none]
    refine Eq.trans ?_ (congrArg _ (funext fun r => congrArg _ (congrArg _ (if_neg fun b => ok b.1)).symm))
    simp

def draftAtL (g : GhostL later) (c : LifeL) (b : Batch T.Mode) (d : Seated (T := livesTypes later) protocol b.mode × Told Report × (ℕ → Bytes) × (Bd → Digest)) :=
  let value := valueL honest later secrets string keys g c
  if DraftOk (T := livesTypes later) S' v b.mode value.kept d.1.1 d.2.2.1 d.2.2.2 ∧ side.follows b d.1 (draftPlay (protocol b.mode) value.kept d.1.1 d.2.2.2).result.1 then
    some (((statementsOf value.kept d.1.1.copy).withValues v).bind fun st => .done (draftFiled (T := livesTypes later) b.mode value d.1.1 d.2.1 d.2.2.1 d.2.2.2 st)) else none

def linkAtL (g : GhostL later) (n : ℕ) : Option (Alg (Filed (List ProofFiles × LifeL))) :=
  if okL honest later secrets string keys g (some n) then some (((preOf (later.after honest.first)).withValues v).bind fun hashes => .done (linkFileL honest later secrets string keys g n hashes)) else none

variable {honest later links secrets string keys S} {N : ℕ} (budget : LinkBudget) (inside : ∀ t ∈ treesL honest budget.links, ∀ l ∈ addrs (rowShape (protocol honest.first) t.2), trAddr t.2 l ∈ S)
  (few : ∑ t ∈ treesL honest budget.links, (addrs (rowShape (protocol honest.first) t.2)).length ≤ N)

theorem row_not_nine {x} {g : GhostL later} (form : ∀ t ∈ treesL honest links, (rowShape (protocol honest.first) t.2).rule.saltLength ≠ 0) (h : ∃ b, x = bits (tagged 9 b)) : ¬ rowL honest later links secrets string g x :=
  fun ⟨t, m, _, he, q⟩ => h.elim fun b e => salted_not_nine (form t m) he b (q.trans e)

theorem rows_snoc {n : NoteL} {x} (h : x ∈ rowsL honest later links secrets string (l ++ [n]) g) : x ∈ rowsL honest later links secrets string l g ∨ ∃ t ∈ treesL honest links,
    ∃ y ∈ (tl fun l => g.2.2 (addrL t l)).log (rowShape (protocol honest.first) t.2) (leavesL honest later secrets string g t), y.1.Shown (rowShape (protocol honest.first) t.2) (n t) ∧ y.2.1 = x := by
  obtain ⟨t, m, e, he, q⟩ := h
  obtain ⟨a, b⟩ := List.mem_filter.1 he
  rw [decide_eq_true_eq, openedL_snoc] at b
  exact (shown_union b).imp (fun w => ⟨t, m, e, List.mem_filter.2 ⟨a, decide_eq_true w⟩, q⟩) fun w => ⟨t, m, e, a, w, q⟩

def draftsL (form : honest.FormLinks later budget.links admits sizes) : Files (GoodRows honest later budget.links secrets string keys) (fun l => shownBy addrL (pubL honest budget.links l)) again (rowsL honest later budget.links secrets string) (rowL honest later budget.links secrets string)
    (Batch T.Mode) (Draft (Σ mode, (protocol mode).Outcome) × Told Report) Eq :=
  { Ω b := Seated (T := livesTypes later) protocol b.mode × Told Report × (ℕ → Bytes) × (Bd → Digest)
    D g c b := (seatedAt (honest.lives later budget.links) side (valueL honest later secrets string keys g c) b).bind fun z => (side.told b z.2).bind fun t =>
      (lawOf (drawList (4 * (protocol b.mode).slots) 32)).bind fun d => (labLaw (S' b.mode)).map fun ω => (z, t, d, ω)
    h := draftAtL honest later secrets string keys v S' side
    note g c b d t := if t.1 = c.1 ∧ t.2.2 = .copy d.1.1.copy then copyOpened (protocol b.mode) (draftPlay (protocol b.mode) (valueL honest later secrets string keys g c).kept d.1.1 d.2.2.2).moves t.2.1 else ∅
    keeps g g' c κ b l good un w := by
      have tw := twL_again un w
      have e := (tw.files small form starts covers good.drawn good.life good.ok good.noted).1
      refine ⟨by simp only [seatedAt, valueL, tw.fst], fun d => ⟨by rw [(draftOk_trees (T := livesTypes later) (S := S') (v := v) (drawn := d.2.2.1) e).1], fun un' => ?_⟩⟩
      have tw' := (twL_again un' w).rel (secrets := secrets) c.1
      unfold draftAtL
      simp only [(draftOk_trees (T := livesTypes later) (S := S') (v := v) (drawn := d.2.2.1) e).1, (draftOk_trees (T := livesTypes later) e).2]
      split_ifs with ok
      · refine .inr ⟨_, _, _, _, (congrArg (fun k => some (((statementsOf k d.1.1.copy).withValues v).bind fun st => .done (draftFiled (T := livesTypes later) b.mode (valueL honest later secrets string keys g' c) d.1.1 d.2.1 d.2.2.1 d.2.2.2 st))) e :), rfl, fun st => ?_⟩
        obtain ⟨helds, names, laid⟩ := laidL small form starts covers good b.mode ok.1.1 ok.1.2.1
        refine draft_twin (T := livesTypes later) names (laid g rfl rfl good.ok) (laid g' tw.fst tw'.coins (tw.ok good.ok)) e ok.1 _ (fun s => ?_) st
        have sh : copyShape (protocol b.mode) s = rowShape (relAt honest later secrets honest.first g.1 c.1).1 (s, .copy d.1.1.copy) :=
          (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => copyShape x.1 s) (small.oneRelease b.mode secrets g.1.1) :).trans (congrFun (rel_shape ..).1 (s, .copy d.1.1.copy)).symm
        have sub := fun s => (openedL_snoc (fun t => if t.1 = c.1 ∧ t.2.2 = .copy d.1.1.copy then copyOpened (protocol b.mode) (draftPlay (protocol b.mode) (valueL honest later secrets string keys g c).kept d.1.1 d.2.2.2).moves t.2.1 else ∅)
          (c.1, s, .copy d.1.1.copy) l).symm.subset.trans' ((if_pos ⟨rfl, rfl⟩).symm.subset.trans Finset.subset_union_right)
        refine ⟨fun x z => tw'.lab (s, .copy d.1.1.copy) x trivial (sh ▸ z.mono (sub s)), fun p m => ?_⟩
        by_cases z : s = 0
        · subst z; exact tw'.salt (0, .copy d.1.1.copy) p (.inr (sub 0 m))
        · simp only [shelfOf, if_neg z]
          exact tw'.salt (1, .copy d.1.1.copy) p (.inr (sub 1 (by simpa [copyOpened, z] using m)))
      · exact .inl ⟨rfl, rfl⟩
    shows g c b d program t r l good e m := by
      unfold draftAtL at e; dsimp only at e; split_ifs at e with ok; cases e
      rw [runL_done] at m
      obtain ⟨z, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      have fit := rel_fit small form starts good.drawn good.life (g.W c.1)
      have nine' : Nine (statementsOf (valueL honest later secrets string keys g c).kept d.1.1.copy) :=
        (congrArg (fun k => Nine (statementsOf k d.1.1.copy)) (both_shown _ string _ _ c.2 _ ((rel_shape ..).2.2 ▸ covers) (fun x m => (fit x m).1) good.ok).2.1).mpr (nine_keptJ ..)
      refine ⟨fun x hx => (rows_snoc hx).imp_right fun ⟨⟨j, s, t⟩, mt, y, hy, sh, q⟩ => ?_, fun x hx => row_not_nine (fun t m => (formL small form starts covers good.drawn m).2.2.1) (Nine.asked (Nine.values v nine') t z m' x hx)⟩
      · split_ifs at sh with k
        swap
        · exact absurd sh (shown_empty _ _)
        obtain ⟨rfl, rfl⟩ := k
        have row := (mem_treesL.1 mt).1
        have := rel_copy (fun x m => (fit x m).1) ((rel_shape ..).2.2 ▸ covers) good.ok c.2 (s := s) (c := d.1.1.copy) ⟨(rel_shape ..).2.1 ▸ row.1, (rel_shape ..).2.2 ▸ row.2⟩ y (by
          simp only [W_tr, Z_tr, (rel_shape ..).1]; exact hy)
        have shp : copyShape (protocol b.mode) s = copyShape (protocol honest.first) s := (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => copyShape x.1 s) (small.oneRelease b.mode secrets g.1.1) :)
        exact ⟨y.2, List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.2 ⟨this, decide_eq_true ⟨s, _, rfl, (seen_ad ..).2 (shp ▸ sh)⟩⟩)), q⟩
 }

def linksL (form : honest.FormLinks later budget.links admits sizes) : Files (GoodRows honest later budget.links secrets string keys) (fun l => shownBy addrL (pubL honest budget.links l)) again (rowsL honest later budget.links secrets string) (rowL honest later budget.links secrets string)
    (Set.Icc 1 budget.links) (List ProofFiles × LifeL) fun _ _ => True :=
  { Ω _ := Unit
    D _ _ _ := PMF.pure ()
    h g _ n _ := linkAtL honest later secrets string keys v g n
    note g _ n _ := noteRel honest later secrets string g (some n)
    keeps g g' c κ n l good un w := by
      have tw := twL_again un w
      refine ⟨rfl, fun _ => ⟨tw.note _, fun un' => ?_⟩⟩
      have tw' := twL_again un' w
      unfold linkAtL
      by_cases ok : okL honest later secrets string keys g (some n)
      · rw [if_pos ok, if_pos (tw.ok ok)]
        refine .inr ⟨_, _, _, _, rfl, rfl, fun hashes => ?_⟩
        obtain ⟨a, b⟩ := tw'.files small form starts covers (c := (some n, hashes)) good.drawn (fun _ e => by cases e; exact n.2) ok fun t => openedL_snoc .. ▸ Finset.subset_union_right
        refine ⟨Prod.ext (congrArg (fun k => (published _ k).2) a :) rfl, trivial, fun e => ?_⟩
        simp only [linkFileL, logEntries, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, and_left_comm (a := _ ∈ _), b]
      · rw [if_neg ok, if_neg fun z => ok (tw.symm.ok z)]; exact .inl ⟨rfl, rfl⟩
    shows g c n d program t r l good e m := by
      unfold linkAtL at e; split_ifs at e with ok; cases e
      rw [runL_done] at m
      obtain ⟨z, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      refine ⟨fun x hx => (rows_snoc hx).imp_right fun ⟨t, mt, y, hy, sh, q⟩ => ?_, fun x hx => row_not_nine (fun t m => (formL small form starts covers good.drawn m).2.2.1) (Nine.asked (Nine.values v (nine_preOf _)) t z m' x hx)⟩
      obtain ⟨a, u, w, k⟩ := shows_rel small form starts covers (hashes := z.1) good.drawn (fun _ e => by cases e; exact n.2) ok mt hy sh
      exact ⟨y.2, List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.2 ⟨w, decide_eq_true ⟨u, k⟩⟩)), q⟩ }

include small starts covers inside in
theorem startedL (form : honest.FormLinks later budget.links admits sizes) (c u) (p : PubL (Σ mode, (protocol mode).Outcome) Report × LifeL × List NoteL) :
    let s := (ghostLawL honest later budget.links keys S (runL ((preOf (protocol honest.first)).withValues v) table)).map (startOfL honest later budget.links secrets string keys)
    Unread (fun l => shownBy addrL (pubL honest budget.links l)) again p.2.2 (fun g => s (some (c, u, p, g))) ∧ ∀ g, s (some (c, u, p, g)) ≠ 0 →
      GoodRows honest later budget.links secrets string keys p.2.1 p.2.2 g ∧ ∀ x ∈ rowsL honest later budget.links secrets string p.2.2 g, p.1.table x ≠ none := by
  dsimp only
  set law := ghostLawL honest later budget.links keys S (runL ((preOf (protocol honest.first)).withValues v) table)
  have mass : ∀ g, (law.map (startOfL honest later budget.links secrets string keys)) (some (c, u, p, g)) =
      ∑' y, law (g, y) * if startOfL honest later budget.links secrets string keys (g, y) = some (c, u, p, g) then 1 else 0 := fun g => by
    rw [PMF.map_apply, ENNReal.tsum_prod']
    refine (tsum_eq_single g fun g' ne => ENNReal.tsum_eq_zero.2 fun y => if_neg fun e => ?_).trans (tsum_congr fun y => by simp only [eq_comm (a := some _)]; split_ifs <;> simp)
    unfold startOfL at e; dsimp only at e; split_ifs at e; cases e; exact ne rfl
  have at_ : ∀ g y, law (g, y) ≠ 0 → startOfL honest later budget.links secrets string keys (g, y) = some (c, u, p, g) →
      GoodRows honest later budget.links secrets string keys p.2.1 p.2.2 g ∧ ∀ x ∈ rowsL honest later budget.links secrets string p.2.2 g, p.1.table x ≠ none := fun g y m e => by
    unfold startOfL at e; dsimp only at e; split_ifs at e with ok; cases e
    refine ⟨⟨(ghostL_mass m).1, (ghostL_mass m).2, nofun, ok.1.1, fun t => by simp [openedL]⟩, fun x hx => add_keeps (.inr ?_)⟩
    obtain ⟨_, -, _, he, -⟩ | ⟨t, mt, z, hz, sh, q⟩ := rows_snoc (l := []) hx
    · exact absurd (of_decide_eq_true (List.mem_filter.1 he).2) (shown_empty _ _)
    obtain ⟨a, -, w, k⟩ := shows_rel small form starts covers (j := none) (hashes := y.1) (ghostL_mass m).1 nofun ok.1.1 mt hz sh
    exact ⟨z.2, List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.2 ⟨w, decide_eq_true k⟩)), q⟩
  have good : ∀ g, (law.map (startOfL honest later budget.links secrets string keys)) (some (c, u, p, g)) ≠ 0 →
      GoodRows honest later budget.links secrets string keys p.2.1 p.2.2 g ∧ ∀ x ∈ rowsL honest later budget.links secrets string p.2.2 g, p.1.table x ≠ none := fun g z => by
    obtain ⟨⟨g', y⟩, m, e⟩ := (PMF.mem_support_map_iff ..).1 z
    obtain rfl : g' = g := by unfold startOfL at e; dsimp only at e; split_ifs at e; cases e; rfl
    exact at_ _ y m e
  refine ⟨fun κ un => ?_, good⟩
  by_cases ex : ∃ g, (law.map (startOfL honest later budget.links secrets string keys)) (some (c, u, p, g)) ≠ 0
  swap
  · exact fun _ => by simp [not_not.1 (not_exists.1 ex _)]
  obtain ⟨g₀, z₀⟩ := ex
  have st : Stable law fun y => (again κ y.1).map (·, y.2) := by
    cases κ with
    | inl k =>
      simp only [shownBy, not_forall, not_or, not_le] at un
      obtain ⟨y, hy, -, lt, -⟩ := un
      obtain ⟨m, rfl⟩ := pubL_mem.1 hy
      obtain ⟨a, b, -, -, -, ky⟩ := formL small form starts covers (good g₀ z₀).1.drawn m
      obtain ⟨key, mk, e⟩ := ky _ lt
      have := ghostL_salt (honest := honest) (later := later) (S := S) (pre := runL ((preOf (protocol honest.first)).withValues v) table) a b mk
      rw [e] at this; exact this
    | inr a =>
      obtain ⟨t, y, hy, b, hb, rfl, -⟩ := not_not.1 un
      obtain ⟨m, rfl⟩ := pubL_mem.1 hy
      exact ghostL_label (formL small form starts covers (good g₀ z₀).1.drawn m).1 (inside t m b hb)
  have go : ∀ {g g' : GhostL later} y, TwL honest budget.links p.2.2 g g' → DrawnL honest budget.links g.1 →
      startOfL honest later budget.links secrets string keys (g, y) = some (c, u, p, g) → startOfL honest later budget.links secrets string keys (g', y) = some (c, u, p, g') := fun {g g'} y tw r e => by
    unfold startOfL at e ⊢; dsimp only at e ⊢; split_ifs at e with ok
    cases e
    obtain ⟨a, b⟩ := tw.files small form starts covers (c := (none, y.1)) r nofun ok.1.1 fun t => by simp [openedL]
    have same : ∀ e, e ∈ logEntries ((valueL honest later secrets string keys g' (none, y.1)).log.filter fun e => classL honest later secrets string keys g' none e.1 = .now) ++ [] ↔
        e ∈ logEntries ((valueL honest later secrets string keys g (none, y.1)).log.filter fun e => classL honest later secrets string keys g none e.1 = .now) ++ [] := fun e => by
      simp only [logEntries, List.append_nil, List.mem_map, List.mem_filter, decide_eq_true_eq, b]
    have fn := ok.2
    unfold Functional at fn
    simp only [← same] at fn
    rw [if_pos ⟨⟨tw.ok ok.1.1, fun n m => by rw [tw.fst]; exact (tw.rel (some n)).kept (ok.1.2 n m)⟩, fn⟩, add_same fn same, tw.note]
    have pb := congrArg (published (protocol honest.first).model.copies) a
    exact congrArg some (Prod.ext (congrArg Prod.fst pb :) (Prod.ext (congrArg Prod.snd pb :) rfl))
  simp only [mass]
  refine Stable.marginal (m := fun y => law y * if startOfL honest later budget.links secrets string keys y = some (c, u, p, y.1) then 1 else 0) (Stable.mul' st fun y y' m z => ?_)
  obtain ⟨g', w, rfl⟩ := (PMF.mem_support_map_iff ..).1 z
  have tw := twL_again un w
  exact if_congr ⟨go y.2 tw.symm (tw.fst ▸ (ghostL_mass m).1), go y.2 tw (ghostL_mass m).1⟩ rfl rfl

include small starts covers few in
theorem hitL (form : honest.FormLinks later budget.links admits sizes) (c l) (m : GhostL later → ℝ≥0∞) (x) (good : ∀ g, m g ≠ 0 → GoodRows honest later budget.links secrets string keys c l g) (un : Unread (fun l => shownBy addrL (pubL honest budget.links l)) again l m) :
    ∑' g, m g * {g | rowL honest later budget.links secrets string g x ∧ x ∉ rowsL honest later budget.links secrets string l g}.indicator 1 g ≤ ((treesL honest budget.links).card / 2 ^ 256 + N / 2 ^ 512) * ∑' g, m g := by
  by_cases ex : ∃ g, m g ≠ 0
  swap
  · simp [not_not.1 (not_exists.1 ex _)]
  obtain ⟨g₀, z₀⟩ := ex
  have fm := fun t (a : t ∈ treesL honest budget.links) => formL small form starts covers (good g₀ z₀).drawn a
  refine le_trans (ENNReal.tsum_le_tsum fun g => ?_) (forest_hit (addr := addrL) (pub := pubL honest budget.links l) (fun _ _ _ e => (trAddr_inj (Prod.mk.inj e).2).2) un (treesL honest budget.links)
    (le_trans (Finset.sum_le_sum fun t h => by rw [pubL, if_pos h]; rfl) few) (fun t s hs => by obtain ⟨a, rfl⟩ := pubL_mem.1 hs; exact ⟨(fm t a).2.2.2.1, (fm t a).2.2.2.2.1⟩)
    (fun g t p => (leavesL honest later secrets string g t p).2) (fun g z t s hs p lt _ => by
      obtain ⟨a, rfl⟩ := pubL_mem.1 hs
      obtain ⟨k, mk, e⟩ := (fm t a).2.2.2.2.2 p lt
      have := (good g z).long t.1 (fm t a).1 _ (fm t a).2.1 k mk
      rw [e] at this; exact this) x)
  by_cases z : m g = 0
  · simp [z]
  refine mul_le_mul' le_rfl (Set.indicator_apply_le' (fun ⟨⟨t, a, e, he, q⟩, no⟩ => le_of_eq (Set.indicator_of_mem ?_ _).symm) fun _ => zero_le)
  refine ⟨t, a, _, pubL_mem.2 ⟨a, rfl⟩, ⟨e, List.mem_filter.2 ⟨?_, decide_eq_true fun sh => no ⟨t, a, e, List.mem_filter.2 ⟨he, decide_eq_true sh⟩, q⟩⟩, q⟩, fun p j part b _ => (fm t a).2.2.1 ?_⟩
  · rwa [log_salts _ _ (leaf := fun p => (g.2.1 (t, p), (leavesL honest later secrets string g t p).2)) (leaf' := leavesL honest later secrets string g t) fun p lt => ⟨rfl, fun _ => (leaves_salt small form starts covers (good g₀ z₀).drawn a g lt).symm⟩]
  · rcases b.2.2 with ⟨r, -⟩ | ⟨_, r, -⟩ <;> rw [show (rowShape _ t.2).rule = _ from r] <;> rfl

def rowsNotedL (form : honest.FormLinks later budget.links admits sizes) (programmed) : NotedL programmed (makerAS honest later budget.links v secrets string S S' side keys) table
    (linkAhead (linkAtS honest later v secrets string keys)) budget (isRowL honest later budget.links secrets string) (GhostL later) LifeL ((TreeL × ℕ) ⊕ (Option ℕ × At)) NoteL
    ((treesL honest budget.links).card / 2 ^ 256 + N / 2 ^ 512) where
  f := keptL honest later secrets string keys
  s := (ghostLawL honest later budget.links keys S (runL ((preOf (protocol honest.first)).withValues v) table)).map (startOfL honest later budget.links secrets string keys)
  good := GoodRows honest later budget.links secrets string keys
  shown l := shownBy addrL (pubL honest budget.links l)
  res := again
  rows := rowsL honest later budget.links secrets string
  row := rowL honest later budget.links secrets string
  drafts := draftsL small starts covers v S' side budget form
  links := linksL small starts covers v budget form
  started := startedL small starts covers v table budget inside form
  hit := hitL small starts covers budget few form
  start := start_imageL honest later budget.links secrets string keys S v table S' side programmed
  draft g c b := by
    show draftFrom (T := livesTypes later) S' v side _ b _ = _
    simp only [draftFrom, draftsL, PMF.map_bind, PMF.map_comp]; rfl
  link g c n := by
    show mapFile _ (PMF.pure (linkAtS honest later v secrets string keys _ n (g.1.2 n, fun a => g.2.2 (some n, a), g.salts (some n)))) = _
    simp only [linkAtS, keptL, link_data, fileLV, linksL, linkAtL, mapFile, PMF.pure_map]
    refine congrArg _ ?_
    by_cases ok : okL honest later secrets string keys g (some n)
    · rw [if_pos ok, if_pos (by exact ok)]
      simp only [Option.map_some]
      erw [DOA.bind_assoc, DOA.bind_assoc, DOA.bind_assoc]
      refine congrArg some (congrArg _ (funext fun hashes => congrArg DeterministicOracleAlgorithm.done ?_))
      simp only [linkFiledV, linkFileL, valueL, relKept, relAt, LinkStrategies.after, cutKept_via]; rfl
    · rw [if_neg ok, if_neg (by exact ok)]; rfl
  linked g c l n d program t r good e m := by
    dsimp only [linksL] at e; unfold linkAtL at e; split_ifs at e with ok; cases e
    rw [runL_done] at m
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨good.drawn, good.long, fun _ e => by cases e; exact n.2, ok, fun t => openedL_snoc .. ▸ Finset.subset_union_right⟩
  grows c l n g good := { good with noted := fun t => (good.noted t).trans (openedL_snoc .. ▸ Finset.subset_union_left) }
  mono _ _ _ := shownL_snoc
  isRow g c es x := fun ⟨t, m, e, he, q⟩ => ⟨t, m, e, by
    obtain ⟨j, t⟩ := t
    have : leavesL honest later secrets string (ghostOf g.1 (g.W none) (fun n a => g.2.2 (some n, a)) (g.salts none) fun n => g.salts (some n)) (j, t) = leavesL honest later secrets string g (j, t) := by
      funext p
      refine Prod.ext (congrArg (toSalts · _) ((salts_ghostOf ..).trans ?_)) ?_ <;> cases j <;> rfl
    cases j <;> exact this ▸ he, q⟩

include small starts covers inside few in
/-- **The rows' kind, with links.** -/
theorem rows_kindL (form : honest.FormLinks later budget.links admits sizes) (drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report honest.verdictOf) (programmed slotsOf slots) (scheduler)
    {adversary : Commitment → List ProofFiles → Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles))} {q parts : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (n : ℕ) :
    ((watchedL drafter programmed (makerAS honest later budget.links v secrets string S S' side keys) table slotsOf slots (linkAhead (linkAtS honest later v secrets string keys)) budget
        (firstW (isRowL honest later budget.links secrets string))).experiment scheduler adversary n).run none ≤
      ((looseL drafter programmed (makerAS honest later budget.links v secrets string S S' side keys) table slotsOf slots (linkAhead (linkAtS honest later v secrets string keys)) budget).experiment scheduler adversary n).run none +
        q * ((treesL honest budget.links).card / 2 ^ 256 + N / 2 ^ 512) :=
  (rowsNotedL small starts covers v table S' side budget inside few form programmed).bound drafter slotsOf slots scheduler bounded n

end FlashProve.Compiler.Twin2
