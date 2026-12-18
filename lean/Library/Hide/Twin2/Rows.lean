-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Rows.lean: questions against the rows, the start's entries under the copies, which batches show later. At makerS a question of the adversary meets a row that isn't shown
with probability (trees) / 2^256 + (entries) / 2^512; a file's own questions never do. About definitions, not programs.
-/
import Hide.Twin2.RowsStart
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
local notation "Alg" => DeterministicOracleAlgorithm

/-! ## Questions of use 9 are no rows -/

def Nine {α : Type} : Alg α → Prop
  | .done _ => True
  | .query x next => (∃ b, x = bits (tagged 9 b)) ∧ ∀ d, Nine (next d)

theorem Nine.bind {α β : Type} {k : α → Alg β} (hk : ∀ a, Nine (k a)) : ∀ {p : Alg α}, Nine p → Nine (p.bind k)
  | .done a, _ => hk a
  | .query _ _, h => ⟨h.1, fun d => Nine.bind hk (h.2 d)⟩

theorem Nine.values {α : Type} (v) : ∀ {p : Alg α}, Nine p → Nine (p.withValues v)
  | .done _, _ => trivial
  | .query x next, h => by
    unfold DeterministicOracleAlgorithm.withValues
    split
    exacts [Nine.values v (h.2 _), ⟨h.1, fun d => Nine.values v (h.2 d)⟩]

theorem Nine.asked {α : Type} : ∀ {p : Alg α}, Nine p → ∀ t, ∀ r ∈ (runL p t).support, ∀ x ∈ r.2.2, ∃ b, x = bits (tagged 9 b)
  | .done _, _, _, _, m, _, a => by rw [(PMF.mem_support_pure_iff ..).1 m] at a; cases a
  | .query y next, h, t, _, m, x, a => by
    obtain ⟨u, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨z, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rcases List.mem_append.1 a with a | a
    · split_ifs at a
      exacts [List.mem_singleton.1 a ▸ h.1, nomatch a]
    · exact (h.2 _).asked _ z w x a

theorem nine_keptJ {Weights Safeguard Verdict : Type} (protocol : Protocol Weights Safeguard Verdict) (string ω σ o hashes c) : Nine (statementsOf (keptJ protocol string ω σ o hashes) c) := by
  have one : ∀ {Secret : Type} s (part : Committed protocol.Name Secret) h σ (o : Option (Offline protocol.Name)), Nine ((o.elim (bare ({} : Release protocol.Name)) (shownBare ω s part h σ)).statement c) :=
    fun s part h σ o => by cases o; exacts [trivial, ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩]
  have cut : ∀ b : Bare, Nine (b.statement c) → Nine ((rangedBare protocol.model.copies b).statement c) := fun b h => by simp only [rangedBare]; split_ifs; exacts [h, trivial]
  refine Nine.bind (fun a => Nine.bind (k := fun b => .done (a, b)) (fun _ => trivial) (cut _ ?_)) (cut _ (one ..))
  cases protocol.safeguard; exacts [trivial, one ..]

theorem salted_not_nine {t : TL} {s : TreeShape} {leaf : Leaves} (z : s.rule.saltLength ≠ 0) {e} (m : e ∈ t.log s leaf) (b : Bytes) : e.2.1 ≠ bits (tagged 9 b) := fun q => by
  have l : ∀ d : Digest, (digestBytes d).length = 32 := length_digestBytes
  simp only [TL.log, List.mem_append, List.mem_flatMap] at m
  rcases m with (⟨p, -, m⟩ | m) | ⟨h, -, m⟩
  · cases r : s.rule with
    | salted _ _ => rw [r] at m; rw [List.mem_singleton.1 m] at q; exact absurd (tagged_use (by decide) (by decide) (bits_inj q)).1 (by decide)
    | _ => exact z (by rw [r]; rfl)
  · split_ifs at m
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact tagged_even (by simp only [List.length_append, l]; decide) (bits_inj q).symm
    · cases m
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact tagged_even (by simp only [List.length_append, TL.valAt_eq, l]; decide) (bits_inj q).symm

/-! ## Notes -/

abbrev Note : Type := ℕ × (ℕ → Finset ℕ)
def openedBy (l : List Note) (t : ℕ × ℕ) : Finset ℕ := l.foldr (fun n acc => (if n.1 = t.2 then n.2 t.1 else ∅) ∪ acc) ∅
theorem openedBy_snoc (n : Note) (t) : ∀ l : List Note, openedBy (l ++ [n]) t = openedBy l t ∪ if n.1 = t.2 then n.2 t.1 else ∅
  | [] => by simp [openedBy]
  | a :: l => by have := openedBy_snoc n t l; simp only [openedBy, List.cons_append, List.foldr_cons] at this ⊢; rw [this, Finset.union_assoc]

theorem shown_union {s : TreeShape} {P Q : Finset ℕ} {l : Loc} (h : l.Shown s (P ∪ Q)) : l.Shown s P ∨ l.Shown s Q := by
  cases l <;> simp only [Loc.Shown, Finset.mem_union] at h ⊢
  exacts [h, h, h.elim fun p a => a.1.imp (⟨p, ·, a.2⟩) (⟨p, ·, a.2⟩), h.elim fun p a => a.1.imp (⟨p, ·, a.2⟩) (⟨p, ·, a.2⟩)]

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- x is the input of an entry under one of the copies 1 to n. -/
def isRow {X : Type} (n : ℕ) (k : X × Value protocol Tape) (x : BitString) : Prop := ∃ e ∈ k.2.log, ∃ s c a, 1 ≤ c ∧ c ≤ n ∧ e.1 = At.copy s c a ∧ e.2.1 = x

def rowTrees : Finset (ℕ × ℕ) := Finset.range (copiesOf (protocol honest.first)).length ×ˢ Finset.Icc 1 (protocol honest.first).model.copies
def rowPub (l : List Note) (t : ℕ × ℕ) : Option (TreeShape × Finset ℕ) := if t ∈ rowTrees honest then some (copyShape (protocol honest.first) t.1, openedBy l t) else none
def rowAddr (t : ℕ × ℕ) (l : Loc) : At := .copy t.1 t.2 (l.ad 0)

variable {honest}

theorem rowPub_mem {l : List Note} {t y} : y ∈ rowPub honest l t ↔ t ∈ rowTrees honest ∧ y = (copyShape (protocol honest.first) t.1, openedBy l t) := by
  unfold rowPub; split_ifs with m <;> simp [m, eq_comm]

theorem tw_again {l : List Note} {κ} {g g' : Ghost T} (un : ¬ shownBy rowAddr (rowPub honest l) κ) (h : again κ g g' ≠ 0) : Tw honest (openedBy l) g g' := by
  rcases again_cases h with ⟨k, x, rfl, rfl⟩ | ⟨a, d, rfl, rfl⟩
  · refine ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun s c p m => dif_neg fun e => un fun y hy => ?_⟩
    subst e; obtain ⟨-, rfl⟩ := rowPub_mem.1 hy; exact .inl m
  · obtain ⟨t, y, hy, b, -, rfl, no⟩ := not_not.1 un
    obtain ⟨-, rfl⟩ := rowPub_mem.1 hy
    refine ⟨rfl, fun a z => dif_neg (z _ _ _), fun s c l' z => dif_neg fun e => no ?_, fun _ _ _ _ => rfl⟩
    obtain ⟨rfl, rfl, e'⟩ := At.copy.inj e
    exact (Loc.ad_inj e').2 ▸ z

theorem shownBy_snoc {l : List Note} {n : Note} {κ} (h : shownBy rowAddr (rowPub honest l) κ) : shownBy rowAddr (rowPub honest (l ++ [n])) κ := by
  cases κ with
  | inl k =>
    intro y hy
    obtain ⟨m, rfl⟩ := rowPub_mem.1 hy
    exact (h (_, _) (rowPub_mem.2 ⟨m, rfl⟩)).imp_left fun a => openedBy_snoc .. ▸ Finset.mem_union_left _ a
  | inr a =>
    rintro ⟨t, y, hy, b, m', e, no⟩
    obtain ⟨m, rfl⟩ := rowPub_mem.1 hy
    exact h ⟨t, _, rowPub_mem.2 ⟨m, rfl⟩, b, m', e, fun z => no (z.mono (openedBy_snoc .. ▸ Finset.subset_union_left))⟩

variable {keys : List HeldKey} {secrets : Secrets} {string : List Bytes} {admits sizes} (small : honest.Small admits sizes) (starts : honest.Starts secrets string)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
include small starts

theorem held_at {g : Ghost T} (ok : okAt honest keys secrets string g) {s c o} (one : 1 ≤ c) (le : c ≤ (protocol honest.first).model.copies)
    (h : (honest.held honest.first secrets string (coinsAt honest g.2.2) g.1.1)[s]? = some o) : (s, c) ∈ rowTrees honest ∧ s ≤ 1 ∧ (o.copy c).2.1 = copyShape (protocol honest.first) s ∧ Salted (o.copy c) := by
  have e := held_copies _ (honest.committers honest.first secrets g.1.1) string (coinsAt honest g.2.2) c
  have f : (copiesOf (protocol honest.first))[s]? = some ((o.copy c).1, (o.copy c).2.1) := by rw [← e, List.getElem?_map]; exact congrArg _ h
  have fit := fit_of honest string secrets small starts ok.1 _ o (List.mem_of_getElem? h)
  exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 f).1, Finset.mem_Icc.2 ⟨one, le⟩⟩, by rcases (copiesOf_at _ f).2 with ⟨a, -⟩ | ⟨a, -⟩ <;> omega,
    (copiesOf_at _ f).1, fit.salted c one (fit.copies ▸ le)⟩

theorem tree_form {g : Ghost T} (ok : okAt honest keys secrets string g) {t} (m : t ∈ rowTrees honest) : t.1 ≤ 1 ∧ (copyShape (protocol honest.first) t.1).leaves ≤ 2 ^ 40 ∧
    ∀ count, (copyShape (protocol honest.first) t.1).rule = .parts count → 2 ≤ count := by
  obtain ⟨a, b⟩ := Finset.mem_product.1 m
  have e := congrArg List.length (held_copies _ (honest.committers honest.first secrets g.1.1) string (coinsAt honest g.2.2) t.2)
  rw [List.length_map] at e
  obtain ⟨-, u, v, w⟩ := held_at small starts ok (Finset.mem_Icc.1 b).1 (Finset.mem_Icc.1 b).2 (List.getElem?_eq_getElem ((Finset.mem_range.1 a).trans_eq e.symm))
  exact ⟨u, v ▸ w.2.2.2.1, v ▸ w.2.2.2.2.1⟩

include covers

/-- A row is an entry of a copy's tree over the ghost's salts. -/
theorem row_entry {g : Ghost T} (ok : okAt honest keys secrets string g) {e} (m : e ∈ (fileAt honest keys secrets string g).result.2.2.log) {s c a} (one : 1 ≤ c) (le : c ≤ (protocol honest.first).model.copies)
    (q : e.1 = At.copy s c a) : (s, c) ∈ rowTrees honest ∧ (copyShape (protocol honest.first) s).rule.saltLength ≠ 0 ∧ ∃ y ∈ (tl fun l => g.2.2 (rowAddr (s, c) l)).log (copyShape (protocol honest.first) s) fun p =>
      (g.2.1 ((s, c), p), (((honest.held honest.first secrets string (coinsAt honest g.2.2) g.1.1)[s]?).map fun o => ((o.copy c).2.2 p).2).getD []), a = y.1.ad 0 ∧ e.2 = y.2 := by
  obtain ⟨o, ho, m⟩ := ((shelved_at small starts covers ok).1.log _ c one le e s a q).1 m
  simp only [givenOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.mem_def, Option.map_eq_some_iff] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨u, le1, sh, z⟩ := held_at small starts ok one le ho
  cases q
  refine ⟨u, sh ▸ z.1, y, ?_, rfl, rfl⟩
  simp only [ho, Option.map_some, Option.getD_some, ← sh]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  exacts [m', m']

/-! ## The start's law -/

omit small starts covers

variable (honest keys secrets string) (S : Finset At) (v : BitString → Option Digest) (table : Table)

def ghostLaw : PMF (Ghost T × Table × List BitString) :=
  (both (both (lawOf honest.sample) (runL ((preOf (protocol honest.first)).withValues v) table)) (both (saltsLaw keys) (labLaw S))).map fun x => (((x.1.1, x.1.2.1, others x.2.1), copies x.2.1, x.2.2), x.1.2.2)

def startOf (y : Ghost T × Table × List BitString) : Option (Commitment × List ProofFiles × (PubL (Σ mode, (protocol mode).Outcome) Report × List Note) × Ghost T) :=
  let file := fileAt honest keys secrets string y.1
  if startOk honest y.1.2.2 (heldAt honest keys secrets string y.1).1 ∧ Functional (file.now ++ []) then some (file.result.1, file.result.2.1, (⟨add y.2.1 (file.now ++ []), [], [], [], y.2.2, [], False⟩, []), y.1) else none

def Long (g : Ghost T) : Prop := ∀ s ≤ 1, ∀ c ≤ (protocol honest.first).model.copies, ∀ p < 2 ^ 40, (g.2.1 ((s, c), p)).length = 32

variable {honest keys secrets string S v table}

theorem ghost_mass (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) {y} (h : ghostLaw honest keys S v table y ≠ 0) : y.1.1.1 ∈ (lawOf honest.sample).support ∧ Long honest y.1 := by
  obtain ⟨x, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have σ := both_ne (p := draws (lawOf (drawBytes 32)) keys) (q := draws (lawOf (drawBytes 32)) keys) (both_ne (both_ne m).2).1
  refine ⟨(both_ne (both_ne m).1).1, fun s a c b p d => ?_⟩
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  exacts [drawBytes_length (draws_mem (σ := x.2.1.1) (covers.copy c b p d) σ.1), drawBytes_length (draws_mem (σ := x.2.1.2) (covers.copy c b p d) σ.2)]

theorem ghost_label {a : At} (m : a ∈ S) : Stable (ghostLaw honest keys S v table) fun y => (again (.inr a) y.1).map (·, y.2) :=
  Stable.image (Stable.snd _ (Stable.snd _ (labLaw_stable m))) _ fun x => by simp only [again, PMF.map_comp]; rfl

theorem ghost_salt {s c p : ℕ} (le : s ≤ 1) (m : .copy c p ∈ keys) : Stable (ghostLaw honest keys S v table) fun y => (again (.inl ((s, c), p)) y.1).map (·, y.2) := by
  have o : ∀ σ x, putCopies (fun _ => []) (Function.update σ (.copy c p) x) = putCopies (fun _ => []) σ := fun σ x => funext fun k => by cases k <;> simp [putCopies]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · refine Stable.image (Stable.snd _ (Stable.fst (Stable.fst (draws_stable _ m) _) _)) _ fun x => ?_
    simp only [again, redraw, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun b => ?_)
    simp only [Function.comp, others, mix, o, Prod.mk.injEq, and_true, true_and]
    funext ⟨⟨s', c'⟩, p'⟩
    by_cases e : s' = 0 <;> simp [copies, Function.update, e]
  · refine Stable.image (Stable.snd _ (Stable.fst (Stable.snd _ (draws_stable _ m)) _)) _ fun x => ?_
    simp only [again, redraw, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun b => ?_)
    simp only [Function.comp, others, mix, o, Prod.mk.injEq, and_true, true_and]
    funext ⟨⟨s', c'⟩, p'⟩
    by_cases e : s' = 0 <;> by_cases e' : s' = 1 <;> simp [copies, Function.update, e, e']

theorem fileB_bind {α X : Type} (t : Table) (p : PMF X) (k : X → FileLaw α) : fileB t (p.bind k) = p.bind fun x => fileB t (k x) := by
  simp only [fileB, fileO, obind, PMF.bind_bind, PMF.map_bind]

theorem start_image (programmed S' side) : (looseStart programmed (makerS honest S S' v (startOk honest) secrets string side keys) table).map (Option.map fun y => (y.1, y.2.1, y.2.2.1.erase, y.2.2.2)) =
    ((ghostLaw honest keys S v table).map (startOf honest keys secrets string)).map (Option.map fun y => (y.1, y.2.1, y.2.2.1.1.erase,
      ((y.2.2.2.2.2, y.2.2.2.1.1, mix y.2.2.2.1.2.2 y.2.2.2.2.1), (fileAt honest keys secrets string y.2.2.2).result.2.2), (fileAt honest keys secrets string y.2.2.2).shut)) := by
  rw [loose_start]
  simp only [makerS, fileB_bind, ghostLaw, both, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  simp only [Function.comp_def, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm, PMF.bind_comm (runL _ _)]
  refine congrArg _ (funext fun σ => ?_)
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm (runL _ _)]
  refine congrArg _ (funext fun ω => ?_)
  simp only [startOf, fileAt, heldAt, mix_split, mapFile, PMF.pure_map, fileV, fileB, fileO, obind, PMF.pure_bind]
  by_cases ok : startOk honest ω (saltBoth honest keys σ (heldOf honest secrets string ω r)).1
  · simp only [ok, if_true, true_and, Option.map_some, Option.elim]
    erw [DOA.bind_assoc, runL_done]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Option.bind_some]
    refine congrArg _ (funext fun z => congrArg _ ?_)
    split_ifs <;> first | contradiction | simp only [Option.map_some, Option.map_none, mix_split] <;> rfl
  · simp [ok, PMF.pure_map]

/-! ## The rows are noted -/

variable (honest keys secrets string S v table) (S' : T.Mode → Finset Bd) (side : Side protocol Report)

def draftAt (g : Ghost T) (b : Batch T.Mode) (d : Seated protocol b.mode × Told Report × (ℕ → Bytes) × (Bd → Digest)) :=
  let value := (fileAt honest keys secrets string g).result.2.2
  if DraftOk S' v b.mode value.kept d.1.1 d.2.2.1 d.2.2.2 ∧ side.follows b d.1 (draftPlay (protocol b.mode) value.kept d.1.1 d.2.2.2).result.1 then
    some (((statementsOf value.kept d.1.1.copy).withValues v).bind fun st => .done (draftFiled b.mode value d.1.1 d.2.1 d.2.2.1 d.2.2.2 st)) else none

def rowsAt (l : List Note) (g : Ghost T) : Set BitString := {x | ∃ e ∈ (fileAt honest keys secrets string g).result.2.2.log, ∃ s c a, e.1 = At.copy s c a ∧
  Twin2.Seen (copyShape (protocol honest.first) s) (openedBy l (s, c)) a ∧ e.2.1 = x}

variable {honest keys secrets string S} {N : ℕ} (inside : ∀ t ∈ rowTrees honest, ∀ l ∈ addrs (copyShape (protocol honest.first) t.1), rowAddr t l ∈ S)
  (few : ∑ t ∈ rowTrees honest, (addrs (copyShape (protocol honest.first) t.1)).length ≤ N)

def rowsNoted (programmed) : Noted programmed (makerS honest S S' v (startOk honest) secrets string side keys) table (isRow (protocol honest.first).model.copies) (Ghost T) (((ℕ × ℕ) × ℕ) ⊕ At) Note
    (fun _ => True) ((rowTrees honest).card / 2 ^ 256 + N / 2 ^ 512) where
  f g := (((g.2.2, g.1.1, mix g.1.2.2 g.2.1), (fileAt honest keys secrets string g).result.2.2), (fileAt honest keys secrets string g).shut)
  s := (ghostLaw honest keys S v table).map (startOf honest keys secrets string)
  Ω b := Seated protocol b.mode × Told Report × (ℕ → Bytes) × (Bd → Digest)
  D g b := (seatedAt honest side (fileAt honest keys secrets string g).result.2.2 b).bind fun z => (side.told b z.2).bind fun t =>
    (lawOf (drawList (4 * (protocol b.mode).slots) 32)).bind fun d => (labLaw (S' b.mode)).map fun ω => (z, t, d, ω)
  h := draftAt honest keys secrets string v S' side
  note g b d := (d.1.1.copy, copyOpened (protocol b.mode) (draftPlay (protocol b.mode) (fileAt honest keys secrets string g).result.2.2.kept d.1.1 d.2.2.2).moves)
  good g := okAt honest keys secrets string g ∧ Long honest g
  shown l := shownBy rowAddr (rowPub honest l)
  res := again
  rows := rowsAt honest keys secrets string
  start := start_image programmed S' side
  started c u p := by
    have mass : ∀ g, ((ghostLaw honest keys S v table).map (startOf honest keys secrets string)) (some (c, u, p, g)) =
        ∑' y, ghostLaw honest keys S v table (g, y) * if startOf honest keys secrets string (g, y) = some (c, u, p, g) then 1 else 0 := fun g => by
      rw [PMF.map_apply, ENNReal.tsum_prod']
      refine (tsum_eq_single g fun g' ne => ENNReal.tsum_eq_zero.2 fun y => if_neg fun e => ?_).trans (tsum_congr fun y => by simp only [eq_comm (a := some _)]; split_ifs <;> simp)
      unfold startOf at e; dsimp only at e; split_ifs at e; cases e; exact ne rfl
    have good : ∀ g, ((ghostLaw honest keys S v table).map (startOf honest keys secrets string)) (some (c, u, p, g)) ≠ 0 → (okAt honest keys secrets string g ∧ Long honest g) ∧ p.2 = [] := fun g z => by
      obtain ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 z
      unfold startOf at e; dsimp only at e; split_ifs at e with ok; cases e
      exact ⟨⟨⟨(ghost_mass covers m).1, ok.1⟩, (ghost_mass covers m).2⟩, rfl⟩
    refine ⟨fun κ un => ?_, fun g z => ⟨(good g z).1, Set.eq_empty_of_forall_notMem fun x ⟨_, _, s, c, a, _, ⟨l, _, sh⟩, _⟩ => by
      rw [(good g z).2] at sh; cases l <;> simp [Loc.Shown, openedBy] at sh⟩⟩
    by_cases ex : ∃ g, ((ghostLaw honest keys S v table).map (startOf honest keys secrets string)) (some (c, u, p, g)) ≠ 0
    swap
    · exact fun _ => by simp [not_not.1 (not_exists.1 ex _)]
    obtain ⟨g₀, z₀⟩ := ex
    have st : Stable (ghostLaw honest keys S v table) fun y => (again κ y.1).map (·, y.2) := by
      cases κ with
      | inl k =>
        simp only [shownBy, not_forall, not_or, not_le] at un
        obtain ⟨y, hy, -, lt, -⟩ := un
        obtain ⟨m, rfl⟩ := rowPub_mem.1 hy
        have f := tree_form small starts (good g₀ z₀).1.1 m
        exact ghost_salt f.1 (covers.copy _ (Finset.mem_Icc.1 (Finset.mem_product.1 m).2).2 _ (lt.trans_le f.2.1))
      | inr a =>
        obtain ⟨t, y, hy, b, hb, rfl, -⟩ := not_not.1 un
        obtain ⟨m, rfl⟩ := rowPub_mem.1 hy
        exact ghost_label (inside t m b hb)
    have go : ∀ {g g' : Ghost T} y, Tw honest (openedBy p.2) g g' → g.1.1 ∈ (lawOf honest.sample).support → startOf honest keys secrets string (g, y) = some (c, u, p, g) →
        startOf honest keys secrets string (g', y) = some (c, u, p, g') := fun {g g'} y tw r e => by
      unfold startOf at e ⊢; dsimp only at e ⊢; split_ifs at e with ok
      obtain ⟨a, b⟩ := tw.files small starts covers ⟨r, ok.1⟩
      have fn : Functional ((fileAt honest keys secrets string g').now ++ []) := by simpa only [Functional, List.append_nil, b] using ok.2
      rw [if_pos ⟨(tw.ok ⟨r, ok.1⟩).2, fn⟩, add_same fn (b := (fileAt honest keys secrets string g).now ++ []) (by simpa using b)]
      have pb := congrArg (published (protocol honest.first).model.copies) a
      cases e
      exact congrArg some (Prod.ext (congrArg Prod.fst pb :) (Prod.ext (congrArg Prod.snd pb :) rfl))
    simp only [mass]
    refine Stable.marginal (m := fun y => ghostLaw honest keys S v table y * if startOf honest keys secrets string y = some (c, u, p, y.1) then 1 else 0) (Stable.mul' st fun y y' m z => ?_)
    obtain ⟨g', w, rfl⟩ := (PMF.mem_support_map_iff ..).1 z
    have tw := tw_again un w
    exact if_congr ⟨go y.2 tw.symm (tw.fst ▸ (ghost_mass covers m).1), go y.2 tw (ghost_mass covers m).1⟩ rfl rfl
  draft g b := by simp only [makerS, draftLaw, draftFrom, PMF.map_bind, PMF.map_comp]; rfl
  mono _ _ _ := shownBy_snoc
  keeps g g' κ b l good _ un w := by
    have tw := tw_again un w
    have e := (tw.files small starts covers good.1).1
    have r : g'.1.1 = g.1.1 := congrArg (·.1) tw.fst
    refine ⟨by simp only [seatedAt, fileAt, startFiledV, heldAt, saltBoth, heldOf, r], fun d => ⟨by rw [(draftOk_trees (S := S') (v := v) (drawn := d.2.2.1) e).1], fun un' => ?_⟩⟩
    have tw' := tw_again un' w
    unfold draftAt
    simp only [(draftOk_trees (S := S') (v := v) (drawn := d.2.2.1) e).1, (draftOk_trees e).2]
    split_ifs with ok
    · refine .inr ⟨_, _, _, _, (congrArg (fun k => some (((statementsOf k d.1.1.copy).withValues v).bind fun st => .done (draftFiled b.mode (fileAt honest keys secrets string g').result.2.2 d.1.1 d.2.1 d.2.2.1 d.2.2.2 st))) e :), rfl, fun st => ?_⟩
      have h' := (shelved_at small starts covers (tw.ok good.1)).1
      rw [tw.coins, r] at h'
      refine draft_near (shelved_at small starts covers good.1).1 h' e ok.1 _ (fun s => ?_) st
      have sub : copyOpened (protocol b.mode) (draftPlay (protocol b.mode) (fileAt honest keys secrets string g).result.2.2.kept d.1.1 d.2.2.2).moves s ⊆
          openedBy (l ++ [(d.1.1.copy, copyOpened (protocol b.mode) (draftPlay (protocol b.mode) (fileAt honest keys secrets string g).result.2.2.kept d.1.1 d.2.2.2).moves)]) (s, d.1.1.copy) := by
        rw [openedBy_snoc, if_pos rfl]; exact Finset.subset_union_right
      have sh : copyShape (protocol b.mode) s = copyShape (protocol honest.first) s := (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => copyShape x.1 s) (small.oneRelease b.mode secrets g.1.1) :)
      refine ⟨fun x z => tw'.lab s _ x (sh ▸ z.mono sub), fun p m => ?_⟩
      by_cases z : s = 0
      · subst z; exact tw'.salt 0 _ p (sub m)
      · by_cases z' : s = 1
        · subst z'; exact tw'.salt 1 _ p (sub m)
        · simp only [shelfAt, shelfOf, if_neg z]
          exact tw'.salt 1 _ p (by rw [openedBy_snoc, if_pos rfl]; exact Finset.mem_union_right _ (by simpa [copyOpened, z] using m))
    · exact .inl ⟨rfl, rfl⟩
  shows g b d program t r l good _ e m := by
    unfold draftAt at e; dsimp only at e; split_ifs at e with ok; cases e
    rw [runL_done] at m
    obtain ⟨z, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine ⟨fun x ⟨e, he, s, c, a, q, ⟨y, hy, sh⟩, hx⟩ => ?_, fun x hx ⟨e, he, s, c, a, one, le, q, w⟩ => ?_⟩
    · rw [openedBy_snoc] at sh
      refine (shown_union sh).imp (fun w => ⟨e, he, s, c, a, q, ⟨y, hy, w⟩, hx⟩) fun w => ⟨e.2, List.mem_map_of_mem (List.mem_filter.2 ⟨he, decide_eq_true ?_⟩), hx⟩
      have shp : copyShape (protocol b.mode) s = copyShape (protocol honest.first) s := (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => copyShape x.1 s) (small.oneRelease b.mode secrets g.1.1) :)
      dsimp only at w
      split_ifs at w with k
      · exact ⟨s, a, k ▸ q, y, hy, shp ▸ w⟩
      · cases y <;> simp [Loc.Shown] at w
    · have nine : Nine (statementsOf (fileAt honest keys secrets string g).result.2.2.kept d.1.1.copy) :=
        (congrArg (fun k => Nine (statementsOf k d.1.1.copy)) (shelved_at small starts covers good.1).2.1).mpr (nine_keptJ ..)
      obtain ⟨u, rfl⟩ := (nine.values v).asked t z m' x hx
      obtain ⟨-, sl, y, hy, -, k⟩ := row_entry small starts covers good.1 he one le q
      exact salted_not_nine sl hy u (k ▸ w)
  hit l m x good un := by
    by_cases ex : ∃ g, m g ≠ 0
    swap
    · simp [not_not.1 (not_exists.1 ex _)]
    obtain ⟨g₀, z₀⟩ := ex
    refine le_trans (ENNReal.tsum_le_tsum fun g => ?_) (forest_hit (addr := rowAddr) (pub := rowPub honest l) (fun _ _ _ e => (Loc.ad_inj (At.copy.inj e).2.2).2) un (rowTrees honest)
      (le_trans (Finset.sum_le_sum fun t h => by rw [rowPub, if_pos h]; rfl) few) (fun t s hs => by obtain ⟨a, rfl⟩ := rowPub_mem.1 hs; exact (tree_form small starts (good g₀ z₀).1 a).2)
      (fun g t p => (((honest.held honest.first secrets string (coinsAt honest g.2.2) g.1.1)[t.1]?).map fun o => ((o.copy t.2).2.2 p).2).getD [])
      (fun g z t s hs p lt _ => by
        obtain ⟨a, rfl⟩ := rowPub_mem.1 hs
        have f := tree_form small starts (good g z).1 a
        exact (good g z).2 _ f.1 _ (Finset.mem_Icc.1 (Finset.mem_product.1 a).2).2 p (lt.trans_le f.2.1)) x)
    by_cases z : m g = 0
    · simp [z]
    refine mul_le_mul' le_rfl (Set.indicator_apply_le' (fun ⟨⟨e, he, s, c, a, one, le, q, w⟩, no⟩ => le_of_eq (Set.indicator_of_mem ?_ _).symm) fun _ => zero_le)
    obtain ⟨u, sl, y, hy, rfl, k⟩ := row_entry small starts covers (good g z).1 he one le q
    refine ⟨(s, c), u, _, rowPub_mem.2 ⟨u, rfl⟩, ⟨y, List.mem_filter.2 ⟨hy, decide_eq_true fun sh => no ⟨e, he, s, c, _, q, (seen_ad ..).2 sh, w⟩⟩, k ▸ w⟩, fun p j part b _ => sl ?_⟩
    rcases b.2.2 with ⟨r, -⟩ | ⟨_, r, -⟩ <;> rw [show (copyShape _ s).rule = _ from r] <;> rfl

include small starts covers inside few in
/-- **The rows' kind.** -/
theorem rows_kind (drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report honest.verdictOf) (programmed slotsOf slots) (scheduler)
    {adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)} {q parts : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (n : ℕ) :
    ((World.tested _ (firstTest drafter programmed (makerS honest S S' v (startOk honest) secrets string side keys) table slotsOf slots (isRow (protocol honest.first).model.copies))).experiment scheduler adversary n).run none ≤
      ((looseI drafter programmed (makerS honest S S' v (startOk honest) secrets string side keys) table slotsOf slots).experiment scheduler adversary n).run none +
        q * ((rowTrees honest).card / 2 ^ 256 + N / 2 ^ 512) :=
  (rowsNoted small starts covers v table S' side inside few programmed).bound drafter slotsOf slots (fun _ _ _ => trivial) bounded n

end FlashProve.Compiler.Twin2
