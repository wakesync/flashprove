-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartView.lean: the start of the maker with fresh salts (makerS) is rendered from the offline view: startJ (Render.start), start_views (MakerViews.start),
start_shelved (MakerViews.started: the value is on its shelf).
-/
import Hide.Twin2.StartShown
import Hide.Twin2.DraftView

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict : Type}

section
variable (protocol : Protocol Weights Safeguard Verdict) (string : List Bytes) (ω : At → Digest) (σ : Salts2) (o : List (Offline protocol.Name)) (hashes : Bytes × Bytes)

def keptJ : Kept := ranged protocol.model.copies ⟨o[0]?.elim (bare ({} : Release protocol.Name)) (shownBare ω 0 protocol.model hashes.1 σ.1),
  protocol.safeguard.elim (bare ({} : Release protocol.Name)) fun part => o[1]?.elim (bare ({} : Release protocol.Name)) (shownBare ω 1 part hashes.2 σ.2), string, hashes.1⟩

def nowJ : Entries := o[0]?.elim [] (shownNow ω 0 protocol.model hashes.1 σ.1) ++ protocol.safeguard.elim [] fun part => o[1]?.elim [] (shownNow ω 1 part hashes.2 σ.2)

omit protocol string o hashes in
/-- It holds the labels and salts of the copies only. -/
def shelfOf (kept : Kept) : Shelf := ⟨kept, fun | a@(.copy _ _ _) => ω a | _ => fun _ => false, fun secret c p => (if secret = 0 then σ.1 else σ.2) (.copy c p)⟩

/-- What Small says of each Held. -/
structure Fit (oracles : ℕ) (held : Held protocol.Name) : Prop extends Ready held oracles where
  copies : held.copies = protocol.model.copies
  salted : ∀ c, 1 ≤ c → c ≤ held.copies → Salted (held.copy c)

omit ω σ o hashes in
/-- Shelved's three facts on a copy. -/
def OnShelf (committers : protocol.Committers) (coins : ℕ → SetupCoins) (kept : Kept) (shelf : Shelf) (log : List (Entry At)) (c : ℕ) : Prop :=
  let helds := committers.held string coins
  let data := (helds.zipIdx.map fun h : Held protocol.Name × ℕ => h.1.offline (coins h.2).tosses).map fun x : Offline protocol.Name => x.data c
  (kept.model.data c = data.getD 0 ([], []) ∧ kept.safeguard.data c = data.getD 1 ([], [])) ∧
  List.Forall₂ (fun tree o => tree.1 = o.1.1 ∧ ∀ places, (∀ p ∈ places, p < o.1.2.1.leaves) →
    tree.2.opening places = (labRun shelf.labels (buildA (At.copy o.2 c) 0 o.1.2.1 o.1.2.2)).1.opening places) (treesAt protocol kept c) (givenOf shelf helds c).zipIdx ∧
  ∀ e s a, e.1 = At.copy s c a → (e ∈ log ↔ ∃ o ∈ (givenOf shelf helds c)[s]?, e ∈ lift (At.copy s c) 0 ((TL.of shelf.labels (At.copy s c) 0).log o.2.1 o.2.2))

theorem both_shown (committers : protocol.Committers) {keys oracles} (covers : Covers keys protocol.model.copies oracles) :
    let coins := coinsOf (anchorShapes protocol) ω
    let helds := committers.held string coins
    let salted := ((helds.map Held.trim).modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2)
    let o := helds.zipIdx.map fun h => h.1.offline (coins h.2).tosses
    let out := labRun ω (bothHeld protocol salted hashes)
    let kept := ranged protocol.model.copies (cutKept protocol (keptOf out.1 string hashes))
    (∀ held ∈ helds, Fit protocol oracles held) → (∀ entry ∈ salted.zipIdx, Played ω entry.2 entry.1) →
      (∀ entry ∈ helds.zipIdx, (entry.1.play (coins entry.2).tosses).result.2 = true) ∧
      noTrees kept = keptJ protocol string ω σ (cutAt (fun _ _ => ∅) o) hashes ∧
      (logEntries (out.2.filter fun e => startClass (salted[·]?) (fun s => tossesAt ω (At.proof s false)) e.1 = .now)).Perm (nowJ protocol ω σ (cutAt (fun _ _ => ∅) o) hashes) ∧
      ∀ c, 1 ≤ c → c ≤ protocol.model.copies → OnShelf protocol string committers coins kept (shelfOf ω σ kept) out.2 c := by
  have cut : ∀ kept s c shape leaves, labRun (shelfOf ω σ kept).labels (buildA (At.copy s c) 0 shape leaves) = labRun ω (buildA (At.copy s c) 0 shape leaves) := fun _ _ _ _ _ => by
    rw [labRun_build, labRun_build]; rfl
  have cut' : ∀ kept s c, TL.of (shelfOf ω σ kept).labels (At.copy s c) 0 = TL.of ω (At.copy s c) 0 := fun _ _ _ => rfl
  obtain ⟨model, safeguard⟩ := committers
  have shapes : ∀ part, protocol.safeguard = some part → copyShape protocol 1 = part.copy.2 ∧ (copyNames protocol).2 = part.copy.1 := fun part e => by simp [copyShape, copyNames, e]
  have one : ∀ {Secret : Type} {part : Committed protocol.Name Secret} (s h σ) (prover : part.Prover) coins, Fit protocol oracles (prover.held string coins) →
      Played ω s (saltHeld keys σ (prover.held string coins).trim) → coins.tosses = tossesAt ω (At.proof s false) →
      let held := prover.held string coins
      let out := labRun ω (heldA s part h (saltHeld keys σ held.trim))
      (held.play coins.tosses).result.2 = true ∧
      { rangedBare protocol.model.copies (bare out.1) with trees := fun _ => [] } = rangedBare protocol.model.copies (shownBare ω s part h σ ((held.offline coins.tosses).at fun _ => ∅)) ∧
      (∀ helds : ℕ → Option (Held protocol.Name), helds s = some (saltHeld keys σ held.trim) →
        (logEntries (out.2.filter fun e => startClass helds (fun s => tossesAt ω (At.proof s false)) e.1 = .now)).Perm (shownNow ω s part h σ ((held.offline coins.tosses).at fun _ => ∅))) ∧
      ∀ c, 1 ≤ c → c ≤ protocol.model.copies → (∃ tree, (bare out.1).trees c = [tree] ∧ ∀ places, (∀ p ∈ places, p < part.copy.2.leaves) → (cutTree part.copy.2.leaves tree).opening places =
          (labRun ω (buildA (At.copy s c) 0 part.copy.2 fun p => (σ (.copy c p), (prover.copy string c p).2))).1.opening places) ∧
        ∀ e s' a, e.1 = At.copy s' c a → (e ∈ out.2 ↔ s' = s ∧ e ∈ lift (At.copy s c) 0 ((TL.of ω (At.copy s c) 0).log part.copy.2 fun p => (σ (.copy c p), (prover.copy string c p).2))) :=
    fun {_ part} s h σ prover coins fit played e => by
      have n : part.copies = protocol.model.copies := fit.copies
      have like := like_held part string prover coins
      have covers' : Covers keys part.copies oracles := n ▸ covers
      dsimp only
      rw [e, ← n, ← offline_trim fit.toReady]
      refine ⟨kept_of_played ω s σ fit.toReady played, bare_shown ω s h σ like.trim fit.toReady.trim covers' played,
        fun _ here => now_shown ω s h σ like.trim fit.toReady.trim covers' played here, fun c a b => ?_⟩
      have same := copy_salted σ like covers' a b (fit.salted c a b)
      refine ⟨⟨_, held_trees ω s h _ a b, fun places inside => ?_⟩, fun e s' x at_ => ?_⟩
      · rw [cut_build ω _ 0 _ same]; exact if_pos inside
      · rw [(held_replay ω s h (Like.salt σ like.trim) played.finds played.kept).2.mem_iff, copy_mem ω s h at_, TL.log_inside _ _ same]
        exact and_congr_right fun _ => ⟨fun h => h.2.2, fun h => ⟨a, b, h⟩⟩
  simp only [OnShelf, cut, cut', Protocol.Committers.held, bothHeld, keptJ, nowJ, treesAt, cutKept, keptOf]
  generalize copyShape protocol 1 = shape' at shapes ⊢
  generalize (copyNames protocol).2 = name' at shapes ⊢
  have tosses : ∀ s, (coinsOf (anchorShapes protocol) ω s).tosses = tossesAt ω (At.proof s false) := fun _ => rfl
  generalize coinsOf (anchorShapes protocol) ω = coins at tosses ⊢
  revert safeguard shapes
  generalize protocol.safeguard = guard
  intro safeguard shapes fit played
  cases guard with
  | none =>
    simp only [Option.pelim_none, List.modify_nil, Option.elim_none, List.getD_nil, List.map_cons, List.map_nil, List.modify_zero_cons, List.modify_succ_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.elim_some, labRun_bind, labRun_pure, List.zipIdx_cons, List.zipIdx_nil, cutAt, List.append_nil, givenOf, List.forall_mem_cons, zero_add, List.getD_cons_zero,
      List.getD_cons_succ] at fit played ⊢
    obtain ⟨kept, files, now, copies⟩ := one 0 hashes.1 σ.1 model (coins 0) fit.1 played.1 (tosses 0)
    refine ⟨⟨kept, nofun⟩, congrArg (fun b => Kept.mk b _ string hashes.1) files, now _ rfl, fun c a b => ⟨⟨?_, ?_⟩, ?_, fun e s x at_ => ?_⟩⟩
    · exact (congrArg (·.data c) files).trans (if_pos ⟨a, b⟩)
    · exact if_pos ⟨a, b⟩
    · obtain ⟨tree, e, h⟩ := (copies c a b).1
      simp only [ranged, rangedBare, cutBare, e, List.map_cons, List.map_nil, List.cons_ne_nil, if_false]
      exact .cons ⟨rfl, h⟩ .nil
    · rw [(copies c a b).2 e s x at_]
      rcases s with _ | s <;> simp [shelfOf, Committed.Prover.held]
  | some part =>
    simp only [Option.pelim_some, List.map_cons, List.map_nil, List.modify_zero_cons, List.modify_succ_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.elim_some, labRun_bind, labRun_pure, List.zipIdx_cons, List.zipIdx_nil, cutAt, List.append_nil, givenOf, List.forall_mem_cons, zero_add, List.getD_cons_zero,
      List.getD_cons_succ] at fit played ⊢
    obtain ⟨kept, files, now, copies⟩ := one 0 hashes.1 σ.1 model (coins 0) fit.1 played.1 (tosses 0)
    obtain ⟨kept', files', now', copies'⟩ := one 1 hashes.2 σ.2 (safeguard part rfl) (coins 1) fit.2.1 played.2.1 (tosses 1)
    refine ⟨⟨kept, kept', nofun⟩, congrArg₂ (fun b b' => Kept.mk b b' string hashes.1) files files', ?_, fun c a b => ⟨⟨?_, ?_⟩, ?_, fun e s x at_ => ?_⟩⟩
    · rw [List.filter_append, logEntries, List.map_append]
      exact (now _ rfl).append (now' _ rfl)
    · exact (congrArg (·.data c) files).trans (if_pos ⟨a, b⟩)
    · exact (congrArg (·.data c) files').trans (if_pos ⟨a, b⟩)
    · obtain ⟨tree, e, h⟩ := (copies c a b).1
      obtain ⟨tree', e', h'⟩ := (copies' c a b).1
      simp only [ranged, rangedBare, cutBare, e, e', List.map_cons, List.map_nil, List.cons_ne_nil, if_false, (shapes part rfl).1, (shapes part rfl).2]
      exact .cons ⟨rfl, h⟩ (.cons ⟨rfl, h'⟩ .nil)
    · rw [List.mem_append, (copies c a b).2 e s x at_, (copies' c a b).2 e s x at_]
      rcases s with _ | _ | s <;> simp [shelfOf, Committed.Prover.held]
end

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (keys : List HeldKey) (v : BitString → Option Digest) (string : List Bytes) (table : Table)

/-- **Render.start.** -/
def startJ (ω : At → Digest) (o : Object honest) : PMF ((Commitment × List ProofFiles × Shelf) × Table) :=
  (saltsLaw keys).bind fun σ => (onTable ((preOf (protocol honest.first)).withValues v) table).map fun r =>
    let kept := keptJ (protocol honest.first) string ω σ o r.1
    (((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2, shelfOf ω σ kept), add r.2 (nowJ (protocol honest.first) ω σ o r.1))

variable (S : Finset At) (S' : T.Mode → Finset Bd) (secrets : Secrets) (side : Side protocol Report)

/-- MakerViews.pub, origin and good at makerS. -/
def pubS (k : (makerS honest S S' v (startOk honest) secrets string side keys).Kept) : Shelf := shelfOf k.1.1 k.1.2.2 (noTrees k.2.kept)
def originS (k : (makerS honest S S' v (startOk honest) secrets string side keys).Kept) : (At → Digest) × T.Randomness := (k.1.1, k.1.2.1)
def GoodS (k : (makerS honest S S' v (startOk honest) secrets string side keys).Kept) : Prop :=
  Shelved honest k.2 (pubS honest keys v string S S' secrets side k) secrets string (coinsAt honest k.1.1) k.1.2.1 ∧ k.1.2.1 ∈ (lawOf honest.sample).support ∧
    honest.KeptOffline honest.first secrets string (coinsAt honest k.1.1) k.1.2.1

variable {admits sizes} (small : honest.Small admits sizes) (starts : honest.Starts secrets string) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
include small starts

theorem fit_of {r} (drawn : r ∈ (lawOf honest.sample).support) (coins) : ∀ held ∈ honest.held honest.first secrets string coins r, Fit (protocol honest.first) sizes.oracles held := fun held m =>
  let ⟨a, b, _, _, c, d⟩ := (small.offline secrets string coins starts r drawn).2 held m
  ⟨⟨a.2.1, fun τ => (a.2.2 τ).2.2, b.2.2.2.1⟩, c, d⟩

include covers

/-- The start at labels, randomness and salts, on the public table. -/
theorem start_at {r} (drawn : r ∈ (lawOf honest.sample).support) (ω σ) {x}
    (mass : fileP table (mapFile (fun x => (x.1, x.2.1, (ω, r, σ), x.2.2)) (PMF.pure (fileV honest v (startOk honest) string ω (saltBoth honest keys σ (heldOf honest secrets string ω r))))) (some x) ≠ 0) :
    GoodS honest keys v string S S' secrets side x.1.2.2 ∧ x.1.2.2.1 = (ω, r, σ) := by
  simp only [fileP, mapFile, PMF.pure_map, obind, PMF.pure_bind, fileV] at mass
  split_ifs at mass with ok
  swap
  · simp at mass
  obtain ⟨y, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 mass
  dsimp only at mem
  erw [DOA.bind_assoc, onTable_bind] at mem
  obtain ⟨z, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem
  split_ifs at e
  obtain rfl := Option.some.inj e
  obtain ⟨kept, files, -, copies⟩ := both_shown (protocol honest.first) string ω σ z.1 (honest.committers honest.first secrets r) covers (fit_of honest string secrets small starts drawn _) ok
  have all := fun mode c a (b : c ≤ (protocol mode).model.copies) => (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => OnShelf x.1 string x.2 (coinsAt honest ω) _ _ _ c)
    (small.oneRelease mode secrets r)).mpr (copies c a ((congrArg (·.1.model.copies) (small.oneRelease mode secrets r) :) ▸ b))
  exact ⟨⟨⟨rfl, rfl, rfl, fun mode c a b => (all mode c a b).1, fun mode c a b => (all mode c a b).2.1, fun mode c a b => (all mode c a b).2.2⟩, drawn, kept⟩, rfl⟩

/-- **MakerViews.started.** -/
theorem start_shelved (x) (mass : fileP table (makerS honest S S' v (startOk honest) secrets string side keys).start (some x) ≠ 0) : GoodS honest keys v string S S' secrets side x.1.2.2 := by
  simp only [makerS, fileP, obind, PMF.bind_bind] at mass
  obtain ⟨ω, -, mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
  obtain ⟨r, drawn, mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
  obtain ⟨σ, -, mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
  exact (start_at honest keys v string table S S' secrets side small starts covers drawn ω σ mass).1

/-- **MakerViews.start.** -/
theorem start_views : UnderA ((fileP table (makerS honest S S' v (startOk honest) secrets string side keys).start).map
      (Option.map fun r => (((r.1.1, r.1.2.1, pubS honest keys v string S S' secrets side r.1.2.2), r.2), originS honest keys v string S S' secrets side r.1.2.2)))
    ((labLaw S).bind fun ω => obind (keptLaw (lawOf honest.sample) (honest.KeptOffline honest.first secrets string (coinsAt honest ω)) id) fun r =>
      (startJ honest keys v string table ω (cutAt (fun _ _ => ∅) (honest.offline honest.first secrets string (coinsAt honest ω) r))).map fun made => some (made, ω, r)) := by
  simp only [makerS, fileP, obind, keptLaw, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
  refine Twin.UnderA.bind _ fun ω _ => Twin.UnderA.bind _ fun r drawn => ?_
  by_cases kept : honest.KeptOffline honest.first secrets string (coinsAt honest ω) r
  · simp only [Function.comp, if_pos kept, Option.elim_some, id, startJ, PMF.map_bind]
    refine Twin.UnderA.bind _ fun σ _ => ?_
    simp only [mapFile, PMF.pure_map, PMF.pure_bind, fileV]
    split_ifs with ok
    · simp only [Option.map_some, Option.elim_some]
      erw [DOA.bind_assoc, onTable_bind]
      simp only [PMF.map_bind, PMF.map_comp]
      refine Twin.UnderA.bind _ fun z _ => ?_
      obtain ⟨-, files, now, -⟩ := both_shown (protocol honest.first) string ω σ z.1 (honest.committers honest.first secrets r) covers (fit_of honest string secrets small starts drawn _) ok
      erw [PMF.pure_map]
      dsimp only [Function.comp]
      split_ifs with functional
      · erw [List.append_nil] at functional
        refine le_of_eq_underA (congrArg PMF.pure ?_)
        simp only [pubS, originS, Option.map_some]
        erw [List.append_nil, add_same functional fun e => now.mem_iff, ← files]
        rfl
      · exact UnderA.abort _
    · simp only [Option.map_none, Option.elim_none, PMF.pure_map]; exact UnderA.abort _
  · refine fun a => (le_of_eq (by_contra fun ne => kept ?_)).trans zero_le
    obtain ⟨σ, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 ne
    rw [← PMF.map_bind] at mem
    obtain ⟨_ | x, mass, e⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
    · cases e
    · have := start_at honest keys v string table S S' secrets side small starts covers drawn ω σ mass
      have k := this.1.2.2
      rwa [this.2] at k

end FlashProve.Compiler.Twin2
