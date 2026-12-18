-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsTwin.lean: two starts that differ only in salts and labels of copies that aren't shown: the same files, public entries and cut; and two values over such shelves give the same draft.
About definitions, not programs.
-/
import Hide.Twin2.StartBlind
import Hide.Twin2.RowsLoose
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Name Secret : Type} [DecidableEq Name] {ω ω' : At → Digest} {σ σ' : HeldKey → Bytes}

theorem shown_rows (s : ℕ) (part : Committed Name Secret) (hashes : Bytes) (o : Offline Name) (off : ∀ a, (∀ s c b, a ≠ .copy s c b) → ω' a = ω a)
    (roots : copyRootAt ω' s part = copyRootAt ω s part) (salts : ∀ k, (∀ c p, k ≠ .copy c p) → σ' k = σ k) :
    shownBare ω' s part hashes σ' o = shownBare ω s part hashes σ o ∧ shownNow ω' s part hashes σ' o = shownNow ω s part hashes σ o := by
  have anchor : TL.of ω' (At.anchor s) 0 = TL.of ω (At.anchor s) 0 := TL.of_congr fun l => off _ nofun
  have sealed : TL.of ω' (At.seal s) 0 = TL.of ω (At.seal s) 0 := TL.of_congr fun l => off _ nofun
  have upper : upperAt ω' s part = upperAt ω s part := by
    rw [upperAt, roots]
    exact labRun_congr _ fun e m => by rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact off _ nofun
  have point : labRun ω' (pointA s part (rootAt ω' s part)) = labRun ω (pointA s part (rootAt ω s part)) := by
    rw [rootAt, anchor]
    refine labRun_congr _ fun e m => ?_
    simp only [pointA, chainA, cellA, labRun_bind, labRun_ask, labRun_pure, List.append_nil, List.mem_append, List.mem_singleton] at m
    rcases m with rfl | rfl <;> exact off _ nofun
  have a : ∀ p, σ' (.anchor p) = σ (.anchor p) := fun _ => salts _ nofun
  have b : σ' .sealed = σ .sealed := salts _ nofun
  have commit : ω' (.commitment s) = ω (.commitment s) := off _ nofun
  have proof : shownProof ω' s part hashes σ' o = shownProof ω s part hashes σ o := by
    simp only [shownProof, upper, HashCore.Hide.Twin2.sealAt, seenAt, sealed, anchor, a, b]
    exact proofOf_congr _ _ (fun a _ => (off (.proof s false a) nofun).symm) (sameAt_refl ..) fun k y _ => ⟨fun l _ => off (.proof s false _) nofun, fun _ _ _ => salts _ nofun⟩
  exact ⟨by simp only [shownBare, proof, upper, roots, commit, HashCore.Hide.Twin2.sealAt, sealed], by simp only [shownNow, proof, upper, point, commit, HashCore.Hide.Twin2.sealAt, sealed, anchor, a, b]⟩

theorem played_rows {s : ℕ} {keys} {H : Held Name} (off : ∀ a, (∀ s c b, a ≠ .copy s c b) → ω' a = ω a) (salts : ∀ k, (∀ c p, k ≠ .copy c p) → σ' k = σ k)
    (h : Played ω s (saltHeld keys σ H)) : Played ω' s (saltHeld keys σ' H) := by
  have t : tossesAt ω' (At.proof s false) = tossesAt ω (At.proof s false) := funext₂ fun _ _ => off _ nofun
  have p : (fun κ : ℕ × ℕ => σ' (.proof κ.1 κ.2)) = fun κ => σ (.proof κ.1 κ.2) := funext fun _ => salts _ nofun
  have e : heldPlay ω' s (saltHeld keys σ' H) = heldPlay ω s (saltHeld keys σ H) := by simp only [heldPlay, play_saltHeld, t, p]
  refine ⟨?_, ?_, e ▸ h.kept⟩
  · have := h.regular
    simp only [saltHeld, p] at this ⊢
    exact this
  · rw [e, ← finds_blind, finds_congr (ω := ω) fun _ _ => off (.proof s false _) nofun]; exact h.finds

theorem lookup_named {X : Type} (nm : X → Name) (name : Name) : ∀ (L : List X) (k : ℕ), (∀ (Y : Type) (F : X × ℕ → Y), ((L.zipIdx k).map fun o => (nm o.1, F o)).lookup name = none) ∨
    ∃ s o, L[s]? = some o ∧ nm o = name ∧ (∀ j < s, ∀ o' ∈ L[j]?, nm o' ≠ name) ∧ ∀ (Y : Type) (F : X × ℕ → Y), ((L.zipIdx k).map fun o => (nm o.1, F o)).lookup name = some (F (o, k + s))
  | [], _ => .inl fun _ _ => rfl
  | o :: L, k => by
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons]
    cases e : name == nm o with
    | true => exact .inr ⟨0, o, rfl, (beq_iff_eq.1 e).symm, nofun, fun _ _ => rfl⟩
    | false =>
      refine (lookup_named nm name L (k + 1)).imp id fun ⟨s, o', a, b, c, d⟩ => ⟨s + 1, o', a, b, fun j lt x m => ?_, fun Y F => by rw [d, Nat.add_assoc, Nat.add_comm 1]⟩
      obtain _ | j := j
      · cases m; exact fun q => by simp [q] at e
      · exact c j (by omega) x m

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}

theorem draft_log_trees (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (drawn ω st) : (draftRun mode kept prover drawn ω st).2 = (draftRun mode (noTrees kept) prover drawn ω st).2 := by
  simp only [draftRun, draftA, labRun_bind, labRun_pure]
  rw [(write_blind ω _ _ _ _ _ _ _).2.2]; rfl

theorem draftOk_trees {S v} {mode : T.Mode} {kept kept' : Kept} (e : noTrees kept' = noTrees kept) {prover : (protocol mode).Prover} {drawn ω} :
    draftPlay (protocol mode) kept' prover ω = draftPlay (protocol mode) kept prover ω ∧ (DraftOk S v mode kept' prover drawn ω ↔ DraftOk S v mode kept prover drawn ω) := by
  have p : draftPlay (protocol mode) kept' prover ω = draftPlay (protocol mode) kept prover ω := (congrArg (draftPlay (protocol mode) · prover ω) e :)
  exact ⟨p, by simp only [DraftOk, p, draft_log_trees mode kept', draft_log_trees mode kept, e]⟩

/-- **Two values whose shelves agree where the batch opens its copy give one draft.** -/
theorem draft_near {value value' : Value protocol Tape} {shelf shelf' : Shelf} {secrets string coins r} (h : Shelved honest value shelf secrets string coins r) (h' : Shelved honest value' shelf' secrets string coins r)
    (e : noTrees value'.kept = noTrees value.kept) {S v} {mode : T.Mode} {prover : (protocol mode).Prover} {drawn ω} (ok : DraftOk S v mode value.kept prover drawn ω) (told : Told Report)
    (same : ∀ s, let P := copyOpened (protocol mode) (draftPlay (protocol mode) value.kept prover ω).moves s
      (∀ l, HashCore.Hide.Twin2.Seen (copyShape (protocol mode) s) P l → shelf'.labels (.copy s prover.copy (l.ad 0)) = shelf.labels (.copy s prover.copy (l.ad 0))) ∧ ∀ p ∈ P, shelf'.salts s prover.copy p = shelf.salts s prover.copy p)
    (st) : let F := draftFiled mode value prover told drawn ω st; let F' := draftFiled mode value' prover told drawn ω st
      F'.result = F.result ∧ F'.shut = F.shut ∧ ∀ x, x ∈ F'.now ++ F'.again ↔ x ∈ F.now ++ F.again := by
  obtain ⟨one, le, -, finds, inside, -⟩ := id ok
  have play := (draftOk_trees (S := S) (v := v) e (prover := prover) (drawn := drawn) (ω := ω)).1
  set helds := honest.held mode secrets string coins r
  have at_ : ∀ s o, helds[s]? = some o → (o.copy prover.copy).2.1 = copyShape (protocol mode) s ∧ (s = 0 ∧ (o.copy prover.copy).1 = (copyNames (protocol mode)).1 ∨ s = 1 ∧ (o.copy prover.copy).1 = (copyNames (protocol mode)).2) :=
    fun s o a => copiesOf_at (protocol mode) (o := ((o.copy prover.copy).1, (o.copy prover.copy).2.1)) (by rw [← held_copies _ (honest.committers mode secrets r) string coins prover.copy, List.getElem?_map]; exact congrArg _ a)
  have lab := fun s l z => (TL.at_of shelf'.labels (At.copy s prover.copy) 0 l).trans (((same s).1 l z).trans (TL.at_of shelf.labels (At.copy s prover.copy) 0 l).symm)
  have run : draftRun mode value'.kept prover drawn ω st = draftRun mode value.kept prover drawn ω st := by
    have k := congrArg Kept.model e; have k' := congrArg Kept.safeguard e
    simp only [noTrees, Bare.mk.injEq] at k k'
    simp only [draftRun, draftA, labRun_bind, labRun_pure, k.2.1, k.2.2.1, k.2.2.2.2.2, k'.1, k'.2.1, k'.2.2.1, k'.2.2.2.2.2, show value'.kept.string = value.kept.string from congrArg (·.string) e,
      show value'.kept.hashes = value.kept.hashes from congrArg (·.hashes) e]
    rw [write_inside ω (fun _ => Bd.proof) _ _ _ [] finds fun names places marked found m name n => ?_]
    have on : ∀ p ∈ places, p ∈ FlashProve.Compiler.opened (draftPlay (protocol mode) value.kept prover ω).moves name := fun p mp => List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, m, by simpa [n] using mp⟩)
    have sub : ∀ s o, helds[s]? = some o → (o.copy prover.copy).1 = name → (∀ j < s, ∀ o' ∈ helds[j]?, (o'.copy prover.copy).1 ≠ name) →
        ∀ p ∈ places, p ∈ copyOpened (protocol mode) (draftPlay (protocol mode) value.kept prover ω).moves s := fun s o a b c p mp => by
      rcases (at_ s o a).2 with ⟨rfl, q⟩ | ⟨rfl, q⟩
      · rw [copyOpened, if_pos rfl, ← q, b]; exact on p mp
      · obtain ⟨o₀, a₀⟩ : ∃ o₀, helds[0]? = some o₀ := ⟨_, List.getElem?_eq_getElem (lt_trans one_pos (List.getElem?_eq_some_iff.1 a).1)⟩
        rw [copyOpened, if_neg one_ne_zero, openedSecond, ← q, b, if_neg fun z => c 0 one_pos o₀ a₀ (by simpa [← z] using (at_ 0 o₀ a₀).2)]; exact on p mp
    have first := lookup_named (fun h : Held _ => (h.copy prover.copy).1) name helds 0
    have ins : ∀ sh : Shelf, ∀ o ∈ (givenOf sh helds prover.copy).lookup name, ∀ p ∈ places, p < o.1.leaves := fun sh o a p mp => by
      rcases first with c | ⟨s, y, b, c, d, f⟩
      · exact nomatch (c _ _).symm.trans a
      · cases (f _ _).symm.trans a
        exact (at_ s y b).1 ▸ inside s p (sub s y b c d p mp)
    refine (open_alike (h'.trees mode _ one le) (ins _)).trans (Eq.trans ?_ (open_alike (h.trees mode _ one le) (ins _)).symm)
    have z : ∀ (sh : Shelf) (G : (_ × TreeShape × Leaves) × ℕ → Tree), (givenOf sh helds prover.copy).zipIdx.map (fun o => (o.1.1, G o)) = helds.zipIdx.map fun o =>
        ((o.1.copy prover.copy).1, G (((o.1.copy prover.copy).1, (o.1.copy prover.copy).2.1, fun p => (sh.salts o.2 prover.copy p, ((o.1.copy prover.copy).2.2 p).2)), o.2)) := fun sh G =>
      List.ext_getElem (by simp [givenOf]) fun _ _ _ => by simp [givenOf]
    rw [z, z]
    rcases first with c | ⟨s, y, b, c, d, f⟩
    · rw [c, c]
    · rw [f, f]
      simp only [Option.map_some, labRun_build, Nat.zero_add, (at_ s y b).1]
      exact congrArg some (congrArg₂ _ (contents_congr _ fun p mp => Prod.ext ((same s).2 p (sub s y b c d p mp)) rfl) (TL.beside_seen (lab s) (sub s y b c d)))
  have cls : draftClass (protocol mode) value'.kept prover ω = draftClass (protocol mode) value.kept prover ω := by unfold draftClass; rw [play]
  refine ⟨by simp only [draftFiled, run], by simp only [draftFiled, run, cls], fun x => ?_⟩
  simp only [draftFiled, run, cls, play, List.mem_append]
  refine or_congr Iff.rfl ?_
  have key : ∀ {value : Value protocol Tape} {shelf}, Shelved honest value shelf secrets string coins r → ∀ moves, x ∈ shownAgain (protocol mode) value.log prover.copy moves ↔ ∃ s, ∃ o ∈ helds[s]?,
      ∃ y ∈ (TL.of shelf.labels (At.copy s prover.copy) 0).now (copyShape (protocol mode) s) (fun p => (shelf.salts s prover.copy p, ((o.copy prover.copy).2.2 p).2)) (copyOpened (protocol mode) moves s), y.2 = x := fun {value shelf} h moves => by
    simp only [shownAgain, logEntries, List.mem_map, List.mem_filter, decide_eq_true_eq, TL.now]
    constructor
    · rintro ⟨y, ⟨m, s, a, q, z⟩, rfl⟩
      obtain ⟨o, ho, m⟩ := (h.log mode _ one le y s a q).1 m
      simp only [givenOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.mem_def, Option.map_eq_some_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      cases q
      exact ⟨s, o, ho, y, ⟨by simpa [(at_ s o ho).1] using m', (seen_ad ..).1 z⟩, rfl⟩
    · rintro ⟨s, o, ho, y, ⟨m, z⟩, rfl⟩
      refine ⟨(.copy s prover.copy (y.1.ad 0), y.2), ⟨(h.log mode _ one le _ s _ rfl).2 ⟨_, by
        simp only [givenOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.mem_def]; exact congrArg _ ho, List.mem_map_of_mem ?_⟩, s, _, rfl, (seen_ad ..).2 z⟩, rfl⟩
      simpa [(at_ s o ho).1] using m
  rw [key h', key h]
  refine exists_congr fun s => exists_congr fun o => and_congr_right fun _ => ?_
  rw [(TL.now_seen (lab s) fun p => (shelf'.salts s prover.copy p, ((o.copy prover.copy).2.2 p).2)).trans (TL.now_congr _ _ (leaf' := fun p => (shelf.salts s prover.copy p, ((o.copy prover.copy).2.2 p).2)) fun p m => Prod.ext ((same s).2 p m) rfl)]

end FlashProve.Compiler.Twin2
