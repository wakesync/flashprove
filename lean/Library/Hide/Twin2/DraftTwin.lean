-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftTwin.lean: draft_near over any list of Held (so after links too). About definitions, not programs.
-/
import Hide.Twin2.RowsTwin
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Safeguard Verdict : Type} {T : ServiceTypes} {Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

/-- The trees and the log of a copy are those of the shelf. -/
def Laid {Weights : Type} (P : Protocol Weights Safeguard Verdict) (kept : Kept) (log : List (Entry At)) (shelf : Shelf) (helds : List (Held P.Name)) (c : ℕ) : Prop :=
  List.Forall₂ (fun tree o => tree.1 = o.1.1 ∧ ∀ places, (∀ p ∈ places, p < o.1.2.1.leaves) →
    tree.2.opening places = (labRun shelf.labels (buildA (At.copy o.2 c) 0 o.1.2.1 o.1.2.2)).1.opening places) (treesAt P kept c) (givenOf shelf helds c).zipIdx ∧
  ∀ e s a, e.1 = At.copy s c a → (e ∈ log ↔ ∃ o ∈ (givenOf shelf helds c)[s]?, e ∈ lift (At.copy s c) 0 ((TL.of shelf.labels (At.copy s c) 0).log o.2.1 o.2.2))

/-- **Two values whose shelves agree where the batch opens its copy give one draft.** -/
theorem draft_twin {value value' : Value protocol Tape} {shelf shelf' : Shelf} {mode : T.Mode} {prover : (protocol mode).Prover} {helds : List (Held (protocol mode).Name)}
    (names : helds.map (fun h => ((h.copy prover.copy).1, (h.copy prover.copy).2.1)) = copiesOf (protocol mode)) (h : Laid (protocol mode) value.kept value.log shelf helds prover.copy)
    (h' : Laid (protocol mode) value'.kept value'.log shelf' helds prover.copy) (e : noTrees value'.kept = noTrees value.kept) {S v} {drawn ω} (ok : DraftOk S v mode value.kept prover drawn ω) (told : Told Report)
    (same : ∀ s, let P := copyOpened (protocol mode) (draftPlay (protocol mode) value.kept prover ω).moves s
      (∀ l, HashCore.Hide.Twin2.Seen (copyShape (protocol mode) s) P l → shelf'.labels (.copy s prover.copy (l.ad 0)) = shelf.labels (.copy s prover.copy (l.ad 0))) ∧ ∀ p ∈ P, shelf'.salts s prover.copy p = shelf.salts s prover.copy p)
    (st) : let F := draftFiled mode value prover told drawn ω st; let F' := draftFiled mode value' prover told drawn ω st
      F'.result = F.result ∧ F'.shut = F.shut ∧ ∀ x, x ∈ F'.now ++ F'.again ↔ x ∈ F.now ++ F.again := by
  obtain ⟨-, -, -, finds, inside, -⟩ := id ok
  have play := (draftOk_trees (S := S) (v := v) e (prover := prover) (drawn := drawn) (ω := ω)).1
  have at_ : ∀ s o, helds[s]? = some o → (o.copy prover.copy).2.1 = copyShape (protocol mode) s ∧ (s = 0 ∧ (o.copy prover.copy).1 = (copyNames (protocol mode)).1 ∨ s = 1 ∧ (o.copy prover.copy).1 = (copyNames (protocol mode)).2) :=
    fun s o a => copiesOf_at (protocol mode) (o := ((o.copy prover.copy).1, (o.copy prover.copy).2.1)) (by rw [← names, List.getElem?_map]; exact congrArg _ a)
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
    refine (open_alike h'.1 (ins _)).trans (Eq.trans ?_ (open_alike h.1 (ins _)).symm)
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
  have key : ∀ {value : Value protocol Tape} {shelf}, Laid (protocol mode) value.kept value.log shelf helds prover.copy → ∀ moves, x ∈ shownAgain (protocol mode) value.log prover.copy moves ↔ ∃ s, ∃ o ∈ helds[s]?,
      ∃ y ∈ (TL.of shelf.labels (At.copy s prover.copy) 0).now (copyShape (protocol mode) s) (fun p => (shelf.salts s prover.copy p, ((o.copy prover.copy).2.2 p).2)) (copyOpened (protocol mode) moves s), y.2 = x := fun {value shelf} h moves => by
    simp only [shownAgain, logEntries, List.mem_map, List.mem_filter, decide_eq_true_eq, TL.now]
    constructor
    · rintro ⟨y, ⟨m, s, a, q, z⟩, rfl⟩
      obtain ⟨o, ho, m⟩ := (h.2 y s a q).1 m
      simp only [givenOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.mem_def, Option.map_eq_some_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      cases q
      exact ⟨s, o, ho, y, ⟨by simpa [(at_ s o ho).1] using m', (seen_ad ..).1 z⟩, rfl⟩
    · rintro ⟨s, o, ho, y, ⟨m, z⟩, rfl⟩
      refine ⟨(.copy s prover.copy (y.1.ad 0), y.2), ⟨(h.2 _ s _ rfl).2 ⟨_, by
        simp only [givenOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.mem_def]; exact congrArg _ ho, List.mem_map_of_mem ?_⟩, s, _, rfl, (seen_ad ..).2 z⟩, rfl⟩
      simpa [(at_ s o ho).1] using m
  rw [key h', key h]
  refine exists_congr fun s => exists_congr fun o => and_congr_right fun _ => ?_
  rw [(TL.now_seen (lab s) fun p => (shelf'.salts s prover.copy p, ((o.copy prover.copy).2.2 p).2)).trans (TL.now_congr _ _ (leaf' := fun p => (shelf.salts s prover.copy p, ((o.copy prover.copy).2.2 p).2)) fun p m => Prod.ext ((same s).2 p m) rfl)]

end FlashProve.Compiler.Twin2
