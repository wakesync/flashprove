-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalKitsCommon
import KL.TwinQuiet
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Proofs.Formats.Accepted
import Proofs.Outputs.Suits
import Proofs.SiteChecks.Secrets

open scoped Proofs.Conditions

/-! Services that read a safeguard alike have tables with equal rows under it, and weights extend to services that write them alike. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Extra.Deploy
open Statements Proofs.Sites Proofs.SiteChecks KL KL.Klv KL.Final KL.Klp.Rooms

def Near (a b : Setup) (X Y : Scrolls) : Prop :=
  (a.schedules.guard = b.schedules.guard ∧ a.schedules.index.onWord = b.schedules.index.onWord ∧ a.meaning.Shaped = b.meaning.Shaped) ∧ a.schedules.index.reads = [] ∧
    (X.fills.getD 0 {}).knows.filter (· ∉ a.schedules.index.here.claims) = (Y.fills.getD 0 {}).knows.filter (· ∉ b.schedules.index.here.claims)

theorem equal_rows {ι : Type} {kinds : ι → ℕ → Bool} (rooms : ∀ i, Rooms (kinds i)) {plans : ∀ i, (rooms i).Room → Scrolls} {first : ∀ i, (rooms i).Room → Bool} (planned : ∀ i, (rooms i).Planned (plans i) (first i)) (o : ι → ι) (oo : ∀ i, o (o i) = o i)
    (near : ∀ i, i = o i ∨ Near ((rooms i).setup 0) ((rooms (o i)).setup 0) (plans i 0) (plans (o i) 0)) (w : ∀ i, (rooms i).Weights) (G : ∀ i, (rooms i).Safeguard) :
    ∃ (g : ∀ i, (rooms i).Safeguard) (V : ∀ i, ((rooms i).setup 0).kernel.Witnesses) (M : ι → List Bytes → List ℕ → Scalar), ∀ i, (g i).1 = (G (o i)).1 ∧
      ((rooms i).setup 0).kernel.Meets ((plans i 0).plans ((rooms i).files 0).schedules.pair) (V i) ∧
      ∀ s, ((rooms i).setup 0).kernel.full (g i).1 ((V i).index s (w i, g i)) = M (o i) s := by
  let S i := ((rooms i).setup 0).kernel
  have alike i : ((S i).toPair.bare = (S (o i)).toPair.bare ∧ (S i).full = (S (o i)).full) ∧ (S i).Shaped = (S (o i)).Shaped := by
    obtain e | ⟨⟨g, x, s⟩, -⟩ := near i; · rw [← e]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    have b : (S i).toPair.bare = (S (o i)).toPair.bare := (congrArg₂ (fun (h : Half) (I : Index) => [h.code.len - h.tail - 1, h.rows - I.spare - 1]) g x :)
    refine ⟨⟨b, ?_⟩, s⟩
    funext _ _; unfold Guarded.full; rw [b, show (S i).guard.shape = (S (o i)).guard.shape from congrArg Half.shape g]
  let g i : (rooms i).Safeguard := ⟨(G (o i)).1, (congrArg (clip · _) (alike i).1.1).trans (G _).2.1, (congrFun (alike i).2 _).mpr (G _).2.2⟩
  choose W meets any using fun i => Rooms.Proof.someIndex (planned i) (.inr ⟨w i⟩)
  have zero i x : (W i).model.branch x = 0 := Nat.lt_one_iff.1 (((meets i).1 x).1.trans_eq ((List.length_map _).trans (Rooms.Proof.parts ((Rooms.Proof.sizes (planned i)).2 0).2).1))
  let own j s := (W j).index s (w j, g j)
  have full i (r : List ℕ → Scalar) : (S i).full (g i).1 r = (S (o i)).full (g (o i)).1 r :=
    (congrFun₂ (alike i).1.2 _ r).trans (congrArg (fun j => (S (o i)).full (G j).1 r) (oo i).symm)
  have mine i s : (S i).Fills ((plans i 0).fills.getD 0 {}) s (g i) (own i s) := by
    have k := (any i).1 s (w _, g _); dsimp only at k; rwa [zero] at k
  have fills i s : (S i).Fills ((plans i 0).fills.getD 0 {}) s (g i) (own (o i) s) := by
    obtain e | ⟨e, none, knows⟩ := near i; · exact e ▸ mine i s
    have x := e.2.1
    have here : (S i).index.here = (S (o i)).index.here := (congrArg Index.here x :)
    refine fun σ a _ c m => mine (o i) s σ (a.trans (full i _)) (fun _ r => ?_) c ?_
    · rw [show (S (o i)).index.reads = [] from (congrArg Index.reads x :).symm.trans none] at r; cases r
    by_cases u : c ∈ (S i).index.here.claims; · exact List.mem_append_left _ (here ▸ u)
    exact List.mem_append_right _ (List.mem_of_mem_filter ((congrArg (c ∈ ·) knows).mp (List.mem_filter.2 ⟨(List.mem_append.1 m).resolve_left u, decide_eq_true u⟩)))
  choose V k using fun i => (any i).2 (fun s y => if y.2 = g i then own (o i) s else (W i).index s y) fun s y => by
    dsimp only; split; swap; · exact (any i).1 s y
    rw [zero, ‹y.2 = g i›]; exact fills i s
  exact ⟨g, V, fun j s => (S j).full (g j).1 (own j s), fun i => ⟨rfl, (k i).1, fun s =>
    (congrArg ((S i).full (g i).1) ((congrFun₂ (k i).2.1 s (w i, g i)).trans (if_pos rfl))).trans (full i _)⟩⟩

theorem shared_secrets (J : CoServices) (alike : ∀ i, ∀ j ≠ i, J.commitmentOf i true = J.commitmentOf j true → 
    Near ((J.member i).verifierDescription.rooms.setup 0) ((J.member j).verifierDescription.rooms.setup 0) ((J.member i).proverDescription.contents 0) ((J.member j).proverDescription.contents 0))
    (w : ∀ i, (J.iop i).Weights) (same : ∀ i j, J.commitmentOf i false = J.commitmentOf j false → arrayOf (w i).1 = arrayOf (w j).1)
    (fits : ∀ j s p texts, (J.member j).proverDescription.Fits s p texts → (J.member j).proverDescription.isPartial p.1 → let V := (J.member j).verifierDescription
      Hush V (arrayOf (w j).1) ∨ Existence.Open V p.1 ∧ Existence.Narrow V s p texts)
    (i : Fin J.count) (g : ∀ j, Option (J.iop j).Safeguard) (single : Set.InjOn (J.commitmentOf · true) {j | (g j).isSome}) :
    ∃ T, ∃ x : { J with tables _ := T }.Secrets, (∀ j, (x.own j).1 = w j) ∧ ∀ j, ∀ y ∈ g j, (x.own j).2 = y := by
  let F j := (J.member j).verifierDescription
  obtain ⟨keeper, keeps, first⟩ : ∃ keeper : Fin J.commitments → Fin J.count, (∀ j, J.commitmentOf (keeper (J.commitmentOf j true)) true = J.commitmentOf j true) ∧ ∀ j, (g j).isSome → keeper (J.commitmentOf j true) = j := by
    have each k : ∃ a, (∀ j, J.commitmentOf j true = k → J.commitmentOf a true = k) ∧ ∀ j, J.commitmentOf j true = k → (g j).isSome → a = j := by
      by_cases u : ∃ a, J.commitmentOf a true = k ∧ (g a).isSome
      · obtain ⟨a, e, s⟩ := u; exact ⟨a, fun _ _ => e, fun j e' s' => single s s' (e.trans e'.symm)⟩
      by_cases v : ∃ a, J.commitmentOf a true = k
      · exact v.imp fun a e => ⟨fun _ _ => e, fun j e' s' => absurd ⟨j, e', s'⟩ u⟩
      exact ⟨i, fun j e => absurd ⟨j, e⟩ v, fun j e => absurd ⟨j, e⟩ v⟩
    choose keeper a b using each
    exact ⟨keeper, fun j => a _ j rfl, fun j => b _ j rfl⟩
  obtain ⟨g', V, M, k⟩ := equal_rows (fun j => (F j).rooms) (fun j => (J.member j).proverDescription.accepted) (fun j => keeper (J.commitmentOf j true)) (fun j => congrArg keeper (keeps j))
    (fun j => (eq_or_ne _ _).imp_right fun ne => alike j _ ne.symm (keeps j).symm) (fun j => (F j).weightsEquiv (w j))
    fun j => (F j).safeguardEquiv ((g j).getD (some_secrets _ ⟨w j⟩).choose.2)
  choose T rows ok using fun j => Existence.rows_of_staff (F j).full_outputsAgree (F j).full_verdictsAgree
    ⟨_, _, (J.member j).proverDescription.accepted, V j, (k j).2.1, 0, fun _ => [], 0, (Final.Proof.facts _).2.1.some⟩
  choose G e using fun j => (F j).safeguardEquiv.surjective (g' j)
  obtain rfl := funext e
  have matrix j : (T j).matrix (w j, G j) true = M (keeper (J.commitmentOf j true)) := funext fun s => by
    rw [Witnesses.matrix_eq, rows]; exact (k j).2.2 s
  refine ⟨T, ⟨fun j => (w j, G j), fun _ _ => [], fun _ a b c e => ?_, fun _ j s => (ok j _ s).imp_right fun y p texts b => y p texts
    ⟨(J.member j).proverDescription.admitted _ _ _ b, (em' _).elim (fun n => .inl (absurd · n)) fun part => (fits j _ _ _ b part).imp_left fun q _ => (hushed_set (F j) p.1 ((F j).weightsEquiv (w j))).2 q⟩⟩, fun _ => rfl,
    fun j y m => (F j).safeguardEquiv.injective (Subtype.ext ((k j).1.trans ?_))⟩
  · cases c
    · exact funext fun _ => same a b e
    · exact (matrix a).trans ((congrArg (M <| keeper ·) e).trans (matrix b).symm)
  · rw [first j (Option.isSome_of_mem m), show g j = some y from m]; rfl

theorem unfixed_of {files : ParsedVerifierDescription} (h : files.FixNothing) (d) : (files.rooms.setup 0).Unfixed d := fun q k => by
  unfold KL.Says.Further.fixesAt; split
  · simpa [KL.Says.Fix.Fixes.idle] using h q k
  · rfl

theorem spread {U V : ParsedVerifierDescription} [U.Faithful] [V.Faithful] (same : writtenForm (U.contents 0) false = writtenForm (V.contents 0) false) (free : V.FixNothing) (w : U.iop.Weights) :
    (∃ v : V.iop.Weights, arrayOf v.1 = arrayOf w.1) ∧ (Hush U (arrayOf w.1) → (∃ a, Hush V a) → Hush V (arrayOf w.1)) := by
  let u := U.weightsEquiv w
  have k := Final.Proof.format_read (T := (U.rooms.setup 0).schedules) (T' := (V.rooms.setup 0).schedules) same
  obtain ⟨v, e⟩ := V.weightsEquiv.surjective (Final.Proof.loose (V.rooms.setup 0) ⟨u.1, k.2 ▸ u.plain.2.1, (congrFun k.1 u.1).mp u.plain.2.2⟩ (unfixed_of free _))
  have e' : arrayOf v.1 = arrayOf w.1 := congrArg (·.1) e
  refine ⟨⟨v, e'⟩, fun q ⟨_, q'⟩ => e' ▸ (hushed_set V 0 (V.weightsEquiv v)).1 ?_⟩
  exact (show (V.weightsEquiv v).1 = u.1 from e') ▸ KL.Final.Proof.hushed same _ ⟨_, q'⟩ ((hushed_set U 0 u).2 q)

end Proofs.Extra.Deploy
