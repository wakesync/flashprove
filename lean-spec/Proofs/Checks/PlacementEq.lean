-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBatches
import Proofs.Checks.Basics
import Proofs.Checks.Before
import Proofs.Standard.Oracle
import Proofs.Standard.Requests
open Statements
open KL.Klv (Papers)
open KL.Final (Setup PublicFiles)
namespace PlacementEq
theorem entries_list (b : ByteArray) : (Papers.entries b).toList = ents b.data.toList := by
  simp only [Papers.entries, ents, Array.toList_map, Array.toList_range, Array.length_toList]
  refine List.map_congr_left fun j _ => ?_
  show FlashProve.Compiler.number (b.extract _ _).data.toList = _
  simp [List.extract]; rw [number_eq_old]; rfl
theorem bang (a : Array ℕ) (j : ℕ) : a[j]! = a.toList.getD j 0 := by simp [getElem!_def, List.getD_eq_getElem?_getD]; cases a[j]? <;> rfl
theorem bang' (a : Array ℕ) (j : ℕ) : a[j]! = a.getD j 0 := by rw [bang]; simp
theorem most (l : List ℕ) (x) : l.foldr max 0 ≤ x ↔ ∀ y ∈ l, y ≤ x := by induction l <;> simp [*]
variable {T : Papers}
theorem earliest_le (z : T.spans ≠ 0) (j x) : (batchShapeOf T true).earliest j ≤ x ↔ ∀ q ∈ T.lists, q.2.2[j]! ≤ x := by
  simp only [batchShapeOf, z, ne_eq, not_false_eq_true, and_self, if_true, most, List.forall_mem_map, bang']
theorem track_is (z : T.spans ≠ 0) : (batchShapeOf T true).track = T.spans := by simp [batchShapeOf, z]
theorem fits_iff (z : T.spans ≠ 0) (b) : T.Fits b ↔ b.size = 4 * T.slots ∧ Good (batchShapeOf T true) (ents b.data.toList) := by
  unfold Papers.Fits Good; simp only [z, if_false, false_or, earliest_le z, track_is z, bang (Papers.entries b), entries_list]
  refine and_congr_right fun h => (and_iff_right ?_).symm
  show _ = T.slots; simp [ents]; have : b.data.size = 4 * T.slots := h; omega

/-- The implementation's validity of a request in m rows. -/
theorem valid_iff (q : T.terms.question ≠ 0) (s m x y) : (KL.Ends.request x y).Valid { T.terms with rows := m } ↔
    (request x y).Fits T.terms.vocabulary ((batchShapeOf T s).longestIn m) T.terms.start := by
  have t : (KL.Ends.request x y).text = (request x y).text := rfl
  have p : (KL.Ends.request x y).promptLength = (request x y).promptLength := rfl
  have h : (KL.Ends.request x y).temperature = (request x y).temperature := rfl
  simp only [KL.Ends.Request.Valid, KL.Ends.Request.length, KL.Ends.Request.token, t, p, h, DecodedRequest.Fits, BatchShape.longestIn, batchShapeOf, if_neg q, KL.Ends.promptRows, KL.Ends.Manner.added]
  generalize request x y = r
  have first (l : 0 < r.text.length) (u : ℕ) : r.text.getD 0 0 = u ↔ r.text.head? = some u := by revert l; cases r.text <;> simp
  constructor
  · rintro ⟨a, b, c, d, ⟨e, f⟩, g⟩; refine ⟨c, a, b, ?_, d, fun u k => (first (by omega) u).1 (e u k)⟩
    revert f g; by_cases z : T.terms.shut = 0 <;> cases T.terms.prompted <;> simp only [z, if_true, if_false, Option.elim, Option.getD, Option.mem_def, Option.some.injEq, forall_eq'] <;> intro f g <;> omega
  · rintro ⟨c, a, b, g, d, e⟩; refine ⟨a, b, c, d, ⟨fun u k => (first (by omega) u).2 (e u k), fun n k => ?_⟩, by omega, fun z => ?_⟩
    · rw [Option.mem_def.1 k] at g; simp only [Option.elim] at g; omega
    rw [if_neg z, Option.elim_some] at g; omega
theorem takes_iff (q : T.terms.question ≠ 0) (s x y) : (KL.Ends.request x y).Valid T.terms ↔ (batchShapeOf T s).WellFormedFor (request x y) := valid_iff q s T.terms.rows x y

variable (S : KL.Final.Setup)
abbrev shape := batchShapeOf S.schedules S.shared
theorem packed (s : S.shared) (z : S.schedules.spans ≠ 0) : Packed (batchShapeOf S.schedules true) (S.schedules.slots / S.schedules.spans / 8) := by
  obtain ⟨-, ⟨-, d⟩, l, -⟩ := KL.Final.Proof.bySpans S s z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l
  refine ⟨by rw [track_is z]; omega, by rw [track_is z]; omega, ?_⟩
  rw [track_is z, Nat.div_div_eq_div_mul, ← Nat.mul_assoc]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero d)).symm
def trivial (B : BatchShape) (h : ∀ j, B.earliest j = 0) : BatchLayout B := ⟨id, fun _ => .inl rfl, fun _ _ => by rw [h]; omega⟩
theorem bytes_one {B} (p : BatchLayout B) (h : B.track = 1) : p.entries = [] ∧ p.bytes = [] := by simp [BatchLayout.bytes, BatchLayout.entries, h]

/-- **With the bit 1, the implementation's places are exactly the bytes of placements.** With the bit 0 both sides have one element. -/
theorem places_eq (s : S.shared) (b : ByteArray) : S.schedules.Fits b ↔ ∃ p : BatchLayout (batchShapeOf S.schedules true), p.bytes = b.data.toList := by
  by_cases z : S.schedules.spans = 0
  · have t : (batchShapeOf S.schedules true).track = 1 := by simp [batchShapeOf, z]
    have : Nonempty (BatchLayout (batchShapeOf S.schedules true)) := ⟨trivial _ fun _ => by simp [batchShapeOf, z]⟩
    simp only [Papers.Fits, z, if_true, true_or, and_true, (bytes_one _ t).2, exists_const]
    show b.data.toList.length = 0 ↔ _; rw [List.length_eq_zero_iff, eq_comm]
  have P := packed S s z
  rw [fits_iff z]; constructor
  · rintro ⟨l, g⟩; obtain ⟨p, e⟩ := onto P g; exact ⟨p, by rw [BatchLayout.bytes, e, bytes_ents _ _ l]⟩
  · rintro ⟨p, e⟩; rw [← e, ents_eq p P]; refine ⟨?_, good p P⟩
    show b.data.toList.length = _; rw [← e, BatchLayout.bytes, bytes_length, (good p P).1]; rfl
theorem bytes_injective {p q : BatchLayout (shape S)} (h : p.bytes = q.bytes) : p = q := by
  by_cases k : S.shared ∧ S.schedules.spans ≠ 0
  · have P : Packed (shape S) (S.schedules.slots / S.schedules.spans / 8) := by rw [shape, k.1]; exact packed S k.1 k.2
    exact bytes_inj P h
  · have t : (shape S).track = 1 := if_neg k
    exact ext fun i _ => by rw [start_one p t, start_one q t]
/-- The implementation reads these places off the placement's bytes. -/
def Same (p : BatchLayout (shape S)) (places : S.Places) : Prop := S.readPlaces ⟨p.bytes.toArray⟩ = some places
theorem same_exists (p) : ∃ places, Same S p places := by
  have := places_eq S
  obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S; · exact ⟨_, rfl⟩
  exact ⟨_, dif_pos ((this rfl _).2 ⟨p, rfl⟩)⟩
theorem same_onto (places) : ∃ p, Same S p places := by
  have := places_eq S
  obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S; · exact ⟨trivial _ fun _ => by simp [batchShapeOf], rfl⟩
  obtain ⟨b, f⟩ := places; obtain ⟨p, e⟩ := (this rfl b).1 f
  refine ⟨p, ?_⟩; show files.schedules.pick ⟨(BatchLayout.bytes p).toArray⟩ = _; rw [e]; exact dif_pos f
theorem picked {b} {x : {b // T.Fits b}} (h : T.pick b = some x) : x.1 = b := by unfold Papers.pick at h; split at h <;> cases h; rfl
/-- The condition in readPlacement has a solution exactly if the implementation reads places, and any solution stands for these. -/
theorem read_eq (bytes : Bytes) : ((∃ p : BatchLayout (shape S), S.shared → p.bytes = bytes) ↔ (S.readPlaces ⟨bytes.toArray⟩).isSome) ∧
    ∀ p : BatchLayout (shape S), (S.shared → p.bytes = bytes) → ∀ places ∈ S.readPlaces ⟨bytes.toArray⟩, Same S p places := by
  have := places_eq S
  obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S
  · exact ⟨iff_of_true ⟨trivial _ fun _ => by simp [batchShapeOf], nofun⟩ rfl, fun _ _ _ h => h⟩
  refine ⟨?_, fun p e _ h => by unfold Same; rw [e rfl]; exact h⟩
  refine ((exists_congr fun _ => ⟨(· rfl), fun e _ => e⟩).trans (this rfl ⟨bytes.toArray⟩).symm).trans ?_
  show files.schedules.Fits _ ↔ (files.schedules.pick _).isSome; clear this; unfold Papers.pick; split <;> simp [*]

variable (M : Statements.LanguageModel)
theorem admitted_eq {p places} (h : Same S p places) (requests : List ClientRequest) :
    (Statements.Before.parametersOf S.toPublicFiles M).Admitted p requests ↔ S.Admitted places (requests.map fun r => ⟨0, 0 :: r.prompt, r.output⟩) := by
  have q := KL.Final.Proof.question S; have P := packed S
  have all (l : List ClientRequest) (f : ClientRequest → Prop) : (∀ i : ℕ, ∀ x ∈ l[i]?, f x) ↔ ∀ x ∈ l, f x := ⟨fun h x m => let ⟨i, e⟩ := List.getElem?_of_mem m; h i x e, fun h i x e => h x (List.mem_of_getElem? e)⟩
  show BatchLayout.Admits p requests ↔ _; unfold BatchLayout.Admits; dsimp only
  obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S <;> replace q : files.schedules.terms.question ≠ 0 := q
  · have t : (batchShapeOf files.schedules false).track = 1 := rfl
    simp only [shape, t, if_true, all, PublicFiles.Admitted, List.length_map, List.forall_mem_map, takes_iff q false]; rfl
  simp only [shape, PublicFiles.Admitted, KL.Says.Further.placed, KL.System.texts, List.length_map, List.map_map]
  by_cases z : files.schedules.spans = 0
  · have t : (batchShapeOf files.schedules true).track = 1 := by simp [batchShapeOf, z]
    have c : (batchShapeOf files.schedules true).usableSlots = files.schedules.slots / 2 := by simp [batchShapeOf, z]
    simp only [t, c, if_true, all, if_pos z, List.forall_mem_map, Function.comp, takes_iff q true]
    exact ⟨fun x => ⟨by omega, x⟩, (·.2)⟩
  replace P : Packed (batchShapeOf files.schedules true) (files.schedules.slots / files.schedules.spans / 8) := P rfl z
  have e := picked (T := files.schedules) h; obtain ⟨b, f⟩ := places; replace e : b = _ := e; replace f : files.schedules.Fits b := f
  change BatchLayout (batchShapeOf files.schedules true) at p
  have c : (batchShapeOf files.schedules true).usableSlots = files.schedules.slots := by simp [batchShapeOf, z]
  have two := P.two; have t := track_is z
  simp only [c, if_neg z, if_neg (show ¬(batchShapeOf files.schedules true).track = 1 by omega), KL.Bridge.roomy, KL.Spec.Batch.places, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp, takes_iff q true]
  refine and_congr_right fun few => forall₄_congr fun i x at' _ => ?_
  have lt : i < files.schedules.slots := (List.getElem?_eq_some_iff.1 at').1.trans_le few
  have sl : files.schedules.slots = _ := P.slots; rw [t] at sl two
  rw [and_iff_right (show i < _ by simp only [KL.Bridge.packedBatch]; rwa [Nat.mul_comm, ← sl])]
  show _ ↔ (KL.Bridge.packedBatch files.schedules).holds (KL.Bridge.starts files.schedules b) i ((request (0 :: x.prompt) x.output).text.length + (batchShapeOf files.schedules true).question)
  unfold KL.Spec.Batch.holds; dsimp only
  generalize ((request (0 :: x.prompt) x.output).text.length + (batchShapeOf files.schedules true).question - 1) / 32 = d
  show _ ↔ i % files.schedules.spans + d < files.schedules.spans ∧ (KL.Bridge.packedBatch files.schedules).first _ (i / files.schedules.spans % 8) (i / files.schedules.spans / 8) (i % files.schedules.spans + d) = i % files.schedules.spans
  have n0 : 0 < files.schedules.spans := by omega
  have dv := start_div p (by omega) (i + d); have is := start_is p (by omega) (i + d); rw [t] at dv is
  have dm := Nat.div_add_mod i files.schedules.spans
  by_cases u : i % files.schedules.spans + d < files.schedules.spans; swap
  · refine iff_of_false (fun x => u ?_) (u ·.1)
    rw [x] at dv; have := Nat.div_add_mod (i + d) files.schedules.spans; have := Nat.mod_lt (i + d) n0; rw [dv] at dm; omega
  obtain ⟨a₁, a₂⟩ : (i + d) / files.schedules.spans = i / files.schedules.spans ∧ (i + d) % files.schedules.spans = i % files.schedules.spans + d := (Nat.div_mod_unique n0).2 ⟨by omega, u⟩
  have lt' : i + d < files.schedules.slots := by
    rw [sl, Nat.mul_comm, ← Nat.div_lt_iff_lt_mul n0] at lt ⊢; rwa [a₁]
  have en := entry' p P lt'; have tl := tr_lt (lt_of_lt_of_eq lt' P.slots'); rw [← P.slots'] at tl
  rw [t, tr, a₁, a₂] at en tl
  rw [KL.Bridge.first_entry _ f _ u, if_pos (by exact tl), bang, entries_list, e]
  show _ ↔ _ ∧ (ents (BatchLayout.bytes p)).getD _ 0 = _
  rw [ents_eq p P, en]; rw [a₁] at is; omega

theorem describe_eq {p places} (h : Same S p places) : ((Statements.Before.parametersOf S.toPublicFiles M).describe p).1 ++ ((Statements.Before.parametersOf S.toPublicFiles M).describe p).2 = S.kernel.describe places := by
  obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S
  · show files.schedules.describe ++ BatchLayout.bytes p = files.schedules.describe; rw [(bytes_one p rfl).2, List.append_nil]
  · show files.schedules.describe ++ BatchLayout.bytes p = files.schedules.describe ++ places.1.data.toList; rw [picked (T := files.schedules) h]

theorem arrays_eq {p places} (h : Same S p places) (string i) : (Statements.Before.parametersOf S.toPublicFiles M).arrays p string i =
    if i ∈ S.kernel.batch.book.base then S.kernel.feed string (S.kernel.batchData places) i else 0 := by
  have P := packed S
  obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S; · rfl
  have e := picked (T := files.schedules) h
  change BatchLayout (batchShapeOf files.schedules true) at p
  refine if_congr .rfl (congrArg (fun D : KL.Klv.Data => KL.Guarded.feed _ string (KL.Klv.Data.leaves (D ++ files.schedules.data) files.schedules.part) i) ?_) rfl
  refine List.map_congr_left fun ⟨id, distance, _⟩ _ => congrArg (fun a => (id, KL.Klv.Datum.pick a)) ?_
  have l : Papers.entries places.1 = (ents (BatchLayout.bytes p)).toArray := by rw [e]; exact Array.toList_inj.1 (entries_list _)
  show (p.entries.mapIdx fun k e => if distance then k % (batchShapeOf files.schedules true).track - e else e).toArray = if distance then (Papers.entries places.1).mapIdx _ else Papers.entries places.1
  rw [l]
  by_cases z : files.schedules.spans = 0
  · obtain ⟨a, b⟩ := bytes_one p (by simp [batchShapeOf, z]); rw [a, b]; cases distance <;> simp [ents]
  rw [ents_eq p (P rfl z), track_is z]; cases distance <;> simp
  exact List.ext_getElem (by simp) (by simp)

theorem keys_is (q : T.terms.question ≠ 0) : T.terms.keys = ["number", "G", "K", "token", "next", "judged", "end", "closing", "D", "reveal", "verdict"] := if_neg q
theorem bitsRead_eq (p places slot verdict) : (Statements.Before.parametersOf S.toPublicFiles M).bitsArrays p slot verdict = S.kernel.reading places slot verdict := by
  have q := KL.Final.Proof.question S
  have r : S.kernel.reading places slot verdict = Function.update (S.schedules.terms.unveil S.schedules.own slot) S.schedules.told fun _ => (verdict : ZMod HashCore.F128.p128) := by
    obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S <;> rfl
  funext i index; rw [r, Function.update_apply]
  show (if i = S.schedules.told then (verdict : ZMod HashCore.F128.p128) else if S.schedules.own.idxOf i = 9 ∧ index.headD 0 = slot then 1 else 0) = _
  by_cases t : i = S.schedules.told; · simp [t]
  simp only [if_neg t, KL.Ends.Terms.unveil, KL.Ends.Terms.leaves, keys_is q]; generalize S.schedules.own.idxOf i = k
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [KL.Ends.unveilOwn]
open KL KL.Bridge KL.Klv KL.Final KL.Final.Proof in
theorem sizes (S : KL.Final.Setup) (s : S.shared) : let T := S.schedules; (T.spans = 0 → Single.rows T S.layout = T.terms.rows) ∧
    (T.spans ≠ 0 → (∀ j : ℕ, j < reach T S.layout → (Papers.entries (longRuns T))[j]! = 0) ∧ (64 < T.spans → S.layout.lineup.lengthy) ∧ T.lists ≠ []) := by
  have k {T L} (c : packedSizes T L = []) : T.spans ≠ 0 ∧ (∀ j < reach T L, (Papers.entries (longRuns T))[j]! = 0) ∧ (64 < T.spans → L.lineup.lengthy) ∧ T.lists ≠ [] := by
    obtain ⟨⟨-, -, a⟩, -, -, ⟨s, -⟩, -, -, l, -⟩ := of_decide_eq_true (Even.need_nil.1 c)
    exact ⟨by omega, a, fun h => by rcases s with _ | _ | s; omega; omega; exact s.1.2, fun e => by simp [e] at l⟩
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, F, _⟩, yes, _⟩ := S; cases s
  unfold PublicFiles.Accepted at yes; rw [ahead_eq] at yes; obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes; replace h := (before_ok h).2.2.2.2
  rcases F with _ | ⟨F, a⟩ <;> have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
  · replace r : sharedFaults T.unfed L once batch = [] := r
    have := k (T := T.unfed) (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1
    exact ⟨fun z => absurd z this.1, fun _ => this.2⟩
  · replace r : F.sharedFaults T.thin.unfed L once batch = [] := r; unfold Says.Further.sharedFaults at r
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [if_pos (show T.thin.unfed.spans = 0 from z)] at r
      exact (Single.sized_flat (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1).2.2.1.1
    · rw [if_neg (show ¬T.thin.unfed.spans = 0 from z)] at r
      exact (k (T := Says.Further.full T.unfed) (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2).2
/-- **The reach is the implementation's number of rows.** -/
theorem reach_eq : (shape S).reach = KL.Single.rows S.schedules S.layout := by
  by_cases s : S.shared; swap
  · rw [KL.Final.Proof.allRows S s]; simp [BatchShape.reach, batchShapeOf, s]
  rw [shape, s]; by_cases z : S.schedules.spans = 0
  · rw [(sizes S s).1 z]; simp [BatchShape.reach, batchShapeOf, z]
  obtain ⟨zero, lengthy, some⟩ := (sizes S s).2 z
  obtain ⟨f, ⟨pos, d⟩, l, near, least⟩ := KL.Final.Proof.bySpans S s z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l
  rw [KL.Final.Proof.reaches S, BatchShape.reach, Nat.count_eq_card_filter_range, track_is z, if_neg (by omega), ← Finset.card_range (KL.Bridge.reach ..)]; congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_range, ← Nat.le_zero (i := BatchShape.earliest ..), earliest_le z]
  by_cases b : 64 < S.schedules.spans
  · have r : KL.Bridge.reach S.schedules S.layout = S.schedules.spans := by simp [KL.Bridge.reach, near, b, lengthy b, show ¬S.schedules.spans ≤ 1 by omega]
    rw [r] at zero ⊢; refine and_iff_left_of_imp fun h q m => ?_
    have := Nat.le_of_dvd pos (Nat.dvd_of_mod_eq_zero d)
    have := (f.2.resolve_left z j (by omega)).2 q m; rwa [Nat.mod_eq_of_lt h, zero j h] at this
  · have r : KL.Bridge.reach S.schedules S.layout = 32 := by simp [KL.Bridge.reach, near, b, show ¬S.schedules.spans ≤ 1 by omega]
    have e (q m) (h : j < S.schedules.spans) := least q m j h (by omega)
    simp only [KL.Spec.least, KL.Spec.Reach.short_spans] at e
    rw [r]; refine ⟨fun ⟨h, k⟩ => ?_, fun h => ⟨by omega, fun q m => by rw [e q m (by omega), if_pos h]⟩⟩
    obtain ⟨q, m⟩ := List.exists_mem_of_ne_nil _ some; have := k q m; rw [e q m h] at this; split_ifs at this <;> omega
/-- So well-formed requests are the implementation's, for a model with the files' tokens. -/
theorem wellFormed_eq (t : M.tokens = S.schedules.terms.vocabulary) (f : M.firstToken = S.schedules.terms.start) (x y) :
    (Statements.Before.parametersOf S.toPublicFiles M).WellFormed x y ↔ S.WellFormed x y := by
  unfold PublicFiles.WellFormed; rw [valid_iff (KL.Final.Proof.question S) S.shared, ← reach_eq, ← t, ← f]; rfl

open Classical in noncomputable def mark (c : Prop) : ℤ := if c then 1 else 0
def theirs (r : DecodedRequest) : KL.Ends.Request := ⟨r.score, r.seed, r.temperature, r.promptLength, r.text⟩
abbrev names := ["number", "G", "K", "token", "next", "judged", "end", "closing", "D", "reveal", "verdict"]
theorem key_G (k) : ["number", "G", "K", "token", "next", "judged", "end", "closing", "D", "reveal", "verdict"].getD k "" = "G" ↔ k = 1 := by rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
theorem key_number (k) : ["number", "G", "K", "token", "next", "judged", "end", "closing", "D", "reveal", "verdict"].getD k "" = "number" ↔ k = 0 := by rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
noncomputable def body (tokens question : ℕ) (marked : Bool) (r : DecodedRequest) (t u k : ℕ) : ℤ :=
  let c := r.score; let length := r.text.length; let m := length - r.promptLength; let judged := r.promptLength - 1 ≤ t ∧ t < length - 1; let next := r.text.getD (t + 1) 0
  match k with
  | 1 => (min (2816 * m) ((m + 128) * [0, 4, 8, 16, 32, 64].getD (c % 7) 2816) : ℕ)
  | 2 => (min m ([0, 1 + m / 1024].getD (c / 7 % 3) m) : ℕ)
  | 3 => (r.text.getD t 0 : ℕ) | 4 => (next : ℕ) | 5 => mark judged | 6 => mark (t = length - 2 ∧ c / 21 % 2 = 1)
  | 7 => mark (t = length + question - 1) * if marked ∧ r.seed = 2 ^ 256 - 1 then 3 else 1
  | 8 => mark (judged ∧ u < tokens) * ((noiseAt r.seed r.temperature t u : ℤ) - noiseAt r.seed r.temperature t next + mark (u < next))
  | _ => 0
theorem array_is (B : BatchShape) (marked slot r k index) : B.clientArray marked slot r k index = if k = 0 then mark (index.headD 0 = if slot < B.usableSlots then slot else 0)
    else if k = 1 ∧ ¬(slot < B.usableSlots ∧ r.text.length ≤ B.longestIn (B.positions - 32 * (slot % B.track))) then -1
    else if index ≠ [] ∧ index.headD 0 < 32 * (slot % B.track) then 0 else body B.tokens B.question marked r (index.headD 0 - 32 * (slot % B.track)) (index.getD 1 0) k := rfl
theorem ownAt_is (r : KL.Ends.Request) (Z n i key l) : r.ownAt Z n i key l = if key = "G" ∧ ¬r.Valid { Z with rows := Z.rows - 32 * (i % n) } then -1 else if key = "number" then r.own Z i key l
    else if l ≠ [] ∧ l.headD 0 < 32 * (i % n) then 0 else r.own Z i key [l.headD 0 - 32 * (i % n), l.getD 1 0] := by
  unfold KL.Ends.Request.ownAt; dsimp only; refine if_congr .rfl rfl ?_; generalize 32 * (i % n) = o
  by_cases k : key = "number"; · rw [if_pos (.inl k), if_pos k]
  rw [if_neg k]; rcases l with _ | ⟨a, l⟩
  · rw [if_pos (.inr rfl), if_neg (by simp), List.headD_nil, Nat.zero_sub]; rfl
  rw [if_neg (by simp [k]), List.headD_cons]; by_cases h : o ≤ a
  · rw [if_pos h, if_neg (by omega)]; rfl
  · rw [if_neg h, if_pos ⟨by simp, by omega⟩]
theorem mark_is (c : Prop) [Decidable c] : mark c = if c then 1 else 0 := by unfold mark; congr
theorem body_eq (noise : noiseAt = KL.Ends.noiseAt) (Z : KL.Ends.Terms) (heats : Z.heats = 0) (r i t u k) (z : k ≠ 0) :
    body Z.vocabulary Z.question Z.marked r t u k = (theirs r).own Z i (["number", "G", "K", "token", "next", "judged", "end", "closing", "D", "reveal", "verdict"].getD k "") [t, u] := by
  unfold KL.Ends.Request.own
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, String.reduceEq, if_true, if_false, List.headD_cons, body, mark_is]
  · exact absurd rfl z
  · rw [Nat.mul_comm 2816]; rfl
  iterate 4 rfl
  · show _ = if t = r.text.length - 2 then ((r.score / 21 % 2 : ℕ) : ℤ) else 0; split_ifs <;> omega
  · rw [ite_mul, one_mul, zero_mul]; refine if_congr .rfl ?_ rfl; rw [KL.Ends.Request.closer, Nat.cast_ite]; rfl
  · rw [ite_mul, one_mul, zero_mul, ite_and, KL.Ends.Request.dealt, if_pos heats, noise]; rfl
theorem own_eq (noise : noiseAt = KL.Ends.noiseAt) (q : T.terms.question ≠ 0) (heats : T.terms.heats = 0) (s x y) (takes : (batchShapeOf T s).WellFormedFor (request x y)) (slot k index) :
    let B := batchShapeOf T s; (B.usableSlots ≤ slot → B.track = 1) →
    B.clientArray T.terms.marked slot (request x y) k index = if k = 1 ∧ B.usableSlots ≤ slot then -1 else
      (KL.Ends.request x y).ownAt T.terms B.track (if slot < B.usableSlots then slot else 0) (T.terms.keys.getD k "") index := by
  intro B one
  have off : (if slot < B.usableSlots then slot else 0) % B.track = slot % B.track := by split_ifs with h; rfl; rw [one (by omega), Nat.mod_one, Nat.mod_one]
  have room (m) : (KL.Ends.request x y).Valid { T.terms with rows := m } ↔ (request x y).text.length ≤ B.longestIn m := by
    rw [valid_iff q s]; obtain ⟨a, b, c, -, d⟩ := takes; exact ⟨(·.2.2.2.1), (⟨a, b, c, ·, d⟩)⟩
  have e : KL.Ends.request x y = theirs (request x y) := by rw [request_eq_old]; rfl
  rw [array_is, ownAt_is]; simp only [off, room, keys_is q, key_G, key_number]
  by_cases z : k = 0
  · subst z; simp [KL.Ends.Request.own, mark]
  rw [if_neg z, if_neg z, e, ← body_eq noise T.terms heats _ _ _ _ _ z]
  show (if k = 1 ∧ ¬(slot < B.usableSlots ∧ _ ≤ B.longestIn (T.terms.rows - _)) then _ else if _ then _ else body T.terms.vocabulary T.terms.question ..) = _
  by_cases o : k = 1 <;> by_cases c : slot < B.usableSlots <;> simp only [o, c, ← not_lt (a := slot), true_and, false_and, and_true, and_false, not_true, not_false_iff, if_true, if_false]
theorem client_eq (noise : noiseAt = KL.Ends.noiseAt) (p places) {slot} (lt : slot < S.schedules.slots) (x y) :
    (Statements.Before.parametersOf S.toPublicFiles M).clientArrays p slot x y = S.kernel.input places slot x y := by
  have q := KL.Final.Proof.question S; have heats := S.listed.2.2.2
  have key (k) : S.schedules.terms.keys.getD k "" = "G" ↔ k = 1 := by rw [keys_is q]; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
  have source : S.kernel.input places slot x y = if (KL.Ends.request x y).Valid S.schedules.terms then some fun i l =>
      (((if S.schedules.own.idxOf i = 1 ∧ (shape S).usableSlots ≤ slot then -1 else (KL.Ends.request x y).ownAt S.schedules.terms (shape S).track (if slot < (shape S).usableSlots then slot else 0)
        (S.schedules.terms.keys.getD (S.schedules.own.idxOf i) "") l : ℤ)) : ZMod HashCore.F128.p128) else none := by
    obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S <;> replace lt : slot < files.schedules.slots := lt <;> replace key : ∀ k, files.schedules.terms.keys.getD k "" = "G" ↔ k = 1 := key
    · show (files.schedules.terms.inputs files.schedules.own x y).map (· slot) = _
      rw [← KL.Ends.Terms.packed_one]; unfold KL.Ends.Terms.packedInputs; dsimp only; rw [apply_ite (Option.map _)]
      refine if_congr .rfl (congrArg some (funext₂ fun i l => congrArg Int.cast ?_)) rfl
      simp [KL.Ends.Request.ownIn, batchShapeOf, lt, not_le.2 lt]
    · show (files.schedules.terms.packedInputs files.schedules.spans (if files.schedules.spans = 0 then #[files.schedules.slots / 2] else #[]) files.schedules.own x y).map (· slot) = _
      unfold KL.Ends.Terms.packedInputs; dsimp only; rw [apply_ite (Option.map _)]
      refine if_congr .rfl (congrArg some (funext₂ fun i l => congrArg Int.cast ?_)) rfl
      simp only [KL.Ends.Request.ownIn, key]
      by_cases z : files.schedules.spans = 0
      · rcases Nat.lt_or_ge slot (files.schedules.slots / 2) with h | h
        · simp [KL.Ends.seated, batchShapeOf, z, h, not_le.2 h]
        · simp [KL.Ends.seated, batchShapeOf, z, show files.schedules.slots / 2 ≤ slot from h, not_lt.2 h]
      · simp [KL.Ends.seated, batchShapeOf, z, lt, not_le.2 lt]
  rw [source]
  letI := Classical.propDecidable ((batchShapeOf S.schedules S.shared).WellFormedFor (request x y))
  refine if_ctx_congr (takes_iff q S.shared x y).symm (fun v => congrArg some (funext₂ fun i l => congrArg Int.cast ?_)) fun _ => rfl
  refine own_eq noise q heats _ _ _ ((takes_iff q _ x y).1 v) _ _ _ fun h => ?_
  simp only [batchShapeOf] at h ⊢; split_ifs at h with k; simp [k.2]; omega
end PlacementEq
