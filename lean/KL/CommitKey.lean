-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CommitKey.lean: the record of a commit key. Committing, the checks of one-time files and links, and the extractor are functions of it. -/
import KL.AnyTexts
namespace KL
open KL.Klv KL.Bridge KL.Run FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
noncomputable section

/-- **A commit key**: code, rows, tail, frame and first bytes, the one-time program and that of links with their public data (all in `half`), the kinds of matrices that these programs draw,
the number of last rows that the committer fills at random, and the format of the secret. -/
structure CommitKey where
  half : Half
  kinds : List (ℕ × Option MatKind × Option MatKind)
  spare : ℕ
  Format : (List ℕ → ZMod p128) → Prop
namespace CommitKey
variable (key : CommitKey)
def table : Kinds := key.kinds.flatMap fun q => q.2.1.toList.map (q.1, ·) ++ q.2.2.toList.map (q.1 % 2 ^ 24, ·)
/-- The key in the places of both commitments, with no batch. -/
def under (certs : List Cert) : Guarded p128 := let h := key.half
  let P : Programs := ⟨340282366920938463463374607393113505793, h.code, h.rows, h.tail, 0, 0, [], h.part, h.part, certs, h.ties.at, (h.tries true).at, fun _ => [], [], h.longer, h.bound⟩
  { toPrograms := P, guard := P, verdicts := 0, told := 0, index := { spare := key.spare }, pt := Word.point, distinct := Word.point_distinct, gen := key.table.gen p128, Format := key.Format, Shaped := key.Format
    prime := p128_eq.symm, Mode := Empty, describe := nofun, batchData := nofun, inputs := nofun, claim := nofun, unveil := nofun, IsRight := nofun
    onceData := h.data.leaves h.part, guardData := h.data.leaves h.part, frame := h.frame, guardFrame := h.frame }
def _root_.KL.System.Runs {p : ℕ} [Big p] (A : System p) : Prop := ∀ linking second, ∃ last, run (A.cfg false) (A.tie linking second).moves (A.start false) = some last
/-- Certificates only decide whether the kernel takes a schedule. Any that let it run give the same verifier. -/
def system : Guarded p128 := key.under (Classical.epsilon fun certs => (key.under certs).model.Runs)
/-- All that the compiler reads of a commitment: the committed secret with its one-time proof, the proof of links, and the decoder. -/
structure Part (Secret : Type) where
  committed : Committed ℕ Secret
  link : LinkProof ℕ
  decode : Oracle → Option Secret
def Part.of {Secret : Type} (scheme : Iop.Scheme ℕ Secret) (layout : Iop.SchemeLayout ℕ) : Part Secret := ⟨(scheme.dress layout).salted, ⟨layout.linkLabel, scheme.rounds layout true⟩, scheme.extract⟩
def Weights : Type := key.system.model.Weights
def Safeguard : Type := key.system.Bare
/-- The key as that of a model, and as that of a safeguard. -/
def model : Part key.Weights := .of key.system.model.scheme key.system.model.schemeLayout
def safeguard : Part key.Safeguard := .of key.system.indexScheme key.system.guardLayout
namespace Part
variable {Secret : Type} (part : Part Secret)
/-- No public string is drawn. -/
def commit (secret : Secret) (randomness : part.committed.Randomness) : DeterministicOracleAlgorithm Commitment := part.committed.commit [] secret randomness
/-- The check of a one-time file or of a link, alone. -/
def check (linking : Bool) (commitment : Commitment) (file : Bytes) : Check (Bytes × Bytes × Bytes) := (part.committed.via part.link linking).first [] commitment file none
def extractor : Commitment → QueryLog → Option Secret := part.committed.extractor part.decode
/-- The checks don't read the string. -/
def Deaf : Prop := ∀ string, part.committed.rounds string = part.committed.rounds [] ∧ part.link.rounds string = part.link.rounds []
theorem Deaf.check {part : Part Secret} (deaf : part.Deaf) (string linking commitment file) : (part.committed.via part.link linking).first string commitment file none = part.check linking commitment file := by
  have : (part.committed.via part.link linking).rounds string = (part.committed.via part.link linking).rounds [] := by cases linking; exacts [(deaf string).1, (deaf string).2]
  simp only [Part.check, Committed.first, this]
end Part
end CommitKey

section
variable {p : ℕ} [Big p]
theorem System.runs {A : System p} (a : A.accepts) : A.Runs := fun l s => let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true (System.tie_ok a l s)).1; ⟨y, e⟩
theorem System.SameOnce.ofRuns {A B : System p} (k : SameOnce A B) (a : A.Runs) (b : B.Runs) : (∀ l s, A.proofOnce (A.tie l s) = B.proofOnce (B.tie l s)) ∧ A.schemeLayout = B.schemeLayout := by
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, k⟩ := k
  refine ⟨fun l s => funext₂ fun _ _ => congrFun₂ ((runs_alike (a l s).choose_spec (b l s).choose_spec).2.2 (k l s)) _ _, ?_⟩
  simp only [schemeLayout, layoutOf, Programs.tossesOf]
  congr; funext l s; congr; funext j
  exact congrArg (List.getD · j 0) (runs_alike (out := fun _ _ => ()) (a l s).choose_spec (b l s).choose_spec (G := ⟨_, ‹_›, 0, ⊤⟩) (G' := ⟨_, ‹_›, 0, ⊤⟩)).2.1
/-- A one-time proof reads the data that its program lists, and not the format. -/
theorem System.proofOnce_data {A : System p} (runs : A.Runs) {data F} (same : ∀ i ∈ A.once.book.base, data i = A.onceData i) (l s) : System.proofOnce { A with onceData := data, Format := F } (A.tie l s) = A.proofOnce (A.tie l s) := by
  refine ((System.SameOnce.ofRuns (A := { A with onceData := data, Format := F }) (B := { A with onceData := data }) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ runs runs).1 l s).trans ?_
  funext point answer
  have : System.seen { A with onceData := data } false data = A.seen false A.onceData := by
    funext z ans i; simp only [System.seen, System.beyond_batch]; split_ifs with _ _ _ m <;> first | rfl | exact same i m
  unfold System.proofOnce; rw [this]; rfl
end

namespace CommitKey
theorem lookup_table {K : Kinds} {all kind} (m : (kind, K.lookup kind, K.lookup (kind % 2 ^ 24)) ∈ drawnKinds K all) (half spare F) :
    let t := table ⟨half, drawnKinds K all, spare, F⟩; t.lookup kind = K.lookup kind ∧ t.lookup (kind % 2 ^ 24) = K.lookup (kind % 2 ^ 24) := by
  intro t
  have sound x v (h : (x, v) ∈ t) : K.lookup x = some v := by
    obtain ⟨q, a, h⟩ := List.mem_flatMap.1 h; obtain ⟨k, -, rfl⟩ := List.mem_map.1 a
    simp only [List.mem_append, List.mem_map, Option.mem_toList, Prod.mk.injEq] at h
    obtain ⟨_, e, rfl, rfl⟩ | ⟨_, e, rfl, rfl⟩ := h <;> exact e
  have one x (h : ∀ v, K.lookup x = some v → (x, v) ∈ t) : t.lookup x = K.lookup x := by
    cases e : t.lookup x with
    | some v => exact (sound _ _ (mem_of_lookup e)).symm
    | none => cases f : K.lookup x with
      | none => rfl
      | some v => simpa using List.lookup_eq_none_iff.1 e _ (h v f)
  exact ⟨one _ fun v e => List.mem_flatMap.2 ⟨_, m, by simp [e]⟩, one _ fun v e => List.mem_flatMap.2 ⟨_, m, List.mem_append_right _ (List.mem_map.2 ⟨v, Option.mem_toList.2 e, rfl⟩)⟩⟩
theorem draws {K : Kinds} {all ms} (m : ms ∈ all) (half spare F) {G G' : Ground p128} (g : G.gen = K.gen _) (g' : G'.gen = (table ⟨half, drawnKinds K all, spare, F⟩).gen _) : Draws G G' ms := fun d q k => funext fun _ => val_congr fun kind s b x => by
  have := lookup_table (K := K) (List.mem_map.2 ⟨kind, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨ms, m, List.mem_flatMap.2 ⟨_, d, List.mem_filterMap.2 ⟨q, k, by obtain ⟨_, _, _⟩ := q; cases x; rfl⟩⟩⟩), rfl⟩) half spare F
  rw [g, g', gen_congr this.1 this.2]
/-- The key of a commitment of these texts. -/
def of (T : Papers) (M : Meaning) : (safeguard : Bool) → CommitKey
  | false => ⟨T.model, drawnKinds T.kinds (Bridge.movesOf T.model), 0, M.Format⟩
  | true => ⟨T.guard, drawnKinds T.kinds (Bridge.movesOf T.guard), T.index.spare, M.Shaped⟩
variable {T : Papers} {M : Meaning}
theorem of_runs (yes : (T.guarded M).passes) (g) : (of T M g).system.model.Runs := Classical.epsilon_spec (p := fun certs => ((of T M g).under certs).model.Runs) ⟨T.certs, by
  cases g; exacts [(System.runs (Guarded.sides yes).1 :), (System.runs (Guarded.sides yes).2 :)]⟩
theorem of_model (yes : (T.guarded M).passes) : Part.of (T.guarded M).model.scheme (T.guarded M).model.schemeLayout = (of T M false).model := by
  have k := System.SameOnce.ofRuns (A := (T.guarded M).model) (B := (of T M false).system.model) ⟨rfl, rfl, rfl, rfl, fun l s => by
    have := @draws T.kinds _ _ (tries_mem T.model l s) T.model 0 M.Format (T.guarded M).toGround (of T M false).system.toGround rfl rfl; cases l <;> exact @this⟩ (System.runs (Guarded.sides yes).1) (of_runs yes false)
  have a := funext (k.1 false); have b := funext (k.1 true)
  rw [model, ← k.2]; refine congrArg (Part.of · _) ?_
  unfold System.scheme; congr 1
  exacts [funext fun _ => a, funext fun _ => b]
theorem model_deaf (key : CommitKey) : key.model.Deaf := fun _ => ⟨rfl, rfl⟩
theorem safeguard_deaf (key : CommitKey) : key.safeguard.Deaf := fun _ => ⟨rfl, rfl⟩
/-- The safeguard's one-time programs read no leaf that the public string makes. -/
def Unfed (T : Papers) : Prop := ∀ i ∈ T.guard.part.book.base, T.index.made.lookup i = none
theorem of_safeguard (yes : (T.guarded M).passes) (unfed : Unfed T) : Part.of (T.guarded M).indexScheme (T.guarded M).guardLayout = (of T M true).safeguard := by
  have k := System.SameOnce.ofRuns (A := (T.guarded M).safe) (B := (of T M true).system.safe) ⟨rfl, rfl, rfl, rfl, fun l s => by
    have := @draws T.kinds _ _ (tries_mem T.guard l s) T.guard T.index.spare M.Shaped (T.guarded M).toGround (of T M true).system.toGround rfl rfl; cases l <;> exact @this⟩ (System.runs (Guarded.sides yes).2) (of_runs yes true)
  have fed (S : Guarded p128) (r : S.safe.Runs) (h : ∀ i ∈ S.guard.once.book.base, S.index.made.lookup i = none) (s l b) : (S.at s).safe.proofOnce (S.safe.tie l b) = S.safe.proofOnce (S.safe.tie l b) :=
    System.proofOnce_data r (data := S.feed s S.guardData) (fun i m => by simp only [Guarded.feed, make, h i m]; rfl) l b
  have all (s l b) := (fed (T.guarded M) (System.runs (Guarded.sides yes).2) unfed s l b).trans ((k.1 l b).trans (fed (of T M true).system (of_runs yes true) (fun _ _ => rfl) s l b).symm)
  rw [safeguard, Guarded.guardLayout, Guarded.guardLayout, ← k.2]; refine congrArg (Part.of · _) ?_
  exact congrArg₂ (fun a b => ({ (of T M true).system.indexScheme with offline := a, link := b } : Iop.Scheme ℕ _)) (funext₂ fun s b => all s false b) (funext₂ fun s b => all s true b)
end CommitKey
end
end KL
