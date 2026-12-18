-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveChecks
import Proofs.Checkers.Theorems
import Proofs.Executable.Theorems

/-! Valid files are read as a verifier description with a prover description. -/

noncomputable section
open scoped Classical
namespace Proofs.Front
open Statements

theorem chosen_spec {α : Type} {c : α → Prop} {x} (h : chosen c = some x) : c x := by
  unfold chosen at h; split at h
  · cases h; exact Exists.choose_spec ‹_›
  · cases h

theorem chosen_some {α : Type} {c : α → Prop} (h : ∃ x, c x) : ∃ x, chosen c = some x := ⟨_, dif_pos h⟩

theorem read_unique [KL.Final.Intake] {raw : RawVerifierDescription} {S S' : KL.Final.PublicFiles} (a : raw.ReadAs S) (b : raw.ReadAs S') : S = S' := by
  obtain ⟨⟨T, c, L, n, m⟩, X, s⟩ := S
  obtain ⟨⟨T', c', L', n', m'⟩, X', s'⟩ := S'
  obtain ⟨rfl, rfl⟩ : T = T' ∧ L = L' := Prod.mk.inj (Option.some.inj (a.1.parsed.symm.trans b.1.parsed))
  obtain rfl : c = c' := a.2.1.trans b.2.1.symm
  obtain rfl : n = n' := a.2.2.1.trans b.2.2.1.symm
  obtain rfl : m = m' := a.2.2.2.1.trans b.2.2.2.1.symm
  obtain rfl : s = s' := a.1.kind.trans b.1.kind.symm
  obtain rfl : X = X' := by
    have u := a.1.stated
    have v := b.1.stated
    dsimp only at u v
    split_ifs at u v
    exacts [u.trans v.symm, u.2.trans v.2.symm]
  rfl

theorem hex_inj : ∀ {a b : Bytes}, (a.flatMap fun byte : UInt8 => [byte / 16, byte % 16].map fun d => if d < 10 then 48 + d else 87 + d) =
    (b.flatMap fun byte : UInt8 => [byte / 16, byte % 16].map fun d => if d < 10 then 48 + d else 87 + d) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at h
    have digit (u v : UInt8) (p : u < 16) (q : v < 16) (e : (if u < 10 then 48 + u else 87 + u) = if v < 10 then 48 + v else 87 + v) : u = v := by
      have all : ∀ i j : Fin 16, ((if i.1.toUInt8 < 10 then 48 + i.1.toUInt8 else 87 + i.1.toUInt8) = if j.1.toUInt8 < 10 then 48 + j.1.toUInt8 else 87 + j.1.toUInt8) → i = j := by decide +kernel
      have := all ⟨u.toNat, p⟩ ⟨v.toNat, q⟩ (by simpa using e)
      exact UInt8.toNat_inj.1 (congrArg (Fin.val (n := 16)) this)
    have low (u : UInt8) : u % 16 < 16 := by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_mod]; exact Nat.mod_lt _ (by decide)
    have high (u : UInt8) : u / 16 < 16 := by
      rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_div]; have := u.toNat_lt; change u.toNat / 16 < 16; omega
    have p := congrArg UInt8.toNat (digit _ _ (high x) (high y) h.1)
    have q := congrArg UInt8.toNat (digit _ _ (low x) (low y) h.2.1)
    rw [UInt8.toNat_div, UInt8.toNat_div] at p; rw [UInt8.toNat_mod, UInt8.toNat_mod] at q
    have : x = y := UInt8.toNat_inj.1 (by change x.toNat / 16 = y.toNat / 16 at p; change x.toNat % 16 = y.toNat % 16 at q; omega)
    rw [this, hex_inj (a := a) (b := b) (by simpa using h.2.2)]

theorem written {s t : Set Bytes} (h : s.InjOn concreteHash) (sub : t ⊆ s) : t.InjOn writtenHash :=
  fun _ x _ y e => h (sub x) (sub y) (hex_inj e)

/-- The verifier description that the files are read as. -/
def Is [KL.Final.Intake] (files : VerifierDescription) (V : ParsedVerifierDescription) : Prop :=
  V.last = files.last ∧ ∀ i, (files.raw i).ReadAs (V.variant (.ofNat _ i))

/-- The prover description in use. -/
def used (files : VerifierDescription) (data : ProverDescription) (V : ParsedVerifierDescription) : ParsedProverDescription V := fun i =>
  if files.last = 0 then data.programs i else withCommonTape (data.programs i)

def weightsOf (V : ParsedVerifierDescription) (w : V.iop.Weights) : Tensors := tensorsOf ((V.contents 0).layout.laid.headD []) (arrayOf w.1)
def safeguardOf (V : ParsedVerifierDescription) (g : V.iop.Safeguard) : Tensors := safeguardTensorsOf ((V.contents 0).layout.laid.headD []) (arrayOf g.1)

theorem parsed_one [KL.Final.Intake] {raw : RawVerifierDescription} {G : KL.Final.PublicFiles} (read : raw.ReadAs G) : raw.parsed = some G := by
    unfold RawVerifierDescription.parsed
    obtain ⟨r, a, b, c, -⟩ := read
    obtain ⟨⟨T, _, L, _, _⟩, X, s⟩ := G
    cases a; cases b; cases c
    have k := r.stated; obtain rfl : s = !T.lists.isEmpty := r.kind
    rw [r.parsed, Option.bind_some]; dsimp only; rw [KL.Klp.settings]
    dsimp only at k ⊢; split at k <;> rename_i h
    · rw [if_pos h, k]; rfl
    · rw [if_neg h, ← k.2]; obtain _ | X := X; exacts [absurd rfl k.1, rfl]

theorem parsed_of [KL.Final.Intake] {files : VerifierDescription} {F : Fin (files.last + 1) → KL.Final.PublicFiles} (read : ∀ i, (files.raw i).ReadAs (F i)) : files.parsed = some F := by
  have each (i) : (files.raw i).parsed = some (F i) := parsed_one (read i)
  unfold VerifierDescription.parsed; dsimp only
  have each' (i : Fin (files.last + 1)) : (Vector.ofFn fun i => (files.raw i).parsed)[i] = some (F i) := (Vector.getElem_ofFn i.2).trans (each i)
  exact (dif_pos fun i => Option.isSome_iff_exists.2 ⟨_, each' i⟩).trans (congrArg some (funext fun i => Option.get_of_eq_some _ (each' i)))

theorem parsed_at [KL.Final.Intake] {files : VerifierDescription} {F} (e : files.parsed = some F) (i) : (files.raw i).parsed = some (F i) := by
  unfold VerifierDescription.parsed at e; dsimp only at e
  split at e; swap; · cases e
  rename_i all; cases e
  exact (Vector.getElem_ofFn i.2).symm.trans (Option.some_get (all i)).symm

theorem parsed_eq [KL.Final.Intake] {files V} (h : Is files V) : files.parsed = some fun i : Fin (files.last + 1) => (V.variant (.ofNat _ i.1)).toPublicFiles :=
  parsed_of h.2

theorem mapM_some {α β} (f : α → Option β) : ∀ {l : List α} {r}, l.mapM f = some r → r.map some = l.map f
  | [], _, h => by cases h; rfl
  | x :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, a, r, b, rfl⟩ := h
    rw [List.map_cons, List.map_cons, a, mapM_some f b]

theorem all_some {n β} {f : Fin (n + 1) → Option β} {l} (e : (List.finRange (n + 1)).mapM f = some l) :
    ∃ s : Fin (n + 1) → β, (∀ i, s i ∈ f i) ∧ l = .ofFn s := by
  have m := mapM_some _ e
  have each (i) : (f i).isSome := by
    have : f i ∈ l.map some := m ▸ List.mem_map_of_mem (List.mem_finRange i)
    obtain ⟨y, -, e⟩ := List.mem_map.1 this; rw [← e]; rfl
  refine ⟨fun i => Option.get _ (each i), fun i => (Option.some_get _).symm, List.map_injective_iff.2 (Option.some_injective _) (m.trans ?_)⟩
  rw [List.map_ofFn, List.ofFn_eq_map]; exact List.map_congr_left fun i _ => (Option.some_get _).symm

theorem no_collision {l : List ByteArray} (h : haveNoCollision l) {x y} (a : x ∈ l) (b : y ∈ l) (e : concreteHash x.toList = concreteHash y.toList) : x = y := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h _ (List.mem_map_of_mem a)) _ (List.mem_map_of_mem b)
  exact (of_decide_eq_true this).resolve_left fun k => k (by rw [Surface.blake_eq, Surface.blake_eq, e])

/-- The protocol parameters of parsed length variants. -/
def parFrom {n} (F : Fin (n + 1) → KL.Final.PublicFiles) : BatchShapes :=
  ⟨n + 1, fun i => batchShapeOf (F (.ofNat _ i)).schedules (F (.ofNat _ i)).shared⟩

/-- What the verifier's test gives. -/
theorem check_gives {spec par files} (passes : checkVerifierDescription spec par files) : ∃ F ∈ files.parsed,
    (shapesOf files = parFrom F ∧ checkSpec spec par files ∧ readAlike files ∧ ∀ i, KL.Bridge.plainIndexes (F i).schedules) ∧
    (∀ i, let raw := files.raw i; (raw.cached files.version).isSome ∧ (F i).functions.length = 1 ∧ descriptionCacheSize files i < 2 ^ 64) ∧
    (files.last ≠ 0 → (∃ summaries : Fin (files.last + 1) → KL.Klp.Rooms.Line, (∀ i, summaries i ∈ (files.raw i).summary none false) ∧ KL.Klp.Rooms.alike (.ofFn summaries)) ∧
      haveNoCollision ((List.finRange (files.last + 1)).flatMap fun i => let T := (F i).schedules
        KL.Klp.Rooms.write (KL.Klp.Rooms.ground T (F i).layout ((F i).further.map (·.1))) :: (KL.Bridge.indexBytes T).toByteArray :: KL.Bridge.dataOf T)) := by
  obtain ⟨F, e, k⟩ := (Option.any_eq_true ..).1 passes
  have p := of_decide_eq_true k
  refine ⟨F, e, ⟨by rw [shapesOf, e]; rfl, p.2.1, p.2.2.1, fun i => List.all_eq_true.1 p.2.2.2 i (List.mem_finRange i)⟩, fun i => ?_, fun z => ?_⟩
  · obtain ⟨m, s⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 p.1.1 i (List.mem_finRange i))
    obtain ⟨m, u⟩ := Bool.and_eq_true_iff.1 m
    exact ⟨u, of_decide_eq_true m, of_decide_eq_true s⟩
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 ((Bool.or_eq_true_iff.1 p.1.2).resolve_left fun k => z (of_decide_eq_true k))
    obtain ⟨l, e, k⟩ := (Option.any_eq_true ..).1 a
    obtain ⟨s, m, rfl⟩ := all_some e
    exact ⟨⟨s, m, k⟩, b⟩

theorem spec_gives [s : KL.Final.Intake] {spec par files} (passes : checkVerifierDescription spec par files) : checkSpec spec par files := by
  obtain ⟨-, k⟩ | ⟨o, -⟩ := KL.Door.or_iff.1 passes; · exact k.1
  obtain rfl := s.either.resolve_left o
  exact let ⟨_, _, k, _⟩ := check_gives passes; k.2.1

theorem description_exists [s : KL.Final.Intake] {spec par files} (passes : checkVerifierDescription spec par files) : ∃ V, Is files V := by
  obtain ⟨-, k⟩ | ⟨o, -⟩ := KL.Door.or_iff.1 passes; · exact k.2
  obtain rfl := s.either.resolve_left o
  obtain ⟨F, parsed, -, each, many⟩ := check_gives passes
  have one (i) : ∃ V : ParsedVerifierDescription, V.last = 0 ∧ (files.raw i).ReadAs (V.variant 0) :=
    ((Proved.programChecksDescription (files.raw i) files.version).1 (each i).1).1 fun G k => by
      obtain ⟨P, e⟩ := List.length_eq_one_iff.1 (each i).2.1
      have : F i = G := Option.some.inj ((parsed_at parsed i).symm.trans (parsed_one k))
      exact Option.isSome_of_eq_some (ParsedVerifierDescription.gives_iff.2 ⟨P, this ▸ e, rfl⟩)
  choose V last reads using one
  by_cases z : files.last = 0
  · refine ⟨V 0, (last 0).trans z.symm, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.2; simp; omega)
    exact reads 0
  obtain ⟨⟨summaries, runs, alike⟩, clean⟩ := many z
  obtain rfl : F = fun i => ((V i).variant 0).toPublicFiles := Option.some.inj (parsed.symm.trans (parsed_of reads))
  have mem {f : Fin (files.last + 1) → List ByteArray} (i) {x} (m : x ∈ f i) : x ∈ (List.finRange _).flatMap f := List.mem_flatMap.2 ⟨i, List.mem_finRange i, m⟩
  refine Proved.summariesGiveVerifierDescription files.last files.raw V reads summaries (fun i => ⟨_, _, runs i⟩) alike (fun i e => ?_) (written (s := _) ?_ subset_rfl)
  · refine no_collision clean (mem i (.head _)) (mem 0 (.head _)) ?_
    simpa [fileHash, Surface.toList_eq] using congrArg Quick.Run.L e
  · have back (x : Bytes) : x.toByteArray.toList = x := by rw [Surface.toList_eq, Quick.Run.L_toByteArray]
    intro x a y b e
    rw [← back x, ← back y]
    refine congrArg _ (no_collision clean ?_ ?_ (by rw [back, back]; exact e))
    · obtain ⟨i, rfl | m⟩ := a; exacts [mem i (.tail _ (.head _)), mem i (.tail _ (.tail _ m))]
    · obtain ⟨i, rfl | m⟩ := b; exacts [mem i (.tail _ (.head _)), mem i (.tail _ (.tail _ m))]

def parOf (V : ParsedVerifierDescription) : BatchShapes := parFrom (fun i => (V.variant i).toPublicFiles)

theorem par_eq [KL.Final.Intake] {files V} (is : Is files V) : shapesOf files = parOf V := by
  obtain ⟨version, last, raw, data⟩ := files
  obtain rfl : V.last = last := is.1
  rw [shapesOf, parsed_eq is]
  simp only [Fin.ofNat_val_eq_self]; rfl

theorem form_eq [KL.Final.Intake] {files V} (is : Is files V) (g) : writtenForms files g = writtenForm (V.contents 0) g := by
  obtain ⟨version, last, raw, data'⟩ := files
  obtain rfl : V.last = last := is.1
  simp only [writtenForms, parsed_eq is, Option.elim]; rfl

theorem Is.read [KL.Final.Intake] {version data} {V : ParsedVerifierDescription} {raw : Fin (V.last + 1) → RawVerifierDescription} (is : Is ⟨version, V.last, raw, data⟩ V) (i) : (raw i).ReadAs (V.variant i) := by
  simpa only [Fin.ofNat_val_eq_self] using is.2 i

/-- What the prover's test gives. -/
theorem plans_give [KL.Final.Intake] {files data A V} (is : Is files V) (passes : checkProverDescription files data = some A) : let X := used files data V
    X.Passes ∧ V.FixNothing ∧ (∃ n, V.Usable (X 0) A.batches n ∧ A.links = min n (2 ^ 15)) ∧
      ((V.contents 0).layout.lineup matches .menu .. ∨ KL.Bridge.pairOnto (V.contents 0).schedules (V.contents 0).layout = []) := by
  obtain ⟨version, last, raw, data'⟩ := files
  obtain rfl : V.last = last := is.1
  intro X
  unfold checkProverDescription at passes
  split at passes; · cases passes
  rename_i idle
  have unfixed : V.FixNothing := fun s m => by
    rw [not_not, parsed_eq is, Option.any_some] at idle
    exact of_decide_eq_true ((Option.all_eq_true ..).1 (Bool.and_eq_true_iff.1 idle).1 s m)
  split at passes <;> rename_i o
  · obtain ⟨F, k, rfl⟩ := Option.map_eq_some_iff.1 passes
    obtain ⟨e, y⟩ := Option.filter_eq_some_iff.1 k
    obtain rfl := Option.some.inj (e.symm.trans (parsed_eq is))
    obtain ⟨a, b, c, d, -, e⟩ := (KL.Door.ok (d := KL.Final.Intake.door) y :) V is
    exact ⟨a, unfixed, ⟨_, Checkers.usable V b c d, rfl⟩, e⟩
  obtain rfl := (KL.Final.Intake.either _).resolve_left o
  split at passes <;> rename_i z
  · obtain ⟨report, runs, rfl⟩ := Option.map_eq_some_iff.1 passes
    obtain ⟨runs, yes⟩ := Option.filter_eq_some_iff.1 runs
    obtain ⟨a, -, b, -, -, k⟩ := Proved.programValidatesProverDescription V z (raw 0) (Is.read is 0) (data.programs 0) true report runs yes
    have : X 0 = data.programs 0 := if_pos z
    exact ⟨.inl ⟨z, this ▸ a⟩, unfixed, ⟨_, this ▸ b, rfl⟩, (k rfl).2⟩
  · obtain ⟨l, runs, first⟩ := Option.bind_eq_some_iff.1 passes
    obtain ⟨runs, agree⟩ := Option.filter_eq_some_iff.1 runs
    obtain ⟨summaries, each, rfl⟩ := all_some runs
    obtain ⟨a, b, -, k⟩ := Proved.summariesGiveProverDescription V raw (Is.read is) (fun i => data.programs i) (fun _ => false) summaries each (Bool.and_eq_true_iff.1 agree)
    have : X = fun i : Fin (V.last + 1) => withCommonTape (data.programs i) := funext fun i => if_neg z
    rw [List.ofFn_succ, List.head?_cons] at first
    cases first
    exact ⟨.inr (this ▸ a), unfixed, ⟨_, this ▸ b, rfl⟩, (k 0).1⟩

theorem renews [KL.Final.Intake] {files data A V} (is : Is files V) (passes : checkProverDescription files data = some A) {n m} (few : n ≤ A.links) (short : m ≤ A.batches) :
    AllowsLinks (V.contents 0).schedules (used files data V 0) n m := by
  obtain ⟨-, -, ⟨k, ⟨-, -, ⟨a, ⟨b, c⟩, d⟩, -⟩, e⟩, -⟩ := plans_give is passes
  rw [← e] at b c
  exact ⟨a, ⟨few.trans b, (Nat.mul_le_mul_right _ few).trans c⟩, short.trans d⟩

theorem runs_eq [KL.Final.Intake] {files data A V} (is : Is files V) (passes : checkProverDescription files data = some A) {secrets} (s : ProverSetup V secrets)
    (k : ∀ i, s.description i = used files data V i) : s.provers.onlineRunsPerCopy = A.batches := by
  obtain ⟨-, -, ⟨_, u, -⟩, -⟩ := plans_give is passes
  exact (congrArg (batchesPerCopy _) (k 0)).trans u.1

end Proofs.Front
