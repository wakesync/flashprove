-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalKeyedRooms
import Proofs.Earlier.Sites
import Proofs.Sites.Drawn

/-! The page's shared randomness (drawShared, withShared) against the implementation's masters (Kits.master, Troupe.written). -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Sites
open Statements HashCore.F128 Proofs.Prover
open FlashProve.Compiler (Kits.Master Kits.master zeroSalts lawOf drawList drawBytes withSalts)
open Proofs.Writer (table indices)
open Top (tapeOf)

namespace Shared

/-! ## The law of a table of salts -/

@[irreducible] def salt : PMF Bytes := lawOf (drawBytes 32)

theorem table_cons (i l) : table 32 (i :: l) = (table 32 l).bind fun s => salt.map (Function.update s i) := by
  have (n) (e : n = 32) (s : Salts) : ((PMF.uniformOfFintype (Fin (256 ^ n - 1 + 1))).bind fun value =>
      PMF.pure (Function.update s i (littleEndian n value))) = salt.map (Function.update s i) := by
    rw [salt, ← e]
    exact ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))).symm
  rw [table]
  exact congrArg _ (funext (this _ (ite_self _)))

/-- Drawing one salt again doesn't change the law. -/
theorem table_fresh {i l} (m : i ∈ l) : ((table 32 l).bind fun s => salt.map (Function.update s i)) = table 32 l := by
  induction l with
  | nil => cases m
  | cons j l ih =>
    rw [table_cons]
    by_cases e : i = j
    · subst e
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, Function.update_idem, PMF.bind_const]
    · conv_rhs => rw [← ih ((List.mem_cons.1 m).resolve_left e)]
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, Function.update_comm e]
      exact congrArg _ (funext fun _ => PMF.bind_comm ..)

theorem mem_table {l} {s : Salts} :
    s ∈ (table 32 l).support ↔ ∀ i, if i ∈ l then s i ∈ salt.support else s i = littleEndian 32 0 := by
  induction l generalizing s with
  | nil =>
    simp only [table, PMF.mem_support_pure_iff, funext_iff, zeroSalts, ite_self, List.not_mem_nil, if_false]; rfl
  | cons j l ih =>
    simp only [table_cons, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨s, k, v, m, rfl⟩ i
      by_cases e : i = j
      · subst e; rwa [if_pos (.inl rfl), Function.update_self]
      · simpa only [e, false_or, Function.update_of_ne e] using k i
    · intro k
      have m := k j
      rw [if_pos (.inl rfl)] at m
      refine ⟨Function.update s j (if j ∈ l then s j else littleEndian 32 0), fun i => ?_, s j, m, by simp⟩
      by_cases e : i = j
      · subst e; rw [Function.update_self]; split_ifs; exacts [m, rfl]
      · simpa only [e, false_or, Function.update_of_ne e] using k i

theorem mem_indices {trees leaves g t p} : (g, t, p) ∈ indices trees leaves ↔ g < 8 ∧ t < trees ∧ p < leaves := by
  rw [indices]; simp [List.pair_mem_product]

def row (n : ℕ) (u : ℕ → Bytes) (s : Salts) : Salts := fun i => if i.1 = 0 ∧ i.2.1 = 0 ∧ i.2.2 < n then u i.2.2 else s i

theorem table_row {l n} (m : ∀ i < n, (0, 0, i) ∈ l) :
    ((lawOf (drawList n 32)).bind fun u => (table 32 l).map (row n u)) = table 32 l := by
  induction n with
  | zero =>
    have none : ∀ u, row 0 u = id := fun u => funext₂ fun s i => if_neg (by omega)
    simp only [none, PMF.map_id, PMF.bind_const]
  | succ n ih =>
    conv_rhs => rw [← table_fresh (m n n.lt_succ_self), ← ih fun i lt => m i (by omega)]
    rw [FlashProve.Compiler.Kits.drawList_succ, ← salt]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun u => (PMF.bind_comm ..).trans (congrArg _ (funext fun s => congrArg _ (funext fun v =>
      congrArg _ (funext fun ⟨a, b, c⟩ => ?_)))))
    simp only [row, Function.update_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | omega

theorem run_drawShared (N h) : (drawShared N).run h = (PMF.uniformOfFintype (KL.Slot p128 N)).bind fun t =>
    (table 32 (indices (2 ^ 26) (2 ^ 35))).map (tapeOf (n := 1) fun _ => t, ·) := by
  simp only [drawShared, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, Plans.run_sample, Writer.run_drawSalts]
  rw [← Plans.uniform_map (Equiv.funUnique (Fin 1) (KL.Slot p128 N)).symm, PMF.bind_map, PMF.bind_map]; rfl

theorem run_master (N leaves h) : (Kits.master (KL.Slot p128 N) leaves).run h = (PMF.uniformOfFintype (KL.Slot p128 N)).bind fun t =>
    (lawOf (drawList leaves 32)).bind fun u => salt.map (t, u, ·) := by
  refine (Src.run_bind ..).trans (congrArg₂ _ (Plans.run_uniform ..) (funext fun t => (Src.run_bind ..).trans
    (congrArg₂ _ (FlashProve.Compiler.Ride.run_quiet _ _ _ (FlashProve.Compiler.Twin2.drawList_quiet ..)) (funext fun u => ?_))))
  rw [salt]; exact Src.run_bind ..

/-! ## Tapes -/

theorem tape_written {N n m} (t : KL.Slot p128 N) (o : KL.Tape p128 n m) :
    (fun line cell => if line = 0 ∧ line < n ∧ cell < m then tapeOf (n := 1) (fun _ => t) 0 cell else tapeOf o line cell) =
      tapeOf (KL.renew t.tape o) := by
  funext line cell
  simp only [tapeOf, KL.renew]
  split_ifs <;> first | omega | rfl | (simp only [KL.Slot.tape]; split_ifs <;> first | omega | rfl)

end Shared
open Shared

/-- The page's randomness of a commitment is the implementation's master, for a word with so many symbols. -/
structure Shares {N} (leaves : ℕ) (a : RandomTape × Salts) (μ : Kits.Master (KL.Slot p128 N)) : Prop where
  tape : a.1 = tapeOf (n := 1) fun _ => μ.1
  word : ∀ i < leaves, μ.2.1 i = a.2 (0, 0, i)
  sealed : μ.2.2 = a.2 (0, 1, 0)
  full : FlashProve.Compiler.Salts.Full a.2 32
  drawn : a.2 ∈ (table 32 (indices (2 ^ 26) (2 ^ 35))).support

theorem shared_coupled {leaves} (le : leaves ≤ 2 ^ 35) (N h h') :
    Coupled (Shares leaves) ((drawShared N).run h) ((Kits.master (KL.Slot p128 N) leaves).run h') := by
  rw [run_drawShared, run_master]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_
  rintro t - _ - rfl
  have a : (0, 1, 0) ∈ indices (2 ^ 26) (2 ^ 35) := Shared.mem_indices.2 (by omega)
  have b : ∀ i < leaves, (0, 0, i) ∈ indices (2 ^ 26) (2 ^ 35) := fun _ _ => Shared.mem_indices.2 (by omega)
  refine Coupled.mono (R := fun a μ => a.2 ∈ (table 32 (indices (2 ^ 26) (2 ^ 35))).support → Shares leaves a μ) ?_ fun _ m _ _ k => by
    obtain ⟨s, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact k drawn
  suffices ∀ l (_ : (0, 1, 0) ∈ l) (_ : ∀ i < leaves, (0, 0, i) ∈ l), Coupled (fun a μ => a.2 ∈ (table 32 (indices (2 ^ 26) (2 ^ 35))).support → Shares leaves a μ)
    ((table 32 l).map (tapeOf (n := 1) fun _ => t, ·)) ((lawOf (drawList leaves 32)).bind fun u => salt.map (t, u, ·)) from this _ a b
  intro l a b
  rw [← table_fresh a, ← table_row b]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.map_comp]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_
  rintro u - _ - rfl
  rw [← PMF.bind_const (table 32 l) (salt.map (t, u, ·))]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind fun s _ _ _ _ => .of_maps _ _ _ fun v _ drawn => ⟨rfl, fun i lt => ?_, ?_, Writer.table_full drawn, drawn⟩
  · simp [row, lt]
  · simp

/-- These plans and formats have the troupe's sizes. -/
structure Sized {I : Type} (C : KL.Troupe p128 I) (plan : Bool → ProverProgram) (format : Bool → CommitmentFormat) : Prop where
  lines : ∀ g, (plan g).lines = (C.S.plansOf C.H g).slots
  cells : ∀ g, (plan g).cells = (C.S.plansOf C.H g).size
  symbols : ∀ g, (format g).symbols = bif g then C.S.guard.code.n else C.S.code.n

theorem Drawn.salts {n m n' m' a} {r : (KL.Tape p128 n m × KL.Tape p128 n' m') × Salts} (k : Drawn a r) : r.2 = a.2 :=
  funext fun i => k.2.1 i (.inr rfl)

theorem Drawn.written {I : Type} {C : KL.Troupe p128 I} {N plan format} (sized : Sized C plan format) {shared}
    {μ : Bool → Kits.Master (KL.Slot p128 N)} (shares : ∀ g, Shares (format g).symbols (shared g) (μ g))
    {a} {r : C.S.Both C.H × Salts} (k : Drawn a r) : Drawn (withShared plan format shared a) (C.written N μ r) := by
  have same : (C.written N μ r).2 = (withShared plan format shared a).2 := funext fun ⟨g, t, p⟩ => by
    have one c : (μ c).into (format c).symbols r.2 (g, t, p) =
        if t = 0 ∧ p < (format c).symbols ∨ t = 1 ∧ p = 0 then (shared c).2 (0, t, p) else a.2 (g, t, p) := by
      simp only [FlashProve.Compiler.Kits.Master.into, k.salts]
      split_ifs with u v w w v <;> first | omega | rfl | skip
      · rw [u]; exact (shares c).word _ v
      · rw [‹t = 1 ∧ p = 0›.1, ‹t = 1 ∧ p = 0›.2]; exact (shares c).sealed
    by_cases zero : g = 0
    · subst zero
      refine (Eq.trans (congrArg ((μ false).into · r.2 _) (sized.symbols false).symm) (one false)).trans ?_
      simp [withShared]
    by_cases four : g = 4
    · subst four
      refine (Eq.trans (congrArg ((μ true).into · r.2 _) (sized.symbols true).symm) (one true)).trans ?_
      simp [withShared]
    simp [KL.Troupe.written, withShared, zero, four, k.salts]
  refine ⟨funext fun g => ?_, fun i _ => congrFun same i, ?_, ?_⟩
  · simp only [withShared, sized.lines, sized.cells, (shares g).tape, k.1]
    cases g <;> exact tape_written _ _
  · rw [same]
    rintro ⟨g, t, p⟩
    simp only [withShared]
    split
    · exact ((shares _).full _).trans (by simp only [zeroSalts, ite_self])
    · exact k.salts ▸ k.2.2.1 _
  · have m := k.2.2.2
    have ms g := (shares g).drawn
    rw [Writer.run_drawSalts] at m ⊢
    simp only [mem_table] at m ms ⊢
    rintro ⟨g, i, p⟩
    simp only [withShared]
    by_cases c : (g = 0 ∨ decide (g = 4) = true) ∧ (i = 0 ∧ p < (format (decide (g = 4))).symbols ∨ i = 1 ∧ p = 0)
    · have few : g < 8 := by have := c.1; simp only [decide_eq_true_eq] at this; omega
      simpa only [if_pos c, Shared.mem_indices, few, Nat.ofNat_pos] using ms (decide (g = 4)) (0, i, p)
    · simpa only [if_neg c] using m (g, i, p)

/-- The tapes of both secrets, as Tables.provers draws them. -/
def twoTapes (plan : Bool → ProverProgram) : RandomizedAlgorithm (Bool → RandomTape) := do
  let ρ ← RandomTape.sample (plan false).lines (plan false).cells
  let ρ' ← RandomTape.sample (plan true).lines (plan true).cells
  pure fun ofSafeguard : Bool => if ofSafeguard then ρ' else ρ

theorem withShared_mem {plan : Bool → ProverProgram} (format) {N h h'} {shared : Bool → RandomTape × Salts}
    (drawn : ∀ g, shared g ∈ ((drawShared N).run h').support) {a} (m : a ∈ (salted (twoTapes plan) 32 h).support) :
    withShared plan format shared a ∈ (salted (twoTapes plan) 32 h).support := by
  rw [salted, twoTapes, Plans.run_sampleTwo, Writer.run_drawSalts] at m ⊢
  simp only [run_drawShared, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, mem_table] at drawn m ⊢
  choose t _ s ms e using drawn
  obtain rfl := funext e
  obtain ⟨_, ⟨o, -, rfl⟩, own, m, rfl⟩ := m
  refine ⟨_, ⟨(KL.renew (t false).tape o.1, KL.renew (t true).tape o.2), PMF.mem_support_uniformOfFintype _, funext fun g => ?_⟩,
    _, fun ⟨g, i, p⟩ => ?_, rfl⟩
  · cases g <;> exact (tape_written _ _).symm
  · dsimp only
    by_cases c : (g = 0 ∨ decide (g = 4) = true) ∧ (i = 0 ∧ p < (format (decide (g = 4))).symbols ∨ i = 1 ∧ p = 0)
    · have few : g < 8 := by have := c.1; simp only [decide_eq_true_eq] at this; omega
      simpa only [if_pos c, Shared.mem_indices, few, Nat.ofNat_pos] using ms (decide (g = 4)) (0, i, p)
    · simpa only [if_neg c] using m (g, i, p)

/-- The implementation can draw what the page can. A node's honest.sample is this algorithm. -/
theorem Drawn.mem {n m n' m' a} {r : (KL.Tape p128 n m × KL.Tape p128 n' m') × Salts} (k : Drawn a r) (h') :
    r ∈ ((withSalts (FlashProve.Compiler.CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32).run h').support := by
  have drawn := k.2.2.2
  rw [Writer.run_drawSalts, ← k.salts] at drawn
  rw [Writer.run_withSalts, Plans.run_uniform]
  exact (PMF.mem_support_bind_iff ..).2 ⟨r.1, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff ..).2 ⟨r.2, drawn, rfl⟩⟩

theorem symbols_le (files : ParsedVerifierDescription) (g) : (files.format g).symbols ≤ 2 ^ 35 := by
  let S : KL.Spun p128 := (files.rooms.setup 0).kernel
  have k := KL.Guarded.sides (KL.Final.Proof.checked (files.rooms.setup 0).accepted).1.passes
  cases g
  exacts [(S.model.sizes k.1).1, (S.safe.sizes k.2).1]

theorem sized (S : CoService) {staff : S.verifierDescription.rooms.Staff} (same : staff.plans = S.proverDescription.contents) :
    Sized staff.tagged.best S.offline S.verifierDescription.format := by
  unfold CoService.offline
  rw [← same]
  constructor <;> rintro (_ | _) <;> rfl

end Proofs.Sites
