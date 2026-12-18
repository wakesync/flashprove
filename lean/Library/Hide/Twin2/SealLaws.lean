-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealLaws.lean: the seals that the compiler's drafter draws (drawList of 32 bytes, read as digests) are, as a law, four uniform digests a slot (Cut.sealP).
-/
import Hide.Twin2.Cut
import Hide.Twin2.Packages
import Hide.Twin2.Sim

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {α β : Type}

/-- n draws of one law. -/
def eachN (p : PMF β) : ℕ → PMF (List β)
  | 0 => PMF.pure []
  | n + 1 => p.bind fun b => (eachN p n).map (b :: ·)

theorem eachP_const (p : PMF β) : ∀ l : List α, eachP (fun _ => p) l = eachN p l.length
  | [] => rfl
  | a :: l => by
    show (p.bind fun b => (eachP (fun _ => p) l).bind fun bs => PMF.pure (b :: bs)) = p.bind fun b => (eachN p l.length).map (b :: ·)
    rw [eachP_const p l]
    exact congrArg _ (funext fun b => PMF.bind_pure_comp _ _)

theorem eachN_append (p : PMF β) : ∀ m n : ℕ, eachN p (m + n) = (eachN p m).bind fun a => (eachN p n).map (a ++ ·)
  | 0, n => by
    simp only [eachN, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact (PMF.map_id _).symm
  | m + 1, n => by
    rw [show m + 1 + n = (m + n) + 1 by ring]
    simp only [eachN, eachN_append p m n, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, List.cons_append]

theorem lawOf_bind (a : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) : lawOf (a.bind f) = (lawOf a).bind fun x => lawOf (f x) := by
  induction a with
  | done a => exact (PMF.pure_bind a fun x => lawOf (f x)).symm
  | query x k ih => exact ih _
  | sample b k ih =>
    show (PMF.uniformOfFintype _).bind _ = ((PMF.uniformOfFintype _).bind _).bind _
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun d => ih d)

local instance : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun {_} x => by
    show x.bind .done = x
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun {_ _ _} x f g => by
    show (x.bind f).bind g = x.bind fun a => (f a).bind g
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))

theorem lawOf_mapM (f : α → RandomizedOracleAlgorithm β) : ∀ l : List α, lawOf (l.mapM f) = eachP (fun a => lawOf (f a)) l
  | [] => by rw [List.mapM_nil]; rfl
  | a :: l => by
    rw [List.mapM_cons]
    show lawOf ((f a).bind fun b => (l.mapM f).bind fun bs => .done (b :: bs)) = _
    simp only [lawOf_bind, lawOf_mapM f l, eachP]
    rfl

theorem lawOf_drawList (count length : ℕ) : lawOf (drawList count length) = (eachN (lawOf (drawBytes length)) count).map fun drawn i => drawn.getD i [] := by
  show lawOf (((List.range count).mapM fun _ => drawBytes length).bind fun drawn => .done (drawn.getD · [])) = _
  rw [lawOf_bind, lawOf_mapM, eachP_const, List.length_range]
  exact PMF.bind_pure_comp _ _

/-- The labels of a slot among drawn bytes. -/
def labelsAt (bitChecked : Bool) (drawn : ℕ → Bytes) (slot : ℕ) : Labels := fun kind =>
  if kind.val = 2 ∧ bitChecked = false then default else digestIn (drawn (4 * slot + kind.val)) 0

theorem seal_slot (bitChecked : Bool) : (eachN (lawOf (drawBytes 32)) 4).map (fun a => labelsAt bitChecked (fun i => a.getD i []) 0) = sealP bitChecked := by
  have four : ∀ F : Digest → Digest → Digest → Digest → Labels, (eachN (lawOf (drawBytes 32)) 4).map (fun a =>
      F (digestIn (a.getD 0 []) 0) (digestIn (a.getD 1 []) 0) (digestIn (a.getD 2 []) 0) (digestIn (a.getD 3 []) 0)) =
      (unif Digest).bind fun a => (unif Digest).bind fun b => (unif Digest).bind fun c => (unif Digest).bind fun d => PMF.pure (F a b c d) := fun F => by
    rw [← label_law]
    simp only [eachN, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
    rfl
  have e : (eachN (lawOf (drawBytes 32)) 4).map (fun a => labelsAt bitChecked (fun i => a.getD i []) 0) = (eachN (lawOf (drawBytes 32)) 4).map (fun a =>
      (fun a b c d => (![a, b, if bitChecked then c else default, d] : Labels)) (digestIn (a.getD 0 []) 0) (digestIn (a.getD 1 []) 0) (digestIn (a.getD 2 []) 0)
        (digestIn (a.getD 3 []) 0)) := by
    refine congrArg (PMF.map · _) (funext fun a => ?_)
    funext kind
    fin_cases kind <;> cases bitChecked <;> rfl
  rw [e, four fun a b c d => (![a, b, if bitChecked then c else default, d] : Labels)]
  unfold sealP
  have last : ∀ G : Digest → Digest → Digest → Digest → PMF Labels,
      ((unif Digest).bind fun a => (unif Digest).bind fun b => (unif Digest).bind fun c => (unif Digest).bind fun d => G a b c d) =
        (unif Digest).bind fun d => (unif Digest).bind fun a => (unif Digest).bind fun b => (unif Digest).bind fun c => G a b c d := fun G => by
    calc _ = (unif Digest).bind fun a => (unif Digest).bind fun b => (unif Digest).bind fun d => (unif Digest).bind fun c => G a b c d :=
          congrArg _ (funext fun a => congrArg _ (funext fun b => PMF.bind_comm _ _ _))
      _ = (unif Digest).bind fun a => (unif Digest).bind fun d => (unif Digest).bind fun b => (unif Digest).bind fun c => G a b c d :=
          congrArg _ (funext fun a => PMF.bind_comm _ _ _)
      _ = _ := PMF.bind_comm _ _ _
  rw [last]
  cases bitChecked with
  | true => rfl
  | false => simp only [Bool.false_eq_true, if_false, PMF.bind_const, PMF.pure_bind]

theorem eachN_length {p : PMF β} : ∀ {n : ℕ} {l : List β}, l ∈ (eachN p n).support → l.length = n
  | 0, l, h => by
    simp only [eachN, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; rfl
  | n + 1, l, h => by
    simp only [eachN, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨b, -, l', h', rfl⟩ := h
    simp [eachN_length h']

theorem bind_same_on {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases m : a ∈ p.support
  · rw [h a m]
  · simp [(PMF.apply_eq_zero_iff p a).2 m]

theorem seals_lists (bitChecked : Bool) : ∀ c : ℕ, (eachN (lawOf (drawBytes 32)) (4 * c)).map
    (fun a => (List.range c).map (labelsAt bitChecked fun i => a.getD i [])) = eachN (sealP bitChecked) c
  | 0 => by simp only [eachN, PMF.pure_map]; rfl
  | c + 1 => by
    rw [show 4 * (c + 1) = 4 + 4 * c by ring, eachN_append, PMF.map_bind]
    show _ = (sealP bitChecked).bind fun b => (eachN (sealP bitChecked) c).map (b :: ·)
    rw [← seals_lists bitChecked c]
    conv_rhs => rw [← seal_slot, PMF.bind_map]
    refine bind_same_on fun a ha => ?_
    have len := eachN_length ha
    simp only [Function.comp_def, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨funext fun kind => ?_, List.map_congr_left fun slot _ => funext fun kind => ?_⟩
    · have := kind.isLt
      simp only [labelsAt, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · simp only [Function.comp_def, labelsAt, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), len, show 4 * slot.succ + kind.val - 4 = 4 * slot + kind.val by simp only [Nat.succ_eq_add_one]; omega]

/-- **The drafter's drawn seals are four uniform labels a slot.** -/
theorem seals_law (bitChecked : Bool) (c : ℕ) : (lawOf (drawList (4 * c) 32)).map (fun drawn => (List.range c).map (labelsAt bitChecked drawn)) =
    eachP (fun _ => sealP bitChecked) (List.range c) := by
  rw [lawOf_drawList, PMF.map_comp, eachP_const, List.length_range]
  exact seals_lists bitChecked c

variable {T : ServiceTypes} {Safeguard Verdict : Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

theorem labelsAt_sealAt (mode : T.Mode) (drawn : ℕ → Bytes) (slot : ℕ) (kind : Fin 4) :
    labelsAt (protocol mode).safeguard.isSome drawn slot kind = sealAt (protocol := protocol) mode drawn slot kind.val := by
  unfold labelsAt sealAt
  cases (protocol mode).safeguard <;> simp

end FlashProve.Compiler.Twin2.Seals
