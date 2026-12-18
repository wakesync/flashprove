-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/Unsalted.lean: the honest side with drawn salts has fresh salts; fresh parts can be drawn again all at once.
-/
import FaceProof.UnsaltedTable

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α β Secret Weights Safeguard Verdict : Type}

/-- The replacement writes one entry of the table, or does nothing. -/
def WritesSalt (trees leaves first length : ℕ) (value : Salts → β) (replace : Bytes → β → β) : Prop :=
  (∃ group < 8, ∃ tree < trees, ∃ place < leaves, length = (if group = 0 then first else 32) ∧
    ∀ salts salt, value (Function.update salts (group, tree, place) salt) = replace salt (value salts)) ∨
  ∀ salts salt, replace salt (value salts) = value salts

theorem freshIn_withSalts {program : RandomizedOracleAlgorithm α} {trees leaves first length : ℕ} {value : α × Salts → β} {replace}
    (writes : ∀ a, WritesSalt trees leaves first length (fun salts => value (a, salts)) replace) :
    FreshIn (lawOf (withSalts program trees leaves first)) value length replace := by
  rw [FreshIn, drawn_withSalts, PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.map_comp, PMF.bind_map]
  rcases writes a with ⟨group, g, tree, t, place, p, rfl, same⟩ | same
  · conv_lhs => rw [saltLaw, tableOver_fresh (mem_indices g t p), PMF.map_bind]
    refine congrArg _ (funext fun salts => ?_)
    rw [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext (same salts))
  · refine congrArg _ (funext fun salts => ?_)
    exact ((congrArg (PMF.map · _) (funext (same salts))).trans (PMF.map_const _ _)).symm

/-- The place holds a salt that is read. -/
def TreeShape.Reads (shape : TreeShape) (place : ℕ) : Prop := shape.rule.saltLength ≠ 0 ∧ place < shape.leaves

theorem TreeShape.salted_update {shape : TreeShape} {place} (h : shape.Reads place) (leaves : Leaves) (salts : ℕ → Bytes) (salt) :
    shape.salted leaves (Function.update salts place salt) = shape.withSalt (shape.salted leaves salts) place salt := by
  funext other
  rw [TreeShape.withSalt, if_pos (show _ ∧ _ from h)]
  by_cases same : other = place <;> simp [TreeShape.salted, same]

theorem TreeShape.withSalt_outside {shape : TreeShape} {place} (h : ¬ shape.Reads place) (leaves salt) : shape.withSalt leaves place salt = leaves := if_neg h

theorem update_first {γ : Type} [DecidableEq γ] (salts : ℕ × γ → Bytes) (a b : ℕ) (c : γ) (salt) :
    (fun x => Function.update salts (a, c) salt (b, x)) = if a = b then Function.update (fun x => salts (b, x)) c salt else fun x => salts (b, x) := by
  funext x
  by_cases h : a = b
  · simp [h, Function.update_apply]
  · simp [h, Function.update_apply, Ne.symm h]

theorem Strategy.salted_update (place : ℕ) (salt : Bytes) : ∀ (strategy : Strategy Name α) (salts : ℕ × ℕ → Bytes) (oracle : ℕ) {shapes}, strategy.Sends shapes →
    (∃ shape ∈ shapes[oracle]?, shape.Reads place) → strategy.salted (Function.update salts (oracle, place) salt) = (strategy.salted salts).withSalt place salt oracle
  | .done _, _, _, _, _, _ => by simp [salted, withSalt]
  | .message _ next, _, _, _, h, r | .answer _ _ _ next, _, _, _, h, r => by simp [salted, withSalt, salted_update place salt next _ _ h r]
  | .coins _ next, salts, _, _, h, r | .draw _ next, salts, _, _, h, r | .work _ next, salts, _, _, h, r => by
    simp [salted, withSalt, fun v => salted_update place salt (next v) salts _ (h v) r]
  | .oracle _ shape leaves next, salts, 0, shapes, h, ⟨_, m, r⟩ => by
    obtain rfl := Option.some.inj ((List.head?_eq_getElem? ▸ h.1).symm.trans m)
    simp [salted, withSalt, update_first, TreeShape.salted_update r]
  | .oracle _ shape leaves next, salts, later + 1, shapes, h, r => by
    rw [salted, salted, withSalt, ← salted_update place salt next _ _ h.2 (by simpa using r), update_first, if_neg (by omega)]
    congr 2
    funext index
    simp [Function.update_apply, Prod.ext_iff]

theorem Strategy.withSalt_outside {place : ℕ} (salt : Bytes) : ∀ (strategy : Strategy Name α) (salts : ℕ × ℕ → Bytes) {oracle : ℕ} {shapes}, strategy.Sends shapes →
    ¬ (∃ shape ∈ shapes[oracle]?, shape.Reads place) → (strategy.salted salts).withSalt place salt oracle = strategy.salted salts
  | .done _, _, _, _, _, _ => by simp [salted, withSalt]
  | .message _ next, _, _, _, h, out | .answer _ _ _ next, _, _, _, h, out => by simp [salted, withSalt, withSalt_outside salt next _ h out]
  | .coins _ next, salts, _, _, h, out | .draw _ next, salts, _, _, h, out | .work _ next, salts, _, _, h, out => by
    simp [salted, withSalt, fun v => withSalt_outside salt (next v) salts (h v) out]
  | .oracle _ shape _ next, _, 0, _, h, out => by
    rw [salted, withSalt, TreeShape.withSalt_outside fun r => out ⟨_, List.head?_eq_getElem? ▸ h.1, r⟩]
  | .oracle _ shape _ next, _, later + 1, _, h, out => by rw [salted, withSalt, withSalt_outside salt next _ h.2 (by simpa using out)]

theorem Attempts.salted_other (attempts : Attempts Name α) (salts : Salts) (group rest salt) (low : group < 2) :
    attempts.salted (Function.update salts (group, rest) salt) = attempts.salted salts := by
  funext second
  rw [Attempts.salted, update_first, if_neg (by omega), Attempts.salted]

theorem Attempts.salted_update {attempts : Attempts Name α} {shapes oracle place} (h : (attempts false).2.Sends shapes)
    (r : ∃ shape ∈ shapes[oracle]?, shape.Reads place) (salts : Salts) (salt) :
    attempts.salted (Function.update salts (2, oracle, place) salt) = (attempts.salted salts).withSalt oracle place salt := by
  funext second
  cases second <;> simp [Attempts.salted, Attempts.withSalt, update_first, Strategy.salted_update _ _ _ _ _ h r]

theorem Attempts.withSalt_outside {attempts : Attempts Name α} {shapes oracle place} (h : (attempts false).2.Sends shapes)
    (out : ¬ ∃ shape ∈ shapes[oracle]?, shape.Reads place) (salts salt) : (attempts.salted salts).withSalt oracle place salt = attempts.salted salts :=
  Function.update_eq_self_iff.2 (Prod.ext rfl (Strategy.withSalt_outside salt _ _ h out))

theorem FitTable.inside {shapes trees leaves oracle place} (fit : FitTable shapes trees leaves) (r : ∃ shape ∈ shapes[oracle]?, shape.Reads place) :
    oracle < trees ∧ place < leaves :=
  let ⟨_, m, r⟩ := r
  ⟨(List.getElem?_eq_some_iff.1 m).1.trans_le fit.1, r.2.trans_le (fit.2 _ (List.mem_of_getElem? m) r.1)⟩

theorem update_tree (salts : Salts) (a b c d e : ℕ) (salt) : (fun x => Function.update salts (a, b, c) salt (d, e, x)) =
    if a = d ∧ b = e then Function.update (fun x => salts (d, e, x)) c salt else fun x => salts (d, e, x) := by
  funext x
  split <;> simp_all [Function.update_apply, eq_comm]

theorem Held.writes {held : Held Name} {trees leaves : ℕ} (two : 2 ≤ trees ∧ 2 ≤ leaves) {replace} (resalts : Held.Resalts replace)
    (within : held.anchor.2.1.leaves ≤ leaves ∧ (∀ copy, (held.copy copy).2.1.leaves ≤ leaves) ∧ held.copies < trees ∧
      ∃ shapes, FitTable shapes trees leaves ∧ (held.attempts false).2.Sends shapes) :
    (∃ group < 4, ∃ tree < trees, ∃ place < leaves,
      ∀ salts salt, held.salted (Function.update salts (group, tree, place) salt) = replace salt (held.salted salts)) ∨
    ∀ salts salt, replace salt (held.salted salts) = held.salted salts := by
  obtain ⟨anchor, copies, count, shapes, fit, first⟩ := within
  cases resalts with
  | anchor place =>
    by_cases p : held.anchor.2.1.Reads place
    · exact .inl ⟨0, by omega, 0, by omega, place, p.2.trans_le anchor, fun salts salt => by
        simp [Held.salted, update_tree, TreeShape.salted_update p, Attempts.salted_other]⟩
    · exact .inr fun salts salt => by simp only [Held.salted, TreeShape.withSalt_outside p]
  | sealed => exact .inl ⟨0, by omega, 1, by omega, 0, by omega, fun salts salt => by simp [Held.salted, update_tree, Attempts.salted_other]⟩
  | copy copy place =>
    by_cases c : 1 ≤ copy ∧ copy ≤ held.copies
    · by_cases p : (held.copy copy).2.1.Reads place
      · refine .inl ⟨1, by omega, copy, by omega, place, p.2.trans_le (copies copy), fun salts salt => ?_⟩
        simp only [Held.salted, c, update_tree, Attempts.salted_other _ _ 1 _ _ Nat.one_lt_two]
        simp
        funext other
        by_cases same : other = copy
        · simp [same, TreeShape.salted_update p]
        · simp [same, Ne.symm same]
      · refine .inr fun salts salt => ?_
        simp only [Held.salted, c, TreeShape.withSalt_outside p]
        simp
    · exact .inr fun salts salt => if_neg c
  | proof oracle place =>
    by_cases inside : ∃ shape ∈ shapes[oracle]?, shape.Reads place
    · exact .inl ⟨2, by omega, oracle, (fit.inside inside).1, place, (fit.inside inside).2, fun salts salt => by
        simp [Held.salted, update_tree, Attempts.salted_update first inside]⟩
    · exact .inr fun salts salt => by simp only [Held.salted, Attempts.withSalt_outside first inside]

theorem Held.salted_congr (held : Held Name) {salts salts' : Salts} (same : ∀ group < 4, ∀ rest, salts (group, rest) = salts' (group, rest)) :
    held.salted salts = held.salted salts' := by
  have attempts : held.attempts.salted salts = held.attempts.salted salts' :=
    funext fun second => by cases second <;> simp [Attempts.salted, same]
  simp [Held.salted, same, attempts]

theorem writes_list {list : List (Held Name)} {trees leaves : ℕ} (two : 2 ≤ trees ∧ 2 ≤ leaves) {replace} (resalts : Held.Resalts replace)
    (short : list.length ≤ 2) (each : ∀ held ∈ list, held.anchor.2.1.leaves ≤ leaves ∧ (∀ copy, (held.copy copy).2.1.leaves ≤ leaves) ∧
      held.copies < trees ∧ ∃ shapes, FitTable shapes trees leaves ∧ (held.attempts false).2.Sends shapes) (i : ℕ) :
    WritesSalt trees leaves 32 32 (fun salts => list.zipIdx.map fun held => held.1.salted fun index => salts (4 * held.2 + index.1, index.2))
      fun salt list => list.modify i (replace salt) := by
  by_cases inside : i < list.length
  · rcases Held.writes two resalts (each _ (List.getElem_mem inside)) with ⟨group, g, tree, t, place, p, same⟩ | same
    · refine .inl ⟨4 * i + group, by omega, tree, t, place, p, (ite_self _).symm, fun salts salt => List.ext_getElem (by simp) fun j _ _ => ?_⟩
      simp only [List.getElem_modify, List.getElem_map, List.getElem_zipIdx, zero_add]
      split
      · subst j
        refine .trans (congrArg _ (funext fun index => ?_)) (same _ salt)
        simp [Function.update_apply, Prod.ext_iff]
      · exact Held.salted_congr _ fun other _ rest => Function.update_of_ne (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) _ _
    · refine .inr fun salts salt => List.ext_getElem (by simp) fun j _ _ => ?_
      simp only [List.getElem_modify, List.getElem_map, List.getElem_zipIdx, zero_add]
      split
      · subst j; exact same _ salt
      · rfl
  · exact .inr fun salts salt => List.modify_eq_self (by simpa using inside)

variable {T : ServiceTypes} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}
  {honest : Honest protocol Secrets Tape Report} {trees leaves : ℕ}

theorem length_held (mode secrets string coins randomness) : (honest.held mode secrets string coins randomness).length ≤ 2 := by
  unfold Honest.held Protocol.Committers.held
  generalize (honest.committers mode secrets randomness).safeguard = provers
  revert provers
  cases (protocol mode).safeguard <;> intro provers <;> simp

theorem saltsOffline_ofUnsalted (within : honest.Within trees leaves) (secrets string coins i replace) (resalts : Held.Resalts replace) :
    let salted := honest.ofUnsalted trees leaves
    FreshIn (lawOf salted.sample) (fun randomness => (salted.held salted.first secrets string coins randomness, (salted.strategy · secrets randomness)))
      32 fun salt both => (both.1.modify i (replace salt), both.2) := by
  refine freshIn_withSalts fun randomness => ?_
  have held := held_ofUnsalted honest trees leaves honest.first secrets string coins randomness
  rcases writes_list within.two resalts (length_held (honest := honest) honest.first secrets string coins randomness)
      (within.offline secrets string coins randomness) i with
    ⟨group, g, tree, t, place, p, long, same⟩ | same
  · exact .inl ⟨group, g, tree, t, place, p, long, fun salts salt => Prod.ext
      ((held _).trans ((same salts salt).trans (congrArg (List.modify · i (replace salt)) (held salts).symm))) rfl⟩
  · exact .inr fun salts salt => Prod.ext
      ((congrArg (List.modify · i (replace salt)) (held salts)).trans ((same salts salt).trans (held salts).symm)) rfl

theorem saltsOnline_ofUnsalted (within : honest.Within trees leaves) (mode secrets randomness requests length replace)
    (resalts : Protocol.Prover.Resalts length replace) :
    let salted := honest.ofUnsalted trees leaves
    FreshIn (lawOf (salted.seededTape mode)) (fun tape => (salted.strategy mode secrets randomness tape requests, salted.slot tape))
      length fun salt both => (replace salt both.1, both.2) := by
  refine freshIn_withSalts fun tape => ?_
  obtain ⟨few, shapes, fit, each⟩ := within.online mode secrets randomness.1 tape requests
  have two := within.two
  show WritesSalt _ _ _ _ (fun salts => ((honest.strategy mode secrets randomness.1 tape requests).salted salts, honest.slot tape)) _
  generalize honest.strategy mode secrets randomness.1 tape requests = prover at each
  cases resalts with
  | seat slot inside _ change mem =>
    have t : slot < trees := inside.trans_le few
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    have seat (group place) (g : group < 2) (h : ∀ (salts : Salts) salt, (prover.salted (Function.update salts (group, slot, place) salt)).seat slot =
        change salt ((prover.salted salts).seat slot)) (salts : Salts) (salt) : prover.salted (Function.update salts (group, slot, place) salt) =
        { prover.salted salts with seat := Function.update (prover.salted salts).seat slot (change salt ((prover.salted salts).seat slot)) } := by
      rw [← h]
      simp only [Protocol.Prover.salted, Attempts.salted_other _ _ _ _ _ g, Protocol.Prover.mk.injEq, true_and, and_true]
      funext other
      by_cases same : other = slot <;> simp [same]
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨0, by omega, slot, t, 0, by omega, rfl, fun _ _ => Prod.ext (seat 0 0 (by omega) (by simp [Protocol.Prover.salted]) _ _) rfl⟩
    · exact .inl ⟨0, by omega, slot, t, 1, by omega, rfl, fun _ _ => Prod.ext (seat 0 1 (by omega) (by simp [Protocol.Prover.salted]) _ _) rfl⟩
    · exact .inl ⟨1, by omega, slot, t, 0, by omega, rfl, fun _ _ => Prod.ext (seat 1 0 (by omega) (by simp [Protocol.Prover.salted]) _ _) rfl⟩
    · exact .inl ⟨1, by omega, slot, t, 1, by omega, rfl, fun _ _ => Prod.ext (seat 1 1 (by omega) (by simp [Protocol.Prover.salted]) _ _) rfl⟩
  | proof oracle place =>
    by_cases inside : ∃ shape ∈ shapes[oracle]?, shape.Reads place
    · exact .inl ⟨2, by omega, oracle, (fit.inside inside).1, place, (fit.inside inside).2, rfl, fun salts salt => by
        simp [Protocol.Prover.salted, fun s d d' => Attempts.salted_update (each s d d') inside]⟩
    · refine .inr fun salts salt => ?_
      simp only [Protocol.Prover.salted, fun s d d' => Attempts.withSalt_outside (each s d d') inside]

end FlashProve.Compiler
