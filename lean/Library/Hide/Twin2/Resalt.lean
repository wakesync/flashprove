-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Resalt.lean: from Honest.Form's fresh salts: the law of a batch's prover (with the slots of the requests) doesn't change if, in every slot, the first 32 bytes
of the two salts of 40 bytes and the two salts of 32 bytes are drawn anew.
-/
import Hide.Twin2.Salt40
import Hide.Twin2.Salts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict : Type} {P : Protocol Weights Safeguard Verdict}

/-- A seat with other salts, by kind: 0 request, 1 name, 2 verdict, 3 reply. -/
def resaltSeat (seat : Seat) (s : Fin 4 → Salt) : Seat :=
  { seat with salt := resalted (s 0) seat.salt, nameSalt := salt32 (s 1), verdictSalt := salt32 (s 2), replySalt := resalted (s 3) seat.replySalt }

/-- The prover with other salts in a slot, beside the slots of the requests. -/
def resaltAt (slot : ℕ) (s : Fin 4 → Salt) (v : P.Prover × (ℕ → ℕ)) : P.Prover × (ℕ → ℕ) :=
  ({ v.1 with seat := Function.update v.1.seat slot (resaltSeat (v.1.seat slot) s) }, v.2)

/-- Four salts, drawn in the order of Protocol.seals. -/
def draw4 : PMF (Fin 4 → Salt) :=
  (unif Salt).bind fun s3 => (unif Salt).bind fun s0 => (unif Salt).bind fun s1 => (unif Salt).bind fun s2 => PMF.pure ![s0, s1, s2, s3]

/-- Stable under a whole new value of 40 bytes, so under new first 32 bytes. -/
theorem stable_first32 {V : Type} {m : V → ℝ≥0∞} (get : V → Bytes) (set : Bytes → V → V) (get_set : ∀ x v, get (set x v) = x) (set_set : ∀ x y v, set x (set y v) = set x v)
    (h : Stable m (resalt 40 set)) : Stable m fun v => (unif Salt).map fun s => set (resalted s (get v)) v := fun f => by
  have e : ∀ F : Bytes → ℝ≥0∞, ∑' x, lawOf (drawBytes 40) x * F x = ∑' s, unif Salt s * ∑' t, unif Tail t * F (salt40 s t) := fun F => by
    rw [lawOf_draw40, tsum_bind]; simp only [tsum_map]
  rw [h f, h fun v => ∑' g', ((unif Salt).map fun s => set (resalted s (get v)) v) g' * f g']
  refine tsum_congr fun v => congrArg _ ?_
  simp only [resalt, tsum_map, get_set, set_set, e, resalted_salt40]
  rw [tsum_swap]
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem stable_congr {V : Type} {m : V → ℝ≥0∞} {r r' : V → PMF V} (h : Stable m r) (e : ∀ v, r' v = r v) : Stable m r' := (funext e : r' = r) ▸ h

theorem stable_32 {V : Type} {m : V → ℝ≥0∞} {set : Bytes → V → V} (h : Stable m (resalt 32 set)) : Stable m fun v => (unif Salt).map fun s => set (salt32 s) v := by
  have e : (resalt 32 set) = fun v => (unif Salt).map fun s => set (salt32 s) v := by
    funext v; simp only [resalt, lawOf_draw32, PMF.map_comp]; rfl
  exact e ▸ h

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- What the rest of a batch reads of its tape. -/
def sideOf (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness) (requests : List (List Token × List Token)) (tape : Tape mode) :
    (protocol mode).Prover × (ℕ → ℕ) := (honest.strategy mode secrets randomness tape requests, honest.slot tape)

/-- One part of a seat replaced. -/
def setSeat (slot : ℕ) (replace : Bytes → Seat → Seat) (x : Bytes) (v : P.Prover × (ℕ → ℕ)) : P.Prover × (ℕ → ℕ) :=
  ({ v.1 with seat := Function.update v.1.seat slot (replace x (v.1.seat slot)) }, v.2)

theorem stable_slot {admits sizes} (form : honest.Form admits sizes) (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness)
    (requests : List (List Token × List Token)) {slot : ℕ} (inside : slot < (protocol mode).slots) :
    Stable ((lawOf (honest.seededTape mode)).map (sideOf honest mode secrets randomness requests)) fun v => draw4.map (resaltAt slot · v) := by
  have fresh : ∀ length replace, (length, replace) ∈ [(40, fun salt seat => { seat with salt }), (40, fun replySalt (seat : Seat) => { seat with replySalt }),
      (32, fun verdictSalt seat => { seat with verdictSalt }), (32, fun nameSalt seat => { seat with nameSalt })] →
      Stable ((lawOf (honest.seededTape mode)).map (sideOf honest mode secrets randomness requests)) (resalt length (setSeat slot replace)) :=
    fun length replace mem => FreshIn.stable (form.saltsOnline mode secrets randomness requests length _ (.seat slot inside length replace mem))
  have h3 := stable_first32 (fun v => (v.1.seat slot).replySalt) _ (by intro x v; simp [setSeat]) (by intro x y v; simp [setSeat])
    (fresh 40 (fun replySalt seat => { seat with replySalt }) (by simp))
  have h0 := stable_first32 (fun v => (v.1.seat slot).salt) _ (by intro x v; simp [setSeat]) (by intro x y v; simp [setSeat])
    (fresh 40 (fun salt seat => { seat with salt }) (by simp))
  have h1 := stable_32 (fresh 32 (fun nameSalt seat => { seat with nameSalt }) (by simp))
  have h2 := stable_32 (fresh 32 (fun verdictSalt seat => { seat with verdictSalt }) (by simp))
  have all := ((h3.then h0).then h1).then h2
  refine stable_congr all fun v => ?_
  symm
  simp only [draw4, PMF.bind_bind, Function.comp_def, PMF.map]
  simp only [PMF.pure_bind]
  refine congrArg _ (funext fun s3 => congrArg _ (funext fun s0 => congrArg _ (funext fun s1 => congrArg _ (funext fun s2 => congrArg _ ?_))))
  simp [setSeat, resaltAt, resaltSeat]

/-- Other salts in the slots of a list. -/
def resaltOn (l : List ℕ) (σ : ℕ → Fin 4 → Salt) (v : P.Prover × (ℕ → ℕ)) : P.Prover × (ℕ → ℕ) :=
  ({ v.1 with seat := fun slot => if slot ∈ l then resaltSeat (v.1.seat slot) (σ slot) else v.1.seat slot }, v.2)

theorem putAll_resaltAt (σ : ℕ → Fin 4 → Salt) (v : P.Prover × (ℕ → ℕ)) : ∀ {l : List ℕ}, l.Nodup → putAll resaltAt l σ v = resaltOn l σ v
  | [], _ => by simp [putAll, resaltOn]
  | a :: l, nd => by
    have nd := List.nodup_cons.1 nd
    show resaltAt a (σ a) (putAll resaltAt l σ v) = _
    rw [putAll_resaltAt σ v nd.2]
    simp only [resaltAt, resaltOn, nd.1, if_false]
    congr 2
    funext slot
    by_cases e : slot = a
    · subst e; simp
    · simp [e]

/-- **All salts of a batch at once.** -/
theorem resalt_law {admits sizes} (form : honest.Form admits sizes) (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness)
    (requests : List (List Token × List Token)) :
    (lawOf (honest.seededTape mode)).map (sideOf honest mode secrets randomness requests) =
      (lawOf (honest.seededTape mode)).bind fun tape => (draws draw4 (List.range (protocol mode).slots)).map fun σ =>
        resaltOn (List.range (protocol mode).slots) σ (sideOf honest mode secrets randomness requests tape) := by
  have all := Stable.all (q := draw4) (replace := resaltAt) List.nodup_range fun slot mem =>
    stable_slot honest form mode secrets randomness requests (List.mem_range.1 mem)
  conv_lhs => rw [← all.law]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun tape => congrArg (PMF.map · _) (funext fun σ => ?_))
  exact putAll_resaltAt σ _ List.nodup_range

end FlashProve.Compiler.Twin2.Seals
