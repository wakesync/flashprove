-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RealRuns.lean: how the run with real hashing (Hide/Twin2/Sealed, lrealK) runs the pieces of Hide/Twin2/SealedBatch: oracle algorithms, commitments at fresh
indices, openings at known ones, the seals of a slot and of all slots: the salts can be drawn first, and then the seals are asked as Protocol.seals asks them.
-/
import Hide.Twin2.SealedRuns
import Hide.Twin2.Resalt

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {ι S α β γ : Type}

section generic
variable [Fintype S] [Nonempty S]

theorem lrealK_emb : ∀ (a : ROA α) (K : Env ι S) (T : Ans), lrealK (G.emb a : G ι S α) K T = (tabled a T).map fun z => (z.1, K, z.2)
  | .done a, K, T => (PMF.pure_map (fun z : α × Ans => (z.1, K, z.2)) (a, T)).symm
  | .query x k, K, T => by
    show (askL T x).bind _ = ((Table.answer T x).bind _).map _
    rw [AtStart.answer_eq, PMF.map_bind]
    exact congrArg _ (funext fun z => lrealK_emb (k z.1) K z.2)
  | .sample b k, K, T => by
    show (unif _).bind _ = ((PMF.uniformOfFintype _).bind _).map _
    rw [PMF.map_bind]
    exact congrArg _ (funext fun d => lrealK_emb (k d) K T)

theorem pick_none {K : Env ι S} {i : ι} (h : K i = none) : pick K i = unif S := by simp [pick, h]

theorem pick_some {K : Env ι S} {i : ι} {s : S} (h : K i = some s) : pick K i = PMF.pure s := by simp [pick, h]

end generic

theorem tabled_query (x : BitString) (k : Digest → ROA α) (T : Ans) : tabled (.query x k) T = (askL T x).bind fun z => tabled (k z.1) z.2 := by
  show (Table.answer T x).bind _ = _
  rw [AtStart.answer_eq]

/-- One oracle algorithm after another, over a list. -/
def eachR (f : α → ROA β) : List α → ROA (List β)
  | [] => .done []
  | a :: l => (f a).bind fun b => (eachR f l).bind fun bs => .done (b :: bs)

theorem eachR_congr {f g : α → ROA β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → eachR f l = eachR g l
  | [], _ => rfl
  | a :: l, h => by
    simp only [eachR, h a List.mem_cons_self, eachR_congr fun b m => h b (List.mem_cons_of_mem _ m)]

theorem lrealK_opn {K : Env ι Salt} {i : ι} {s : Salt} (h : K i = some s) (x : Salt → BitString) (l : Digest) (T : Ans) :
    lrealK (opnAt (some i) x l) K T = PMF.pure (s, K, T) := by
  show (pick K i).bind _ = _
  rw [pick_some h, PMF.pure_bind, update_known h]
  rfl

variable {Weights Safeguard Verdict : Type} (P : Protocol Weights Safeguard Verdict)

/-- The questions of Protocol.seals at given first 32 bytes of the salts. -/
def sealR (seat : Seat) (s : Fin 4 → Salt) : ROA Labels :=
  .query (sealInput P seat default 3 (s 3)) fun reply =>
  .query (sealInput P seat reply 0 (s 0)) fun request =>
  .query (sealInput P seat reply 1 (s 1)) fun name =>
  if P.safeguard.isSome then .query (sealInput P seat reply 2 (s 2)) fun verdict => .done ![request, name, verdict, reply]
  else .done ![request, name, default, reply]

/-- The salts of a slot, drawn. -/
def fill4 (bitChecked : Bool) (K : Env ι Salt) (a : Fin 4 → ι) (s : Fin 4 → Salt) : Env ι Salt :=
  let K := Function.update (Function.update (Function.update K (a 3) (some (s 3))) (a 0) (some (s 0))) (a 1) (some (s 1))
  if bitChecked then Function.update K (a 2) (some (s 2)) else K

theorem vec0 {X : Type} (a b c d : X) : (![a, b, c, d] : Fin 4 → X) 0 = a := rfl
theorem vec1 {X : Type} (a b c d : X) : (![a, b, c, d] : Fin 4 → X) 1 = b := rfl
theorem vec2 {X : Type} (a b c d : X) : (![a, b, c, d] : Fin 4 → X) 2 = c := rfl
theorem vec3 {X : Type} (a b c d : X) : (![a, b, c, d] : Fin 4 → X) 3 = d := rfl

theorem ask_comm (T : Ans) (x : BitString) (F : Digest × Ans → Salt → PMF γ) :
    ((askL T x).bind fun z => (unif Salt).bind fun s => F z s) = (unif Salt).bind fun s => (askL T x).bind fun z => F z s := PMF.bind_comm _ _ _

theorem seal_run {K : Env ι Salt} {a : Fin 4 → ι} (fresh : ∀ kind, K (a kind) = none) (apart : Function.Injective a) (seat : Seat) (T : Ans) :
    lrealK (sealG P (fun kind => some (a kind)) seat) K T =
      draw4.bind fun s => (tabled (sealR P seat s) T).map fun z => (z.1, fill4 P.safeguard.isSome K a s, z.2) := by
  have n0 : ∀ s3, Function.update K (a 3) (some s3) (a 0) = none := fun s3 => by rw [Function.update_of_ne (apart.ne (by decide))]; exact fresh 0
  have n1 : ∀ s3 s0, Function.update (Function.update K (a 3) (some s3)) (a 0) (some s0) (a 1) = none := fun s3 s0 => by
    rw [Function.update_of_ne (apart.ne (by decide)), Function.update_of_ne (apart.ne (by decide))]; exact fresh 1
  have n2 : ∀ s3 s0 s1, Function.update (Function.update (Function.update K (a 3) (some s3)) (a 0) (some s0)) (a 1) (some s1) (a 2) = none := fun s3 s0 s1 => by
    rw [Function.update_of_ne (apart.ne (by decide)), Function.update_of_ne (apart.ne (by decide)), Function.update_of_ne (apart.ne (by decide))]; exact fresh 2
  cases aud : P.safeguard.isSome
  · simp only [sealG, sealR, comAt, G.bind, lrealK, aud, pick_none (fresh 3), pick_none (n0 _), pick_none (n1 _ _), ask_comm, draw4, PMF.bind_bind, PMF.pure_bind,
      fill4, Bool.false_eq_true, if_false, tabled_query, tabled_done, PMF.map_bind, PMF.pure_map, vec0, vec1, vec3, PMF.bind_const]
  · simp only [sealG, sealR, comAt, G.bind, lrealK, aud, pick_none (fresh 3), pick_none (n0 _), pick_none (n1 _ _), pick_none (n2 _ _ _), ask_comm, draw4, PMF.bind_bind,
      PMF.pure_bind, fill4, if_true, tabled_query, tabled_done, PMF.map_bind, PMF.pure_map]
    rfl

/-- The salts of the slots of a list, drawn. -/
def fillAll (bitChecked : Bool) (a : ℕ → Fin 4 → ι) (σ : ℕ → Fin 4 → Salt) : List ℕ → Env ι Salt → Env ι Salt
  | [], K => K
  | slot :: l, K => fillAll bitChecked a σ l (fill4 bitChecked K (a slot) (σ slot))

theorem fillAll_congr (bitChecked : Bool) (a : ℕ → Fin 4 → ι) {σ σ' : ℕ → Fin 4 → Salt} : ∀ {l : List ℕ} (K : Env ι Salt), (∀ slot ∈ l, σ slot = σ' slot) →
    fillAll bitChecked a σ l K = fillAll bitChecked a σ' l K
  | [], _, _ => rfl
  | slot :: l, K, h => by
    simp only [fillAll, h slot List.mem_cons_self]
    exact fillAll_congr bitChecked a _ fun b m => h b (List.mem_cons_of_mem _ m)

theorem fill4_other (bitChecked : Bool) (K : Env ι Salt) (a : Fin 4 → ι) (s : Fin 4 → Salt) {i : ι} (h : ∀ kind, i ≠ a kind) : fill4 bitChecked K a s i = K i := by
  unfold fill4
  cases bitChecked <;> simp [Function.update_of_ne (h _)]

theorem fillAll_other (bitChecked : Bool) (a : ℕ → Fin 4 → ι) (σ : ℕ → Fin 4 → Salt) {i : ι} : ∀ (l : List ℕ) (K : Env ι Salt), (∀ slot ∈ l, ∀ kind, i ≠ a slot kind) →
    fillAll bitChecked a σ l K i = K i
  | [], _, _ => rfl
  | slot :: l, K, h => by
    rw [fillAll, fillAll_other bitChecked a σ l _ fun b m => h b (List.mem_cons_of_mem _ m), fill4_other bitChecked K _ _ (h slot List.mem_cons_self)]

theorem fill4_at (bitChecked : Bool) (K : Env ι Salt) {a : Fin 4 → ι} (apart : Function.Injective a) (s : Fin 4 → Salt) (kind : Fin 4) (h : kind = 2 → bitChecked = true) :
    fill4 bitChecked K a s (a kind) = some (s kind) := by
  unfold fill4
  have ne : ∀ {x y : Fin 4}, x ≠ y → a x ≠ a y := fun h => apart.ne h
  cases bitChecked
  · fin_cases kind
    · simp [Function.update_of_ne (ne (show (0 : Fin 4) ≠ 1 by decide))]
    · simp
    · simp at h
    · simp [Function.update_of_ne (ne (show (3 : Fin 4) ≠ 1 by decide)), Function.update_of_ne (ne (show (3 : Fin 4) ≠ 0 by decide))]
  · fin_cases kind
    · simp [Function.update_of_ne (ne (show (0 : Fin 4) ≠ 1 by decide)), Function.update_of_ne (ne (show (0 : Fin 4) ≠ 2 by decide))]
    · simp [Function.update_of_ne (ne (show (1 : Fin 4) ≠ 2 by decide))]
    · simp
    · simp [Function.update_of_ne (ne (show (3 : Fin 4) ≠ 1 by decide)), Function.update_of_ne (ne (show (3 : Fin 4) ≠ 0 by decide)),
        Function.update_of_ne (ne (show (3 : Fin 4) ≠ 2 by decide))]

/-- The indices of the slots of a list are all different. -/
def ApartOn (a : ℕ → Fin 4 → ι) (l : List ℕ) : Prop := ∀ s ∈ l, ∀ s' ∈ l, ∀ k k', a s k = a s' k' → s = s' ∧ k = k'

theorem ApartOn.tail {a : ℕ → Fin 4 → ι} {b : ℕ} {l : List ℕ} (h : ApartOn a (b :: l)) : ApartOn a l :=
  fun s m s' m' => h s (List.mem_cons_of_mem _ m) s' (List.mem_cons_of_mem _ m')

theorem ApartOn.head {a : ℕ → Fin 4 → ι} {b : ℕ} {l : List ℕ} (h : ApartOn a (b :: l)) : Function.Injective (a b) :=
  fun x y eq => (h b List.mem_cons_self b List.mem_cons_self x y eq).2

theorem fillAll_at (bitChecked : Bool) {a : ℕ → Fin 4 → ι} (σ : ℕ → Fin 4 → Salt) (kind : Fin 4)
    (h : kind = 2 → bitChecked = true) {slot : ℕ} : ∀ {l : List ℕ} (K : Env ι Salt), ApartOn a l → l.Nodup → slot ∈ l → fillAll bitChecked a σ l K (a slot kind) = some (σ slot kind)
  | b :: l, K, apart, nd, mem => by
    have nd := List.nodup_cons.1 nd
    rw [fillAll]
    by_cases e : slot = b
    · subst e
      rw [fillAll_other bitChecked a σ l _ fun c m k eq => nd.1 (by rw [(apart slot List.mem_cons_self c (List.mem_cons_of_mem _ m) kind k eq).1]; exact m)]
      exact fill4_at bitChecked K apart.head _ kind h
    · exact fillAll_at bitChecked σ kind h _ apart.tail nd.2 ((List.mem_cons.1 mem).resolve_left e)

theorem upd_ne {A B : Type} {inst : DecidableEq A} (f : A → B) {a c : A} (v : B) (h : c ≠ a) : @Function.update A (fun _ => B) inst f a v c = f c := by
  simp [Function.update, h]

theorem fillAll_update {inst : DecidableEq ℕ} (bitChecked : Bool) (a : ℕ → Fin 4 → ι) (σ : ℕ → Fin 4 → Salt) (b : ℕ) (s : Fin 4 → Salt) {l : List ℕ} (K : Env ι Salt) (h : b ∉ l) :
    fillAll bitChecked a (@Function.update ℕ _ inst σ b s) l K = fillAll bitChecked a σ l K :=
  fillAll_congr bitChecked a K fun c m => upd_ne _ _ fun e : c = b => h (e ▸ m)

theorem tabled_comm {X : Type} (a : ROA α) (T : Ans) (q : PMF X) (F : α × Ans → X → PMF γ) :
    ((tabled a T).bind fun z => q.bind fun s => F z s) = q.bind fun s => (tabled a T).bind fun z => F z s := PMF.bind_comm _ _ _

/-- **The seals of all slots**: the salts drawn first, then the questions. -/
theorem seals_run {a : ℕ → Fin 4 → ι} (seat : ℕ → Seat) {ixf : ℕ → Fin 4 → Option ι} :
    ∀ {l : List ℕ} (K : Env ι Salt) (T : Ans), ApartOn a l → l.Nodup → (∀ slot ∈ l, ixf slot = fun kind => some (a slot kind)) → (∀ slot ∈ l, ∀ kind, K (a slot kind) = none) →
      lrealK (eachG (fun slot => sealG P (ixf slot) (seat slot)) l) K T =
        (draws draw4 l).bind fun σ => (tabled (eachR (fun slot => sealR P (seat slot) (σ slot)) l) T).map fun z => (z.1, fillAll P.safeguard.isSome a σ l K, z.2)
  | [], K, T, _, _, _, _ => by simp [eachG, eachR, lrealK, draws, fillAll, PMF.pure_map]
  | b :: l, K, T, apart, nd, at_, fresh => by
    have nd := List.nodup_cons.1 nd
    have inj : Function.Injective (a b) := apart.head
    have step : ∀ (s : Fin 4 → Salt) (T' : Ans), lrealK (eachG (fun slot => sealG P (ixf slot) (seat slot)) l) (fill4 P.safeguard.isSome K (a b) s) T' = _ := fun s T' =>
      seals_run seat (fill4 P.safeguard.isSome K (a b) s) T' apart.tail nd.2 (fun c m => at_ c (List.mem_cons_of_mem _ m)) fun c m kind => by
        rw [fill4_other _ _ _ _ fun k eq => nd.1 (by rw [← (apart c (List.mem_cons_of_mem _ m) b List.mem_cons_self kind k eq).1]; exact m)]
        exact fresh c (List.mem_cons_of_mem _ m) kind
    simp only [eachG, eachR, lrealK_bind, at_ b List.mem_cons_self, seal_run P (fresh b List.mem_cons_self) inj, PMF.bind_bind, PMF.bind_map, Function.comp_def, step,
      draws, tabled_bind, PMF.map_bind, lrealK, tabled_done, PMF.pure_map, fillAll, Function.update_self, tabled_comm]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun σ => congrArg _ (funext fun s => ?_))
    conv_rhs =>
      rw [eachR_congr (g := fun slot => sealR P (seat slot) (σ slot)) fun c m => by rw [upd_ne _ _ fun e : c = b => nd.1 (e ▸ m)],
        fillAll_update _ _ _ _ _ _ nd.1]

end FlashProve.Compiler.Twin2.Seals
