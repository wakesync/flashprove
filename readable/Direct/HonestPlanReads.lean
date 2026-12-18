-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Definitions and checks read finitely many entries. -/
import Direct.HonestScene
noncomputable section
namespace Readable.Direct
open KL Function Finset
local notation "F" => ZMod prime

def AgreeOn (B : List (ℕ × List ℕ)) (σ σ' : Leaves F) : Prop := ∀ q ∈ B, ∀ l, In l q.2 → σ q.1 l = σ' q.1 l
def Few {α : Sort*} (f : Leaves F → α) : Prop := ∃ B, ∀ σ σ', AgreeOn B σ σ' → f σ = f σ'
namespace Few
variable {α β γ : Type} {f : Leaves F → α} {g : Leaves F → β}
theorem const (a : α) : Few fun _ => a := ⟨[], fun _ _ _ => rfl⟩
theorem entry (i l) : Few (· i l) := ⟨[(i, l)], fun _ _ h => h _ (.head _) l (List.forall₂_same.2 fun _ _ => le_rfl)⟩
theorem all {ι : Type} {β : ι → Type} {g : ∀ i, Leaves F → β i} : ∀ l : List ι, (∀ i ∈ l, Few (g i)) → ∃ B, ∀ σ σ', AgreeOn B σ σ' → ∀ i ∈ l, g i σ = g i σ'
  | [], _ => ⟨[], fun _ _ _ => nofun⟩
  | a :: l, h => let ⟨A, x⟩ := h a (.head _); let ⟨B, y⟩ := all l fun i m => h i (.tail _ m)
    ⟨A ++ B, fun σ σ' k => List.forall_mem_cons.2 ⟨x σ σ' fun q m => k q (List.mem_append_left _ m), y σ σ' fun q m => k q (List.mem_append_right _ m)⟩⟩
theorem of {ι : Type} {g : ι → Leaves F → β} (l : List ι) (h : ∀ i ∈ l, Few (g i)) (k : ∀ σ σ', (∀ i ∈ l, g i σ = g i σ') → f σ = f σ') : Few f :=
  (all l h).imp fun _ x σ σ' w => k σ σ' (x σ σ' w)
theorem map (h : Few f) (u : α → β) : Few fun σ => u (f σ) := h.imp fun _ x σ σ' w => congrArg u (x σ σ' w)
theorem both (h : Few f) (k : Few g) (u : α → β → γ) : Few fun σ => u (f σ) (g σ) := let ⟨A, x⟩ := h; let ⟨B, y⟩ := k
  ⟨A ++ B, fun σ σ' w => congrArg₂ u (x σ σ' fun q m => w q (List.mem_append_left _ m)) (y σ σ' fun q m => w q (List.mem_append_right _ m))⟩
theorem cases [Fintype α] {g : α → Leaves F → β} (h : Few f) (k : ∀ a, Few (g a)) : Few fun σ => g (f σ) σ :=
  h.both (of (f := fun σ a => g a σ) univ.toList (fun a _ => k a) fun _ _ e => funext fun a => e a (by simp)) fun a v => v a
variable {R Γ : Type} [CommRing R] {τ : Leaves F → Leaves R} {c : Leaves F → Γ → Coins R}
theorem added {g : ℕ → Leaves F → R} (n) (h : ∀ i, Few (g i)) : Few fun σ => ∑ i ∈ range n, g i σ :=
  of (List.range n) (fun i _ => h i) fun _ _ k => sum_congr rfl fun i m => k i (by simpa using m)
theorem across {g : Leaves F → Γ → Env → R} (h : ∀ e, Few fun σ y => g σ y e) : ∀ vs e, Few fun σ y => sumOver vs (g σ y) e
  | [], e => h e
  | v :: vs, e => of (List.range (v.top + 1)) (fun i _ => across h vs (update e v i)) fun _ _ k => funext fun y => sum_congr rfl fun i m => congrFun (k i (by simpa using m)) y
theorem terms (a : ∀ i l, Few (τ · i l)) (b : ∀ k i, Few fun σ y => c σ y k i) (ts : List KL.Term) (e) : Few fun σ y => sumT (τ σ) e ts (c σ y) := by
  have head (x : Head) (l) : Few fun σ y => x.val (τ σ) (c σ y) l := by
    cases x
    case leaf i => exact (a i l).map fun v _ => v
    case power i => exact (a i l.tail).map fun v _ => v ^ l.headD 0
    case vec k => exact b k _
    case pow k n => exact (b k 0).map fun v y => v y ^ n
    case bit k n => exact (b k 0).imp fun _ x σ σ' w => funext fun y => by simp only [Head.val, congrFun (x σ σ' w) y]
    case tie => exact ⟨[], fun _ _ _ => rfl⟩
  refine of ts (g := fun t σ y => t.val (τ σ) (c σ y) e) (fun t _ => ?_) fun _ _ k => funext fun y => congrArg List.sum (List.map_congr_left fun t m => congrFun (k t m) y)
  refine (across (fun e => ?_) t.bound e).map fun v y => (t.coef : R) * v y
  exact of t.fs (fun f _ => head f.1 (f.2.map (Aff.val e))) fun _ _ k => funext fun y => congrArg List.prod (List.map_congr_left fun f m => congrFun (k f m) y)
theorem clipped {g : Leaves F → Γ → List ℕ → R} (s) (h : ∀ l, Few fun σ y => g σ y l) : Few fun σ y => clip s (g σ y) :=
  of (box s) (fun l _ => h l) fun _ _ k => funext₂ fun y l => ite_congr rfl (fun m => congrFun (k l (mem_box.2 m)) y) fun _ => rfl
theorem body (ps ts) : Few fun σ ρ => bodyVal σ ρ ps [] ts := clipped _ fun _ => terms (τ := id) entry (fun _ _ => const _) ts _
theorem check (x : Claim) : Few fun σ ρ => x.check σ ρ :=
  of (box _) (fun l _ => terms (τ := id) (c := fun _ ρ => ρ) entry (fun _ _ => const _) x.terms (envAt _ l)) fun σ σ' k => funext fun ρ => by
    unfold Claim.check; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall₂_congr fun l m => by rw [show sumT σ _ _ ρ = sumT σ' _ _ ρ from congrFun (k l m) ρ]
theorem ext (i l) : Few fun σ => Bin.ext (σ i) l := added _ fun h => (entry i _).map fun v => Bin.y ^ h * Bin.word v.val
theorem view (i l) : Few (Bin.view · i l) := by
  unfold Bin.view; dsimp only; split
  exacts [(entry _ _).map fun v => ((ZMod.valMinAbs v : ℤ) : E), (entry _ _).map fun v => Bin.word v.val, ext _ _,
    added _ fun k => (entry _ _).map fun v => ((ZMod.valMinAbs v : ℤ) : E) * (Bin.y ^ (k / 64) * Bin.x ^ (k % 64)), (ext _ _).map _, const _, const _, const _]
theorem pair (i l) : Few fun σ => pairOf (σ i) l := (entry i _).both (entry i _) fun a b => Gf.ofWords a.val b.val
theorem inG (i l) : Few (viewG · i l) := by
  unfold viewG; dsimp only; split
  exacts [(entry _ _).map fun v => ((ZMod.valMinAbs v : ℤ) : Gf), pair _ _, (entry _ _).map fun v => if v.val.testBit (l.headD 0) then (1 : Gf) else 0, const _, const _]
theorem inL (i l) : Few (viewL · i l) := by
  unfold viewL; dsimp only; split
  exacts [(entry _ _).map fun v => ((ZMod.valMinAbs v : ℤ) : ZMod ell),
    (entry _ _).both (entry _ _) fun a b => ((ZMod.valMinAbs a : ℤ) + 2 ^ 64 * (ZMod.valMinAbs b : ℤ) : ZMod ell), (pair _ _).map _, const _, const _, const _]
theorem whole (half : R) (i l) : Few (ints · half i l) := by
  unfold ints; split
  exacts [(entry _ _).map fun v => (oddPart v : R), (added _ fun j => (entry _ _).map fun v => ZMod.valMinAbs v * 2 ^ (64 * j)).map fun v : ℤ => v * half ^ l.getLastD 0,
    const _, const _, (entry _ _).map fun v => ((ZMod.valMinAbs v : ℤ) : R)]
theorem viewed (a : ∀ i l, Few (τ · i l)) (ps ts) : Few fun σ => bodyVal (τ σ) (coinsAt (τ σ)) ps [] ts :=
  (clipped (Γ := Unit) _ fun _ => terms (c := fun σ _ => coinsAt (τ σ)) a (fun k i => (a k.2 [i]).map fun v _ => v) ts _).map (· ())
/-- All that the verifier computes beside sums over the prime. -/
theorem ghost : ∀ {g : Ghost}, g.plain → Few g.val
  | .sum ps ts, _ => (viewed view ps ts).map (Bin.store _)
  | .bits a s, _ => (clipped (Γ := Unit) (63 :: s) fun l => (entry a l.tail).map fun v _ => if v.val.testBit (l.headD 0) then (1 : F) else 0).map (· ())
  | .sumG ps ts, _ => (viewed inG ps ts).map (storeG _)
  | .exp ps ts, _ => (viewed inL ps ts).map fun v => storeG _ fun l => .exp (v l)
  | .digits ps ts shift width count signed, _ => (viewed (whole (2⁻¹ : ℚ)) ps ts).map fun v =>
      clip _ fun l => (digitOf ⌊v l.dropLast * 2 ^ shift⌋ width count signed (l.getLastD 0) : F)
  | .residue q ps ts, _ => (entry q [0]).cases fun a => (viewed (τ := (residues · (oddPart a))) (whole _) ps ts).map fun v => clip (KL.tops ps) fun l => ((v l).val : F)
  | .inverse q x flag, _ => (entry q [0]).cases fun a => (whole ((oddPart a / 2 + 1 : ℕ) : ZMod (oddPart a)) (8 * x) []).map fun v =>
      clip [] fun _ => if flag then if v ^ (oddPart a - 2) * v = 1 then (1 : F) else 0 else (v ^ (oddPart a - 2)).val
end Few
end Readable.Direct
