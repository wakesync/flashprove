-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuLineTotal.lean: the class's debts for completeness. -/
import KL.MenuLine
import KL.MenuBlank
namespace KL.Menu
open Spec Ends
attribute [local instance] Depth.reach
variable [Depth] {D : Llama.Dial} {B : Batch}
abbrev lone : Batch := ⟨8, 1, Reach.spans, false⟩
def served (D : Llama.Dial) : Bool := checked D lone ∧ apart (families D) ∧ Sized.tame
theorem total (s : served D) (h : B.broad) (c : checked D B) : ∀ F ∈ families D, F.Total B := have ⟨u, _⟩ := checked.suits c h; have k := of_decide_eq_true c
  each (fun _ F => F.Total B) c (Sized.total_at u k.2.2.2.1 (of_decide_eq_true s).2.2 k.2.2.2.2.1) (Super.Hybrid.total k.2.2.2.2.2.1 u)
    (fun p => have g := (k.2.2.2.2.2.2.2.2 p).2; Broad.filled g.1 g.2.1 g.2.2 u) fun _ _ _ _ => .inParts
theorem line_total (s : served D) (h : B.broad) (c : checked D B) : (body (families D)).PacksTotal (honest (families D)) B :=
  packsTotal (of_decide_eq_true c).2.1 (total s h c) (checked.suits c h).1 (of_decide_eq_true s).2.1
theorem lone_broad : lone.broad := by rcases Reach.is with ⟨-, p, -⟩ | ⟨-, p, -⟩ <;> simp [Batch.broad, p]
theorem line_shape (s : served D) {Z X W} (c : plain (families D) Z X) (h : Lies (blank (families D) Z X) W) : ((body (families D)).narrowed X).Format W.weights ∧ Z.Has (families D) W.weights :=
  blank_format (line_packs lone_broad (of_decide_eq_true s).1).format c (List.forall_mem_flatMap.2 (each (fun _ F => ∀ q ∈ F.onceData, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → |q.2.2 l| ≤ 1) (of_decide_eq_true s).1
    (fun _ m _ => Llama.data_le m) nofun
    (fun _ _ m _ => Llama.data_le m) fun _ _ _ _ _ k => List.forall_mem_map.2 k)) h
theorem line_reaches (s : served D) : (model (families D) ⟨8, 1, 32, false⟩).Reaches (honest (families D)) logit := fun g w u t v q hu ht (hv : _ < tokens) => by
  have c := (of_decide_eq_true s).1; have o := (of_decide_eq_true c).2.1; have T := (chosen o q.1).choose_spec.tidy; have l := logit_le o (total s lone_broad c) q hu.1 (show t < 32 * Reach.spans by
    replace ht : t < 1024 ∨ Reach.long = true ∧ t < 2 ^ 13 := ht.imp_right fun k => (k.resolve_left (nomatch ·.1)).resolve_left nofun
    rcases Reach.is with ⟨q, p, -⟩ | ⟨q, p, -⟩ <;> simp only [p, q, Bool.false_eq_true, false_and, or_false, true_and] at ht ⊢ <;> omega) (Nat.le_sub_one_of_lt hv)
  rename_i d; obtain ⟨_ | _ | _ | _⟩ := d; rotate_left 2; iterate 3 exact (l.resolve_right fun k => by simp [capped, Depth.plus] at k).1.trans_eq (if_congr (and_iff_right rfl).symm rfl rfl)
  exact absurd rfl (of_decide_eq_true c).2.2.2.2.2.2.1
/-! ## With the class far -/
/-- The longest room. -/
def farthest : Batch := if Depth.far then ⟨1, 1, 4096, false⟩ else lone
def lineHonest (D : Llama.Dial) : Body.Honest := let H := honest (families D); let S := Reach.spreadHonest fun N => honest (dealt D N)
  { H with keys := if Depth.far then S.keys else H.keys, promised := if Depth.far then S.promised else H.promised }
omit [Depth] in
/-- Without the terms that read these entries, which are 0. -/
def pruned (z : Nm → List Ix → Bool) : Ex → Ex
  | .leaf n l => if z n l then .num 0 else .leaf n l
  | .add a b => let x := pruned z a; let y := pruned z b; if y = .num 0 then x else if x = .num 0 then y else .add x y
  | .mul a b => let x := pruned z a; let y := pruned z b; if x = .num 0 ∨ y = .num 0 then .num 0 else .mul x y
  | .sum v a => let x := pruned z a; if x = .num 0 then x else .sum v x | a => a
omit [Depth] in
/-- R's rules are empty then, or further ones, or those of S. -/
@[noinline] def among (z : Nm → List Ix → Bool) (R S : Rules) (more : List Ex := []) : Bool := let f (X : Rules) := X.claims.map fun q => (pruned z q.1, q.2); let more := f { zero := more }
  ((f R).filter fun q => ¬(q.1 = .num 0 ∧ ∀ r ∈ q.2, r.1 ≤ 0 ∧ 0 ≤ r.2) ∧ q ∉ more).isSublist (f S)
def wideOff (n : Nm) (l : List Ix) : Bool := l = [.num 0] ∧ (n = ⟨.weight, 0, "mask/wide/family"⟩ ∨ n = ⟨.weight, n.layer - 1 + 1, "mask/wide/block"⟩ ∧ n.layer ≤ layers)
omit [Depth] in
def wideKey (k : String) : Bool := k.startsWith "wide/" ∨ k.startsWith "mask/wide"
/-- A block of ints is near or far. eightRules, below: Mamba has eight groups. -/
def splitRules : List Ex := (List.range layers).flatMap fun i => let s k := word (i + 1) ("mask/ints/" ++ k)
  (s "block" - (s "near" + s "far")) :: ["near", "far"].flatMap fun k => [bitRule (.leaf ⟨.weight, i + 1, "mask/ints/" ++ k⟩ [.on [unit]]), s k - s k * s "block"]
def eightRules : List Ex := (List.range layers).map fun i => word (i + 1) "mask/super/state_space" * (.sum ⟨7, 8⟩ (.leaf ⟨.weight, 0, "mask/group*"⟩ [.on [⟨7, 8⟩]]) - 8)
/-- Far has the one-time rules of the same families for one slot, and few more. -/
def bridged (D : Llama.Dial) : Bool := let a := common (nearby D); let b := common (families D); let c := super.once; let d := (@Reach.super _ ⟨2⟩).once; let no _ _ := false
  (suited D lone ∧ apart (nearby D)) ∧ (among wideOff a b ∧ among no c d) ∧
    among (fun n _ => n.kind = .weight ∧ wideKey n.key) b a (if Depth.ints then splitRules else []) ∧ among no d c eightRules ∧ among (fun n _ => n.kind = .weight → wideKey n.key) Reach.absent.once {}
def spare (D : Llama.Dial) : Bool := let H := honest (families D); (Reach.absent.once.reads Reach.absent.onceKeys [] ∧ ∀ k ∈ ["embedded", "dealt/embedded", "head/spread", "view/x"], k ∉ H.keys) ∧ True ∧ bridged D
def fulfilled (D : Llama.Dial) : Bool := if Depth.far then reached D farthest ∧ spare D else served D
theorem fulfilled.near (s : fulfilled D) (h : Depth.far = false) : served D := by simpa [fulfilled, h] using s
theorem fulfilled.far (s : fulfilled D) (h : Depth.far) : reached D farthest ∧ spare D := by simpa [fulfilled, h] using s
theorem honest_near (h : Depth.far = false) : lineHonest D = honest (families D) := by simp only [lineHonest, h]; rfl
theorem spread_total (s : spare D) (c : reached D B) : (laced D).Total (lineHonest D) B := by
  obtain ⟨x, rfl, k, e⟩ := reached.cells c; have z := of_decide_eq_true c; replace s := (of_decide_eq_true s).1; let _ := Reach.dealOf B; have y := of_decide_eq_true k
  have : lineHonest ⟨some x⟩ = Reach.spreadHonest fun N => honest (dealt ⟨some x⟩ N) := by simp only [lineHonest, z.1, e]; rfl
  rw [laced_far z.1, this, e]; rw [e] at s
  exact Reach.spread_total z.2.1 (Reach.alike k) (Reach.serves_thin (Reach.serves y.1.2.2 y.1.1 (Reach.all_served k s.1) y.2.2.2.1)) Reach.honest_alike (show most ≤ _ by decide) ⟨s.2, ⟨rfl, by simp [honest, body, headInput]⟩, fun _ => ⟨rfl, by simp [honest, body]⟩⟩
/-- The longest room's debts. -/
theorem longest (s : fulfilled D) : (laced D).Forced farthest ∧ (laced D).Total (lineHonest D) farthest ∧ 32 * farthest.spans = Depth.rows ‹_› := by
  cases h : Depth.far
  · have s := fulfilled.near s h; have c := (of_decide_eq_true s).1; have ok := lone_broad
    simp only [farthest, Depth.rows, h, (laced_near (B := lone) h).1, honest_near h]
    exact ⟨(line_packs ok c).flat (ok.admits rfl) rfl, (line_total s ok c).whole ok rfl, rfl⟩
  exact ⟨line_forced (fulfilled.far s h).1, spread_total (fulfilled.far s h).2 (fulfilled.far s h).1, by simp [farthest, Depth.rows, h]⟩
theorem whole_shape (s : fulfilled D) {Z X W} (c : plain (families D) Z X) (h : Lies (blank (families D) Z X) W) : ((body (families D)).narrowed X).Format W.weights ∧ Z.Has (families D) W.weights := by
  cases f : Depth.far; · exact line_shape (fulfilled.near s f) c h
  refine blank_format (longest s).1.format c ?_ h
  obtain ⟨x, rfl, -, e⟩ := reached.cells (fulfilled.far s f).1
  rw [e]; exact List.forall_mem_flatMap.2 (@Reach.every _ x ⟨2⟩ _ (List.forall_mem_map.2 fun _ m _ => Llama.data_le m) nofun nofun)
omit [Depth] in
theorem far_plain [d : Depth] (f : Depth.far) : Depth.plus = false := by obtain ⟨_ | _ | _ | _⟩ := d <;> first | rfl | cases f
theorem reaches_of {fs} {M : Body} {H : Body.Honest} {a b} {y : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ} (np : Depth.plus = false) (o : M.out = y) (i : M.inputs = inputs) (m : M.most = most)
    (h : ∀ w u t v, H.Valid w → (∀ t c, |u t c| ≤ (most : ℤ)) → t < 2 ^ 17 → v ≤ line.top → |w 0 "model/gain" [0] * ∑ c ∈ Finset.range (inputs.top + 1), y w u t c * w 0 "head/lines" [v, c]| ≤ if w 0 "head/unused" [v] = 1 then 0 else (logit : ℤ)) :
    Model.Reaches { model fs ⟨8, 1, 32, false⟩ with body := M, spread := a, eased := b } H logit := by
  cases M; subst o i m
  intro g w u t v q hu ht hv
  have lt : t < 2 ^ 17 := by rcases ht with h | h | h | h; exacts [by omega, h.2 rfl, absurd h (by simp [model, Model.ofPair]), by omega]
  exact Eq.mpr (if_neg (show ¬Depth.plus = true by simp [np])) ((h w u t v q hu.1 lt (Nat.le_sub_one_of_lt hv)).trans_eq (if_congr (and_iff_right rfl).symm rfl rfl))
theorem valid_is : (lineHonest D).Valid = (body (families D)).Format := by unfold lineHonest; generalize families D = fs; rfl
theorem whole_reaches (s : fulfilled D) : (entire D ⟨8, 1, 32, false⟩).Reaches (lineHonest D) logit := by
  cases f : Depth.far; · rw [(laced_near f).2, honest_near f]; exact line_reaches (fulfilled.near s f)
  refine reaches_of (far_plain f) laced_out (by unfold laced; generalize families D = fs; rfl) (by unfold laced; generalize families D = fs; rfl) fun w u t v q hu lt hv => ?_
  rw [valid_is] at q
  obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; let _ := Reach.dealOf farthest; have all := Reach.all_served k (of_decide_eq_true (fulfilled.far s f).2).1.1
  rw [e, ← Reach.out_alike.2] at q; rw [e, ← Reach.out_alike.1]
  exact ((logit_of (of_decide_eq_true k).1.2.2 q (fun F C => .inl ((all F C.mem).range w u _ (C.tidy F C.mem) (q.2 F C.mem) C.deep hu t lt).2) hv).resolve_right fun k => by simp [capped, far_plain f] at k).1
end KL.Menu
