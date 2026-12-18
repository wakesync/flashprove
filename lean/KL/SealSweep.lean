-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealSweep.lean: sums over places, where a one-hot and a tie give the other indices by division, at two points at once. -/
import KL.RunTermOk
set_option linter.unusedSectionVars false
namespace KL.Run.Sweep
open Finset Function
/-- A loop: its top, and how it moves the place, the picked index, both sides of the tie, the entry, the power, the point and two tables. -/
structure Turn where
  (n x p t y o e z u v : ℕ)
deriving DecidableEq
structure Kit (F : Type) [Loops F] where
  places : Array ℕ
  (U V : Array F)
  plain : Bool
  (b₀ b₁ : F)
  (hi₀ lo₀ hi₁ lo₁ : Loops.Tab F)
  (picked free tied : List Turn)
  (p y gap : ℕ)
section
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F] [DecidableEq F]
@[noinline] def far (b : F) (e : ℕ) : F := power b e
@[inline] def look (b : F) (hi lo : @& Loops.Tab F) (e : ℕ) : F := if e < 268435456 then Loops.get hi (e / 16384).toUInt64 * Loops.get lo (e % 16384).toUInt64 else far b e
@[specialize] def second (K : @& Kit F) (w : @& F) : @& List Turn → (r o e : ℕ) → Array F → Array F
  | [], r, o, e, acc => if r = 0 then
      if K.plain then (acc.modify o (· + look K.b₀ K.hi₀ K.lo₀ e)).modify (o + K.gap) (· + look K.b₁ K.hi₁ K.lo₁ e)
      else (acc.modify o (· + look K.b₀ K.hi₀ K.lo₀ e * w)).modify (o + K.gap) (· + look K.b₁ K.hi₁ K.lo₁ e * w) else acc
  | d :: l, r, o, e, acc => let q := if d.y = 1 then r else r / d.y; if q ≤ d.n then second K w l (r - d.y * q) (o + d.o * q) (e + d.e * q) acc else acc
@[specialize] def freely (K : @& Kit F) : @& List Turn → (t o e u v : ℕ) → Array F → Array F
  | [], t, o, e, u, v, acc => if K.y ≤ t then if K.plain then second K K.b₀ K.tied (t - K.y) o e acc else
      let a := K.V.getD v 0; if a = 0 then acc else second K (K.U.getD u 0 * a) K.tied (t - K.y) o e acc else acc
  | d :: l, t, o, e, u, v, acc => turns (fun q acc => freely K l (t + d.t * q) (o + d.o * q) (e + d.e * q) (u + d.u * q) (v + d.v * q) acc) (d.n + 1) 0 acc
@[specialize] def first (K : @& Kit F) : @& List Turn → (r t o e u v : ℕ) → Array F → Array F
  | [], r, t, o, e, u, v, acc => if r = 0 then freely K K.free t o e u v acc else acc
  | d :: l, r, t, o, e, u, v, acc => let q := if d.p = 1 then r else r / d.p
      if q ≤ d.n then first K l (r - d.p * q) (t + d.t * q) (o + d.o * q) (e + d.e * q) (u + d.u * q) (v + d.v * q) acc else acc
@[specialize] def outer (K : @& Kit F) : @& List Turn → (x t o e u v : ℕ) → Array F → Array F
  | [], x, t, o, e, u, v, acc => let p := K.places.getD x 0; if K.p ≤ p then first K K.picked (p - K.p) t o e u v acc else acc
  | d :: l, x, t, o, e, u, v, acc => turns (fun q acc => outer K l (x + d.x * q) (t + d.t * q) (o + d.o * q) (e + d.e * q) (u + d.u * q) (v + d.v * q) acc) (d.n + 1) 0 acc
/-- The first loop goes to tasks. -/
@[specialize] def all (K : Kit F) (size : ℕ) : List Turn → (x t o e u v : ℕ) → Array F
  | [], x, t, o, e, u, v => outer K [] x t o e u v (.replicate size 0)
  | d :: l, x, t, o, e, u, v => (pieces d.n fun q top => outer K ({ d with n := top } :: l) (x + d.x * q) (t + d.t * q) (o + d.o * q) (e + d.e * q) (u + d.u * q) (v + d.v * q) (.replicate size 0)).foldl
      (fun a t => a.zipWith (· + ·) t.get) (.replicate size 0)
@[specialize] def powers (b : F) : Loops.Tab F := let a := geo b 16384 1 #[]; Loops.make 16384 (a.getD · 0)
def reach (w : Turn → ℕ) (l : List Turn) : ℕ := (l.map fun d => w d * d.n).sum
def radixed (w : Turn → ℕ) : List Turn → Bool | [] => true | d :: l => reach w l < w d && radixed w l
def turn (out : Aff) (P T Z U V : Node F) : List Var → List Turn
  | [] => []
  | v :: vs => (let w (a : Aff) := if v ∈ vs then 0 else a.weight v; ⟨v.top, w P.x, w P.y, w T.x, w T.y, w out, w Z.x, w Z.y, w U.x, w V.x⟩) :: turn out P T Z U V vs
def fits (a b c d : List Turn) (g : Turn) : Bool := (∀ q ∈ a, [q.p, q.y, q.z] = [0, 0, 0]) ∧ (∀ q ∈ b, [q.x, q.y, q.z] = [0, 0, 0]) ∧ (∀ q ∈ c, [q.x, q.p, q.y, q.z] = [0, 0, 0, 0]) ∧
  (∀ q ∈ d, [q.x, q.p, q.t, q.z, q.u, q.v] = [0, 0, 0, 0, 0, 0]) ∧ g = ⟨1, 0, 0, 0, 0, g.o, 0, 1, 0, 0⟩ ∧ radixed (·.p) b ∧ radixed (·.y) d
/-- **scatter**, on loops over places, picked digits, free indices, tied digits and the point. -/
@[specialize] def sweep (vs : List Var) (a b c : ℕ) (out : Aff) (size : ℕ) (plain : Bool) : (P T Z U V : Node F) → Option (Array F)
  | P@⟨.pick places, _, _⟩, T@⟨.tie 0, _, _⟩, Z@⟨.pow base, _, _⟩, U@⟨.look u, _, _⟩, V@⟨.look v, _, _⟩ =>
    let l := turn out P T Z U V vs; let A := l.take a; let B := (l.drop a).take b; let C := ((l.drop a).drop b).take c; let D := (((l.drop a).drop b).drop c).dropLast; let g := l.getLastD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    if fits A B C D g ∧ l = A ++ (B ++ (C ++ (D ++ [g]))) ∧ Z.y.c = 0 then let b₀ := base 0; let b₁ := base 1
      some (all ⟨places, u, v, plain, b₀, b₁, powers (power b₀ 16384), powers b₀, powers (power b₁ 16384), powers b₁, B, C, D, P.y.c, T.y.c, g.o⟩ size A P.x.c T.x.c out.c Z.x.c U.x.c V.x.c) else none
  | _, _, _, _, _ => none
def unit : Node F := ⟨.look #[1], num 0, num 0⟩
/-- **Go.spread**, by sweep. -/
@[specialize] def swept (q : Summand F) (js : List ℕ) (us vs order : List Var) (a b c : ℕ) : Option (Summand F) := (pulls js q.2).bind fun r => (without q.1 vs r.2).bind fun left =>
  if covers order r.1 ∧ order.isPerm (us ++ vs) ∧ order.Nodup then (match r.1 with
    | [P, T, Z] => sweep order a b c (radix us) (volume (tops us)) true P T Z unit unit
    | [P, T, Z, U, V] => sweep order a b c (radix us) (volume (tops us)) false P T Z U V
    | _ => none).map fun A => (left, ⟨.look A, radix us, num 0⟩ :: r.2) else none
/-- Factors that are 1, and ties turned round. -/
def padded (q : Summand F) (pick tie : Bool) (units : ℕ) (flip : Aff → Bool) : Summand F :=
  (q.1, (if pick then [⟨.pick #[], num 0, num 0⟩] else []) ++ (if tie then [tied (num 0) (num 0)] else []) ++ .replicate units unit ++
    q.2.map fun n => match n with | ⟨.tie 0, x, y⟩ => if flip x then tied y x else n | n => n)
/-- The untrusted choice: ties are solved, and digits that nothing else reads become one. -/
def tidier (bound : List Var) (ns : List Seen) : List Go :=
  let name := ns.foldl (fun a n => (n.x.vars ++ n.y.vars).foldl (max · <| ·.name + 1) a) (bound.foldl (max · <| ·.name + 1) 0)
  (if bound.any (·.top = 0) then [.tidy] else []) ++ ((ns.filter (·.k matches .tie 0)).flatMap fun n => (onTie name bound n).filter (· matches .vanish .. | .retie .. | .solve ..)) ++
    (ns.filter (·.k matches .pick)).flatMap fun n => (neighbours bound n.y).flatMap fun v => merging name ns true v.1 v.2
@[specialize] def tidied : ℕ → Summand F → Summand F
  | 0, q => q
  | fuel + 1, q => match (tidier q.1 (q.2.mapIdx (Node.seen ⟨0, 0⟩))).findSome? (Go.apply q.1 q.2) with | some q' => tidied fuel q' | none => q
@[specialize] def settle (q : Summand F) : Summand F := let q := tidied 999 q
  let seen (q : Summand F) := q.2.mapIdx (Node.seen ⟨0, 0⟩); let ns := seen q
  match ns.filter (·.k matches .pow) with
  | [Z] =>
    let looks (ns : List Seen) := ns.filter fun n => n.k matches .look _ ∧ !n.vs.isEmpty; let picks := ns.filter (·.k matches .pick)
    let read := union (picks ++ looks ns); let c := (heavy Z.x).getLast?.toList.filter (· ∉ read)
    let T := ns.find? fun n => n.k matches .tie 0 ∧ n.vs.any (· ∈ c); let n := (looks ns).length
    let units := if n = 1 then 1 else 0; let q' := padded q picks.isEmpty T.isNone units fun x => x.vars.any (· ∈ c); let ns := seen q'
    let one (p : Seen → Bool) := (ns.find? p).toList
    let P := one (·.k matches .pick); let T := one fun m => m.k matches .tie 0 ∧ if T.isNone then m.vs.isEmpty else m.vs.any (· ∈ c); let Z := one (·.k matches .pow)
    let group := P ++ T ++ Z ++ (if units = 1 then one fun m => m.k matches .look 1 ∧ m.vs.isEmpty else []) ++ sortBy (·.vs.length) (looks ns)
    let all := union group; let point := Z.flatMap (·.y.vars); let rest := union (ns.filter fun m => group.all (·.j ≠ m.j))
    let us := minus (all.filter fun v => v ∉ q'.1 ∨ v ∈ rest) point ++ point
    let picked := P.flatMap (heavy ·.y); let tied := T.flatMap (heavy ·.y); let others := minus all (picked ++ tied ++ point)
    let places := if picks.isEmpty then others else P.flatMap (·.x.vars)
    let order (l : List Var) := sortBy (fun v => big - (group.map (·.x.weight v)).foldl min' 0) l
    let places := sortBy (fun v => if 64 ≤ v.top then 0 else 1) (order places); let free := minus others places
    (swept q' (inTurn group) us (minus all us) (places ++ picked ++ free ++ tied ++ point) places.length picked.length free.length).getD q
  | _ => q
where min' (a b : ℕ) : ℕ := if a = 0 then b else if b = 0 then a else min a b
/-- View.define for large leaves, with ties solved and nothing summed. -/
@[specialize] def define [IntCast F] (s : View F) (params : List Var) (ts : List Term) : Rep F :=
  if h : params.Nodup ∧ 4096 < volume (tops params) then
    let qs := ((s.parts params ts).map (tidied 999)).filter (!·.2.any Node.nil)
    .form ⟨params, qs, .mk fun _ => .spawn (prio := .max) fun _ => lay params qs, h.1, rfl⟩
  else .tab (tops params) (s.table params ts)
@[specialize] def table [IntCast F] (s : View F) (params : List Var) (ts : List Term) : Array F := lay params ((s.parts params ts).map settle)
end

/-! ## Proofs -/

variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F] [DecidableEq F]
structure At where
  (x p t y o e z u v : ℕ)
def At.step (s : At) (d : Turn) (q : ℕ) : At := ⟨s.x + d.x * q, s.p + d.p * q, s.t + d.t * q, s.y + d.y * q, s.o + d.o * q, s.e + d.e * q, s.z + d.z * q, s.u + d.u * q, s.v + d.v * q⟩
def total (f : At → F) : List Turn → At → F
  | [], s => f s
  | d :: l, s => ∑ q ∈ range (d.n + 1), total f l (s.step d q)
section
omit [Loops F] [Loops.Ok F] [DecidableEq F]
variable {f : At → F} {g y : At → ℕ} {w : Turn → ℕ} (off : ∀ s, g s ≠ y s → f s = 0)
include off
theorem missed : ∀ {l : List Turn}, (∀ d ∈ l, ∀ s q, g (s.step d q) = g s ∧ y (s.step d q) = y s + w d * q) → ∀ s, g s < y s ∨ y s + reach w l < g s → total f l s = 0
  | [], _, s, h => off s (by simp [reach] at h; omega)
  | d :: l, k, s, h => sum_eq_zero fun q m => missed (fun d m => k d (.tail _ m)) _ (by
      have := k d (.head _) s q; have := Nat.mul_le_mul_left (w d) (Nat.le_of_lt_succ (mem_range.1 m)); simp only [reach, List.map_cons, List.sum_cons] at h ⊢; omega)
theorem hit {d l} (k : ∀ c ∈ d :: l, ∀ s q, g (s.step c q) = g s ∧ y (s.step c q) = y s + w c * q) (big : reach w l < w d) (s) (le : y s ≤ g s) : let q := (g s - y s) / w d
    total f (d :: l) s = (if q ≤ d.n then total f l (s.step d q) else 0) ∧ y s + w d * q ≤ g s := by
  intro q
  have a := Nat.div_add_mod (g s - y s) (w d); have b := Nat.mod_lt (g s - y s) (show 0 < w d by omega)
  have other (i) (ne : i ≠ q) : total f l (s.step d i) = 0 := missed off (fun c m => k c (.tail _ m)) _ (by
    rw [(k d (.head _) s i).1, (k d (.head _) s i).2]
    rcases lt_or_gt_of_ne ne with h | h <;> have := Nat.mul_le_mul_left (w d) (Nat.succ_le_of_lt h) <;> rw [Nat.mul_succ] at this <;> simp only [q] at * <;> omega)
  refine ⟨?_, by simp only [q]; omega⟩
  rw [total]; split
  · exact sum_eq_single_of_mem q (mem_range.2 (by omega)) fun i _ => other i
  · exact sum_eq_zero fun i m => other i (by have := mem_range.1 m; omega)
end
theorem reach_more {w : Turn → ℕ} {l m : List Turn} (h : ∀ d ∈ m, w d = 0) : reach w (l ++ m) = reach w l := by
  rw [reach, List.map_append, List.sum_append, List.sum_eq_zero (l := m.map _) (List.forall_mem_map.2 fun d k => by rw [h d k, zero_mul]), add_zero, reach]
variable (K : Kit F) (base : ℕ → F) (j : ℕ)
def Kit.w (u v : ℕ) : F := if K.plain then 1 else K.U.getD u 0 * K.V.getD v 0
def value (s : At) : F := (if s.o = j then 1 else 0) * ((if s.p = K.places.getD s.x 0 then 1 else 0) * ((if s.t = s.y then 1 else 0) * (base s.z ^ s.e * K.w s.u s.v)))
variable {K base j} (b₀ : ∀ e, look K.b₀ K.hi₀ K.lo₀ e = base 0 ^ e) (b₁ : ∀ e, look K.b₁ K.hi₁ K.lo₁ e = base 1 ^ e) {g : Turn} (last : g = ⟨1, 0, 0, 0, 0, K.gap, 0, 1, 0, 0⟩)
omit [Loops.Ok F] [DecidableEq F] in
theorem off_tie (s) (h : s.t ≠ s.y) : value K base j s = 0 := by simp [value, h]
omit [Loops.Ok F] [DecidableEq F] in
theorem off_pick (s) (h : K.places.getD s.x 0 ≠ s.p) : value K base j s = 0 := by rw [value, if_neg h.symm]; simp
include b₀ b₁ last
theorem second_eq {w} : ∀ l : List Turn, (∀ q ∈ l, [q.x, q.p, q.t, q.z, q.u, q.v] = [0, 0, 0, 0, 0, 0]) → radixed (·.y) l → ∀ (s : At) acc, s.p = K.places.getD s.x 0 → s.z = 0 → s.y ≤ s.t → (¬K.plain → w = K.w s.u s.v) →
    (second K w l (s.t - s.y) s.o s.e acc)[j]? = acc[j]?.map (· + total (value K base j) (l ++ [g]) s)
  | [], _, _, s, acc, p, z, le, hw => by
    subst last
    simp only [second, List.nil_append, total, sum_range_succ, sum_range_zero, At.step, value, p, z, b₀, b₁, Kit.w] at hw ⊢
    by_cases r : s.t - s.y = 0; swap; · simp [r, show s.t ≠ s.y by omega]
    by_cases k : K.plain <;> simp [k, show s.t = s.y by omega, modify_at, comp_def, add_assoc] at hw ⊢
    simp [hw]
  | d :: l, h, r, s, acc, p, z, le, hw => by
    simp only [List.forall_mem_cons, List.cons.injEq, radixed, Bool.and_eq_true, decide_eq_true_eq] at h r
    have := hit (w := (·.y)) (g := (·.t)) (y := (·.y)) (off_tie (K := K) (base := base) (j := j)) (d := d) (l := l ++ [g]) (fun c m s q => ⟨by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
      rcases m with rfl | m | rfl; exacts [by simp [At.step, h.1], by simp [At.step, h.2 c m], by simp [At.step, last]], rfl⟩) (by rw [reach_more (by simp [last])]; exact r.1) s le
    rw [second, List.cons_append, this.1, show (if d.y = 1 then s.t - s.y else (s.t - s.y) / d.y) = (s.t - s.y) / d.y by split <;> simp [*]]
    split; swap; · simp
    have k := second_eq l (by simpa using h.2) r.2 (s.step d ((s.t - s.y) / d.y)) acc (by simpa [At.step, h.1] using p) (by simp [At.step, h.1, z]) (by simpa [At.step, h.1] using this.2) (by simpa [At.step, h.1] using hw)
    simpa [At.step, h.1, Nat.sub_add_eq] using k
variable (tied : (∀ q ∈ K.tied, [q.x, q.p, q.t, q.z, q.u, q.v] = [0, 0, 0, 0, 0, 0]) ∧ radixed (·.y) K.tied)
include tied
theorem freely_eq : ∀ l : List Turn, (∀ q ∈ l, [q.x, q.p, q.y, q.z] = [0, 0, 0, 0]) → ∀ (s : At) acc, s.p = K.places.getD s.x 0 → s.z = 0 → s.y = K.y →
    (freely K l s.t s.o s.e s.u s.v acc)[j]? = acc[j]?.map (· + total (value K base j) (l ++ (K.tied ++ [g])) s)
  | [], _, s, acc, p, z, y => by
    have keep (c) (m : c ∈ K.tied ++ [g]) : [c.x, c.p, c.t, c.u, c.v] = [0, 0, 0, 0, 0] := by
      rcases List.mem_append.1 m with m | m; exacts [by simpa using (by simpa using tied.1 c m : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _).imp_right (.imp_right (.imp_right And.right)), by simp [List.mem_singleton.1 m, last]]
    rw [freely, ← y, List.nil_append]
    split; swap
    · rw [missed (w := (·.y)) (g := (·.t)) (y := (·.y)) off_tie (fun c m s q => ⟨by have := keep c m; simp_all [At.step], rfl⟩) s (.inl (by omega))]; simp
    split; · exact second_eq b₀ b₁ last _ tied.1 tied.2 s acc p z ‹_› (absurd ‹_›)
    dsimp only; split; swap; · exact second_eq b₀ b₁ last _ tied.1 tied.2 s acc p z ‹_› fun k => (if_neg k).symm
    rename_i n a
    have none : ∀ l : List Turn, (∀ c ∈ l, c.v = 0) → ∀ s' : At, s'.v = s.v → total (value K base j) l s' = 0 := by
      intro l; induction l with
      | nil => exact fun _ s' e => by simp only [total, value, Kit.w, if_neg n, e, a, mul_zero]
      | cons c l ih => exact fun k s' e => sum_eq_zero fun q _ => ih (fun c m => k c (.tail _ m)) _ (by simp [At.step, k c (.head _), e])
    rw [none _ (fun c m => by have := keep c m; simp_all) s rfl]; simp
  | d :: l, h, s, acc, p, z, y => by
    simp only [List.forall_mem_cons, List.cons.injEq] at h
    rw [freely, List.cons_append, total]
    refine (turns_eq j (fun q => total (value K base j) (l ++ (K.tied ++ [g])) (s.step d q)) (fun q acc => ?_) _ 0 acc).trans (by simp)
    exact freely_eq l (by simpa using h.2) (s.step d q) acc (by simpa [At.step, h.1] using p) (by simp [At.step, h.1, z]) (by simp [At.step, h.1, y])
variable (free : ∀ q ∈ K.free, [q.x, q.p, q.y, q.z] = [0, 0, 0, 0])
include free
omit [CommRing F] [Loops.Ok F] [DecidableEq F] b₀ b₁ in
theorem still (c) (m : c ∈ K.free ++ (K.tied ++ [g])) : c.x = 0 ∧ c.p = 0 := by
  simp only [List.mem_append, List.mem_singleton] at m
  rcases m with m | m | rfl; exacts [by have := free c m; simp_all, by have := tied.1 c m; simp_all, by rw [last]; simp]
theorem first_eq : ∀ l : List Turn, (∀ q ∈ l, [q.x, q.y, q.z] = [0, 0, 0]) → radixed (·.p) l → ∀ (s : At) acc, s.p ≤ K.places.getD s.x 0 → s.z = 0 → s.y = K.y →
    (first K l (K.places.getD s.x 0 - s.p) s.t s.o s.e s.u s.v acc)[j]? = acc[j]?.map (· + total (value K base j) (l ++ (K.free ++ (K.tied ++ [g]))) s)
  | [], _, _, s, acc, p, z, y => by
    rw [first, List.nil_append]; split; · exact freely_eq b₀ b₁ last tied _ free s acc (by omega) z y
    rw [missed (w := (·.p)) (g := fun s => K.places.getD s.x 0) (y := (·.p)) off_pick (fun c m s q => ⟨by simp [At.step, still last tied free c m], rfl⟩) s
      (.inr (by rw [← List.nil_append (_ ++ _), reach_more fun c m => (still last tied free c m).2]; show s.p + 0 < K.places.getD s.x 0; omega))]; simp
  | d :: l, h, r, s, acc, p, z, y => by
    simp only [List.forall_mem_cons, List.cons.injEq, radixed, Bool.and_eq_true, decide_eq_true_eq] at h r
    have := hit (w := (·.p)) (g := fun s => K.places.getD s.x 0) (y := (·.p)) (off_pick (K := K) (base := base) (j := j)) (d := d) (l := l ++ (K.free ++ (K.tied ++ [g]))) (fun c m s q => ⟨by
      rcases List.mem_cons.1 m with rfl | m; · simp [At.step, h.1]
      rcases List.mem_append.1 m with m | m; exacts [by simp [At.step, h.2 c m], by simp [At.step, still last tied free c m]], rfl⟩) (by rw [reach_more fun c m => (still last tied free c m).2]; exact r.1) s p
    dsimp only at this
    rw [first, List.cons_append, this.1, show (if d.p = 1 then K.places.getD s.x 0 - s.p else (K.places.getD s.x 0 - s.p) / d.p) = (K.places.getD s.x 0 - s.p) / d.p by split <;> simp [*]]
    split; swap; · simp
    have k := first_eq l (by simpa using h.2) r.2 (s.step d ((K.places.getD s.x 0 - s.p) / d.p)) acc (by simpa [At.step, h.1] using this.2) (by simp [At.step, h.1, z]) (by simp [At.step, h.1, y])
    simpa [At.step, h.1, Nat.sub_add_eq] using k
variable (picked : (∀ q ∈ K.picked, [q.x, q.y, q.z] = [0, 0, 0]) ∧ radixed (·.p) K.picked)
include picked
theorem outer_eq : ∀ l : List Turn, (∀ q ∈ l, [q.p, q.y, q.z] = [0, 0, 0]) → ∀ (s : At) acc, s.p = K.p → s.z = 0 → s.y = K.y →
    (outer K l s.x s.t s.o s.e s.u s.v acc)[j]? = acc[j]?.map (· + total (value K base j) (l ++ (K.picked ++ (K.free ++ (K.tied ++ [g])))) s)
  | [], _, s, acc, p, z, y => by
    rw [outer, List.nil_append, ← p]; split; · exact first_eq b₀ b₁ last tied free _ picked.1 picked.2 s acc ‹_› z y
    rw [missed (w := (·.p)) (g := fun s => K.places.getD s.x 0) (y := (·.p)) off_pick (fun c m s q => ⟨by
      rcases List.mem_append.1 m with m | m; exacts [by have := picked.1 c m; simp_all [At.step], by simp [At.step, still last tied free c m]], rfl⟩) s (.inl (by omega))]; simp
  | d :: l, h, s, acc, p, z, y => by
    simp only [List.forall_mem_cons, List.cons.injEq] at h
    rw [outer, List.cons_append, total]
    refine (turns_eq j (fun q => total (value K base j) (l ++ (K.picked ++ (K.free ++ (K.tied ++ [g])))) (s.step d q)) (fun q acc => ?_) _ 0 acc).trans (by simp)
    exact outer_eq l (by simpa using h.2) (s.step d q) acc (by simp [At.step, h.1, p]) (by simp [At.step, h.1, z]) (by simp [At.step, h.1, y])
theorem all_eq (size) : ∀ l : List Turn, (∀ q ∈ l, [q.p, q.y, q.z] = [0, 0, 0]) → ∀ s : At, s.p = K.p → s.z = 0 → s.y = K.y →
    (all K size l s.x s.t s.o s.e s.u s.v)[j]? = (Array.replicate size 0)[j]?.map (· + total (value K base j) (l ++ (K.picked ++ (K.free ++ (K.tied ++ [g])))) s)
  | [], h, s, p, z, y => outer_eq b₀ b₁ last tied free picked [] h s _ p z y
  | d :: l, h, s, p, z, y => by
    let sums (k) : Array F := .ofFn (n := size) fun j => ∑ q ∈ range k, total (value K base j) (l ++ (K.picked ++ (K.free ++ (K.tied ++ [g])))) (s.step d q)
    have h' := h; simp only [List.forall_mem_cons, List.cons.injEq] at h'
    have := pieces_fold d.n (fun q top => outer K ({ d with n := top } :: l) (s.x + d.x * q) (s.t + d.t * q) (s.o + d.o * q) (s.e + d.e * q) (s.u + d.u * q) (s.v + d.v * q) (.replicate size 0))
      (fun a t => a.zipWith (· + ·) t) sums fun lo top => Array.ext_getElem? fun i => by
        have k := outer_eq (j := i) b₀ b₁ last tied free picked ({ d with n := top } :: l) (by simpa using h) (s.step d lo) (.replicate size 0) (by simp [At.step, h'.1, p]) (by simp [At.step, h'.1, z]) (by simp [At.step, h'.1, y])
        rw [Array.getElem?_zipWith]; erw [k]
        by_cases lt : i < size <;> simp [sums, lt, total, sum_range_add, At.step, mul_add, add_assoc]
    rw [show sums 0 = .replicate size 0 from Array.ext_getElem? fun i => by by_cases lt : i < size <;> simp [sums, lt]] at this
    rw [all, this]
    by_cases lt : j < size <;> simp [sums, lt, total]
omit b₀ b₁ last tied free picked
theorem look_eq (b : F) (e) : look b (powers (power b 16384)) (powers b) e = b ^ e := by
  have get (b : F) {i} (lt : i < 16384) : Loops.get (powers b) i.toUInt64 = b ^ i := by
    rw [powers, Loops.Ok.get _ _ _ (by omega) (by rw [to64 (by omega)]; exact lt), to64 (by omega), geo_get _ lt]
  unfold look; split; swap; · exact power_eq ..
  rw [get _ (by omega), get _ (by omega), power_eq, ← pow_mul, ← pow_add, Nat.div_add_mod]
omit [Loops.Ok F] [DecidableEq F] in
theorem total_turn (f : At → F) (out : Aff) (P T Z U V : Node F) : ∀ vs e, let at' vs e : At := ⟨off vs e P.x, off vs e P.y, off vs e T.x, off vs e T.y, off vs e out, off vs e Z.x, off vs e Z.y, off vs e U.x, off vs e V.x⟩
    total f (turn out P T Z U V vs) (at' vs e) = sumOver vs (fun e => f (at' [] e)) e
  | [], _ => rfl
  | v :: vs, e => by
    intro at'
    rw [turn, total, sumOver_cons]
    refine sum_congr rfl fun q _ => .trans (congrArg _ ?_) (total_turn f out P T Z U V vs (update e v q))
    simp only [At.step, at', off_cons]
theorem sweep_eq {vs a b c out size plain} {P T Z U V : Node F} {A} (h : sweep vs a b c out size plain P T Z U V = some A) :
    A = scatter vs out (P :: T :: Z :: if plain then [] else [U, V]) (.replicate size 0) := by
  unfold sweep at h; split at h; swap; · cases h
  rename_i places px py tx ty base zx zy u ux uy v vx vy
  dsimp only at h; split at h; swap; · cases h
  rename_i k; obtain ⟨k, cut, z⟩ := k; cases h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := of_decide_eq_true k
  refine Array.ext_getElem? fun j => ?_
  have zero (a : Aff) : off vs (fun _ => 0) a = a.c := by simp [off, Aff.val]
  have t f := total_turn (F := F) f out
    ⟨.pick places, px, py⟩ ⟨.tie 0, tx, ty⟩ ⟨.pow base, zx, zy⟩ ⟨.look u, ux, uy⟩ ⟨.look v, vx, vy⟩ vs fun _ => 0
  simp only [zero] at t
  rw [scatter_get]
  refine (all_eq (base := base) (look_eq _) (look_eq _) k5 ⟨k4, k7⟩ k3 ⟨k2, k6⟩ size _ k1 ⟨px.c, py.c, tx.c, ty.c, out.c, zx.c, zy.c, ux.c, vx.c⟩ rfl z rfl).trans ?_
  dsimp only; rw [← cut, t]
  refine congrArg (fun x => Option.map (· + sumOver vs x _) _) (funext fun e => ?_)
  have here (a : Aff) : off [] e a = a.val e := by simp [off]
  cases plain <;> simp [value, Kit.w, here, prodN, Node.val, Kind.at, power_eq]
variable {e : Env} (he : Ok e)
include he
theorem swept_val {q r : Summand F} {js us vs order a b c} (h : swept q js us vs order a b c = some r) : r.val e = q.val e := by
  refine Go.sound he (g := .spread js us vs order) ?_
  simp only [swept, Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h ⊢
  obtain ⟨x, a, left, b, c, A, d, rfl⟩ := h
  refine ⟨x, a, left, b, c, ?_⟩
  split at d <;> rename_i m
  · rw [sweep_eq d, m]; rfl
  · rw [sweep_eq d, m]; rfl
  · cases d
omit he [DecidableEq F] in
theorem padded_val (q : Summand F) (p t n f) : (padded q p t n f).val e = q.val e := by
  refine congrArg (sumOver q.1 · e) (funext fun e => ?_)
  have one : prodN (List.replicate n (unit : Node F)) e = 1 := by simp [prodN, unit, Node.val, Kind.at, num, Aff.val]
  simp only [padded, prodN_append, one, mul_one]
  refine (congrArg₂ (· * ·) (show _ = (1 : F) by cases p <;> cases t <;> simp [prodN, Node.val, Kind.at, tied, num, Aff.val]) ?_).trans (one_mul _)
  rw [prodN, List.map_map]
  refine congrArg _ (List.map_congr_left fun m _ => ?_)
  dsimp only [comp]; split; swap; · rfl
  split; swap; · rfl
  simp [Node.val, tied, Kind.at, eq_comm]
theorem tidied_val : ∀ fuel (q : Summand F), (tidied fuel q).val e = q.val e
  | 0, _ => rfl
  | fuel + 1, q => by
    unfold tidied; split; swap; · rfl
    rename_i h; obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
    exact (tidied_val fuel _).trans (Go.sound he h)
theorem settle_val (q : Summand F) : (settle q).val e = q.val e := by
  rw [← tidied_val he 999 q]
  unfold settle; dsimp only; split; swap; · rfl
  generalize hs : (swept _ _ _ _ _ _ _ _ : Option (Summand F)) = o
  cases o; exacts [rfl, (swept_val he hs).trans (padded_val ..)]
theorem table_env {params} (h0 : ∀ v ∉ params, e v = 0) (s : View F) (ts) : (table s params ts)[flat (tops params) (params.map e)]? = some (sumT s.σ e ts s.ρ) := by
  have := (has_lay he h0 ((s.parts params ts).map settle)).2
  simp only [List.map_map, comp_def, settle_val he, s.parts_val he] at this; exact this
omit he in
theorem define_val (s : View F) {params} (hn : params.Nodup) (ts) : (define s params ts).val = bodyVal s.σ s.ρ params [] ts := funext fun l => by
  unfold define bodyVal clip
  split <;> refine if_ctx_congr inB_iff (fun hl => ?_) (fun _ => rfl) <;> obtain ⟨k1, k2, k3⟩ := envAt_ok hn hl <;> rw [Array.getD_eq_getD_getElem?]
  · have nil (qs : List (Summand F)) : ((qs.filter (!·.2.any Node.nil)).map (·.val (envAt params l))).sum = (qs.map (·.val (envAt params l))).sum := by
      induction qs with
      | nil => rfl
      | cons q qs ih => rw [List.filter_cons]; split; exacts [by simp [ih], by rw [ih, List.map_cons, List.sum_cons, nil_val (by simp_all), zero_add]]
    have t (qs : List (Summand F)) := (has_lay k1 k2 qs).2
    rw [k3] at t
    refine (congrArg (·.getD 0) (t _)).trans ?_
    simp only [Option.getD_some, nil, List.map_map, comp_def, tidied_val k1, s.parts_val k1]; rfl
  · exact congrArg (·.getD 0) (k3 ▸ s.table_env k1 k2 ts)
end KL.Run.Sweep
