-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuSample.lean: given tensors pass one-time rules, by values: constants as in KL/SpecFlat, and tables place by place. -/
import KL.MenuNarrow
import KL.BridgeOnto
import KL.BridgeLabels
import KL.SpecGates
namespace KL.Menu
open Finset Spec Ends Bridge
abbrev Given := List (Nm × (List ℕ → ℤ))
/-- A tensor, looked up once. -/
structure Found where
  at' : List ℕ → ℤ
  /-- The places of the index that it reads. -/
  keep : List Bool := []
def zeroed {α} (z : α) : List Bool → List α → List α | b :: k, x :: l => (if b then x else z) :: zeroed z k l | _, l => l
theorem zeroed_map {α β} (f : α → β) (z) : ∀ k l, (zeroed z k l).map f = zeroed (f z) k (l.map f)
  | b :: k, x :: l => by cases b <;> simp [zeroed, zeroed_map f z k l]
  | [], _ | _ :: _, [] => by simp [zeroed]
theorem zeroed_twice {α} (z : α) : ∀ k l, zeroed z k (zeroed z k l) = zeroed z k l
  | b :: k, x :: l => by cases b <;> simp [zeroed, zeroed_twice z k l]
  | [], _ | _ :: _, [] => by simp [zeroed]
/-- A product without its factors on weights. -/
def bared : Ex → Ex | .mul g b => if g.names.all (·.kind ≠ .cell) then bared b else .mul g b | a => a
theorem bared_zero {W e} : ∀ a : Ex, (bared a).val W e = 0 → a.val W e = 0
  | .mul g b, h => by rw [bared] at h; split at h; exacts [mul_eq_zero_of_right _ (bared_zero b h), h]
  | .num _, h | .leaf .., h | .tie .., h | .add .., h | .sum .., h => h
def leafwise (f : Nm → List Ix → Ex) : Ex → Ex
  | .leaf n ixs => f n ixs | .add a b => .add (leafwise f a) (leafwise f b) | .mul a b => .mul (leafwise f a) (leafwise f b) | .sum v a => .sum v (leafwise f a) | a => a
theorem leafwise_val {W f} (h : ∀ n ixs e, (f n ixs).val W e = W n (vals e ixs)) : ∀ (a : Ex) e, (leafwise f a).val W e = a.val W e
  | .leaf .., _ => h .. | .num _, _ | .tie .., _ => rfl
  | .add a b, _ | .mul a b, _ => by simp only [leafwise, Ex.val, leafwise_val h a, leafwise_val h b]
  | .sum _ a, _ => by simp only [leafwise, Ex.val, leafwise_val h a]
structure Run where
  at' : Env → ℤ
  spare : Bool := false
def quick (F : Nm → Found) : Ex → Run
  | .num c => ⟨fun _ => c, false⟩ | .leaf n ixs => let f := F n; ⟨fun e => f.at' (vals e ixs), false⟩ | a@(.tie ..) => ⟨a.val 0, false⟩
  | .add a b => let x := quick F a; let y := quick F b; ⟨fun e => x.at' e + y.at' e, false⟩
  | .mul a b => let x := quick F a; let y := quick F b; ⟨fun e => let u := x.at' e; if u = 0 then 0 else u * y.at' e, false⟩
  | .sum v a => let x := quick F a; ⟨fun e => ∑ i ∈ range (v.top + 1), x.at' (Function.update e v i), false⟩
theorem quick_eq (F) : ∀ (a : Ex) e, (quick F a).at' e = a.val (F · |>.at') e
  | .num _, _ | .leaf .., _ | .tie .., _ => rfl
  | .add a b, e => by simp only [quick, Ex.val, quick_eq F a, quick_eq F b]
  | .mul a b, e => by simp only [quick, Ex.val, quick_eq F a, quick_eq F b]; split <;> simp [*]
  | .sum _ a, e => by simp only [quick, Ex.val, quick_eq F a]
def bounded (x : ℤ) : ℤ := if |x| ≤ 2 ^ 126 then x else 0
def tabled (l : Given) : Table (Nm × Found) := .ofList (l.reverse.map fun q => (tag q.1, q.1, ⟨q.2, []⟩))
def Table.find (t : Table (Nm × Found)) (n : Nm) : Option Found := (t[tag n]?.filter (·.1 = n)).map (·.2)
section
variable (K : Nm → Option (List ℕ × Level)) (A : Nm → Level) (hard : Nm → Bool)
def fixed (a : Ex) : Option ℤ := if a.names.any hard then none else a.flat K A ⟨0, 99⟩ 0
def times (a b : Ex) : Ex := if a = .num 0 ∨ b = .num 0 then .num 0 else .mul a b
/-- Constant parts become numbers. -/
def trimmed : Ex → Ex
  | .add a b => match fixed K A hard (.add a b) with | some c => .num c | none => .add (trimmed a) (trimmed b)
  | .mul a b => match fixed K A hard (.mul a b) with | some c => .num c | none => times (trimmed a) (trimmed b)
  | .sum v a => match fixed K A hard (.sum v a) with | some c => .num c | none => let x := trimmed a; if x = .num 0 then x else .sum v x
  | a => (fixed K A hard a).elim a .num
@[noinline] def atPlaces (x : Run) (vs : List Var) (lo hi : ℤ) : Bool := volume (tops vs) ≤ 2 ^ 24 && every (fun e => let y := x.at' e; lo ≤ y ∧ y ≤ hi) vs 0
@[noinline] def atAll (F : Nm → Found) (b : Ex) (lo hi : ℤ) : Bool := atPlaces (quick F b) b.free.dedup lo hi
def through (F : Nm → Found) (a : Ex) (lo hi : ℤ) : Bool := (¬a.names.any hard ∧ a.always K A lo hi) ∨ atAll F (trimmed K A hard a) lo hi
variable {K A hard} {W U : World} (h : ∀ m q, K m = some q → ∀ l, List.Forall₂ (· ≤ ·) l q.1 → W m l = q.2.at l) (u : ∀ n, ¬hard n → U n = inLimbs A W n)
include h u
theorem fixed_eq {a c e} (k : fixed K A hard a = some c) (he : Ok e) : c = a.val U e := by
  unfold fixed at k; split at k; · cases k
  rename_i n; exact (a.flat_eq h (v := ⟨0, 99⟩) (by rwa [show e ⟨0, 99⟩ = 0 from Nat.le_zero.1 (he _)]) he).symm.trans (a.val_congr e fun m x => (u m fun y => n (List.any_eq_true.2 ⟨m, x, y⟩)).symm)
theorem trimmed_eq (a : Ex) : ∀ {e}, Ok e → (trimmed K A hard a).val U e = a.val U e := by
  have t (a b : Ex) e : (times a b).val U e = a.val U e * b.val U e := by unfold times; split_ifs with c; exacts [by obtain rfl | rfl := c <;> simp [Ex.val], rfl]
  induction a with intro e he <;> unfold trimmed <;> (try split) <;> (try exact fixed_eq h u ‹_› he)
  | add _ _ a b => simp only [Ex.val, a he, b he]
  | mul _ _ a b => simp only [t, Ex.val, a he, b he]
  | sum v b a =>
    have k : (Ex.sum v (trimmed K A hard b)).val U e = (Ex.sum v b).val U e := sum_congr rfl fun _ m => a (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
    dsimp only; split; exacts [by rw [← k, ‹trimmed _ _ _ _ = _›]; simp [Ex.val], k]
  | _ => cases k : fixed K A hard _; exacts [rfl, fixed_eq h u k he]
theorem through_le {F a lo hi e} (f : U = (F · |>.at')) (c : through K A hard F a lo hi) (he : Ok e) : lo ≤ a.val U e ∧ a.val U e ≤ hi := by
  obtain ⟨n, c⟩ | c := of_decide_eq_true c
  · rw [show a.val U e = a.val (inLimbs A W) e from a.val_congr e fun m x => u m fun y => n (List.any_eq_true.2 ⟨m, x, y⟩)]; exact Ex.always_le h c he
  obtain ⟨x, p, q⟩ := every_at he (List.nodup_dedup _) (Bool.and_eq_true_iff.1 c).2
  rw [← trimmed_eq h u a he, (trimmed K A hard a).val_free (e' := x) fun v m => by rw [q, if_pos (List.mem_dedup.2 m)], f, ← quick_eq]; exact of_decide_eq_true p
end
def Laid.at (q : Laid) (l : List ℕ) : ℤ := if List.Forall₂ (· ≤ ·) l (tops q.axes) then q.level.at [l.headD 0] else 0
variable (all : Array Laid) (given : Given) (D : Data) (fill : World → Given) (R : Rules)
def levels := all.map fun q => (q.name, tops q.axes, q.level)
def places : Table ℕ := .ofList (all.toList.zipIdx.map fun q => (tag q.1.name, q.2))
/-- Weights and data. -/
def ground (t : Table (Nm × Found)) (l : Array (Nm × List ℕ × Level)) (at' : Table ℕ) (n : Nm) : Found :=
  if n.kind = .data then let q := D.find? (·.1 = n); ⟨fun x => (q.map fun q => if In x q.2.1 then bounded (q.2.2 x) else 0).getD 0, []⟩ else if n.kind ≠ .weight then ⟨0, []⟩ else match t.find n, levelOf l at' n with
    | some f, some q => ⟨fun x => if List.Forall₂ (· ≤ ·) x q.1 then bounded (f.at' x) else 0, []⟩ | _, some q => ⟨fun x => if List.Forall₂ (· ≤ ·) x q.1 then bounded (q.2.at [x.headD 0]) else 0, []⟩ | _, _ => ⟨0, []⟩
def sampled : Tensors := fun i k => (ground D (tabled given) (levels all) (places all) ⟨.weight, i, k⟩).at'
def world (G : Nm → Found) (A : Nm → Level) (cells : Table (Nm × Found)) (n : Nm) : Found := if n.kind = .cell then match cells.find n with
  | some f => ⟨(bounded <| f.at' <| zeroed 0 f.keep ·), []⟩ | none => let x := A n; ⟨fun l => x.at l / 128 ^ l.headD 0 % 128, []⟩ else G n
def shrunk (cells : Table (Nm × Found)) : Ex → Ex := leafwise fun n ixs => .leaf n (if n.kind = .cell then (cells.find n).elim ixs (zeroed (.num 0) ·.keep ixs) else ixs)
theorem shrunk_val {G A cells} : ∀ (a : Ex) e, (shrunk cells a).val (world G A cells · |>.at') e = a.val (world G A cells · |>.at') e := leafwise_val fun n ixs e => by
  simp only [Ex.val, world]; split; swap; · rfl
  cases cells.find n; · rfl
  simp only [Option.elim, vals, zeroed_map, Ix.val_num, zeroed_twice]
/-- Untrusted: a rule's last cell takes what the rule lacks, in limbs or whole. -/
@[noinline] def solved (G : Nm → Found) (K : Nm → Option (List ℕ × Level)) (A : Nm → Level) (first : Table (Nm × Found)) (l : List Ex) : Table (Nm × Found) := l.foldl (fun t a =>
  match (leaves .cell a []).getLast? with
  | some (n, ixs) => if (t.find n).isSome then t else
    let limbed := match ixs with | .num _ :: _ => true | _ => false
    let gs := (if limbed then ixs.tail else ixs).map fun | .on vs => vs | _ => []
    let b := trimmed K A (fun m => m = n ∨ (t.find m).isSome) (shrunk t (bared a)); let rest := (leafwise (fun m x => if m = n then 0 else .leaf m x) b).free
    let keep := gs.map (·.any (· ∈ rest)); let gs := zeroed [] keep gs; let vs := gs.flatten; let at' (c : ℤ) := quick (world G A (t.insert (tag n) (n, ⟨fun _ => c, []⟩))) b
    if 2 ^ 24 < volume (tops vs) then t else
    let x := at' 0; let y := at' 1; let values : Array ℤ := (Array.range (volume (tops vs))).map fun j =>
      let e := (vs.foldr (fun v (r : Env × ℕ) => (Function.update r.1 v (r.2 % (v.top + 1)), r.2 / (v.top + 1))) (0, j)).1; let u := x.at' e; if limbed then u else u * (u - y.at' e)
    let sizes := gs.map (volume <| tops ·); let place (l : List ℕ) := values.getD ((l.zip sizes).foldl (fun s q => s * q.2 + q.1) 0) 0
    t.insert (tag n) (n, if limbed then ⟨fun l => place l.tail / 128 ^ l.headD 0 % 128, true :: keep⟩ else ⟨place, keep⟩)
  | none => t) first
/-- Untrusted: the same, layer beside layer. -/
@[noinline] def solvedApart (G : Nm → Found) (K : Nm → Option (List ℕ × Level)) (A : Nm → Level) (first : Table (Nm × Found)) (l : List Ex) : Table (Nm × Found) :=
  let l := l.map fun a => (a.names.foldl (max · ·.layer) 0, a); let own i := (l.filter (·.1 = i)).map (·.2); let t := solved G K A first (own 0)
  (KL.Even.parAll (fun i => solved G K A t (own (i + 1))) (List.range (l.foldl (max · ·.1) 0))).foldl (fun t u => u.fold (·.insertIfNew · ·) t) t
@[noinline] def passesAt (G : Nm → Found) (K : Nm → Option (List ℕ × Level)) (A : Nm → Level) (cells : Table (Nm × Found)) (R : Rules) : Bool := let hard n := n.kind = .cell ∧ (cells.find n).isSome; let F := world G A cells
  (KL.Even.par (fun a => (¬a.names.any hard ∧ a.always K A 0 0) ∨ through K A hard F (shrunk cells (bared a)) 0 0 ∨ through K A hard F (shrunk cells a) 0 0 : _ → Bool) R.zero).all id ∧ R.bits = [] ∧ (KL.Even.par (fun q => (q.1.kind = .cell ∧ ¬hard q.1) ∧ q.2.2.1 ≤ 0 ∧ 127 ≤ q.2.2.2 ∨ through K A hard F (shrunk cells (.leaf q.1 q.2.1)) q.2.2.1 q.2.2.2 : _ → Bool) R.within).all id
/-- **The check.** -/
def passes : Bool := let t := tabled given; let l := levels all; let at' := places all; let G := ground D t l at'
  let L n := (levelOf l at' n).filter fun _ => (t.find n).isNone; let K n := (L n).filter fun x => x.2.2 = [] ∨ x.1.length = 1
  let R := R.eased L (·.key ∈ ["wide/words/last", "wide/words/rule"]); let A := advice (lacks R (l.map fun q => if (t.find q.1).isSome then (⟨.own, 0, ""⟩, q.2) else q) at')
  let cells := solvedApart G K A (tabled (fill (G · |>.at'))) (R.zero.filter (¬·.always K A 0 0))
  ((∀ q ∈ all, q.ok) ∧ (D.map (·.1)).Nodup ∧ ∀ q ∈ D, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) ∧ passesAt G K A cells R
/-- Untrusted: which rules fail. -/
def misses : List String := let t := tabled given; let l := levels all; let at' := places all; let G := ground D t l at'
  let L n := (levelOf l at' n).filter fun _ => (t.find n).isNone; let K n := (L n).filter fun x => x.2.2 = [] ∨ x.1.length = 1
  let R := R.eased L (·.key ∈ ["wide/words/last", "wide/words/rule"]); let A := advice (lacks R (l.map fun q => if (t.find q.1).isSome then (⟨.own, 0, ""⟩, q.2) else q) at')
  let cells := solvedApart G K A (tabled (fill (G · |>.at'))) (R.zero.filter (¬·.always K A 0 0)); let say (n : Nm) := s!"{n.layer}:{n.key}"
  ((R.zero.filter (¬passesAt G K A cells {zero := [·]})).map (s!"{·.names.eraseDups.map say}") ++ (R.within.filter (¬passesAt G K A cells {within := [·]})).map fun q => s!"{say q.1} in {q.2.2}").take 12
variable {all given D fill R}
theorem bounded_small (x) : 2 * |bounded x| < prime := by unfold bounded; rw [prime_val]; split_ifs; exacts [by omega, by simp]
theorem level_small {q : Laid} (k : q.ok) (l) : |q.level.at l| ≤ 2 ^ 126 := by
  have := (of_decide_eq_true k).2.2.1; unfold Laid.level Level.at; split; · simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (List.range _)[l.getLastD 0]? <;> simp; split_ifs; exacts [by omega, by simp]
theorem level_of {at' n x} (f : levelOf (levels all) at' n = some x) : ∃ q ∈ all, q.name = n ∧ x = (tops q.axes, q.level) := by
  obtain ⟨_, g, rfl⟩ := Option.map_eq_some_iff.1 f; obtain ⟨g, u⟩ := Option.filter_eq_some_iff.1 g
  obtain ⟨q, m, rfl⟩ := Array.mem_map.1 (Array.mem_of_getElem? g); exact ⟨q, m, of_decide_eq_true u, rfl⟩
theorem ground_at (ok : ∀ q ∈ all, q.ok) {t at' n x l} (f : levelOf (levels all) at' n = some x) (no : t.find n = none) (hl : List.Forall₂ (· ≤ ·) l x.1) : (ground D t (levels all) at' n).at' l = x.2.at [l.headD 0] := by
  obtain ⟨q, m, rfl, rfl⟩ := level_of f; have k := (of_decide_eq_true (ok q m)).1
  simp only [ground, k, reduceCtorEq, if_false, ne_eq, not_true, no, f, if_pos hl, bounded, if_pos (level_small (ok q m) _)]
theorem ground_in {t l at' n x} (k : n.kind = .weight) (z : (ground D t l at' n).at' x ≠ 0) : ∃ q ∈ levelOf l at' n, List.Forall₂ (· ≤ ·) x q.1 := by
  simp only [ground, k, reduceCtorEq, if_false, ne_eq, not_true] at z; split at z; iterate 2 exact ⟨_, ‹_›, by_contra fun c => z (if_neg c)⟩
  exact absurd rfl z
/-- One of these uses reads the entry, with its gates open. -/
def reads (uses : List (Nm × List Ix × Gates)) (w : Tensors) (l : List ℕ) : Bool := uses.any fun q =>
  let given := (q.2.1.zip l).flatMap fun | (.on vs, j) => digitsOf vs j | _ => []
  let e : Env := fun v => min ((given.lookup v).getD 0) v.top; vals e q.2.1 = l ∧ ∀ g ∈ q.2.2, w g.1.layer g.1.key (vals e g.2) ≠ 0
theorem reads_ok {uses w n l} (c : reads uses w l) (h : ∀ q ∈ uses, q ∈ R.zero.flatMap (·.behind []) ∧ q.1 = n) : R.Reads w n l :=
  let ⟨q, m, c⟩ := List.any_eq_true.1 c; have c := of_decide_eq_true c; ⟨q, (h q m).1, (h q m).2, _, fun _ => min_le_right .., c⟩
theorem ground_small {t l at' n x} : 2 * |(ground D t l at' n).at' x| < prime := by
  have z : 2 * |(0 : ℤ)| < prime := by simp [prime_val]
  unfold ground; split_ifs; · cases D.find? _; exacts [z, by dsimp only [Option.map, Option.getD]; split_ifs; exacts [bounded_small _, z]]
  · exact z
  split; rotate_right; · exact z
  all_goals dsimp only; split; exacts [bounded_small _, z]
theorem passes_ok (c : passes all given D fill R) : R.Passes D (sampled all given D) := by
  obtain ⟨⟨ok, one, kinds⟩, c⟩ := of_decide_eq_true c
  generalize advice _ = A at c; generalize solvedApart _ _ _ _ _ = cells at c; set G := ground D (tabled given) (levels all) (places all)
  have L {n x} (f : (levelOf (levels all) (places all) n).filter (fun _ => ((tabled given).find n).isNone) = some x) (l) (hl : List.Forall₂ (· ≤ ·) l x.1) : (G n).at' l = x.2.at [l.headD 0] :=
    have f := Option.filter_eq_some_iff.1 f; ground_at ok f.1 (Option.isNone_iff_eq_none.1 f.2) hl
  simp only [passesAt, KL.Even.par_eq, decide_eq_true_eq, List.all_map, List.all_eq_true, Function.comp, id] at c
  have th {a lo hi e} := through_le (K := fun n => ((levelOf (levels all) (places all) n).filter fun _ => ((tabled given).find n).isNone).filter fun x => x.2.2 = [] ∨ x.1.length = 1) (W := (G · |>.at')) (U := (world G A cells · |>.at')) (A := A) (hard := fun n => n.kind = .cell ∧ (cells.find n).isSome) (a := a) (lo := lo) (hi := hi) (e := e) (fun n x f l hl => by
      obtain ⟨f, z⟩ := Option.filter_eq_some_iff.1 f
      rw [L f l hl]; obtain z | z := of_decide_eq_true z; · simp [Level.at, z]
      obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 (hl.length_eq.trans z); rfl)
    (fun n k => funext fun l => by unfold world inLimbs; split_ifs with y; exacts [by cases e : cells.find n; exacts [rfl, by simp [y, e] at k], rfl]) rfl
  refine ⟨(world G A cells · |>.at'), ⟨fun n l => ?_, fun q m l hl => ?_⟩, rfl, Rules.of_eased (K := fun n => (levelOf (levels all) (places all) n).filter fun _ => ((tabled given).find n).isNone) (hard := (·.key ∈ ["wide/words/last", "wide/words/rule"]))
    (fun ⟨_, _, _⟩ x f k l hl => by cases k; exact L f l hl) fun e he => ⟨fun a m => ?_, by rw [c.2.1]; nofun, fun q m => ?_⟩⟩
  · unfold world; split_ifs; swap; · exact ground_small
    split; exacts [bounded_small _, by dsimp only; rw [prime_val, abs_of_nonneg] <;> omega]
  · obtain ⟨q', f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => x.1 = q.1).2 ⟨q, m, by simp⟩)
    obtain rfl : q' = q := List.inj_on_of_nodup_map one (List.mem_of_find?_eq_some f) m (by simpa using List.find?_some f)
    have i : In l q'.2.1 := hl
    have := of_decide_eq_true (allIn_at (kinds _ m).2 i); simp [world, G, ground, (kinds _ m).1, f, i, bounded]; omega
  · have z {b : Ex} (y) : b.val (world G A cells · |>.at') e = 0 := have := th (a := b) y he; (this.1.antisymm this.2).symm
    obtain y | y | y := c.1 a m
    exacts [z (decide_eq_true (.inl y)) ▸ dvd_zero _, bared_zero a ((shrunk_val ..).symm.trans (z y)) ▸ dvd_zero _, ((shrunk_val ..).symm.trans (z y)) ▸ dvd_zero _]
  obtain ⟨⟨k, n⟩, a, b⟩ | y := c.2.2 q m; swap; · have := th y he; rwa [shrunk_val] at this
  unfold world; rw [if_pos k]; cases e : cells.find q.1; exacts [by dsimp only; omega, by simp [k, e] at n]
/-- Untrusted: the line with the single numbers that are pinned. -/
@[noinline, nospecialize] def levelWords [Depth] (K : Views.Kit) (lines : List Narrow.Line) (W : World) : List String := lines.filterMap fun
  | .lever "pin" p g s => (Levers.spotAt K p).bind fun S => if S.level s ∧ (Narrow.product g).val W 0 = 1 then
    some s!"{S.layer}#{s.getLastD 0}#{if S.axes = [] then "layer/" ++ p.key.replace "start/" "" else S.keys.headD ""}" else none
  | _ => none
def fuller [Depth] (D : Llama.Dial) (line : String) (all : Array Laid) : String := let l := levels all; let at' := places all
  " ".intercalate (line :: levelWords (Views.kit D) ((narrowing D).getD []) (ground [] {} l at' · |>.at'))
/-- Untrusted: the levers' tables, and those of the line, as words LAYER#A,B,..#KEY that repeat over all places (wide/words/last repeats by 16). -/
def tables [Depth] (D : Llama.Dial) (line : String) (all : Array Laid) : Given := let l := levels all; let at' := places all
  let own : Given := (line.splitOn " ").filterMap fun w => match w.splitOn "#" with
    | [i, x, k] => if (x.splitOn ",").eraseDups.length = 1 then none else let n : Nm := ⟨.weight, i.toNat?.getD 0, k⟩; let a := ((x.splitOn ",").map (·.toInt?.getD 0)).toArray; let shape := (levelOf l at' n).elim [] (·.1)
      some (n, fun l : List ℕ => a.getD ((l.zip shape).foldl (fun s q => s * (q.2 + 1) + q.1) 0 % if k = "wide/words/last" then 16 else a.size) 0)
    | _ => none
  own ++ (own.filter (·.1.key = "wide/words/last")).map (fun q => (⟨.weight, 0, "wide/live/last"⟩, fun l : List ℕ => if l.headD 0 / 32 % 16 = 15 then q.2 [l.headD 0 / 512] else 0)) ++ (if "0#1#model/ints/heats" ∈ line.splitOn " " then [((⟨.weight, 0, "words/warm"⟩ : Nm), fun l : List ℕ => Reach.Int.warmth.getD (l.headD 0) 0)] else []) ++ (more D).sample (ground [] {} l at' · |>.at')
end KL.Menu
