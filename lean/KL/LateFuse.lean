-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LateFuse.lean: the verifier's steps with routines in the place of residues. -/
import KL.LateMake
import KL.Ops
import KL.Steps
namespace KL.Fuse
open KL.Word KL.Run HashCore.F128 Function

/-! ## The guide, untrusted: for each residue that others read, its inputs and the residues behind it -/
abbrev Known := Std.HashMap ℕ (ℕ × List Var × List Term)
structure Survey where
  shapes : Std.HashMap ℕ (List ℕ)
  lines : Known := {}
  order : List ℕ := []
  read : Std.HashSet ℕ
def views (ts : List Term) : List ℕ := (ids ts ++ (names ts).map (·.2)).filter (· % 8 ∉ [5, 6])
def shapeOf (shapes : @& Std.HashMap ℕ (List ℕ)) (v : ℕ) : Option (List ℕ) := if v < 2 ^ 50 then shapes[v / 8]? else shapes[v % 2 ^ 50 / 8]?.map (·.dropLast)
def survey (fixed : ℕ → Bool) : Ops → Survey → Survey
  | .reject, s => s
  | .check cs, s => { s with read := s.read.insertMany (cs.flatMap (ids ·.terms)) }
  | .draw _ _ made o, s => survey fixed o { s with shapes := s.shapes.insertMany (made.map fun q => (q.1, q.2.2.shape)) }
  | .send i shape o, s => survey fixed o { s with shapes := s.shapes.insert i shape }
  | .commit _ _ _ o, s => survey fixed o s
  | .query i _ _ t _ r o, s => survey fixed o { s with shapes := s.shapes.insert i [t, r] }
  | .define i ps ts o, s => survey fixed o { s with shapes := s.shapes.insert i (tops ps), read := s.read.insertMany (ids ts) }
  | .routine i R o, s => survey fixed o { s with shapes := s.shapes.insert i R.shape, read := s.read.insertMany R.ids }
  | .ghost i g o, ⟨shapes, lines, order, read⟩ => let shapes := shapes.insert i g.shape; match g with
    | .residue q ps ts => let ts := briefs fixed ts; let other := (views ts).filter fun v => v % 8 ≠ 0 ∨ lines[v / 8]?.all (·.1 ≠ q)
      if other.all fun v => fixed (v / 8) ∨ (v % 8 < 2 ∨ 2 ^ 50 ≤ v) ∧ (shapeOf shapes v).any (volume · ≤ 2 ^ 16) then survey fixed o ⟨shapes, lines.insert i (q, ps, ts), i :: order, read.insertMany (other.map (· % 2 ^ 50 / 8))⟩
      else survey fixed o ⟨shapes, lines, order, read.insertMany g.ids⟩
    | _ => survey fixed o ⟨shapes, lines, order, read.insertMany g.ids⟩
abbrev Plan := List (ℕ × List ℕ) × List ℕ
variable (fixed : ℕ → Bool) (s : Survey)
partial def behind (s : @& Survey) (cut : @& Std.HashSet ℕ) (q : ℕ) (ts : List Term) (x : Std.HashSet ℕ × Plan) : Std.HashSet ℕ × Plan :=
  (views ts).foldl (init := x) fun (seen, ins, ds) v => if seen.contains v then (seen, ins, ds) else match s.lines[v / 8]?.filter (v % 8 = 0 ∧ ·.1 = q ∧ !cut.contains (v / 8)) with
    | some d => let (seen, ins, ds) := behind s cut q d.2.2 (seen.insert v, ins, ds); (seen, ins, v / 8 :: ds)
    | none => (seen.insert v, if fixed (v / 8) then ins else (v, (shapeOf s.shapes v).getD []) :: ins, ds)
def plans (cut : Std.HashSet ℕ) : Std.HashMap ℕ Plan := (s.order.foldl (init := (s.read.union cut, {})) fun (read, m) i => let (q, ps, ts) := s.lines.getD i (0, [], [])
    if !read.contains i then (read, m) else if 2 ^ 16 < volume (tops ps) then (read.insertMany ((views ts).map (· % 2 ^ 50 / 8)), m)
    else let x := (behind fixed s cut q ts ({}, [], [])).2; (read, m.insert i (x.1.reverse, x.2.reverse))).2
/-- The lines with leaves named by their places. -/
def bare (x : Plan) : List (List Var × List Term) := let m := Std.HashMap.ofList (x.1.map Prod.fst ++ x.2.map (8 * ·) : List ℕ).zipIdx; let r (v : ℕ) := m.getD v (2 ^ 30 + v)
  x.2.map fun j => (s.lines.getD j (0, [], [])).2.map id <| .map fun t =>
    ⟨t.coef, t.bound, t.fs.map (.map (fun | .pow k e => .pow (0, r k.2) e | .bit k e => .bit (0, r k.2) e | .vec k => .vec (0, r k.2) | h => h.reid r) id)⟩
/-- Where like routines differ, short residues get routines of their own, so that the rest is shared. -/
def cuts (like : List Plan) : List ℕ := let first := bare s (like.headD ([], []))
  let other := (like.tail.map fun x => Task.spawn fun _ => (bare s x).zipWith (· != ·) first).foldl (·.zipWith (· || ·) ·.get) (first.map fun _ => false)
  if first.length < 20 * other.count true then [] else like.flatMap fun x => ((x.2.zip other).foldl (init := ([], [])) fun (short, long) (j, odd) => let d := (s.lines.getD j (0, [], [])).2
    if odd ∨ long ≠ [] ∧ (ids d.2).any (· ∈ long) then if volume (tops d.1) ≤ 4096 then (j :: short, long) else (short, 8 * j :: long) else (short, long)).1
def guide (shapes : List (ℕ × List ℕ)) (keep : List ℕ) (ops : Ops) : Std.HashMap ℕ Plan := let s := survey fixed ops { shapes := .ofList shapes, read := .ofList keep }
  plans fixed s (.ofList (((plans fixed s {}).values.groupByKey fun x => (x.1.map (·.2), x.2.length)).values.flatMap (cuts s)))

/-! ## Like residues share one routine -/
def far (f : ℕ → ℕ) (i : ℕ) : ℕ := 8 * f (i / 8) + i % 8
def moved (f : ℕ → ℕ) (ts : List Term) : List Term := ts.map fun t => ⟨t.coef, t.bound, t.fs.map fun x => (match x.1 with
  | .leaf i => .leaf (far f i) | .power i => .power (far f i) | .vec k => .vec (0, far f k.2) | .pow k e => .pow (0, far f k.2) e | .bit k e => .bit (0, far f k.2) e | h => h, x.2)⟩
/-- What compile takes. -/
structure Form where
  (q : ℕ) (ins : List (ℕ × List ℕ)) (ds : List Line) (ps : List Var) (ts : List Term)
deriving DecidableEq
def Form.under (x : Form) (f : ℕ → ℕ) : Form := ⟨f x.q, x.ins.map (.map (fun i => i / 2 ^ 50 * 2 ^ 50 + far f (i % 2 ^ 50)) id), x.ds.map fun d => (f d.1, d.2.1, moved f d.2.2), x.ps, moved f x.ts⟩
def Form.leaves (x : Form) : List ℕ := x.ins.map (·.1 % 2 ^ 50 / 8) ++ (Ghost.residue x.q x.ps x.ts).ids ++ x.ds.flatMap fun d => d.1 :: (Ghost.residue x.q d.2.1 d.2.2).ids
def Form.key (x : Form) : UInt64 := hash (x.ins, (x.ts :: x.ds.map (·.2.2)).map fun ts => (ids ts, ts.map (·.coef)))

variable (data : ℕ → Option (Rep W)) (plan : ℕ → Option (List (ℕ × List ℕ) × List ℕ))
def behindOf {α β : Type} (t : Option (Task α)) (f : Unit → β) : Task β := match t with | some t => t.map fun _ => f () | none => Task.spawn f
theorem behindOf_get {α β : Type} (t : Option (Task α)) (f : Unit → β) : (behindOf t f).get = f () := by cases t <;> rfl
abbrev Made := {x : Form × Task (Option Routine) // x.2.get = compile data x.1.q x.1.ins x.1.ds x.1.ps x.1.ts}
/-- The form with its own leaves numbered in turn, if the numbers lead back. -/
def plain (x : Form) : Form := let own := ((x.leaves.filter (data · |>.isNone)).foldl (fun (a, m) i => if m.contains i then (a, m) else (a.push i, m.insert i (2 ^ 30 + a.size))) ((#[] : Array ℕ), ({} : Std.HashMap ℕ ℕ)))
  let f (i : ℕ) := own.2.getD i i
  if x.leaves.all fun i => f i < 2 ^ 47 ∧ (if (data (f i)).isSome then f i else own.1.getD (f i - 2 ^ 30) 0) = i then x.under f else x
def shared (made : Std.HashMap UInt64 (List (Made data))) (wait : Option (Task (Option Routine))) (x : Form) : Made data × Bool := let y := plain data x
  match (made.getD y.key []).find? (·.1.1 = y) with
  | some z => (z, false)
  | none => (⟨(y, behindOf wait fun _ => compile data y.q y.ins y.ds y.ps y.ts), behindOf_get ..⟩, true)
theorem shared_eq (made wait x) : (shared data made wait x).1.1.1 = plain data x := by
  unfold shared; dsimp only; split; exacts [of_decide_eq_true (List.find?_some (p := fun z : Made data => decide (z.1.1 = _)) ‹_›), rfl]
/-- No leaf that a known residue rests on is written again. Routines with many inputs are made three at a time, to save memory. -/
def fuse (large : List (Task (Option Routine))) (made' : Std.HashMap UInt64 (List (Made data))) (known : Known) (used : Std.HashSet ℕ) (ops : Ops) : Ops := let new (i : ℕ) : Bool := !used.contains i && (data i).isNone; match ops with
  | .draw now counts made o => if made.all (new ·.1) then .draw now counts made (fuse large made' known used o) else ops
  | .send i shape o => if new i then .send i shape (fuse large made' known used o) else ops
  | .commit i n rows o => .commit i n rows (fuse large made' known used o)
  | .query i f M t n r o => if new i then .query i f M t n r (fuse large made' known used o) else ops
  | .define i ps ts o => if new i then .define i ps ts (fuse large made' known used o) else ops
  | .ghost i (.residue q ps ts) o => let is := (Ghost.residue q ps ts).ids
    if new i ∧ i ∉ is ∧ ps.Nodup ∧ ∀ t ∈ ts, t.free ⊆ ps then
      let wide : Bool := (plan i).any fun x => 2 ^ 17 < (x.1.map (volume ·.2)).sum
      let job := (plan i).map fun x => let ds := x.2.filterMap fun j => known[j]?.bind fun d => if d.1 = q then some (j, d.2) else none; (x.1, shared data made' (if wide then large[2]? else none) ⟨q, x.1, ds, ps, ts⟩)
      let new := job.filter (·.2.2)
      let rest := fuse (if wide then (new.map (·.2.1.1.2)).toList ++ large.take (if new.isSome then 2 else 3) else large) (new.elim made' fun x => made'.alter x.2.1.1.1.key fun l => some (x.2.1 :: l.getD []))
        (known.insert i (q, ps, ts)) (used.insertMany (i :: is)) o
      match job.bind fun x => x.2.1.1.2.get.map ({ · with q, ins := x.1 }) with | some R => .routine i R rest | none => .ghost i (.residue q ps ts) rest
    else ops
  | .ghost i g o => if new i then .ghost i g (fuse large made' known used o) else ops
  | _ => ops
theorem fuse_sane {large made known used ops} (h : ops.sane) : (fuse data plan large made known used ops).sane := by
  fun_induction fuse data plan large made known used ops <;> simp_all +zetaDelta [Ops.sane]
variable {data} [Big p128]
structure Holds (data : ℕ → Option (Rep W)) (known : Known) (used : Std.HashSet ℕ) (σ : Leaves (ZMod p128)) : Prop where
  fixed : ∀ i, ∀ r ∈ data i, σ i = fun l => toZ (r.val l)
  lines : ∀ i, ∀ d ∈ known[i]?, (d.2.1.Nodup ∧ (∀ t ∈ d.2.2, t.free ⊆ d.2.1) ∧ σ i = (Ghost.residue d.1 d.2.1 d.2.2).val σ) ∧ ∀ j ∈ i :: (Ghost.residue d.1 d.2.1 d.2.2).ids, j ∈ used
theorem Holds.same {known used σ σ'} (h : Holds data known used σ) (e : ∀ i, i ∈ used ∨ (data i).isSome → σ' i = σ i) : Holds data known used σ' :=
  ⟨fun i r m => (e i (.inr (m ▸ rfl))).trans (h.fixed i r m), fun i d m => have ⟨a, b⟩ := h.lines i d m
    ⟨⟨a.1, a.2.1, (e i (.inl (b i (.head _)))).trans (a.2.2.trans (Ghost.congr _ fun j k => (e j (.inl (b j (.tail _ k)))).symm))⟩, b⟩⟩
theorem Holds.set {known used σ i} (h : Holds data known used σ) (new : !used.contains i && (data i).isNone) (x) : Holds data known used (update σ i x) :=
  h.same fun j m => update_of_ne (by rintro rfl; rcases m with m | m <;> simp_all) ..
omit [Big p128] in
theorem far_ints {F : Type} [CommRing F] (σ : Leaves (ZMod p128)) (half : F) (f i) : ints σ half (far f i) = ints (σ ∘ f) half i := by
  have a : far f i % 8 = i % 8 := by unfold far; omega
  have b : far f i / 8 = f (i / 8) := by unfold far; omega
  funext l; simp only [ints, a, b]; rfl
theorem moved_val (σ : Leaves (ZMod p128)) (f q ps ts) : (Ghost.residue (f q) ps (moved f ts)).val σ = (Ghost.residue q ps ts).val (σ ∘ f) := by
  have this (n e) : sumT (residues σ n) e (moved f ts) (coinsAt (residues σ n)) = sumT (residues (σ ∘ f) n) e ts (coinsAt (residues (σ ∘ f) n)) := by
    simp only [sumT, moved, List.map_map]; refine congrArg _ (List.map_congr_left fun t _ => congrArg (_ * sumOver _ · e) (funext fun e => ?_))
    simp only [prodF, List.map_map]; refine congrArg _ (List.map_congr_left fun ⟨x, _⟩ _ => ?_)
    cases x <;> simp only [comp_def, Head.val, coinsAt, residues, far_ints]
  simp only [Ghost.val, Ghost.shape, bodyVal, cube, this]; rfl
omit [Big p128] in
theorem compile_keeps {q ins ds ps ts R} (e : compile data q ins ds ps ts = some R) : R.q = q ∧ R.ins = ins := by
  simp only [compile, dbgTrace, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨_, -, -, rfl⟩ := e; exact ⟨rfl, rfl⟩
omit [Big p128] in
theorem reads_far {σ τ : Leaves (ZMod p128)} {f : ℕ → ℕ} {i} (lt : f (i % 2 ^ 50 / 8) < 2 ^ 47) (v : τ (f (i % 2 ^ 50 / 8)) = σ (i % 2 ^ 50 / 8)) (n l) :
    Routine.reads (residues τ n) (i / 2 ^ 50 * 2 ^ 50 + far f (i % 2 ^ 50)) l = Routine.reads (residues σ n) i l := by
  have y : residues τ n (far f (i % 2 ^ 50)) = residues σ n (i % 2 ^ 50) := (far_ints ..).trans (by funext l; simp only [residues, ints, comp_def, v])
  have w : far f (i % 2 ^ 50) < 2 ^ 50 := by unfold far; omega
  generalize far f (i % 2 ^ 50) = a at y w
  obtain ⟨b, c, d⟩ : (i / 2 ^ 50 * 2 ^ 50 + a) % 2 ^ 50 = a ∧ (i / 2 ^ 50 * 2 ^ 50 + a) / 2 ^ 50 = i / 2 ^ 50 ∧ (i / 2 ^ 50 * 2 ^ 50 + a) / 2 ^ 60 = i / 2 ^ 60 := by omega
  unfold Routine.reads; rw [b, c, d, y]
  by_cases g : i < 2 ^ 50
  · rw [if_pos g, if_pos (by omega), Nat.div_eq_of_lt g, zero_mul, zero_add, y, Nat.mod_eq_of_lt g]
  · rw [if_neg g, if_neg (by omega)]
variable {x : Form} {R : Routine} {σ : Leaves (ZMod p128)} (hd : ∀ i, ∀ r ∈ data i, σ i = fun l => toZ (r.val l))
include hd
attribute [local irreducible] compile in
theorem under_ok {f b : ℕ → ℕ} (fix : ∀ i, (data i).isSome → b i = i) (h : ∀ i ∈ x.leaves, f i < 2 ^ 47 ∧ b (f i) = i) (e : let y := x.under f; compile data y.q y.ins y.ds y.ps y.ts = some R)
    (k : ∀ d ∈ x.ds, d.2.1.Nodup ∧ (∀ t ∈ d.2.2, t.free ⊆ d.2.1) ∧ σ d.1 = (Ghost.residue x.q d.2.1 d.2.2).val σ) : Routine.val { R with q := x.q, ins := x.ins } σ = (Ghost.residue x.q x.ps x.ts).val σ := by
  replace h i (m : i ∈ x.leaves) : f i < 2 ^ 47 ∧ (σ ∘ b) (f i) = σ i := (h i m).imp_right (congrArg σ)
  have same {ps ts} (m : (Ghost.residue x.q ps ts).ids ⊆ x.leaves) : (Ghost.residue (f x.q) ps (moved f ts)).val (σ ∘ b) = (Ghost.residue x.q ps ts).val σ := (moved_val ..).trans (Ghost.congr _ fun i u => (h i (m u)).2)
  have top : (Ghost.residue x.q x.ps x.ts).ids ⊆ x.leaves := fun _ u => List.mem_append_left _ (List.mem_append_right _ u)
  rw [← same top]
  refine .trans ?_ (compile_ok (σ := σ ∘ b) (fun i r m => (congrArg σ (fix i (Option.isSome_of_mem m))).trans (hd i r m)) e fun d m => ?_); swap
  · obtain ⟨d, m', rfl⟩ := List.mem_map.1 m; have u i (v) : i ∈ x.leaves := List.mem_append_right _ (List.mem_flatMap.2 ⟨d, m', v⟩)
    refine ⟨(k d m').1, fun t v => ?_, (h _ (u _ (.head _))).2.trans ((k d m').2.2.trans (same fun i v => u i (.tail _ v)).symm)⟩
    obtain ⟨t, v', rfl⟩ := List.mem_map.1 v; simpa only [Term.free, Term.vars, varsOf, List.flatMap_map] using (k d m').2.1 t v'
  obtain ⟨c, c'⟩ := compile_keeps e
  have s (n) : Routine.start (Routine.reads (residues σ n)) x.ins = Routine.start (Routine.reads (residues (σ ∘ b) n)) R.ins := by
    rw [c', Form.under, Routine.start, Routine.start, List.flatMap_map]
    refine congrArg₂ _ (by simp only [Routine.reads, residues, ints, Nat.reducePow, Nat.reduceLT, if_true]) (List.flatMap_congr fun z m => ?_)
    obtain ⟨lt, v⟩ := h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m)))
    exact List.map_congr_left fun l _ => (reads_far lt v n l).symm
  simp only [Routine.val, Routine.cells, Routine.out]; rw [c, show (σ ∘ b) (x.under f).q = σ x.q from (h _ (top (.head _))).2, s]
theorem plain_ok (e : let y := plain data x; compile data y.q y.ins y.ds y.ps y.ts = some R)
    (k : ∀ d ∈ x.ds, d.2.1.Nodup ∧ (∀ t ∈ d.2.2, t.free ⊆ d.2.1) ∧ σ d.1 = (Ghost.residue x.q d.2.1 d.2.2).val σ) : Routine.val { R with q := x.q, ins := x.ins } σ = (Ghost.residue x.q x.ps x.ts).val σ := by
  unfold plain at e; extract_lets own f y at e; simp only [y] at e; clear y; clear_value f own
  split at e; swap; · rw [← compile_ok hd e k, ← (compile_keeps e).1, ← (compile_keeps e).2]
  exact under_ok hd (b := fun i => if (data i).isSome then i else own.1.getD (i - 2 ^ 30) 0) (fun _ m => if_pos m) (fun i m => of_decide_eq_true (List.all_eq_true.1 ‹_› i m)) e k
omit hd
/-- **The steps with routines are the same verifier.** -/
theorem fuse_eq {G : Ground p128} {α : Type} {out : _ → _ → α} {large made known used ops σ ρ} (h : Holds data known used σ) : (fuse data plan large made known used ops).verifier G out σ ρ = ops.verifier G out σ ρ := by
  have more {known used σ i q ps ts} (h : Holds data known used σ) (c : (!used.contains i && (data i).isNone) ∧ i ∉ (Ghost.residue q ps ts).ids ∧ ps.Nodup ∧ ∀ t ∈ ts, t.free ⊆ ps) :
      Holds data (known.insert i (q, ps, ts)) (used.insertMany (i :: (Ghost.residue q ps ts).ids)) (update σ i ((Ghost.residue q ps ts).val σ)) :=
    ⟨(h.set c.1 _).fixed, Tape.inserted (fun j d m => ((h.set c.1 _).lines j d m).imp_right fun a k u => Std.HashSet.mem_insertMany_list.2 (.inl (a k u)))
      ⟨⟨c.2.2.1, c.2.2.2, (update_self ..).trans (Ghost.congr _ fun j k => (update_of_ne (ne_of_mem_of_not_mem k c.2.1) ..).symm)⟩, fun k u => Std.HashSet.mem_insertMany_list.2 (.inr (by simpa using u))⟩⟩
  fun_induction fuse data plan large made known used ops generalizing σ ρ <;> try rfl
  case case1 c ih => exact congrArg _ (funext fun _ => ih (h.same fun i m => make_old fun k => by
    obtain ⟨q, u, rfl⟩ := List.mem_map.1 k; have := List.all_eq_true.1 c q u; rcases m with m | m <;> simp_all +zetaDelta))
  case case3 c ih | case6 c ih => exact congrArg _ (funext fun _ => ih (h.set c _))
  case case5 ih => exact congrArg _ (ih h)
  case case8 c ih | case13 c ih => exact ih (h.set c _)
  case case11 c _ _ _ _ _ ih => exact ih (more h c)
  case case10 c _ _ _ _ R e ih =>
    obtain ⟨_, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨R, e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Ops.verifier]; rw [Subtype.property (p := fun x : Form × Task (Option Routine) => x.2.get = _), shared_eq] at e'
    rw [plain_ok h.fixed e' fun d m => ?_]; · exact ih (more h c)
    simp only [List.mem_filterMap, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
    obtain ⟨j, -, u, k, rfl, rfl⟩ := m; exact (h.lines j u k).1
end KL.Fuse
