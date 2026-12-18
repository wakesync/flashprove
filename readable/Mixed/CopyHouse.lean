-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copies of houses, for every judge. -/
import Mixed.CopyMath
import Mixed.NewHouse
import Mixed.Twins.Query
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL List
variable [Setting] [Unclassed] {X : House.V} {q : Queries.V} {x : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {k : Copy.V} {l : Lodging.V}
omit [Setting] in
theorem modify_pushed {α} (a : Array α) (b : α) (f : α → α) : (a.push b).modify a.size f = a.push (f b) :=
  Array.ext' (by rw [Array.toList_modify, Array.toList_push, Array.toList_push, ← Array.length_toList]; induction a.toList <;> simp [*])
/-- New picks are those of tenants of these houses. -/
def Picked (q : Queries.V) (houses : List House.V) (new : List (ℕ × LeafV)) : Prop :=
  ∀ p ∈ new, ∃ X ∈ houses, ∃ y ∈ X.tenants, p.1 = y.id ∧ ∃ t ∈ q.toFolded.tables, t.toTable = X.toTable ∧ PicksIn q X y t p.2
/-- New numbers. -/
def Fresh (low high : ℕ) (ks : List Copy.V) : Prop := (ks.map (·.whole.id)).Pairwise (· < ·) ∧ ∀ k ∈ ks, low ≤ k.whole.id ∧ k.whole.id < high
theorem Fresh.append {a b e ks ks'} (h : Fresh a b ks) (g : Fresh b e ks') (u : a ≤ b) (v : b ≤ e) : Fresh a e (ks ++ ks') :=
  ⟨by rw [map_append]; exact pairwise_append.2 ⟨h.1, g.1, forall_mem_map.2 fun k m => forall_mem_map.2 fun z n => (h.2 k m).2.trans_le (g.2 z n).1⟩,
    forall_mem_append.2 ⟨fun k m => (h.2 k m).imp_right (·.trans_le v), fun k m => (g.2 k m).imp_left u.trans⟩⟩
variable [Judge]
theorem wp_houseCopy (ok : q.Ok) (drawn : ∀ b < q.n, q.digit b = digitAt true (byteOf q.drawn.raw) b % 64) (B : X.Built)
    (free : X.toTable.hashed = false ∧ X.outer = 1) {d new} (one : k.queried = [d]) (mem : d.table ∈ q.toFolded.tables) (its : d.table.toTable = X.toTable)
    (stage : d.stage = x.queries.size) : wp (House.copy.V X k) (x.with (q.more new), i, o, s) fun y p => ∃ more n,
      p = (x.with (q.more (more ++ new)), i, o, { s with count := n }) ∧ s.count ≤ n ∧ Picked q [X] more ∧ (∀ y ∈ X.tenants, y.id ∈ more.map (·.1)) ∧
      Fresh s.count n y.1.copies ∧ y.1.id = k.whole.id ∧ y.2.queried = [d] ∧
      ∀ all, (∀ y ∈ X.tenants, ∃ M ∈ all.lookup y.id, PicksIn q X y d.table M) → X.Copied y.1 (q.more all) y.2 := by
  unfold House.copy.V queriesOf.V
  simp only [one, head!_cons, stage]
  wp_step
  simp only [show (x.queries.push (q.more new))[x.queries.size]! = q.more new by simp]
  generalize X.toTable.J1 / _ = m
  refine wp_mono (wp_mapM (fun done ks p => ∃ more n, p = (x.with (q.more (more ++ new)), i, o, { s with count := n }) ∧ s.count ≤ n ∧ Picked q [X] more ∧
    (∀ y ∈ done, y.id ∈ more.map (·.1)) ∧ Fresh s.count n ks ∧ Forall₂ (fun y k => (k.whole.Plain ∧ m * Table.chunks.V k.whole = Table.chunks.V y.toTable) ∧
      ∀ all z, z.toTable = k.whole ∧ z.toTenancy = y.toTenancy ∧ m * z.page = y.page → (∃ M ∈ lookup y.id all, PicksIn q X y d.table M) →
      y.Copied X (q.more all) d m k z) done ks) ⟨[], _, rfl, le_rfl, forall_mem_nil _, forall_mem_nil _, ⟨.nil, forall_mem_nil _⟩, .nil⟩ ?_) ?_
  · rintro done y rest ks _ e ⟨more, n, rfl, le, picked, keys, fresh, each⟩
    have m' : y ∈ X.tenants := by simp [e]
    wp_step; refine wp_require fun h => ?_
    obtain ⟨groups, ⟨J, chunks⟩, loose, zeros⟩ := of_decide_eq_true h
    wp_step; refine wp_made fun M shape val _ fits => ?_
    have P := picks_of_lot ok drawn B m' mem its (groups.imp_right And.left) shape val fits
    wp_step
    refine wp_bind (wp_require fun h => wp_bind (wp_fresh fun id new' => wp_pure ?_))
    obtain ⟨-, A, -, pos, align, -⟩ := of_decide_eq_true h
    have m0 : 0 < m := Nat.pos_of_mul_pos_right (chunks ▸ Nat.mul_pos (B.pos m').1 (B.pos m').2.2.1 : 0 < m * J)
    have J0 : 0 < J := Nat.pos_of_mul_pos_left (chunks ▸ Nat.mul_pos (B.pos m').1 (B.pos m').2.2.1 : 0 < m * J)
    have plain : Table.V.Plain ⟨id, "copy of " ++ y.toTable.name, J, m * ceilDiv y.toTable.A q.g, 1, y.toTable.slots, y.toTable.width, y.toTable.rules, 0,
      y.toTable.align, true, false, none, [], false⟩ := ⟨rfl, (absurd rfl ·), align, Nat.zero_le _, nofun⟩
    have z : (if X.ownWords then none else some y.toTable).elim 0 (y.toTable.width - ·.width) = 0 := by split <;> simp
    simp only [chunks, Nat.mul_div_cancel_left _ m0, map_singleton, sum_singleton, mul_right_comm m J, Nat.mul_div_cancel _ J0, z, Nat.div_one]
    refine ⟨(y.id, M) :: more, id + 1, by rw [modify_pushed]; rfl, by dsimp only at new'; omega,
      forall_mem_cons.2 ⟨⟨X, .head _, y, m', rfl, _, mem, its, P⟩, picked⟩, forall_mem_append.2 ⟨fun v u => .tail _ (keys v u), by simp⟩,
      fresh.append ⟨by simp, by simpa using new'⟩ le (by dsimp only at new'; omega), rel_append each (.cons ⟨⟨plain, (congrArg _ (mul_one J)).trans chunks.symm⟩,
        fun all z a ⟨M, look, P⟩ => ⟨a, groups.imp_right (.imp_right (by simp)), by simp only [its, chunks, stage, mul_right_comm m J], rfl, rfl,
          ⟨rfl, plain, rfl, rfl, rfl, chunks.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨by simpa using loose, zeros⟩,
          forall_mem_singleton.2 ⟨M, by rw [lookup_append, show lookup _ all = _ from look]; rfl, by simpa only [Picks, its] using! P⟩⟩⟩ .nil)⟩
  rintro ks _ ⟨more, n, rfl, le, picked, keys, fresh, each⟩
  have long := each.length_eq
  generalize e : zipWith _ X.tenants ks = ys
  have rel : Forall₂ (fun (y : Tenant.V) (p : Copy.V × Tenant.V) => p.2.toTable = p.1.whole ∧ p.2.toTenancy = y.toTenancy) X.tenants (ks.zip ys) :=
    forall₂_of_length_eq_of_get (by simp [← e, long]) fun j a b => by simp [← e]
  have tables : ys.map (·.toTable) = ks.map (·.whole) := ext_getElem (by simp [← e, long]) (by simp [← e])
  wp_use wp_newHouse (xs := ys) (fun n => B.some (by simpa [← e, n, ← length_eq_zero_iff, long] using n))
    (by have := congrArg (map (·.id)) tables; rw [map_map, map_map] at this; exact this.symm ▸ fresh.1.imp ne_of_lt)
    (forall_mem_map.1 (tables ▸ forall_mem_map.2 fun k m => by
      obtain ⟨j, lt, rfl⟩ := getElem_of_mem m; exact (each.get (long ▸ lt) lt).1.1))
  rintro C _ ⟨built, is, new', rfl⟩
  refine wp_pure ⟨more, _, rfl, by dsimp only at new' ⊢; omega, picked, keys, ⟨fresh.1, fun k m => (fresh.2 k m).imp_right (by dsimp only at new' ⊢; omega)⟩,
    rfl, rfl, fun all found => ⟨⟨B, { built with shape := by rw [is]; exact congrArg (fun t : Table.V => { t with id := k.whole.id }) (is ▸ built.shape :) }⟩,
      free, by rw [is]; exact ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, d, rfl, its, ?_, by rw [is]; simp [paged, ← e, long]⟩⟩
  rw [is]
  refine forall₂_of_length_eq_of_get (by simp [paged, ← e, long]) fun j a b => ?_
  have lt := long ▸ a
  simp only [get_eq_getElem, getElem_zip, paged, getElem_mapIdx]
  refine (each.get a lt).2 all _ ⟨by simp [← e], by simp [← e], ?_⟩ (found _ (getElem_mem a))
  rw [get_eq_getElem, B.pages j _ (getElem?_eq_getElem a), show (ys[j]'(by simp [← e, a, lt])).toTenancy = X.tenants[j].toTenancy by simp [← e]]
  refine pages_copied (forall₂_take j (forall₂_of_length_eq_of_get (by simp [← e, long]) fun n u v => ?_)) _
  simpa [← e] using (each.get u (long ▸ u)).1.2
/-- What the loop makes of the copy k. -/
def Swapped (l : Lodging.V) (q : Queries.V) (k : Copy.V) (r : List House.V × Copy.V) : Prop :=
  r = ([], k) ∧ (∀ t ∈ k.source, ∀ X ∈ l.houses, X.id ≠ t.id) ∨
    ∃ X ∈ l.houses, ∃ C, r.1 = [C] ∧ C.id = k.whole.id ∧ X.Copied C q r.2 ∧ r.2.queried = k.queried
structure Recopied (l : Lodging.V) (q : Queries.V) (all : List Copy.V) (low high : ℕ) (out : List (List House.V × Copy.V)) : Prop where
  (each : Forall₂ (Swapped l q) all out) (fresh : Fresh low high (out.unzip.1.flatten.flatMap (·.copies)))
theorem wp_copyHouses {y : Stage.V} {f : Folded.V} {s₀ g all count S b} {d : Descent.V} (fine : x.Fine s₀) (lodges : Lodges l y count) (tables : f.tables = y.tables)
    (A : AfterQueries x s₀ f g false q all s) : wp (all.mapM fun copy => houseOf.V copy.queried.head!.table >>= fun h => h.elim (pure ([], copy)) fun X =>
      copy.source.elim (pure ([], copy)) fun _ => StateT.lift (StateT.lift (StateT.lift (StateT.lift (House.copy.V X copy)))) >>= fun z => pure ([z.1], z.2))
      (l, d, S, b, x.with q, i, o, s) fun out p => ∃ new n, p = (l, d, S, b, x.with (q.more new), i, o, { s with count := n }) ∧ s.count ≤ n ∧
        AfterQueries x s₀ f g false (q.more new) out.unzip.2 { s with count := n } ∧ Recopied l (q.more new) all s.count n out := by
  obtain ⟨n₀, u, v, rfl, le₀, ⟨⟨rfl, rfl, none, drawn⟩, fine', -⟩, new₀, perm⟩ := A
  have ok : q.Ok := fine'.1.1 q (by simp)
  have once {t t'} (m : t ∈ q.toFolded.tables) (m' : t' ∈ q.toFolded.tables) (e : t.toTable.id = t'.toTable.id) : t = t' :=
    inj_on_of_nodup_map (f := fun t : Placed.V => t.toTable.id) (pairwise_map.2 ((pairwise_map.1 ok.lies.ok.apart).imp And.left)) m m' e
  refine wp_mono (wp_mapM (fun done out p => ∃ new n, p = (l, d, S, b, x.with (q.more new), i, o, { s₀.at u v with count := n }) ∧ n₀ ≤ n ∧ Picked q l.houses new ∧
    Fresh n₀ n (out.unzip.1.flatten.flatMap (·.copies)) ∧ Forall₂ (fun k r => ∃ keys ⊆ new.map (·.1), ∀ all, keys ⊆ all.map (·.1) → Picked q l.houses all →
      Swapped l (q.more all) k r) done out) ⟨[], n₀, by rw [show q.more [] = q from rfl], le_rfl, forall_mem_nil _, ⟨.nil, forall_mem_nil _⟩, .nil⟩ ?_) ?_
  · rintro done k rest out _ e ⟨new, n, rfl, le, picked, fresh, each⟩
    have O := (new₀.each k (by simp [e])).1
    have plain (h : ∀ t ∈ k.source, ∀ X ∈ l.houses, X.id ≠ t.id) := And.intro picked (And.intro (show Fresh n₀ n ((out ++ [([], k)]).unzip.1.flatten.flatMap House.V.copies) by
      simpa using fresh) (rel_append each (.cons ⟨[], nil_subset _, fun _ _ _ => .inl ⟨rfl, h⟩⟩ .nil)))
    have own t (m : t ∈ k.source) : ∃ d, k.queried = [d] ∧ d.table.toTable = t := map_eq_singleton_iff.1 (O.own t m).1
    refine wp_bind (wp_bind (wp_get (wp_pure (wp_elim (fun off => wp_pure ⟨_, _, rfl, le, plain fun t m X u => by
      obtain ⟨d, one, rfl⟩ := own t m; simpa [one] using find?_eq_none.1 off X u⟩) fun X found =>
      wp_elim (fun e => wp_pure ⟨_, _, rfl, le, plain (by simp [e])⟩) fun t its => ?_))))
    obtain ⟨d', one, rfl⟩ := own t its
    have mX := mem_of_find?_eq_some found; obtain ⟨B, m, outer⟩ := lodges.houses X mX
    obtain ⟨mem, stage, -⟩ := Of.mem O (one ▸ mem_singleton_self d')
    obtain ⟨t, m, e'⟩ := mem_map.1 m
    obtain rfl := once (tables ▸ m) mem (e' ▸ by simpa [one] using find?_some found)
    have free := e' ▸ (O.own _ its).2.1
    refine wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_mono (wp_houseCopy ok drawn B ⟨free, outer free⟩ one mem e' stage) ?_)))))
    rintro ⟨C, z⟩ _ ⟨more, n', rfl, le', picked', keys, fresh', id, one', copied⟩
    refine wp_pure ⟨_, _, rfl, le.trans le', forall_mem_append.2 ⟨fun p m => ?_, picked⟩, by simpa using fresh.append fresh' le le',
      rel_append (each.imp fun _ _ => .imp fun _ => .imp_left fun a => Subset.trans a (by simp)) (.cons ⟨more.map (·.1), by simp, fun all sub P =>
        .inr ⟨X, mX, C, rfl, id, copied all fun y m => ?_, one'.trans one.symm⟩⟩ .nil)⟩
    · obtain ⟨_, a, r⟩ := picked' p m; cases mem_singleton.1 a; exact ⟨X, mX, r⟩
    obtain ⟨M, look⟩ := Option.isSome_iff_exists.1 (lookup_isSome_iff.2 (let ⟨p, a, b⟩ := mem_map.1 (sub (keys y m)); ⟨p, a, beq_iff_eq.2 b.symm⟩) : (all.lookup y.id).isSome)
    obtain ⟨X', mX', y', m', same, t, mt, et, r⟩ := P (y.id, M) (by obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 look; simp [e])
    obtain rfl := inj_on_of_nodup_map lodges.apart.1 (mem_flatMap.2 ⟨X, mX, m⟩) (mem_flatMap.2 ⟨X', mX', m'⟩) same
    obtain rfl : X = X' := by_contra fun ne => by
      have : Std.Symm (Function.onFun List.Disjoint fun X : House.V => X.tenants) := ⟨fun _ _ => List.Disjoint.symm⟩
      exact (nodup_flatMap.1 (lodges.apart.1.of_map _)).2.forall mX mX' ne m m'
    exact ⟨M, look, once mt mem (by rw [et, e']) ▸ r⟩
  rintro out _ ⟨new, n, rfl, le, picked, fresh, each⟩
  replace each := each.imp fun _ _ ⟨_, a, b⟩ => b new a picked
  have like : Forall₂ (fun k z => z.Of q.toFolded.tables q.g x.queries.size ∧ z.whole.id = k.whole.id ∧ z.queried = k.queried) all out.unzip.2 := by
    rw [unzip_snd, forall₂_map_right_iff]
    refine forall₂_iff_zip.2 ((forall₂_iff_zip.1 each).imp_right fun h k r m => ?_)
    have O := (new₀.each k (of_mem_zip m).1).1
    obtain ⟨rfl, -⟩ | ⟨X, -, C, -, id, c, e⟩ := h m; exacts [⟨O, rfl, rfl⟩, ⟨c.of O e, c.rider.1 ▸ id, e⟩]
  have maps {α} {f : Copy.V → α} (e : ∀ k z : Copy.V, z.whole.id = k.whole.id ∧ z.queried = k.queried → f z = f k) : out.unzip.2.map f = all.map f := by
    have := like.imp fun k z h => e k z h.2; revert this; generalize out.unzip.2 = a; intro this; clear * - this; induction this <;> simp [*]
  have more := fine_with fine (ok_more (new := new) ok fun p m t u => by
    obtain ⟨X, a, y, b, e, -⟩ := picked p m; exact e ▸ (lodges.apart.2 y (mem_flatMap.2 ⟨X, a, b⟩)).2.2 t (tables ▸ u)) (fine'.2 q (by simp)) none
  refine ⟨new, n, rfl, le, ⟨n, u, v, rfl, le₀.trans le, ⟨⟨rfl, rfl, none, drawn⟩, more⟩, ⟨fun z m => ?_, ?_⟩, ?_⟩, each, fresh⟩
  · obtain ⟨j, lt, rfl⟩ := getElem_of_mem m; have lt' := like.length_eq ▸ lt
    obtain ⟨a, b, -⟩ := like.get lt' lt; obtain ⟨-, c, e, -⟩ := new₀.each _ (List.get_mem all ⟨j, lt'⟩)
    exact ⟨a, b ▸ c, (b ▸ e :).trans_le le, nofun⟩
  · exact pairwise_map.1 (maps (f := (·.whole.id)) (fun _ _ => And.left) ▸ pairwise_map.2 new₀.apart)
  · rw [flatMap_def, maps (fun _ _ h => by rw [h.2])]; exact perm
namespace Recopied
omit [Judge]
variable {all low high out} (h : Recopied l q all low high out) {C : House.V}
include h
theorem ids : out.map (·.2.whole.id) = all.map (·.whole.id) := by
  have := h.each; clear h
  induction this with
  | nil => rfl
  | cons a _ ih => obtain ⟨rfl, -⟩ | ⟨X, -, C, -, id, c, -⟩ := a; exacts [congrArg _ ih, congrArg₂ _ ((congrArg (·.id) c.rider.1).trans id) ih]
theorem swapped {r} (m : r ∈ out) : ∃ k ∈ all, Swapped l q k r := by
  obtain ⟨j, lt, rfl⟩ := getElem_of_mem m; exact ⟨_, List.get_mem .., h.each.get (h.each.length_eq ▸ lt) lt⟩
theorem house (m : C ∈ out.unzip.1.flatten) : ∃ r ∈ out, r.1 = [C] ∧ C.id = r.2.whole.id ∧ ∃ X ∈ l.houses, X.Copied C q r.2 := by
  obtain ⟨r, u, v⟩ : ∃ r ∈ out, C ∈ r.1 := by simpa using m
  obtain ⟨k, -, ⟨rfl, -⟩ | ⟨X, a, C, e, -, c, -⟩⟩ := h.swapped u; · cases v
  cases mem_singleton.1 (e ▸ v); exact ⟨r, u, e, c.rider.1 ▸ rfl, X, a, c⟩
theorem tenants : (out.unzip.1.flatten.flatMap (·.tenants)).map (·.id) = (out.unzip.1.flatten.flatMap (·.copies)).map (·.whole.id) := by
  rw [map_flatMap, map_flatMap]
  refine flatMap_congr fun C m => ?_
  obtain ⟨_, -, -, -, X, -, c⟩ := h.house m; obtain ⟨d, -, -, each, long⟩ := c.each
  refine ext_getElem (by simp [long]) fun j a b => ?_
  have lt : j < (C.copies.zip C.tenants).length := by simpa [long] using a
  simpa using congrArg (·.id) (each.get (each.length_eq ▸ lt) lt).tenant.1
theorem once (apart : (all.map (·.whole.id)).Nodup) : (out.unzip.1.flatten.map (·.id)).Nodup := by
  refine Sublist.nodup ?_ apart
  have := h.each; clear h apart
  induction this with
  | nil => exact .slnil
  | cons a _ ih => obtain ⟨rfl, -⟩ | ⟨X, -, C, e, id, -⟩ := a; exacts [.cons _ (by simpa using ih), by simpa [e, id] using ih]
theorem returned (apart : (all.map (·.whole.id)).Nodup) : (zipWith (fun C k => C.head?.elim [k] (·.copies)) out.unzip.1 out.unzip.2).flatten =
    out.unzip.2.flatMap fun k => (out.unzip.1.flatten.find? (·.id = k.whole.id)).elim [k] (·.copies) := by
  have same {r C} (m : r ∈ out) (e : out.unzip.1.flatten.find? (·.id = r.2.whole.id) = some C) : r.1 = [C] := by
    obtain ⟨r', m', a, b, -⟩ := h.house (mem_of_find?_eq_some e)
    exact inj_on_of_nodup_map (h.ids ▸ apart) m' m (b.symm.trans (by simpa using find?_some e)) ▸ a
  rw [unzip_snd, flatMap_map, show out.unzip.1 = out.map (·.1) from unzip_fst, zipWith_map, zipWith_self, ← flatMap_def, ← unzip_fst]
  refine flatMap_congr fun r m => ?_
  cases e : out.unzip.1.flatten.find? (·.id = r.2.whole.id) with
  | some C => rw [same m e]; rfl
  | none =>
    obtain ⟨k, -, ⟨rfl, -⟩ | ⟨X, -, C, a, -, c, -⟩⟩ := h.swapped m; · rfl
    exact absurd (find?_eq_none.1 e C (by simpa using ⟨r.1, ⟨r.2, m⟩, a ▸ mem_singleton_self C⟩)) (by simp [c.rider.1])
theorem sources {tables g stage} (of : ∀ k ∈ all, k.Of tables g stage) {k t}
    (m : k ∈ (zipWith (fun C k => C.head?.elim [k] (·.copies)) out.unzip.1 out.unzip.2).flatten) (its : t ∈ k.source) :
    t ∈ tables.map (·.toTable) ∧ (∀ X ∈ l.houses, X.id ≠ t.id) ∨ t ∈ l.all.map (·.toTable) := by
  rw [unzip_snd, unzip_fst, zipWith_map, zipWith_self, ← flatMap_def] at m
  obtain ⟨r, u, m⟩ := mem_flatMap.1 m
  obtain ⟨z, v, ⟨rfl, off⟩ | ⟨X, a, C, e, -, c, -⟩⟩ := h.swapped u
  · cases mem_singleton.1 m; exact .inl ⟨(of _ v).source_mem its, off t its⟩
  rw [e] at m; obtain ⟨d, -, -, each, long⟩ := c.each
  obtain ⟨j, lt, rfl⟩ := getElem_of_mem (show k ∈ C.copies from m)
  have lt' : j < (C.copies.zip C.tenants).length := by simpa [← long] using lt
  have := (each.get (each.length_eq ▸ lt') lt').source
  simp only [get_eq_getElem, getElem_zip] at this
  rw [this] at its; split at its <;> cases its
  exact .inr (mem_map_of_mem (mem_flatMap.2 ⟨X, a, getElem_mem _⟩))
end Recopied
end Readable.Direct
