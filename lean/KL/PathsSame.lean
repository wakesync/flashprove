-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSame.lean: equal bytes of two indexes mean equal rows under one code. -/
import KL.FinalKeyedSystem
import KL.FinalProof
namespace KL
open Klv Bridge
theorem Public.reads_shown : ∀ {ms shown}, ∀ i ∈ Public.reads (Public.opening ms shown), i ∈ shown
  | [], _ => nofun
  | m :: l, shown => by
    have ih s := Public.reads_shown (ms := l) (shown := s)
    cases m <;> simp only [Public.opening] <;> first | exact ih _ | exact List.forall_mem_nil _ | skip
    case ghost => split; exacts [List.forall_mem_nil _, ih _]
    split; swap; · exact ih _
    refine List.forall_mem_append.2 ⟨by assumption, fun i m => ?_⟩
    split at m; · cases m
    split at m; · cases m
    exact (List.mem_cons.1 (ih _ i (List.mem_filter.1 m).1)).resolve_left (of_decide_eq_true (List.mem_filter.1 m).2)
namespace Final.PublicFiles
/-- The index's rows read no list that the places of a batch fill. -/
def Unlisted (files : PublicFiles) : Prop := ∀ i ∈ Public.reads files.kernel.defined, i ∉ files.schedules.lists.map (·.1)
theorem Unlisted.data {files : PublicFiles} (k : files.Unlisted) (m) : ∀ i ∈ Public.reads files.kernel.defined, files.kernel.batchData m i = files.schedules.data.leaves files.schedules.part i := fun i r => by
  have n := k i r; clear r k
  obtain ⟨_, _, _ | _⟩ := files; · rfl
  have (T : Papers) (g : ℕ × Bool × Array ℕ → Klv.Datum) (n : i ∉ T.lists.map (·.1)) : (T.lists.map fun q => (q.1, g q)).lookup i = none :=
    List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q u => by simpa using fun e : i = q.1 => n (e ▸ List.mem_map_of_mem u))
  show Data.leaves (Papers.under _ _).data _ i = _
  simp only [Papers.under, Data.leaves, Data.rep, List.lookup_append, this _ _ n, Option.none_or]
/-- The test of the steps that `klv seal` runs gives it. -/
theorem Unlisted.of_fit {s : PublicFiles} {R} (ready : s.ahead () = some R) {a b} (fit : Public.fit R.batch.1.ops R.batch.2.ops a b s.schedules.part.book.base (s.schedules.lists.map (·.1))) : s.Unlisted := fun i m z => by
  rw [Proof.ahead_eq] at ready
  obtain ⟨q, -, k⟩ := (Option.any_eq_true _ _).1 fit
  refine (of_decide_eq_true k).2.1 i ?_ (List.mem_append_right _ z)
  rw [show R.batch.1.ops = s.kernel.steps false from (Pair.ahead_ok ((prepared_safe (M := s.meaning) (before_ok ready).1).2.2.2 false)).1.ops]; exact m
/-- What the next theorem asks of each file. -/
structure Indexed (files : PublicFiles) : Prop where
  passes : files.schedules.pair.passes
  grants : grants files.schedules
  formed : files.Formed
  unlisted : files.Unlisted
theorem Indexed.front {files : PublicFiles} (k : files.Indexed) : files.kernel.defined = frontOf files.schedules :=
  front_runs k.passes ⟨k.formed.based.1, fun e => (grants_keyed _ k.grants k.formed.based.1).1 (by rw [e]; rfl)⟩
theorem Indexed.of {files : PublicFiles} (yes : files.Accepted) (formed : files.Formed) (unlisted : files.Unlisted) : files.Indexed := by
  refine ⟨(Proof.checked yes).1.passes, ?_, formed, unlisted⟩
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 yes; rw [Proof.ahead_eq] at yes
  have := (before_ok yes).2.2.2.2; clear yes formed unlisted; revert this; obtain ⟨_, _ | _, _ | _⟩ := files <;> exact fun this => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 this).2).2
/-- **Equal bytes and data give one index.** -/
theorem sameIndex {files other : PublicFiles} (a : files.Indexed) (b : other.Indexed) (bytes : indexBytes files.schedules = indexBytes other.schedules) (data : dataOf files.schedules = dataOf other.schedules) :
    files.schedules.index.labels = other.schedules.index.labels ∧ files.SameIndex other := by
  obtain ⟨front, words, -, leaves⟩ := front_fixed bytes fun _ => data
  have defined : files.kernel.defined = other.kernel.defined := a.front.trans (front.trans b.front.symm)
  have parts := code_inj bytes; simp only [Prod.mk.injEq] at parts
  refine ⟨parts.1.1, Prod.ext (congrArg (fun D => (Public.sizes D).getD (0, 0, 0)) defined) words, fun string m m' => ?_⟩
  have one {x : PublicFiles} (k : x.Indexed) (m) (i) (r : i ∈ Public.reads x.kernel.defined) : (x.kernel.at string).seen true ((x.kernel.at string).batchData m) 0 0 i =
      if i = dom then clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0) else make x.kernel.toGround (rawOf x.schedules.index.counts string) x.schedules.index.made (x.schedules.data.leaves x.schedules.part) i := by
    have no := (k.formed.reads i r).1
    have shown : i ∈ x.schedules.pair.begin.shown := by
      rw [k.front, frontOf] at r; split at r; exacts [Public.reads_shown i r, nomatch r]
    simp only [List.mem_cons, not_or] at no
    refine ite_congr rfl (fun _ => rfl) fun d => ?_
    have base : i ∈ (x.schedules.pair.part true).book.base := by simpa [Pair.begin, Programs.start, no, d] using shown
    refine (if_neg no.1).trans ((if_neg no.2.1).trans ((if_pos base).trans ?_))
    show make _ _ _ (x.kernel.batchData m) i = _
    simp only [make, k.unlisted.data m i r]; rfl
  refine (Public.rows_congr (Public.sizes_rows a.formed.sizes).1 (Public.sizes_rows a.formed.sizes).2 fun i r => ?_).trans (congrArg (Public.rowsOf · _) defined)
  rw [one a m i r, one b m' i (defined ▸ r)]
  exact ite_congr rfl (fun _ => rfl) fun _ => leaves rfl rfl string i (a.front ▸ r)
/-- **The index's frame gives one index**, short of a collision. -/
theorem sameIndex_of_frame {files other : PublicFiles} (a : files.Indexed) (b : other.Indexed) (tied : indexTied files.schedules ∧ indexTied other.schedules) (frame : files.indexFrame = other.indexFrame)
    (apart : (hexDigest (indexBytes files.schedules) = hexDigest (indexBytes other.schedules) → indexBytes files.schedules = indexBytes other.schedules) ∧
      (digests (dataOf files.schedules) = digests (dataOf other.schedules) → dataOf files.schedules = dataOf other.schedules)) :
    files.schedules.index.labels = other.schedules.index.labels ∧ files.SameIndex other := by
  have bytes := index_bytes tied.1 tied.2 frame apart.1
  have parts := code_inj bytes; simp only [Prod.mk.injEq] at parts
  exact sameIndex a b bytes (apart.2 parts.2.2.2)
end Final.PublicFiles
/-- **Rooms have the form** if each has it and the digests of their indexes don't collide. -/
theorem Final.Rooms.formed_of {shared} (rooms : Final.Rooms shared) (named : ∀ room, indexTied (rooms.setup room).schedules) (each : ∀ room, (rooms.setup room).Formed ∧ (rooms.setup room).Unlisted ∧ (rooms.files room).schedules.describe.length = (rooms.files 0).schedules.describe.length)
    (apart : ∀ room other, let T := (rooms.files room).schedules; let T' := (rooms.files other).schedules
      (hexDigest (indexBytes T) = hexDigest (indexBytes T') → indexBytes T = indexBytes T') ∧ (digests (dataOf T) = digests (dataOf T') → dataOf T = dataOf T')) : rooms.Formed := fun room =>
  have k r := Final.PublicFiles.Indexed.of (rooms.setup r).accepted (each r).1 (each r).2.1
  ⟨(each room).1, (each room).2.2, fun other e => (Final.PublicFiles.sameIndex_of_frame (k room) (k other) ⟨named _, named _⟩ e (apart room other)).2⟩
end KL
