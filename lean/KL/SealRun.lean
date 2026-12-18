-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealRun.lean: klv's check of a seal: the sample follows root and frame, and the answers are those of the index's rows. -/
import KL.SealPlanes
import KL.SealSweep
import KL.PublicOps
import KL.KlvOk
namespace KL.Seal
open KL.Run KL.File KL.Hash KL.Word KL.Act KL.Klv HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L L_toByteArray)
def maker (kinds : Kinds) : Maker := fun c all => let D := Task.spawn fun _ => kinds.planeDraws (fun l => (c l).bytes) all
  all.map fun q => (q.1, match q.2.2 with
    | .matrix kind shape B => D.map (kinds.planeRep · q.2.1 kind shape B)
    | m => .spawn fun _ => made (c q.2.1) m)
abbrev Reps := Std.HashMap ℕ (Task (Rep W))
def view (s : Reps) : Run.View W := ⟨fun i => (s.getD i nothing).get, fun _ => (#[], 0)⟩
/-- The leaves up to the rows. -/
def upTo : Defined → Reps → Reps
  | [], s => s
  | (id, ps, ts) :: l, s => let s' := s.insert id (.pure (Sweep.define (view s) ps ts)); if id = indexRows then s' else upTo l s'
/-- Digits of a file as places. -/
def datum (data : Data) (part : KL.Part) (i : ℕ) : Rep W := match data.lookup i, part.data.lookup i with
  | some (.digit a low width), some [n, m] => .pick n m (Sorting.spread (Word.digitOf a low width) 4 0 (n + 1))
  | _, _ => data.rep part i
variable (kinds : Kinds) (I : Index) (part : KL.Part) (data : Data) (D : Defined)
def ground : Reps := let need := Public.reads D; let more := maker kinds (strands I.labels) (I.made.filter (need.contains ·.1))
  mapOf (need.map fun i => (i, match more.lookup i with | some t => t | none => .spawn fun _ => datum data part i)) {}
def whole (len rows : ℕ) (sample : Bytes) : Array W :=
  Sweep.table (view ((upTo D (ground kinds I part data D)).insert indexZ (bytesRep [1] sample))) [⟨1, 1⟩, ⟨rows - 1, 2⟩] [Public.encoding indexZ ⟨len - 1, 0⟩ ⟨1, 1⟩ ⟨rows - 1, 2⟩]
/-- The rows are a sum over terms that read no defined leaf. Those of group g stay. -/
def apart (key : Term → ℕ) (g : ℕ) : Defined → List ℕ → Defined
  | [], _ => []
  | (id, ps, ts) :: l, seen => (id, ps, ts.filter fun t => (ids [t]).any (· ∈ seen) ∨ key t = g) :: if id = indexRows then l else apart key g l (id :: seen)
def linear (key : Term → ℕ) (gs : List ℕ) : Defined → List ℕ → Bool
  | [], _ => true
  | (id, _, ts) :: l, seen => (ts.all fun t => match t.fs.filter (·.1.ids.any (· ∈ seen)) with | [] => key t ∈ gs | [(.leaf _, _)] => true | _ => false) && (id = indexRows || linear key gs l (id :: seen))
/-- **The rows at the sample's two points.** A matrix, or a column of digits, at a time: all leaves at once take much memory. -/
def answers (len rows : ℕ) (sample : Bytes) : Array W := let key (t : Term) := ((ids [t]).findSome? fun i => (I.made.lookup i).map (·.1)).getD (2 ^ 40 + (ids [t]).headD 0)
  let gs := ((0 :: Public.reads D).map fun i => ((I.made.lookup i).map (·.1)).getD (2 ^ 40 + i)).dedup
  if linear key gs D [] ∧ ∀ g ∈ gs, let D' := apart key g D []; Public.sizes D' = Public.sizes D ∧ (∀ d ∈ D', d.2.1.Nodup) ∧ Public.reads D' ⊆ Public.reads D then
    gs.foldl (fun a g => a.zipWith (· + ·) (whole kinds I part data (apart key g D []) len rows sample)) (.replicate (2 * rows) 0)
  else whole kinds I part data D len rows sample
/-- **The check.** The rows read public leaves alone, and not the points. -/
def check (frame : Bytes) (a : ByteArray) : Bool := (Public.sizes D).any fun q => let sample := ((L a).drop 32).take 32
  (a.size = 64 + 32 * q.2.2 ∧ (∀ d ∈ D, d.2.1.Nodup) ∧ indexZ ∈ part.book.base ∧ Public.reads D ⊆ part.book.base ∧ indexZ ∉ Public.reads D ∧ indexZ ∉ I.made.map (·.1)) &&
  hashL (blake true) (tagged 3 (L (chain (blake true) zero32 "sample3" ((L a).take 32 ++ frame).toByteArray) ++ littleEndian 8 0)) = sample &&
  answers kinds I part data D q.2.1 q.2.2 sample = readW (2 * q.2.2) (a.extract 64 a.size)
/-- **The same for a one-time program**, whose points aren't among its data. -/
def checkOnce (frame : Bytes) (a : ByteArray) : Bool := (Public.sizes D).any fun q => let sample := ((L a).drop 32).take 32
  (a.size = 64 + 32 * q.2.2 ∧ ∀ d ∈ D, d.2.1.Nodup) &&
  hashL (blake true) (tagged 3 (L (chain (blake true) zero32 "sample3" ((L a).take 32 ++ frame).toByteArray) ++ littleEndian 8 0)) = sample &&
  answers kinds I part data D q.2.1 q.2.2 sample = readW (2 * q.2.2) (a.extract 64 a.size)

/-! ## Proofs -/

variable {kinds I part data D}
attribute [local irreducible] Kinds.planeRep in
theorem makes (kinds : Kinds) {G : Ground p128} (e : G.gen = kinds.gen p128) : Makes G (maker kinds) := fun c all => by
  unfold maker
  rw [List.map_map]
  refine List.map_congr_left fun q _ => Prod.ext rfl ?_
  dsimp only [comp]; split <;> rename_i h
  · rw [h, e]; exact funext fun l => Kinds.planeRep_val _ _ (funext₂ fun _ _ => Quick.Run.L_inj ((Drawn.ok ..).trans (L_toByteArray _).symm)) ..
  · exact made_seen _ _ h
theorem datum_seen (i) : seen (datum data part i) = data.leaves part i := by
  unfold datum; split; swap; · rfl
  rename_i a low width n m e e'
  refine funext fun l => congrArg Word.toZ ?_
  simp only [Data.rep, e, e', Option.getD_some, digits_val]
  simp only [Rep.val, inB_iff]
  refine if_ctx_congr .rfl (fun k => ?_) fun _ => rfl
  obtain ⟨x, hx, y, -, rfl⟩ := k.two
  simp only [List.headD_cons, Sorting.spread_get, Nat.lt_succ_of_le hx, if_true]; simp [flat, volume]
def σOf (s : Reps) : Leaves Z := fun i => seen (s.getD i nothing).get
theorem ground_ok {G : Ground p128} (gen : G.gen = kinds.gen p128) : ∀ i ∈ Public.reads D, σOf (ground kinds I part data D) i = fed G I (data.leaves part) i := fun i hi => by
  simp only [σOf, ground, Klv.graph, hi, if_true]
  have := congrArg (List.lookup i) (makes kinds gen (strands I.labels) (I.made.filter ((Public.reads D).contains ·.1)))
  rw [lookup_map fun t : Task _ => seen t.get, lookup_map fun q : ℕ × Made => q.2.val G.gen (strands I.labels q.1).num, lookup_filter (f := (Public.reads D).contains) (by simpa using hi)] at this
  rw [fed, make]
  cases g : I.made.lookup i <;> rw [g] at this
  · rw [Option.map_eq_none_iff.1 this]; exact datum_seen i
  · obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 this
    rw [h1]; exact h2
theorem σ_insert (s : Reps) (id t) : σOf (s.insert id t) = update (σOf s) id (seen t.get) := funext fun i => by
  simp only [σOf, Std.HashMap.getD_insert, update_apply, beq_iff_eq, eq_comm (a := id)]; split <;> rfl
theorem view_ρ (s : Reps) : ρW (view s) = 0 := funext₂ fun _ _ => toZ0
theorem upTo_ok : ∀ {D : Defined} {s}, (∀ d ∈ D, d.2.1.Nodup) → (D.map (·.1)).Nodup → indexRows ∈ D.map (·.1) → σOf (upTo D s) indexRows = Public.rowsOf D (σOf s)
  | (id, ps, ts) :: D, s, nd, once, m => by
    have e : seen (Sweep.define (view s) ps ts) = bodyVal (σOf s) 0 ps [] ts := funext fun l => by
      rw [seen, Sweep.define_val _ (nd _ (.head _)), ← view_ρ s]
      simp only [bodyVal, clip, cube_nil]
      split; exacts [map_sumT words.toRingHom .., Nat.cast_zero]
    rw [List.map_cons, List.nodup_cons] at once
    rw [upTo, Public.rowsOf, Public.lay]; split <;> rename_i c
    · subst c; rw [σ_insert, Public.lay_old once.1, update_self, update_self]; exact e
    · rw [upTo_ok (fun d m => nd d (.tail _ m)) once.2 ((List.mem_cons.1 m).resolve_left (Ne.symm c)), σ_insert, ← e]; rfl
theorem shaped {q} (sized : Public.sizes D = some q) : (D.map (·.1)).Nodup ∧ indexRows ∈ D.map (·.1) := by
  unfold Public.sizes at sized; split at sized <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq, List.cons.injEq, and_true] at sized
  rename_i e
  exact ⟨(List.nodup_append.1 sized.1.2.2.2.2.2.2.1).1, List.mem_map.2 ⟨_, List.mem_reverse.1 (by rw [e]; exact .tail _ (.tail _ (.head _))), sized.1.1.2⟩⟩
theorem whole_at {n len rows s} (sized : Public.sizes D = some (n, len, rows)) (nd : ∀ d ∈ D, d.2.1.Nodup)
    {G : Ground p128} (gen : G.gen = kinds.gen p128) {σ} (k : ∀ i ∈ Public.reads D, σ i = fed G I (data.leaves part) i) (points : σ indexZ = readLeaf [1] s) : let A := whole kinds I part data D len rows s
    (A.size = 2 * rows ∧ volume [1, rows - 1] = 2 * rows) ∧ seen (.tab [1, rows - 1] A) = Public.lay 0 D σ indexAns := by
  have ok := Public.sizes_ok (σ := σ) (ρ := 0) sized
  have form := shaped sized
  have vol : volume [1, rows - 1] = 2 * rows := by have := ok.1.2.2.2; simp [volume]; omega
  refine ⟨⟨(has_lay ok_zero (fun _ _ => rfl) _).1.trans vol, vol⟩, ?_⟩
  have rows' : σOf (upTo D (ground kinds I part data D)) indexRows = Public.rowsOf D σ := (upTo_ok nd form.1 form.2).trans (Public.rows_congr form.1 form.2 fun i m => (ground_ok gen i m).trans (k i m).symm)
  rw [ok.2.2.2.2.2, encoded]
  refine tab_seen fun l m => ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := In.two m
  let V := view ((upTo D (ground kinds I part data D)).insert indexZ (bytesRep [1] s))
  have nodup : ([⟨1, 1⟩, ⟨rows - 1, 2⟩] : List Var).Nodup := by simp
  obtain ⟨k1, k2, k3⟩ := envAt_ok nodup (l := [u, v]) m
  have t := Sweep.table_env k1 k2 V [Public.encoding indexZ ⟨len - 1, 0⟩ ⟨1, 1⟩ ⟨rows - 1, 2⟩]
  have σV : σW V = update (σOf (upTo D (ground kinds I part data D))) indexZ (readLeaf [1] s) := bytes_seen .. ▸ σ_insert ..
  rw [k3] at t
  refine (congrArg Word.toZ ((Array.getD_eq_getD_getElem? ..).trans (congrArg (·.getD 0) t))).trans ((map_sumT words.toRingHom ..).trans ?_)
  show sumT (σW V) _ _ (ρW V) = _
  rw [σV, sumT_cons, Public.encoding_val (by simp), update_self, update_of_ne (by decide), rows', points, Nat.sub_add_cancel ok.1.2.2.1]
  simp [sumT]
section
variable {key : Term → ℕ} {gs : List ℕ} {σ : Leaves Z} {τ : ℕ → Leaves Z} {seen : List ℕ}
theorem term_apart (old : ∀ i ∉ seen, ∀ g, τ g i = σ i) (new : ∀ i ∈ seen, ∀ l, σ i l = ∑ g ∈ gs.toFinset, τ g i l) {t : Term} {e}
    (h : (match t.fs.filter (·.1.ids.any (· ∈ seen)) with | [] => decide (key t ∈ gs) | [(.leaf _, _)] => true | _ => false) = true) :
    t.val σ 0 e = ∑ g ∈ gs.toFinset, if (ids [t]).any (· ∈ seen) ∨ key t = g then t.val (τ g) 0 e else 0 := by
  have rest (g e) : prodF (τ g) 0 (t.fs.filter (!·.1.ids.any (· ∈ seen))) e = prodF σ 0 (t.fs.filter (!·.1.ids.any (· ∈ seen))) e := prodF_congr _ (fun i m => by
    obtain ⟨f, a, b⟩ := List.mem_flatMap.1 m; exact old i (fun c => by simpa using (by simpa using (List.mem_filter.1 a).2 : ∀ x ∈ f.1.ids, x ∉ seen) i b c) g) (fun _ _ => rfl) fun _ _ => rfl
  have cut (σ : Leaves Z) (e) : prodF σ 0 t.fs e = prodF σ 0 (t.fs.filter (·.1.ids.any (· ∈ seen))) e * prodF σ 0 (t.fs.filter (!·.1.ids.any (· ∈ seen))) e :=
    (prodF_perm (List.filter_append_perm _ _).symm).trans (prodF_append ..)
  have any : (ids [t]).any (· ∈ seen) = true ↔ t.fs.filter (·.1.ids.any (· ∈ seen)) ≠ [] := by simp [ids, List.filter_eq_nil_iff]
  simp only [any, Term.val, funext (cut _)]
  split at h
  · rename_i y; simp only [y, ne_eq, not_true, false_or, prodF_nil, funext (rest _), Finset.sum_ite_eq, List.mem_toFinset, of_decide_eq_true h, if_true]
  · rename_i i as y
    have m : i ∈ seen := by have := (List.mem_filter.1 (y ▸ List.mem_singleton_self _ : (Head.leaf i, as) ∈ _)).2; revert this; simp [Head.ids]
    simp only [y, ne_eq, reduceCtorEq, not_false_eq_true, true_or, if_true, prodF_cons, prodF_nil, mul_one, Head.val, rest, new i m, Finset.sum_mul, sumOver_sum, Finset.mul_sum]
  · cases h
theorem rows_apart : ∀ {D : Defined} {σ : Leaves Z} {τ : ℕ → Leaves Z} {seen}, (D.map (·.1)).Nodup → indexRows ∈ D.map (·.1) → linear key gs D seen → (∀ i ∉ seen, ∀ g, τ g i = σ i) → (∀ i ∈ seen, ∀ l, σ i l = ∑ g ∈ gs.toFinset, τ g i l) →
    ∀ l, Public.rowsOf D σ l = ∑ g ∈ gs.toFinset, Public.rowsOf (apart key g D seen) (τ g) l
  | (id, ps, ts) :: D, σ, τ, seen, once, m, lin, old, new => by
    obtain ⟨a, lin'⟩ := Bool.and_eq_true_iff.1 lin; clear lin
    have e (l) : bodyVal σ 0 ps [] ts l = ∑ g ∈ gs.toFinset, bodyVal (τ g) 0 ps [] (ts.filter fun t => (ids [t]).any (· ∈ seen) ∨ key t = g) l := by
      simp only [bodyVal, clip, cube_nil]; split; swap; · simp
      clear once m lin'; induction ts with
      | nil => simp
      | cons t ts ih =>
        obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (List.all_cons ▸ a)
        rw [sumT_cons, ih y, term_apart old new x, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [List.filter_cons]; simp only [decide_eq_true_eq]; split <;> simp
    rw [List.map_cons, List.nodup_cons] at once; intro l
    by_cases c : id = indexRows
    · subst c; simp only [apart, if_true, Public.rowsOf, Public.lay, Public.lay_old once.1, update_self, e]
    simp only [apart, if_neg c]
    refine rows_apart (σ := update σ id _) (τ := fun g => update (τ g) id _) once.2 ((List.mem_cons.1 m).resolve_left (Ne.symm c)) (by simpa [c] using lin') (fun i k g => ?_) (fun i k l => ?_) l
    · rw [List.mem_cons, not_or] at k; rw [update_of_ne k.1, update_of_ne k.1, old i k.2]
    · by_cases u : i = id; · simp only [u, update_self, e]
      simp only [update_of_ne u]; exact new i ((List.mem_cons.1 k).resolve_left u) l
end
theorem answers_at {n len rows s} (sized : Public.sizes D = some (n, len, rows)) (nd : ∀ d ∈ D, d.2.1.Nodup)
    {G : Ground p128} (gen : G.gen = kinds.gen p128) {σ} (k : ∀ i ∈ Public.reads D, σ i = fed G I (data.leaves part) i) (points : σ indexZ = readLeaf [1] s) : let A := answers kinds I part data D len rows s
    (A.size = 2 * rows ∧ volume [1, rows - 1] = 2 * rows) ∧ seen (.tab [1, rows - 1] A) = Public.lay 0 D σ indexAns := by
  unfold answers; extract_lets key gs A; simp only [A]; clear A
  split; swap; · exact whole_at sized nd gen k points
  rename_i h; obtain ⟨lin, h⟩ := h
  have one g (m : g ∈ gs) := whole_at ((h g m).1.trans sized) (h g m).2.1 gen (fun i u => k i ((h g m).2.2 u)) points
  have form : (D.map (·.1)).Nodup ∧ indexRows ∈ D.map (·.1) := shaped sized
  have vol := (whole_at sized nd gen k points).1.2
  have sum (l : List ℕ) (a : Array W) (sub : l ⊆ gs) (e : a.size = 2 * rows) : let A := l.foldl (fun a g => a.zipWith (· + ·) (whole kinds I part data (apart key g D []) len rows s)) a
      A.size = 2 * rows ∧ ∀ j < 2 * rows, Word.toZ (A.getD j 0) = Word.toZ (a.getD j 0) + (l.map fun g => Word.toZ ((whole kinds I part data (apart key g D []) len rows s).getD j 0)).sum := by
    induction l generalizing a with
    | nil => simpa
    | cons g l ih =>
      have u := (one g (sub (.head _))).1.1
      obtain ⟨x, y⟩ := ih (a.zipWith (· + ·) (whole kinds I part data (apart key g D []) len rows s)) (fun _ m => sub (.tail _ m)) (by rw [Array.size_zipWith, e, u, min_self])
      refine ⟨x, fun j lt => (y j lt).trans ?_⟩
      rw [List.map_cons, List.sum_cons, ← add_assoc]; congr 1
      simp only [Array.getD, Array.size_zipWith, e, u, min_self, lt, dif_pos, Array.getInternal_eq_getElem, Array.getElem_zipWith]; exact words.toRingHom.map_add ..
  obtain ⟨x, y⟩ := sum gs _ (.refl _) Array.size_replicate
  refine ⟨⟨x, vol⟩, ?_⟩
  rw [(Public.sizes_ok (σ := σ) (ρ := 0) sized).2.2.2.2.2, encoded]
  refine tab_seen fun l m => (y _ (vol ▸ flat_lt m)).trans ?_
  have v g (u : g ∈ gs) := congrFun ((one g u).2.trans (Public.sizes_ok (σ := σ) (ρ := 0) ((h g u).1.trans sized)).2.2.2.2.2) l
  simp only [seen, Rep.val, inB_iff, m, if_true, encoded, clip] at v
  rw [List.map_congr_left v, ← List.sum_toFinset _ (List.nodup_dedup _)]
  have z (j) : (Array.replicate (2 * rows) (0 : W)).getD j 0 = 0 := by simp [Array.getD]
  simp only [z, toZ0, zero_add, evalF, rows_apart (σ := σ) (τ := fun _ => σ) form.1 form.2 lin (fun _ _ _ => rfl) nofun, Finset.sum_mul]
  exact Finset.sum_comm
theorem answers_ok {n len rows s} (sized : Public.sizes D = some (n, len, rows)) (nd : ∀ d ∈ D, d.2.1.Nodup) (z : indexZ ∈ part.book.base) (reads : Public.reads D ⊆ part.book.base) (free : indexZ ∉ Public.reads D) (old : indexZ ∉ I.made.map (·.1))
    {G : Ground p128} (gen : G.gen = kinds.gen p128) {σ} (k : ∀ i ∈ part.book.base, σ i = fed G I (update (data.leaves part) indexZ (readLeaf [1] s)) i) : let A := answers kinds I part data D len rows s
    (A.size = 2 * rows ∧ volume [1, rows - 1] = 2 * rows) ∧ seen (.tab [1, rows - 1] A) = Public.lay 0 D σ indexAns :=
  answers_at sized nd gen (fun i m => by rw [k i (reads m)]; unfold fed make; rw [update_of_ne fun e : i = indexZ => free (e ▸ m)]) ((k _ z).trans ((make_old old).trans (update_self ..)))
theorem sample_eq (x : Bytes) : hashL (blake true) (tagged 3 (L (File.chain (blake true) zero32 "sample3" x.toByteArray) ++ littleEndian 8 0)) =
    (do (Cell.coin 0).value (← Compiler.chain (littleEndian 32 0) "sample3" x).state : DeterministicOracleAlgorithm Bytes).evaluate (hashBy true) := by
  rw [hashL_eq (blake_eq true), evaluate_bind, start_eq (blake_eq true), Cell.value]
theorem tail_eq (a : ByteArray) : L (a.extract 64 a.size) = (L a).drop 64 := by simp [L]
/-- **After a yes the seal has its length, its sample follows root and frame, and its answers are the index's.** -/
theorem check_ok {frame a} (yes : check kinds I part data D frame a) : ∃ n len rows, Public.sizes D = some (n, len, rows) ∧ a.size = 64 + 32 * rows ∧ let sample := ((L a).drop 32).take 32
    ((do (Cell.coin 0).value (← Compiler.chain (littleEndian 32 0) "sample3" ((L a).take 32 ++ frame)).state : DeterministicOracleAlgorithm Bytes).evaluate (hashBy true) = sample) ∧
    ∀ G : Ground p128, G.gen = kinds.gen p128 → ∀ σ, (∀ i ∈ part.book.base, σ i = fed G I (update (data.leaves part) indexZ (readLeaf [1] sample)) i) →
      readLeaf [1, rows - 1] ((L a).drop 64) = Public.lay 0 D σ indexAns := by
  obtain ⟨⟨n, len, rows⟩, sized, yes⟩ := (Option.any_eq_true ..).1 yes
  simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨⟨size, nd, z, reads, free, old⟩, sample⟩, same⟩ := yes
  refine ⟨n, len, rows, sized, size, (sample_eq _).symm.trans sample, fun G gen σ k => ?_⟩
  have A := answers_ok sized nd z reads free old gen k
  rw [← A.2, same, ← tail_eq, ← read_seen, A.1.2]
theorem checkOnce_ok {frame a} (yes : checkOnce kinds I part data D frame a) : ∃ n len rows, Public.sizes D = some (n, len, rows) ∧ a.size = 64 + 32 * rows ∧ let sample := ((L a).drop 32).take 32
    ((do (Cell.coin 0).value (← Compiler.chain (littleEndian 32 0) "sample3" ((L a).take 32 ++ frame)).state : DeterministicOracleAlgorithm Bytes).evaluate (hashBy true) = sample) ∧
    ∀ G : Ground p128, G.gen = kinds.gen p128 → ∀ σ, (∀ i ∈ Public.reads D, σ i = fed G I (data.leaves part) i) → σ indexZ = readLeaf [1] sample →
      readLeaf [1, rows - 1] ((L a).drop 64) = Public.lay 0 D σ indexAns := by
  obtain ⟨⟨n, len, rows⟩, sized, yes⟩ := (Option.any_eq_true ..).1 yes
  simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨⟨size, nd⟩, sample⟩, same⟩ := yes
  refine ⟨n, len, rows, sized, size, (sample_eq _).symm.trans sample, fun G gen σ k z => ?_⟩
  have A := answers_at sized nd gen k z
  rw [← A.2, same, ← tail_eq, ← read_seen, A.1.2]
theorem checkOnce_of {frame a n len rows} (sized : Public.sizes D = some (n, len, rows)) (nd : ∀ d ∈ D, d.2.1.Nodup)
    (size : a.size = 64 + 32 * rows) (sample : (do (Cell.coin 0).value (← Compiler.chain (littleEndian 32 0) "sample3" ((L a).take 32 ++ frame)).state : DeterministicOracleAlgorithm Bytes).evaluate (hashBy true) = ((L a).drop 32).take 32)
    {G : Ground p128} (gen : G.gen = kinds.gen p128) {σ} (k : ∀ i ∈ Public.reads D, σ i = fed G I (data.leaves part) i) (z : σ indexZ = readLeaf [1] (((L a).drop 32).take 32))
    (right : readLeaf [1, rows - 1] ((L a).drop 64) = Public.lay 0 D σ indexAns) : checkOnce kinds I part data D frame a := by
  have A := answers_at sized nd gen k z
  rw [checkOnce, sized]
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨size, nd⟩, (sample_eq _).trans sample⟩, ?_⟩
  have e := A.2.trans (right.symm.trans (by rw [← tail_eq, ← read_seen, A.1.2]))
  have long : (readW (2 * rows) (a.extract 64 a.size)).size = 2 * rows := by rw [← Array.length_toList, readW, pushAll_eq]; simp
  refine Array.ext (A.1.1.trans long.symm) fun j h h' => toZ_inj ?_
  obtain ⟨m, f⟩ := flat_unflat (shape := [1, rows - 1]) (j := j) (by rw [A.1.2, ← long]; exact h')
  have := congrFun e (unflat [1, rows - 1] j)
  simp only [seen, Rep.val, inB_iff, m, if_true, f, Array.getD, dif_pos h, dif_pos h'] at this; exact this
/-- **And such a seal is taken**, where the rows read public leaves alone. -/
theorem check_of {frame a n len rows} (sized : Public.sizes D = some (n, len, rows)) (nd : ∀ d ∈ D, d.2.1.Nodup) (z : indexZ ∈ part.book.base) (reads : Public.reads D ⊆ part.book.base) (free : indexZ ∉ Public.reads D) (old : indexZ ∉ I.made.map (·.1))
    (size : a.size = 64 + 32 * rows) (sample : (do (Cell.coin 0).value (← Compiler.chain (littleEndian 32 0) "sample3" ((L a).take 32 ++ frame)).state : DeterministicOracleAlgorithm Bytes).evaluate (hashBy true) = ((L a).drop 32).take 32)
    {G : Ground p128} (gen : G.gen = kinds.gen p128) {σ} (k : ∀ i ∈ part.book.base, σ i = fed G I (update (data.leaves part) indexZ (readLeaf [1] (((L a).drop 32).take 32))) i)
    (right : readLeaf [1, rows - 1] ((L a).drop 64) = Public.lay 0 D σ indexAns) : check kinds I part data D frame a := by
  have A := answers_ok sized nd z reads free old gen k
  rw [check, sized]
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨size, nd, z, reads, free, old⟩, (sample_eq _).trans sample⟩, ?_⟩
  have e := A.2.trans (right.symm.trans (by rw [← tail_eq, ← read_seen, A.1.2]))
  have long : (readW (2 * rows) (a.extract 64 a.size)).size = 2 * rows := by rw [← Array.length_toList, readW, pushAll_eq]; simp
  refine Array.ext (A.1.1.trans long.symm) fun j h h' => toZ_inj ?_
  obtain ⟨m, f⟩ := flat_unflat (shape := [1, rows - 1]) (j := j) (by rw [A.1.2, ← long]; exact h')
  have := congrFun e (unflat [1, rows - 1] j)
  simp only [seen, Rep.val, inB_iff, m, if_true, f, Array.getD, dif_pos h, dif_pos h'] at this; exact this
end KL.Seal
