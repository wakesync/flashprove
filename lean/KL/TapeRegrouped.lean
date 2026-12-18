-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A tape that was compiled from the same definitions in another grouping. -/
import KL.ConformSound
import KL.TapeCheckOk
namespace KL.Tape
open Readable.Conform Std Function HashCore.F128
abbrev Defining := ℕ × List Var × List Term
/-- Arrays that have a shape are read inside it. -/
def within (shape : HashMap ℕ (List ℕ)) (ts : List Term) : Bool := ts.all (·.fs.all fun
  | (.leaf i, l) | (.power i, _ :: l) => shape[i]?.all (Run.inB (l.map Aff.most)) | (.power _, []) => false | _ => true)
/-- Numbers from n on, each above what it reads. -/
def rising : ℕ → List Defining → Bool
  | _, [] => true
  | n, q :: l => (n ≤ q.1 ∧ ∀ i ∈ ids q.2.2, i < q.1) && rising (q.1 + 1) l
def entriesOf (b : Bool) (l : List Defining) : Array Entry := (l.map fun q => .define b q.1 q.2.1 q.2.2).toArray
/-- Untrusted: as prove, but returns the hints. -/
def hintsFor (J : Job) : ℕ → HashSet ℕ → HashMap ℕ ℕ → Found
  | 0, banned, twins => search J (fun _ => "") banned twins true
  | n + 1, banned, twins => let F := search J (fun _ => "") banned twins true
    let target (i : ℕ) := F.place.getD (F.of F.entries[i]!.id) 0
    let pairs := (Array.range F.entries.size).filter (F.rep.contains F.entries[·]!.id)
    let bad := failing pairs fun i => F.agree F.entries F.rules i (target i)
    if bad.isEmpty then F else hintsFor J n (banned.insertMany ((F.roots bad).map (F.entries[·]!.id)))
      (.ofList ((pairs.filter fun i => i < F.text ∧ !bad.contains i).toList.map fun i => (i, target i)))
/-- Untrusted: for the search, the inputs arrive in their rounds. -/
def paired (l r : List Defining) (equal : List (ℕ × ℕ)) : Hints :=
  let ts := (l.headD default).2.2; let last := ((names ts).map (·.1 + 1)).foldl max 0
  let ops (ds : List Defining) := (ts.foldr (init := (last, ds.foldr (fun q => Ops.define q.1 q.2.1 q.2.2) (.check []))) fun t (now, o) =>
    match ids [t], names [t] with | [i], _ => (now, .send i [] o) | _, [k] => (k.1, (now - k.1).repeat (.draw 0 [] []) o) | _, _ => (now, o)).2
  { (hintsFor { left := ops l, right := ops r, given := (· = ·), print _ := hash, equal } 8 {} {}).toHints with
    place := .ofList ((entriesOf false l ++ entriesOf true r).toList.map (·.id)).zipIdx }
/-- Under both lists of definitions, on the same other arrays, these pairs are equal. -/
def alike (l r : List Defining) (equal : List (ℕ × ℕ)) : Bool := let H := paired l r equal
  let all := entriesOf false l ++ entriesOf true r; let rules := all.map (·.rule H.of); let pairs := H.rep.toList.toArray
  let W := Walk.link ⟨entriesOf false l, entriesOf true r, .ofList (all.toList.flatMap fun e => e.id :: e.reads), {}, 2 ^ 40, []⟩
    (((HashSet.ofList (r.flatMap (ids ·.2.2))).toList.filter (· < 2 ^ 50)).map fun i => (i, i))
  (everywhere all.size fun i => all[i]!.closed (2 ^ 40) ∧ ∀ y ∈ all[i]!.reads, H.rank y ≤ i) &&
    (everywhere pairs.size fun i => H.grounded W all rules pairs[i]!.1 pairs[i]!.2) && equal.all fun q => H.of (joint false q.1) = H.of (joint true q.2)
@[noinline] def awaited (yes : Bool) (t : Task Bool) : Bool := t.get && yes
/-- **The tape computes the other definitions**, whose first are the inputs and whose last is the output. Nothing in these is trusted. -/
def regrouped (data : ℕ → Option Leaf) (file : ℕ → Option Filed) (needs gives other : List Claim) : Bool := (aim needs gives).any fun (g, out, _) =>
    let l := needs.filterMap unequal; let r := other.filterMap unequal
    let shape := HashMap.ofList (l.map fun q => (q.1, tops q.2.1)); let pairs := (out, (r.getLastD default).1) :: g.xs.zip (r.map (·.1))
    let moved := List.map (Claim.reid (reidBy pairs)); let free {α} (f : ℕ → Option α) (i) := if i < 2 ^ 50 ∧ shape[i]? = none then f i else none
    let same := Task.spawn (prio := .dedicated) fun _ => alike l r pairs
    awaited ((rising (2 ^ 50) r ∧ (∀ q ∈ l, shape[q.1]? = some (tops q.2.1) ∧ within shape q.2.2) ∧
      ∀ c ∈ needs.drop (needs.length - 4) ++ gives, (c.pending = [] ∧ names c.terms = []) ∧ within shape c.terms ∧ ∀ i ∈ ids c.terms, i < 2 ^ 50) &&
    [true, false].any (computes (free data) (free file) (r.map (fun q => equal (leaf q.1 q.2.1) q.2.2) ++ moved (needs.drop (needs.length - 4))) (moved gives) 1 ·)) same

variable {τ σ : Leaves Z} {ρ : Coins Z} {shape : HashMap ℕ (List ℕ)} {l r : List Defining}
theorem within_ok {ts} (h : within shape ts) {e} (he : Ok e) : sumT (fun i => shape[i]?.elim (τ i) (clip · (τ i))) e ts ρ = sumT τ e ts ρ := by
  refine congrArg _ (List.map_congr_left fun t a => congrArg _ (sumOver_congr _ he fun e he _ => congrArg _ (List.map_congr_left fun ⟨f, l⟩ b => ?_)))
  have k := List.all_eq_true.1 (List.all_eq_true.1 h t a) _ b
  have one i l (u : shape[i]?.all (Run.inB (List.map Aff.most l))) : shape[i]?.elim (τ i) (clip · (τ i)) (l.map (Aff.val e)) = τ i (l.map (Aff.val e)) := by
    cases v : shape[i]? <;> rw [v] at u; exacts [rfl, clip_in _ (Run.in_most he (Run.inB_iff.1 u))]
  cases f <;> first | rfl | exact one _ _ k | skip
  cases l; exacts [(nomatch k), congrArg (· ^ _) (one _ _ k)]
theorem rising_ok : ∀ {r : List Defining} {n} (τ : Leaves Z), rising n r → ∃ σ : Leaves Z, (∀ i < n, σ i = τ i) ∧ ∀ q ∈ r, σ q.1 = bodyVal σ ρ q.2.1 [] q.2.2
  | [], _, τ, _ => ⟨τ, fun _ _ => rfl, nofun⟩
  | q :: r, n, τ, h => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨σ, a, b⟩ := rising_ok (update τ q.1 (bodyVal τ ρ q.2.1 [] q.2.2)) h.2
    have low i (u : i < q.1) : σ i = τ i := (a i (by omega)).trans (update_of_ne u.ne ..)
    refine ⟨σ, fun i u => low i (by omega), List.forall_mem_cons.2 ⟨(a _ (by omega)).trans ((update_self ..).trans ?_), b⟩⟩
    exact congrArg _ (funext fun _ => sumT_congr _ (fun i u => (low i (h.1.2 i u)).symm) (fun _ _ => rfl) fun _ _ _ _ => rfl)
theorem alike_ok {equal} (h : alike l r equal) : (∀ b, ∀ q ∈ bif b then r else l, closedIn (2 ^ 40) q.2.1 [] q.2.2) ∧ ((∀ q ∈ l, τ q.1 = bodyVal τ ρ q.2.1 [] q.2.2) →
    (∀ q ∈ r, σ q.1 = bodyVal σ ρ q.2.1 [] q.2.2) → (∀ i < 2 ^ 50, σ i = τ i) → ∀ q ∈ equal, τ q.1 = σ q.2) := by
  simp only [alike, Bool.and_eq_true] at h
  generalize paired l r equal = H at h; generalize w : Walk.link _ _ = W at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  replace a i lt := of_decide_eq_true (everywhere_ok a i lt)
  have closed e (m : e ∈ entriesOf false l ++ entriesOf true r) : e.closed (2 ^ 40) := by
    obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem m; have := (a i lt).1; rwa [getElem!_pos _ i lt] at this
  refine ⟨fun b q m => (of_decide_eq_true (closed (.define b q.1 q.2.1 q.2.2) (by cases b <;> simp [entriesOf] <;> exact m))).1, fun u v low q m => ?_⟩
  have k := of_ok (H := H) (s := (bif · then σ else τ)) (ρ := ρ) (W := W) (w ▸ Walk.Holds.link ⟨fun e m => ⟨?_, closed e m, fun x w => ?_⟩, by simp⟩ ?_) (w ▸ rfl) (fun i lt => (a i lt).2) fun q u => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem u
    have := everywhere_ok b i (by simpa using lt); rwa [getElem!_pos _ i (by simpa using lt), List.getElem_toArray] at this
  · have := k (joint false q.1); rw [of_decide_eq_true (List.all_eq_true.1 c q m), k, all_joint, all_joint] at this; exact this.symm
  · simp only [entriesOf, Array.mem_append, List.mem_toArray, List.mem_map] at m
    obtain ⟨q, w, rfl⟩ | ⟨q, w, rfl⟩ := m <;> rw [Entry.id, all_joint]; exacts [u q w, v q w]
  · exact HashSet.mem_ofList.2 (List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨e, Array.mem_toList_iff.2 m, w⟩))
  · exact List.forall_mem_map.2 fun i m => (low i (of_decide_eq_true (List.mem_filter.1 m).2)).symm
theorem regrouped_ok {data file needs gives other now} (h : regrouped data file needs gives other) (hd : ∀ w id, ∀ q ∈ data id, Leaf.Is (Ex.val w) τ id q)
    (hf : ∀ d, ∀ q ∈ file d, q.Is τ d) (met : ∀ c ∈ needs, c.Holds τ ρ now) : ∀ c ∈ gives, c.Holds τ ρ now := fun c m e he ρ ext => by
  simp only [regrouped, awaited, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Task.spawn, List.any_eq_true] at h
  obtain ⟨_, -, same, ⟨rise, shaped, ends⟩, _, -, run⟩ := h
  generalize read : needs.filterMap unequal = l at *
  generalize (HashMap.ofList _ : HashMap ℕ (List ℕ)) = shape, other.filterMap unequal = r at *
  generalize _ :: List.zip _ _ = pairs at *
  replace met c m : Met τ ρ c := fun e he => met c m e he ρ ext
  obtain ⟨σ, low, right⟩ := rising_ok (ρ := ρ) (fun i => shape[i]?.elim (τ i) (clip · (τ i))) rise
  obtain ⟨closed, same⟩ := alike_ok (σ := σ) (ρ := ρ) same
  replace same := same (fun q u => ?_) right low
  · have moved c (m : c ∈ needs.drop (needs.length - 4) ++ gives) e (he : Ok e) : cube (c.reid (reidBy pairs)).pending (sumT σ e (c.reid (reidBy pairs)).terms) ρ = cube c.pending (sumT τ e c.terms) ρ := by
      obtain ⟨⟨a, -⟩, b, d⟩ := ends c m
      simp only [Claim.reid, a, cube, sumT_reid]
      refine (sumT_congr _ (fun i u => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl).trans (within_ok b he)
      rw [comp, reidBy]; cases k : pairs.lookup i; exacts [low i (d i u), (same _ (mem_of_lookup k)).symm]
    have free {α} {f : ℕ → Option α} {i q} (u : q ∈ if i < 2 ^ 50 ∧ shape[i]? = none then f i else none) : q ∈ f i ∧ σ i = τ i :=
      have := Option.ite_none_right_eq_some.1 u; ⟨this.2, by rw [low i this.1.1, this.1.2]; rfl⟩
    refine (moved c (List.mem_append_right _ m) e he).symm.trans (computes_ok (now := 2 ^ 40) run (fun w i q u => ?_) (fun i q u => ?_) ?_ _ (List.mem_map_of_mem m) e he ρ (.refl _ _))
    · have := hd w i q (free u).1; unfold Leaf.Is at *; rwa [(free u).2]
    · have := hf i q (free u).1; unfold Filed.Is at *; rwa [(free u).2]
    refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q u => ?_, List.forall_mem_map.2 fun c u => ?_⟩
    · intro e he ρ' ext
      refine (sumT_equal ..).trans ?_
      rw [val_leaf, right q u, bodyVal_congr (closed true q u) (fun _ _ => rfl) ext, bodyVal_env (closed true q u).2 he]; exact sub_self _
    · have v := List.mem_append_left gives u
      refine (Claim.holds_closed fun k a => ?_).2 fun e he => (moved c v e he).trans (met c (List.mem_of_mem_drop u) e he)
      rw [show names (c.reid _).terms = names c.terms from names_reid .., (ends c v).1.2] at a; cases a
  · obtain ⟨c, v, w⟩ := List.mem_filterMap.1 (read ▸ u)
    obtain ⟨apart, is⟩ := unequal_ok w (met c v)
    rw [(shaped q u).1]
    refine clip_congr fun x fit => ?_
    obtain ⟨e, he, rfl, -⟩ := fit.exists_env apart he
    exact (is e he).trans ((within_ok (shaped q u).2 he).symm.trans ((bodyVal_env (pend := []) (closed false q u).2 he).symm.trans (clip_in _ fit)))
end KL.Tape
