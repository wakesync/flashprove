-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartClean.lean: the addresses of the start's log differ and lie in a box.
- addrs_nodup, addrs_below: the addresses of one tree differ, and their numbers lie below their number plus one.
- Spread, release_spread: so do those of a release whose first attempt finds its numbers and is kept.
- log_length_le, Fewer, both_fewer: the log is no longer than the bound on the release's queries.
- cleanStart: the premise of start_under and started (Hide/Twin2/Start), from Honest.Small, at any cut that makes the trimmed Held's first attempts regular, finding
  and kept. It says nothing of the inputs but that none is of the seals' four uses.
-/
import Hide.Twin2.Box
import Hide.Twin2.StartValue
import Hide.Twin2.Dark

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {α β : Type}

/-! ## 1. The addresses of one tree -/

/-- The addresses of a leaf. -/
def leafLocs (rule : LeafRule) (place : ℕ) : List Loc :=
  match rule with
  | .parts count => (List.range count).map (Loc.part place) ++ [.leaf place]
  | _ => [.leaf place]

theorem addrs_eq (shape : TreeShape) : addrs shape =
    (List.range shape.leaves).flatMap (leafLocs shape.rule) ++ (if shape.InFours then (List.range (shape.leaves / 4)).map Loc.four else []) ++
      (List.range (Nat.clog 2 (lowWidth shape))).flatMap fun h =>
        ((List.range (width (lowWidth shape) (h + 1))).filter fun j => 2 * j + 1 < width (lowWidth shape) h).map (Loc.node (h + 1)) := by
  have leaf : ∀ p a b, ((tl default).leafEntries shape.rule p a b).map (·.1) = leafLocs shape.rule p := fun p a b => by
    unfold TL.leafEntries leafLocs; cases shape.rule <;> simp [Function.comp_def]
  simp only [addrs, TL.log, List.map_append, List.map_flatMap, leaf, nodesAt, List.map_map, Function.comp_def, apply_ite (List.map _), TL.fourEntries, List.map_nil]

theorem nodup_flatMap_range {f : ℕ → List β} (n : ℕ) (each : ∀ i, (f i).Nodup) (apart : ∀ i j, i ≠ j → ∀ b ∈ f i, b ∉ f j) : ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => each i, List.Pairwise.imp (fun {i j} ne => ?_) (List.nodup_range (n := n))⟩
  exact fun b hi hj => apart i j ne b hi hj

theorem leafLocs_place {rule : LeafRule} {place : ℕ} {l : Loc} (mem : l ∈ leafLocs rule place) : l = .leaf place ∨ ∃ k, l = .part place k := by
  unfold leafLocs at mem
  cases rule with
  | parts count =>
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 mem; exact .inr ⟨k, rfl⟩
    · exact .inl (List.mem_singleton.1 mem)
  | salted _ _ => exact .inl (List.mem_singleton.1 mem)
  | whole => exact .inl (List.mem_singleton.1 mem)

theorem leafLocs_nodup (rule : LeafRule) (place : ℕ) : (leafLocs rule place).Nodup := by
  unfold leafLocs
  cases rule with
  | parts count =>
    refine List.Nodup.append ((List.nodup_range).map fun a b e => by cases e; rfl) (List.nodup_singleton _) ?_
    intro l m m'
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
    cases List.mem_singleton.1 m'
  | salted _ _ => exact List.nodup_singleton _
  | whole => exact List.nodup_singleton _

/-- **The addresses of a tree differ.** -/
theorem addrs_nodup (shape : TreeShape) : (addrs shape).Nodup := by
  rw [addrs_eq]
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · refine nodup_flatMap_range _ (leafLocs_nodup _) fun i j ne l mi mj => ?_
    rcases leafLocs_place mi with rfl | ⟨k, rfl⟩ <;> rcases leafLocs_place mj with e | ⟨k', e⟩ <;> cases e <;> exact ne rfl
  · split_ifs
    · exact (List.nodup_range).map fun a b e => by cases e; rfl
    · exact List.nodup_nil
  · intro l m m'
    obtain ⟨p, -, m⟩ := List.mem_flatMap.1 m
    split_ifs at m'
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m'
      rcases leafLocs_place m with e | ⟨k, e⟩ <;> cases e
    · cases m'
  · refine nodup_flatMap_range _ (fun h => ((List.nodup_range).filter _).map fun a b e => by cases e; rfl) fun i j ne l mi mj => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 mi
    obtain ⟨b, -, e⟩ := List.mem_map.1 mj
    cases e
    exact ne rfl
  · intro l m m'
    obtain ⟨h, -, m'⟩ := List.mem_flatMap.1 m'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m'
    rcases List.mem_append.1 m with m | m
    · obtain ⟨p, -, m⟩ := List.mem_flatMap.1 m
      rcases leafLocs_place m with e | ⟨k, e⟩ <;> cases e
    · split_ifs at m
      · obtain ⟨j, -, e⟩ := List.mem_map.1 m; cases e
      · cases m

theorem width_le (w : ℕ) : ∀ h, width w h ≤ w
  | 0 => le_rfl
  | h + 1 => by have := width_le w h; simp only [width]; omega

theorem lowWidth_le (shape : TreeShape) : lowWidth shape ≤ shape.leaves := by
  unfold lowWidth; split_ifs
  · exact Nat.div_le_self _ _
  · exact le_rfl

theorem length_le_of_subset {l l' : List β} (nodup : l.Nodup) (sub : ∀ b ∈ l, b ∈ l') : l.length ≤ l'.length :=
  (List.Nodup.subperm nodup sub).length_le

theorem leaves_le (shape : TreeShape) : shape.leaves ≤ (addrs shape).length := by
  have := length_le_of_subset (l := (List.range shape.leaves).map Loc.leaf) (l' := addrs shape) ((List.nodup_range).map fun a b e => by cases e; rfl) fun l m => by
    obtain ⟨p, lt, rfl⟩ := List.mem_map.1 m
    exact leaf_mem (List.mem_range.1 lt)
  simpa using this

/-- All numbers of the place lie below N. -/
def LocBelow (N : ℕ) : Loc → Prop
  | .leaf place => place < N
  | .part place index => place < N ∧ index < N
  | .four index => index < N
  | .node height index => height < N ∧ index < N

/-- **The numbers of a tree's addresses lie below their number, plus one.** -/
theorem addrs_below (shape : TreeShape) {l : Loc} (mem : l ∈ addrs shape) : LocBelow ((addrs shape).length + 1) l := by
  have leaves := leaves_le shape
  have mem' := mem
  rw [addrs_eq] at mem'
  rcases List.mem_append.1 mem' with m | m
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨p, lt, m⟩ := List.mem_flatMap.1 m
      have lt := List.mem_range.1 lt
      unfold leafLocs at m
      cases r : shape.rule with
      | parts count =>
        rw [r] at m
        rcases List.mem_append.1 m with m | m
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
          have count_le := length_le_of_subset (l := (List.range count).map (Loc.part p)) (l' := addrs shape) ((List.nodup_range).map fun a b e => by cases e; rfl) fun l m => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
            exact part_mem lt r (List.mem_range.1 hk)
          have hk := List.mem_range.1 hk
          simp only [List.length_map, List.length_range] at count_le
          exact ⟨by omega, by omega⟩
        · obtain rfl := List.mem_singleton.1 m
          show p < _; omega
      | salted _ _ => rw [r] at m; obtain rfl := List.mem_singleton.1 m; show p < _; omega
      | whole => rw [r] at m; obtain rfl := List.mem_singleton.1 m; show p < _; omega
    · split_ifs at m
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
        have hj := List.mem_range.1 hj
        have := Nat.div_le_self shape.leaves 4
        show j < _; omega
      · cases m
  · obtain ⟨h, hh, m⟩ := List.mem_flatMap.1 m
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    have hh := List.mem_range.1 hh
    have hj := List.mem_range.1 (List.mem_filter.1 hj).1
    have w := width_le (lowWidth shape) (h + 1)
    have lw := lowWidth_le shape
    have clog : Nat.clog 2 (lowWidth shape) ≤ lowWidth shape := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    exact ⟨by omega, by omega⟩

theorem LocBelow.ad {N tree : ℕ} {l : Loc} (below : LocBelow N l) (lt : tree < N) : AdBelow N (l.ad tree) := by
  cases l <;> simp only [LocBelow] at below <;> simp only [Loc.ad, AdBelow] <;> omega

theorem LocBelow.mono {N M : ℕ} (le : N ≤ M) {l : Loc} (below : LocBelow N l) : LocBelow M l := by
  cases l <;> simp only [LocBelow] at below ⊢ <;> omega

theorem ad_injective (tree : ℕ) : Function.Injective (Loc.ad tree) := fun a b e => by
  cases a <;> cases b <;> simp only [Loc.ad] at e <;> cases e <;> rfl

/-! ## 2. Logs whose addresses differ -/

/-- The part of the release in which an address lies. -/
def tag : At → ℕ
  | .anchor _ _ => 0
  | .copy _ _ _ => 1
  | .root _ _ | .roots _ _ => 2
  | .sample _ _ => 3
  | .seal _ _ => 4
  | .commitment _ => 5
  | .proof _ _ (.state _) | .proof _ _ (.cell _ _) | .proof _ _ (.try _ _) => 6
  | .proof _ _ _ => 7

def secretOf : At → ℕ
  | .anchor s _ | .copy s _ _ | .root s _ | .roots s _ | .sample s _ | .seal s _ | .commitment s | .proof s _ _ => s

/-- The addresses of the log differ, belong to a secret, lie in parts lo ≤ · < hi and below N. -/
structure Spread (s N lo hi : ℕ) (log : List (Addr.Entry At)) : Prop where
  nodup : (log.map (·.1)).Nodup
  each : ∀ e ∈ log, lo ≤ tag e.1 ∧ tag e.1 < hi ∧ secretOf e.1 = s ∧ AtBelow N e.1

theorem Spread.append {s N lo mid hi : ℕ} {x y : List (Addr.Entry At)} (a : Spread s N lo mid x) (b : Spread s N mid hi y) (le : lo ≤ mid) (le' : mid ≤ hi) :
    Spread s N lo hi (x ++ y) := by
  refine ⟨?_, fun e m => ?_⟩
  · rw [List.map_append]
    refine List.Nodup.append a.nodup b.nodup fun c m m' => ?_
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 m
    obtain ⟨e', me', q⟩ := List.mem_map.1 m'
    have := (a.each e me).2.1
    have := (b.each e' me').1
    rw [q] at this
    omega
  · rcases List.mem_append.1 m with m | m
    · have := a.each e m; exact ⟨this.1, by omega, this.2.2⟩
    · have := b.each e m; exact ⟨by omega, this.2⟩

theorem Spread.perm {s N lo hi : ℕ} {x y : List (Addr.Entry At)} (p : x.Perm y) (a : Spread s N lo hi y) : Spread s N lo hi x :=
  ⟨(p.map _).nodup_iff.2 a.nodup, fun e m => a.each e (p.subset m)⟩

/-- The log of one tree. -/
theorem lift_spread {s N lo hi tree : ℕ} (i : Ad → At) (inj : Function.Injective i) (t : TL) (shape : TreeShape) (leaf : Leaves)
    (at_ : ∀ l : Loc, lo ≤ tag (i (l.ad tree)) ∧ tag (i (l.ad tree)) < hi ∧ secretOf (i (l.ad tree)) = s) (below : ∀ a, AdBelow N a → AtBelow N (i a))
    (small : (t.log shape leaf).length < N) (lt : tree < N) : Spread s N lo hi (lift i tree (t.log shape leaf)) := by
  have len : (addrs shape).length = (t.log shape leaf).length := by rw [← log_addrs t shape leaf, List.length_map]
  have e : (lift i tree (t.log shape leaf)).map (·.1) = (addrs shape).map fun l => i (l.ad tree) := by
    rw [← log_addrs t shape leaf, lift, List.map_map, List.map_map]; rfl
  refine ⟨?_, fun e' m => ?_⟩
  · rw [e]
    exact (addrs_nodup shape).map (inj.comp (ad_injective tree))
  · have m' : e'.1 ∈ (addrs shape).map fun l => i (l.ad tree) := e ▸ List.mem_map_of_mem m
    obtain ⟨l, ml, q⟩ := List.mem_map.1 m'
    rw [← q]
    exact ⟨(at_ l).1, (at_ l).2.1, (at_ l).2.2, below _ (((addrs_below shape ml).mono (by omega)).ad lt)⟩

/-- Logs side by side, told apart by a number in their addresses. -/
theorem Spread.flatMap {s N lo hi : ℕ} {L : List β} (idx : β → ℕ) (nd : (L.map idx).Nodup) {f : β → List (Addr.Entry At)}
    (each : ∀ b ∈ L, Spread s N lo hi (f b)) (key : At → ℕ) (keyed : ∀ b ∈ L, ∀ e ∈ f b, key e.1 = idx b) : Spread s N lo hi (L.flatMap f) := by
  refine ⟨?_, fun e m => ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun b m => (each b m).nodup, List.Pairwise.imp_of_mem (fun {a b} ma mb ne => ?_) (List.pairwise_map.1 nd)⟩
    intro c hc hc'
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e', me', q⟩ := List.mem_map.1 hc'
    exact ne ((keyed a ma e me).symm.trans ((congrArg key q.symm).trans (keyed b mb e' me')))
  · obtain ⟨b, mb, m⟩ := List.mem_flatMap.1 m
    exact (each b mb).each e m

/-! ## 3. The parts of a release's log -/

section parts

variable {Name Secret : Type} (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) {N : ℕ}

theorem length_le_flatMap {L : List β} {f : β → List α} {b : β} (m : b ∈ L) : (f b).length ≤ (L.flatMap f).length := by
  induction L with
  | nil => cases m
  | cons c rest ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := ih m; omega

theorem anchor_spread (leaf : Leaves) (lt : secret < N) (small : ((TL.of ω (At.anchor secret) 0).log part.anchor.2 leaf).length < N) :
    Spread secret N 0 1 (lift (At.anchor secret) 0 ((TL.of ω (At.anchor secret) 0).log part.anchor.2 leaf)) :=
  lift_spread _ (fun a b e => by cases e; rfl) _ _ _ (fun l => ⟨Nat.zero_le _, Nat.lt_succ_self _, rfl⟩) (fun a h => ⟨lt, h⟩) small (by omega)

theorem seal_spread (leaf : Leaves) (lt : secret < N) (small : ((TL.of ω (At.seal secret) 0).log part.sealShape leaf).length < N) :
    Spread secret N 4 5 (lift (At.seal secret) 0 ((TL.of ω (At.seal secret) 0).log part.sealShape leaf)) :=
  lift_spread _ (fun a b e => by cases e; rfl) _ _ _ (fun l => ⟨le_rfl, Nat.lt_succ_self _, rfl⟩) (fun a h => ⟨lt, h⟩) small (by omega)

theorem copies_spread (leaf : ℕ → Leaves) (lt : secret < N) (copies : part.copies < N)
    (small : ((List.range part.copies).flatMap fun j => lift (At.copy secret (j + 1)) 0 ((TL.of ω (At.copy secret (j + 1)) 0).log part.copy.2 (leaf j))).length < N) :
    Spread secret N 1 2 ((List.range part.copies).flatMap fun j => lift (At.copy secret (j + 1)) 0 ((TL.of ω (At.copy secret (j + 1)) 0).log part.copy.2 (leaf j))) := by
  refine Spread.flatMap id (by rw [List.map_id]; exact List.nodup_range) (fun j m => ?_) (fun | .copy _ c _ => c - 1 | _ => 0) fun j _ e m => ?_
  · have len := length_le_flatMap (f := fun j => lift (At.copy secret (j + 1)) 0 ((TL.of ω (At.copy secret (j + 1)) 0).log part.copy.2 (leaf j))) m
    have hj := List.mem_range.1 m
    refine lift_spread _ (fun a b e => by cases e; rfl) _ _ _ (fun l => ⟨le_rfl, Nat.lt_succ_self _, rfl⟩) (fun a h => ⟨lt, by omega, h⟩) ?_ (by omega)
    have same : (lift (At.copy secret (j + 1)) 0 ((TL.of ω (At.copy secret (j + 1)) 0).log part.copy.2 (leaf j))).length =
        ((TL.of ω (At.copy secret (j + 1)) 0).log part.copy.2 (leaf j)).length := by rw [lift, List.length_map]
    omega
  · obtain ⟨e', -, rfl⟩ := List.mem_map.1 m
    rfl

theorem point_spread (root : Bytes) (lt : secret < N) (one : 1 < N) : Spread secret N 3 4 (Addr.labRun ω (pointA secret part root)).2 := by
  have e : (Addr.labRun ω (pointA secret part root)).2.map (·.1) = [At.sample secret (.state 0), At.sample secret (.cell 0 0)] := rfl
  refine ⟨by rw [e]; simp, fun x m => ?_⟩
  have m' : x.1 ∈ [At.sample secret (.state 0), At.sample secret (.cell 0 0)] := e ▸ List.mem_map_of_mem m
  rcases List.mem_pair.1 m' with q | q <;> rw [q]
  · exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, show 0 < N by omega⟩
  · exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, show 0 < N by omega, show 0 < N by omega⟩

theorem commitment_spread (x : BitString) (d : Digest) (lt : secret < N) : Spread secret N 5 6 [(At.commitment secret, x, d)] :=
  ⟨List.nodup_singleton _, fun e m => by obtain rfl := List.mem_singleton.1 m; exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt⟩⟩

/-- The tree over the copies' roots has the addresses of a tree with so many leaves. -/
def upperShape : TreeShape := { leaves := part.copies, leafLength := 0, rule := .whole }

def upperLoc : Loc → At
  | .leaf place => .root secret (place + 1)
  | l => .roots secret (l.ad 0)

theorem zipIdx_map_snd' {γ : Type} (l : List β) (F : ℕ → γ) : (l.zipIdx.map fun x => F x.2) = (List.range l.length).map F := by
  have : (l.zipIdx.map fun x => F x.2) = (l.zipIdx.map Prod.snd).map F := by rw [List.map_map]; rfl
  rw [this, List.zipIdx_map_snd, List.range_eq_range']

theorem upper_addresses : (upperAt ω secret part).2.map (·.1) = (addrs (upperShape part)).map (upperLoc secret) := by
  have low : lowWidth (upperShape part) = part.copies := by simp [lowWidth, upperShape, TreeShape.InFours]
  have fours : ¬ (upperShape part).InFours := by simp [upperShape, TreeShape.InFours]
  have hashed : ∀ roots : List Bytes, roots.length = part.copies → (roots.zipIdx.map fun root => (Addr.labRun ω (ask (At.root secret (root.2 + 1)) (tagged 21 root.1))).1) =
      levelAt (fun j => digestBytes (ω (At.root secret (j + 1)))) (TL.of ω (At.roots secret) 0).node part.copies 0 := fun roots len => by
    simp only [labRun_ask, levelAt, width, valAt]
    rw [zipIdx_map_snd' roots fun k => digestBytes (ω (At.root secret (k + 1))), len]
  have len : ((List.range part.copies).map fun j => copyRootAt ω secret part (j + 1)).length = part.copies := by simp
  rw [upperAt, upperA, labRun_bind, labRun_mapM]
  simp only [hashed _ len]
  have width0 : (levelAt (fun j => digestBytes (ω (At.root secret (j + 1)))) (TL.of ω (At.roots secret) 0).node part.copies 0).length = part.copies := by simp [levelAt, width]
  rw [width0, labRun_levels, addrs_eq, low, if_neg fours]
  simp only [List.map_append, List.map_flatMap, List.map_map, List.append_nil, labRun_ask, List.map_nil, lift, nodesAt, ← List.range_eq_range']
  congr 1
  simp only [upperShape, leafLocs, List.map_cons, List.map_nil, upperLoc, ← List.map_eq_flatMap]
  rw [zipIdx_map_snd' _ fun k => At.root secret (k + 1), len]

theorem upper_spread (lt : secret < N) (small : (upperAt ω secret part).2.length + 1 < N) : Spread secret N 2 3 (upperAt ω secret part).2 := by
  have e := upper_addresses ω secret part
  have len : (addrs (upperShape part)).length = (upperAt ω secret part).2.length := by
    have := congrArg List.length e
    simpa only [List.length_map] using this.symm
  have inj : Function.Injective (upperLoc secret) := fun a b q => by
    cases a <;> cases b <;> simp only [upperLoc, Loc.ad, At.root.injEq, At.roots.injEq, Ad.part.injEq, Ad.four.injEq, Ad.node.injEq, reduceCtorEq, true_and,
      Nat.add_right_cancel_iff] at q <;> simp only [q]
  refine ⟨by rw [e]; exact (addrs_nodup _).map inj, fun x m => ?_⟩
  have m' : x.1 ∈ (addrs (upperShape part)).map (upperLoc secret) := e ▸ List.mem_map_of_mem m
  obtain ⟨l, ml, q⟩ := List.mem_map.1 m'
  have below := addrs_below _ ml
  rw [← q]
  cases l with
  | leaf p => exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, by simp only [LocBelow] at below; omega⟩
  | part p k => exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, (below.mono (by omega)).ad (by omega)⟩
  | four j => exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, (below.mono (by omega)).ad (by omega)⟩
  | node h j => exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, (below.mono (by omega)).ad (by omega)⟩

variable [DecidableEq Name]

theorem attempt_spread (shows : ℕ → TreeShape → HashCore.Hide.Twin2.Shown) (label : String) (statement : Bytes) (moves : List (Move Name))
    (seen : List (Name × HashCore.Hide.Twin2.Shown)) (lt : secret < N)
    (small : moves.length + (Addr.labRun ω (attemptA (At.proof secret false) shows label statement moves seen)).2.length < N) :
    Spread secret N 6 7 (Addr.labRun ω (attemptA (At.proof secret false) shows label statement moves seen)).2 := by
  rw [attemptA, labRun_bind] at small ⊢
  generalize (Addr.labRun ω (chainA (At.proof secret false) 0 (littleEndian 32 0) label statement)).1 = t at small ⊢
  obtain ⟨l, e, nodup, within⟩ := replay_addresses ω (At.proof secret false) shows moves t seen [] ⟨0, 1, 0, 0⟩ _ le_rfl
  have first : (Addr.labRun ω (chainA (At.proof secret false) 0 (littleEndian 32 0) label statement)).2.map (·.1) = [At.proof secret false (.state 0)] := rfl
  have one : (Addr.labRun ω (chainA (At.proof secret false) 0 (littleEndian 32 0) label statement)).2.length = 1 := rfl
  simp only [List.length_append, one] at small
  have all : ((Addr.labRun ω (chainA (At.proof secret false) 0 (littleEndian 32 0) label statement)).2 ++
      (Addr.labRun ω (replayA (At.proof secret false) shows moves t seen [] ⟨0, 1, 0, 0⟩)).2).map (·.1) = (Ad.state 0 :: l).map (At.proof secret false) := by
    rw [List.map_append, first, e]; rfl
  refine ⟨?_, fun x m => ?_⟩
  · show (List.map _ (_ ++ _)).Nodup
    rw [all]
    refine List.Nodup.map (fun a b q => by cases q; rfl) (List.nodup_cons.2 ⟨fun m => ?_, nodup⟩)
    have := within _ m
    simp only [Ad.Within] at this
    omega
  · have m' : x.1 ∈ (Ad.state 0 :: l).map (At.proof secret false) := all ▸ List.mem_map_of_mem m
    obtain ⟨a, ma, q⟩ := List.mem_map.1 m'
    rw [← q]
    rcases List.mem_cons.1 ma with rfl | ma
    · exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, show 0 < N by omega⟩
    · have w := within a ma
      cases a <;> simp only [Ad.Within] at w
      all_goals exact ⟨le_rfl, Nat.lt_succ_self _, rfl, lt, by simp only [AdBelow]; omega⟩

omit [DecidableEq Name] in
theorem trees_spread (sent : Oracles Name) (lt : secret < N) (few : sent.length ≤ N) (small : (treeLogs ω (At.proof secret false) sent 0).length < N) :
    Spread secret N 7 8 (treeLogs ω (At.proof secret false) sent 0) := by
  rw [treeLogs_eq] at small ⊢
  refine Spread.flatMap Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range') (fun o m => ?_)
    (fun | .proof _ _ (.leaf t _) | .proof _ _ (.part t _ _) | .proof _ _ (.four t _) | .proof _ _ (.node t _ _) => t | _ => 0) fun o _ e m => ?_
  · have len := length_le_flatMap (f := fun o : (Name × TreeShape × Leaves) × ℕ =>
      lift (At.proof secret false) o.2 ((TL.of ω (At.proof secret false) o.2).log o.1.2.1 o.1.2.2)) m
    have ho : o.2 < sent.length := by have := List.mem_zipIdx m; omega
    have same : (lift (At.proof secret false) o.2 ((TL.of ω (At.proof secret false) o.2).log o.1.2.1 o.1.2.2)).length =
        ((TL.of ω (At.proof secret false) o.2).log o.1.2.1 o.1.2.2).length := by rw [lift, List.length_map]
    refine lift_spread _ (fun a b e => by cases e; rfl) _ _ _ (fun l => ?_) (fun a h => ⟨lt, h⟩) (by omega) (by omega)
    cases l <;> exact ⟨le_rfl, Nat.lt_succ_self _, rfl⟩
  · obtain ⟨e', -, rfl⟩ := List.mem_map.1 m
    cases e'.1 <;> rfl

/-- **The addresses of a release's log differ and lie below N**, where the first attempt is kept. -/
theorem release_spread (string : List Bytes) (prover : part.Prover) (hashes : Bytes) (kept : KeptAt ω secret part string prover) (lt : secret < N)
    (copies : part.copies < N) (few : (playAt ω secret part string prover).sent.length ≤ N)
    (small : (playAt ω secret part string prover).moves.length + (Addr.labRun ω (releaseA secret part string hashes prover)).2.length + 1 < N) :
    Spread secret N 0 8 (Addr.labRun ω (releaseA secret part string hashes prover)).2 := by
  have perm := (release_replay ω secret part string prover hashes kept.finds kept.kept).2.2.2.2.2
  have len := perm.length_eq
  simp only [List.length_append, List.length_singleton] at len
  have a : (lift (At.anchor secret) 0 ((TL.of ω (At.anchor secret) 0).log part.anchor.2 (anchorLeaves part string prover))).length =
      ((TL.of ω (At.anchor secret) 0).log part.anchor.2 (anchorLeaves part string prover)).length := by rw [lift, List.length_map]
  have s : (lift (At.seal secret) 0 ((TL.of ω (At.seal secret) 0).log part.sealShape (HashCore.Hide.Twin2.sealLeaves ω secret part string prover))).length =
      ((TL.of ω (At.seal secret) 0).log part.sealShape (HashCore.Hide.Twin2.sealLeaves ω secret part string prover)).length := by rw [lift, List.length_map]
  refine Spread.perm perm ?_
  refine Spread.append (mid := 6) (Spread.append (mid := 5) (Spread.append (mid := 4) (Spread.append (mid := 3) (Spread.append (mid := 2) (Spread.append (mid := 1)
    (anchor_spread ω secret part _ lt (by omega)) (copies_spread ω secret part (fun j => prover.copy string (j + 1)) lt copies (by omega)) (by omega) (by omega))
    (upper_spread ω secret part lt (by omega)) (by omega) (by omega)) (point_spread ω secret part _ lt (by omega)) (by omega) (by omega))
    (seal_spread ω secret part _ lt (by omega)) (by omega) (by omega)) (commitment_spread secret _ _ lt) (by omega) (by omega))
    (Spread.append (mid := 7) (attempt_spread ω secret _ _ _ _ _ lt ?_) (trees_spread ω secret _ lt few (by omega)) (by omega) (by omega)) (by omega) (by omega)
  simp only [proofAt] at len
  omega

end parts

/-! ## 4. The length of the log -/

local notation "Alg" => DeterministicOracleAlgorithm

theorem bound_succ : ∀ {p : Alg α} {n : ℕ}, p.asExperimentStep.QueryBound n → p.asExperimentStep.QueryBound (n + 1)
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query _ _, _ + 1, h => fun d => bound_succ (h d)

theorem log_length_le {A : Type} (ω : A → Digest) : ∀ (p : Addr A α) {n : ℕ}, p.forget.asExperimentStep.QueryBound n → (Addr.labRun ω p).2.length ≤ n
  | .done _, _, _ => Nat.zero_le _
  | .query _ _ _, 0, h => h.elim
  | .query a _ next, _ + 1, h => Nat.succ_le_succ (log_length_le ω (next (ω a)) (h (ω a)))

/-- The first program makes no more queries than the second. -/
def Fewer (p : Alg α) (q : Alg β) : Prop := ∀ n, q.asExperimentStep.QueryBound n → p.asExperimentStep.QueryBound n

theorem Fewer.pure (a : α) (q : Alg β) : Fewer (pure a : Alg α) q := fun _ _ => trivial

theorem Fewer.drop {γ : Type} (h : Hash) {p : Alg γ} {f : α → Alg β} : ∀ a : Alg α, Fewer p (f (a.evaluate h)) → Fewer p (a >>= f)
  | .done _, rest => rest
  | .query _ _, _ => fun n bound => by
    cases n with
    | zero => exact bound.elim
    | succ n => exact bound_succ (Fewer.drop h _ (by assumption) n (bound _))

theorem Fewer.bind {γ : Type} {f : α → Alg β} {g : α → Alg γ} (each : ∀ x, Fewer (g x) (f x)) : ∀ a : Alg α, Fewer (a >>= g) (a >>= f)
  | .done x => each x
  | .query _ next => fun n bound => by
    cases n with
    | zero => exact bound.elim
    | succ n => exact fun d => Fewer.bind each (next d) n (bound d)

theorem given_fewer {Name Secret γ δ : Type} [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) (h : Hash)
    {k : Release Name → Alg γ} {k' : Release Name → Alg δ} (rest : ∀ x, Fewer (k' x) (k x)) :
    Fewer (releaseGiven part string (part.fileHashes.evaluate h) prover >>= k') (part.release string prover >>= k) := by
  haveI := lawful
  simp only [Committed.release, Committed.commitment, releaseGiven, bind_assoc, pure_bind]
  refine Fewer.bind (fun _ => Fewer.bind (fun _ => Fewer.bind (fun _ => Fewer.bind (fun _ => Fewer.bind (fun _ => Fewer.bind (fun _ => ?_) _) _) _) _) _) _
  refine Fewer.drop h _ (Fewer.bind (fun _ => Fewer.drop h _ (Fewer.bind (fun _ => rest _) _)) _)

theorem pelim_fewer {Name Secret γ δ : Type} [DecidableEq Name] (string : List Bytes) (h : Hash) {k : Release Name → Alg γ} {k' : Release Name → Alg δ}
    (rest : ∀ x, Fewer (k' x) (k x)) : ∀ (o : Option (Committed Name Secret)) (f : ∀ part, o = some part → part.Prover),
    Fewer ((o.pelim (pure {}) fun part mem => releaseA 1 part string ((o.elim (pure []) (·.fileHashes)).evaluate h) (f part mem)).forget >>= k')
      ((o.pelim (pure {}) fun part mem => part.release string (f part mem)) >>= k)
  | none, _ => rest _
  | some part, f => by
    show Fewer ((releaseA 1 part string _ (f part rfl)).forget >>= k') _
    rw [forget_releaseA]
    exact given_fewer part string (f part rfl) h rest

theorem both_fewer {Weights Safeguard Verdict γ : Type} (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (h h' : Hash)
    (k : Release protocol.Name × Release protocol.Name → Alg γ) :
    Fewer (bothA protocol committers ((drawString protocol.randomString).evaluate h) ((preOf protocol).evaluate h')).forget (protocol.release committers >>= k) := by
  haveI := lawful
  simp only [bothA, preOf, Protocol.release, forget_bind, forget_pure, forget_releaseA, bind_assoc, pure_bind, evaluate_bind, evaluate_pure]
  exact Fewer.drop h _ (given_fewer _ _ _ h' fun _ => pelim_fewer _ h' (fun _ => Fewer.pure _ _) _ _)

/-! ## 5. The letters of the start -/

theorem pelim_of_eq {γ : Type 1} {o : Option γ} {b : β} {f : ∀ x, o = some x → β} {x : γ} (mem : o = some x) : o.pelim b f = f x mem := by
  subst mem; rfl

section held

variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover)
  {shape : ℕ → TreeShape} (e : shape secret = part.anchor.2)

include e

omit [DecidableEq Name] in
theorem coins_root : digestBytes (coinsOf shape ω secret).root = rootAt ω secret part := by
  rw [rootAt, ← e]; exact digest_in (root_length ..)

omit [DecidableEq Name] in
theorem attemptsAt_held : attemptsAt ω secret part string prover = (prover.held string (coinsOf shape ω secret)).attempts := by
  simp only [attemptsAt, Committed.Prover.held, coins_root ω secret part e]
  rfl

omit [DecidableEq Name] in
theorem givenAt_held : givenAt ω secret part string prover = [(prover.held string (coinsOf shape ω secret)).anchor, (prover.held string (coinsOf shape ω secret)).sealed] := by
  simp only [givenAt, anchorLeaves, HashCore.Hide.Twin2.sealLeaves, Committed.Prover.held, coins_root ω secret part e]
  rfl

theorem playAt_held : playAt ω secret part string prover = heldPlay ω secret (prover.held string (coinsOf shape ω secret)) := by
  rw [playAt, heldPlay, Held.play, attemptsAt_held ω secret part string prover e, givenAt_held ω secret part string prover e]

/-- What Small says of a Held gives KeptAt, where the first attempt finds its numbers and is kept. -/
theorem keptAt_of_held {sizes : ProverSizes} (small : let held := prover.held string (coinsOf shape ω secret)
      held.attempts.Small [held.anchor, held.sealed] sizes ∧ Salted held.anchor ∧ Salted held.sealed ∧ ∀ copy, 1 ≤ copy → copy ≤ held.copies → Salted (held.copy copy))
    (finds : HashCore.Hide.Twin2.Finds ω (At.proof secret false) (heldPlay ω secret (prover.held string (coinsOf shape ω secret))).moves 0)
    (kept : (heldPlay ω secret (prover.held string (coinsOf shape ω secret))).result.2 = true) : KeptAt ω secret part string prover := by
  obtain ⟨attempts, anchor, sealed, copies⟩ := small
  refine ⟨?_, fun copy one le => (copies copy one le).2.2, ⟨_, attemptsAt_held ω secret part string prover e ▸ attempts.2.1⟩,
    playAt_held ω secret part string prover e ▸ finds, playAt_held ω secret part string prover e ▸ kept⟩
  rw [givenAt_held ω secret part string prover e]
  intro o m
  rcases List.mem_pair.1 m with rfl | rfl
  exacts [anchor.2.2, sealed.2.2]

/-- One secret: KeptAt, and the addresses of its log. -/
theorem one_spread {sizes : ProverSizes} {copies : ℕ} (hashes : Bytes) (small : let held := prover.held string (coinsOf shape ω secret)
      held.attempts.Small [held.anchor, held.sealed] sizes ∧ Salted held.anchor ∧ Salted held.sealed ∧ 0 < held.copies ∧ held.copies = copies ∧
        ∀ copy, 1 ≤ copy → copy ≤ held.copies → Salted (held.copy copy))
    (played : Played ω secret (prover.held string (coinsOf shape ω secret)).trim) (lt : secret < 2)
    (len : (Addr.labRun ω (releaseA secret part string hashes prover)).2.length ≤ sizes.start) :
    KeptAt ω secret part string prover ∧
      Spread secret (sizes.moves + sizes.start + sizes.oracles + copies + 2) 0 8 (Addr.labRun ω (releaseA secret part string hashes prover)).2 := by
  obtain ⟨attempts, anchor, sealed, -, count, each⟩ := small
  have same := heldPlay_trim ω secret (held := prover.held string (coinsOf shape ω secret)) attempts.2.1
  have kept := keptAt_of_held ω secret part string prover e ⟨attempts, anchor, sealed, each⟩ (same ▸ played.finds) (same ▸ played.kept)
  obtain ⟨moves, -, oracles⟩ := attempts.2.2 (tossesAt ω (At.proof secret false))
  have play : playAt ω secret part string prover = _ := playAt_held ω secret part string prover e
  have count' : part.copies = copies := count
  refine ⟨kept, release_spread ω secret part string prover hashes kept (by omega) (by omega) ?_ ?_⟩
  · rw [play]; exact le_trans oracles (by omega)
  · rw [play]
    have : (heldPlay ω secret (prover.held string (coinsOf shape ω secret))).moves.length ≤ sizes.moves := moves
    omega

end held

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The bound on the numbers in the start's addresses; the last term makes room for all cells and tries that a regular strategy may name. -/
def startBound (sizes : ProverSizes) (copies : ℕ) : ℕ := sizes.moves + sizes.start + sizes.oracles + copies + 2 + 2 ^ 97

theorem pelim_spread {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (string : List Bytes) (hashes : Bytes) {N : ℕ} :
    ∀ (o : Option (Committed Name Secret)) (f : ∀ part, o = some part → part.Prover),
    (∀ part mem, Spread 1 N 0 8 (Addr.labRun ω (releaseA 1 part string hashes (f part mem))).2) →
    Spread 1 N 0 8 (Addr.labRun ω (o.pelim (pure {}) fun part mem => releaseA 1 part string hashes (f part mem))).2
  | none, _, _ => ⟨List.nodup_nil, fun _ m => nomatch m⟩
  | some part, _, each => each part rfl

/-- **The start's log is clean but for the table**, at any cut that makes the trimmed Held's first attempts regular, finding and kept. -/
theorem cleanStart {admits sizes} (small : honest.Small admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {v : BitString → Option Digest} (quiet : ∀ x, Quiet4 x → v x = none)
    {ok : (At → Digest) → List (Held (protocol honest.first).Name) → Prop} (played : ∀ ω helds, ok ω helds → ∀ entry ∈ helds.zipIdx, Played ω entry.2 entry.1) :
    CleanStart honest (box (startBound sizes (protocol honest.first).model.copies)) v (fun r ω => ok ω (heldOf honest secrets string ω r).1) secrets string := by
  rintro r hr ω hashes ⟨h', rfl⟩ cut
  obtain ⟨h, hstring⟩ := drawn
  obtain ⟨bound, each⟩ := small.offline secrets string (coinsAt honest ω) starts r hr
  have len : (startRun honest secrets string r ((preOf (protocol honest.first)).evaluate h') ω).2.length ≤ sizes.start := by
    refine log_length_le ω _ ?_
    rw [hstring]
    exact both_fewer _ _ h h' _ _ bound
  have plays := played ω _ cut
  simp only [startRun, bothA, labRun_bind, labRun_pure, List.append_nil, List.length_append] at len ⊢
  have first := one_spread ω 0 (protocol honest.first).model string (honest.committers honest.first secrets r).model (shape := anchorShapes (protocol honest.first)) rfl
    ((preOf (protocol honest.first)).evaluate h').1 (each _ List.mem_cons_self)
    (plays (_, 0) (List.mem_zipIdx_iff_getElem?.2 rfl)) (by omega) (by omega)
  have second : ∀ part mem, KeptAt ω 1 part string ((honest.committers honest.first secrets r).safeguard part mem) ∧
      Spread 1 (sizes.moves + sizes.start + sizes.oracles + (protocol honest.first).model.copies + 2) 0 8
        (Addr.labRun ω (releaseA 1 part string ((preOf (protocol honest.first)).evaluate h').2 ((honest.committers honest.first secrets r).safeguard part mem))).2 := by
    intro part mem
    have list : honest.held honest.first secrets string (coinsAt honest ω) r =
        [(honest.committers honest.first secrets r).model.held string (coinsAt honest ω 0),
          ((honest.committers honest.first secrets r).safeguard part mem).held string (coinsAt honest ω 1)] := by
      rw [Honest.held, Protocol.Committers.held]
      exact congrArg _ (pelim_of_eq mem)
    rw [pelim_of_eq mem] at len
    refine one_spread ω 1 part string _ (shape := anchorShapes (protocol honest.first)) (by simp [anchorShapes, mem]) _
      (each _ (by rw [list]; exact List.mem_cons_of_mem _ List.mem_cons_self)) (plays (_, 1) (List.mem_zipIdx_iff_getElem?.2 ?_)) (by omega) (by omega)
    simp only [heldOf, list]
    rfl
  have last := pelim_spread ω string ((preOf (protocol honest.first)).evaluate h').2 _ _ fun part mem => (second part mem).2
  refine ⟨?_, fun e m => ?_, fun e m => ?_⟩
  · rw [List.map_append]
    refine List.Nodup.append first.2.nodup last.nodup fun a m m' => ?_
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    obtain ⟨y, my, q⟩ := List.mem_map.1 m'
    have zero := (first.2.each x mx).2.2.1
    have one := (last.each y my).2.2.1
    rw [q, zero] at one
    cases one
  · rcases List.mem_append.1 m with m | m
    exacts [mem_box ((first.2.each e m).2.2.2.mono (Nat.le_add_right _ _)), mem_box ((last.each e m).2.2.2.mono (Nat.le_add_right _ _))]
  · refine quiet _ ((quiet_both ω string (protocol honest.first) (honest.committers honest.first secrets r) ((preOf (protocol honest.first)).evaluate h') first.1
      fun part mem => (second part mem).1).all e ?_)
    simpa only [bothA, labRun_bind, labRun_pure, List.append_nil] using m

end FlashProve.Compiler.Twin2
