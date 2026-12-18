-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundTrees.lean: in a good log the oracle under a root stays as it is, an accepted opening shows it, and an honest tree has its leaves.
-/
import FaceProof.RoundLeaf

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {X : Bytes → List Dig} {h : Hash} {L H : Log} {shape : TreeShape} {file rest root : Bytes} {qs : List Bytes}

theorem oracleAt_holds (L : Log) (shape : TreeShape) (r : Dig) : shape.Holds (oracleAt L shape r) := by
  rw [oracleAt, oracle_eq]
  refine ⟨by simp, fun leaf m => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
  exact List.takeD_length _ _ _

theorem nodeBelow_preAt (L : Log) (r : Dig) (k n i : ℕ) : nodeBelow (preAt L) r.toNat k n i = (down L r k n i).map BitVec.toNat := by
  induction k generalizing n i with
  | zero => rfl
  | succ k ih =>
    rw [nodeBelow, down, ih, halfUp]
    cases down L r k ((n + 1) / 2) (i / 2) with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.bind_some, preAt_toNat]
      split
      · simp only [Option.map_map, digestAt_eq]; rfl
      · rfl

/-- The digest of leaf i under the root r. -/
def leafDown (L : Log) (shape : TreeShape) (r : Dig) (i : ℕ) : Option Dig :=
  if shape.InFours then
    (down L r (Nat.clog 2 (shape.leaves / 4)) (shape.leaves / 4) (i / 4)).bind fun v => (pre v L).map (Game.digAt · (32 * (i % 4)))
  else down L r (Nat.clog 2 shape.leaves) shape.leaves i

theorem leafBelow_preAt (L : Log) (shape : TreeShape) (r : Dig) (i : ℕ) :
    shape.leafBelow (preAt L) r.toNat i = (leafDown L shape r i).map BitVec.toNat := by
  unfold TreeShape.leafBelow leafDown
  split
  · rw [nodeBelow_preAt]
    cases down L r _ _ _ with
    | none => rfl
    | some v => simp only [Option.map_some, Option.bind_some, preAt_toNat, Option.map_map, digestAt_eq]; rfl
  · exact nodeBelow_preAt ..

theorem leafDown_seen {r v : Dig} {i : ℕ} (m : r ∈ seen X L) (e : leafDown L shape r i = some v) : v ∈ seen X L := by
  unfold leafDown at e
  split at e
  · obtain ⟨w, -, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    exact seen_place (pre_some e3) (digAt_mem (X := X) y (i := i % 4) (by omega))
  · exact down_seen m e

theorem leafDown_stable {r : Dig} (good : Good X H) (s : L <:+ H) (m : r ∈ seen X L) (i : ℕ) :
    leafDown H shape r i = leafDown L shape r i := by
  unfold leafDown
  split
  · rw [good.down_stable s m]
    exact Option.bind_congr fun v e => by rw [good.pre_stable s (down_seen m e)]
  · exact good.down_stable s m ..

theorem oracleAt_eq (L : Log) (shape : TreeShape) (r : Dig) : oracleAt L shape r = (List.range shape.leaves).map fun place =>
    leafAt (preAt L) shape ((leafDown L shape r place).bind (pre · L)) := by
  rw [oracleAt, oracle_eq]
  refine List.map_congr_left fun i _ => ?_
  rw [leafBelow_preAt]
  cases leafDown L shape r i <;> simp

theorem oracleAt_stable {r : Dig} (good : Good X H) (s : L <:+ H) (m : r ∈ seen X L) (ok : shape.Regular) :
    oracleAt H shape r = oracleAt L shape r := by
  rw [oracleAt_eq, oracleAt_eq]
  refine List.map_congr_left fun i _ => ?_
  rw [leafDown_stable good s m]
  cases e : leafDown L shape r i with
  | none => unfold leafAt; cases shape.rule <;> rfl
  | some v =>
    rw [Option.bind_some, Option.bind_some, good.pre_stable s (leafDown_seen m e)]
    cases e' : pre v L with
    | none => unfold leafAt; cases shape.rule <;> rfl
    | some x =>
      obtain ⟨leaves, n, rule, fours⟩ := shape
      cases rule with
      | salted => rfl
      | whole => rfl
      | parts count =>
        simp only [leafAt, Option.map_some]
        rw [List.flatMap_congr]
        intro j hj
        have : j < 8 := lt_of_lt_of_le (List.mem_range.1 hj) ok.1
        rw [digestAt_eq, preAt_toNat, preAt_toNat, good.pre_stable s (seen_place (pre_some e') (digAt_mem x this))]

theorem lookup_of_nodup {i : ℕ} {v : Bytes} : ∀ {l : List (ℕ × Bytes)}, (l.map (·.1)).Nodup → (i, v) ∈ l → l.lookup i = some v
  | (a, b) :: l, n, m => by
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 m with e | m
    · cases e; simp
    · have : (i == a) = false := by
        simpa using fun e : i = a => n.1 (List.mem_map.2 ⟨_, m, e⟩)
      rw [List.lookup_cons, this]
      exact lookup_of_nodup n.2 m

theorem length_lookup_node {i : ℕ} : ∀ {l : List (ℕ × Bytes)}, (∀ e ∈ l, e.2.length = 32) →
    ((l.lookup i).getD (littleEndian 32 0)).length = 32
  | [], _ => rfl
  | (a, b) :: l, n => by
    rw [List.lookup_cons]
    split
    · exact n _ List.mem_cons_self
    · exact length_lookup_node fun e m => n e (List.mem_cons_of_mem _ m)

theorem nodup_places_above : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, e => by simp at e
  | n + 1, a :: l, e => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_places_above n _ ((List.length_filter_le _ _).trans (by simpa using e))⟩

theorem climb_down {top : List (ℕ × Bytes)} (good : Good X H) (ht : ∀ e ∈ top, e.2 = root) :
    ∀ {height width : ℕ} {known : List (ℕ × Bytes)} {file : Bytes} {qs : List Bytes},
      Reading.Does h (climb height width known) file top rest qs → Logged h H qs → (known.map (·.1)).Nodup →
      (∀ d ∈ known, d.2.length = 32) → (∀ d ∈ known, d.1 < width) →
      Silent qs ∧ ∀ d ∈ known, down H (Dig.ofBytes root) height width d.1 = some (Dig.ofBytes d.2)
  | 0, _, _, _, _, run, _, _, _, _ => by
    rw [climb, Reading.does_pure] at run
    obtain ⟨rfl, -, rfl⟩ := run
    exact ⟨silent_nil, fun d m => by rw [ht d m]; rfl⟩
  | height + 1, width, known, _, _, run, logged, once, long, low => by
    rw [climb] at run
    simp only [Reading.does_bind] at run
    obtain ⟨nb, _, q1, _, r1, ⟨above, _, q2, q3, r2, r3, rfl⟩, rfl⟩ := run
    obtain ⟨a1, a2⟩ := does_mapM (P := fun _ (b : ℕ × Bytes) q => b.2.length = 32 ∧ q = []) (fun a _ b _ q e => by
      simp only [Reading.does_bind, Reading.does_pure, Reading.does_read] at e
      obtain ⟨m, _, _, _, ⟨l, -, rfl⟩, ⟨rfl, -, rfl⟩, rfl⟩ := e
      exact ⟨l, rfl⟩) r1
    have all : ∀ e ∈ known ++ nb, e.2.length = 32 := fun e m => (List.mem_append.1 m).elim (long e) fun m =>
      let ⟨_, _, _, _, l, _⟩ := forall₂_right a1 e m; l
    have at_known : ∀ d ∈ known, ((known ++ nb).lookup d.1).getD (littleEndian 32 0) = d.2 := fun d m => by
      rw [List.lookup_append, _root_.FlashProve.Compiler.lookup_of_nodup once (show (d.1, d.2) ∈ known from m)]; rfl
    have len : ∀ j, (((known ++ nb).lookup j).getD (littleEndian 32 0)).length = 32 := fun j => length_lookup_node all
    generalize hN : (fun j => ((known ++ nb).lookup j).getD (littleEndian 32 0)) = node
    have hN' := fun i => congrFun hN i
    simp only [hN'] at r2 at_known len
    obtain ⟨b1, b2⟩ := does_mapM (P := fun p (b : ℕ × Bytes) q => b.1 = p ∧
      if 2 * p + 1 < width then b.2 = (fn h (node (2 * p) ++ node (2 * p + 1))).bytes ∧ q = [node (2 * p) ++ node (2 * p + 1)]
      else b.2 = node (2 * p) ∧ q = []) (fun a _ b _ q e => by
      split at e
      · next z =>
        simp only [Reading.does_bind, Reading.does_pure, Reading.does_liftM, Reading.does_lift, asks_hash, evaluate_hash'] at e
        obtain ⟨m, _, _, _, ⟨rfl, -, rfl⟩, ⟨rfl, -, rfl⟩, rfl⟩ := e
        simp [z]
      · next z =>
        rw [Reading.does_pure] at e
        obtain ⟨rfl, -, rfl⟩ := e
        simp [z]) r2
    rw [logged_append, logged_append] at logged
    have keys := forall₂_map (g := (·.1)) (fun _ _ ⟨_, _, e, _⟩ => e) b1
    obtain ⟨s3, ih⟩ := climb_down good ht r3 logged.2.2 (keys ▸ nodup_places_above _ _ le_rfl)
      (fun d m => by
        obtain ⟨p, -, q, -, -, e⟩ := forall₂_right b1 d m
        split at e
        · rw [e.1, Dig.length_bytes]
        · rw [e.1, len])
      (fun d m => by
        have : d.1 ∈ above.map (·.1) := List.mem_map_of_mem m
        rw [keys, List.mem_eraseDups] at this
        obtain ⟨_, m1, e⟩ := List.mem_map.1 this
        obtain ⟨k, m2, rfl⟩ := List.mem_map.1 m1
        have := low k m2
        omega)
    refine ⟨silent_append.2 ⟨fun y m => ?_, silent_append.2 ⟨fun y m => ?_, s3⟩⟩, fun d m => ?_⟩
    · obtain ⟨_, _, _, ⟨-, -, rfl⟩, m⟩ := a2 y m
      cases m
    · obtain ⟨p, _, _, ⟨-, -, e⟩, m⟩ := b2 y m
      split at e
      · rw [e.2, List.mem_singleton] at m
        rw [m, use_even (by rw [List.length_append, len, len]; omega)]; omega
      · rw [e.2] at m; cases m
    · obtain ⟨b, mb, q, sq, e1, e⟩ := forall₂_left b1 (d.1 / 2)
        (List.mem_eraseDups.2 (List.mem_map.2 ⟨d.1, List.mem_map_of_mem m, rfl⟩))
      rw [← at_known d m]
      refine down_step (h := h) good (fun j _ => len j) (low d m) (e1 ▸ ih b mb) ?_
      split
      · next z =>
        rw [if_pos z] at e
        exact ⟨e.1, logged.2.1 _ (sq (e.2 ▸ List.mem_singleton.2 rfl))⟩
      · next z => rw [if_neg z] at e; exact e.1

theorem checkPaths_down {leaves : ℕ} {digests : List (ℕ × Bytes)} {u : Unit} (good : Good X H)
    (run : Reading.Does h (checkPaths leaves root digests) file u rest qs) (logged : Logged h H qs)
    (once : (digests.map (·.1)).Nodup) (long : ∀ d ∈ digests, d.2.length = 32) :
    Silent qs ∧ ∀ d ∈ digests, d.1 < leaves ∧
      down H (Dig.ofBytes root) (Nat.clog 2 leaves) leaves d.1 = some (Dig.ofBytes d.2) := by
  simp only [checkPaths, Reading.does_bind, Reading.does_guard] at run
  obtain ⟨_, _, _, _, ⟨low, rfl, rfl⟩, ⟨top, _, q, _, r, ⟨ht, rfl, rfl⟩, rfl⟩, rfl⟩ := run
  rw [List.nil_append, List.append_nil] at logged ⊢
  obtain ⟨s, d⟩ := climb_down good ht r logged once long low
  exact ⟨s, fun e m => ⟨low e m, d e m⟩⟩

/-- The four places of a node over four leaves. -/
theorem digAt_fours {node : ℕ → Bytes} (i : ℕ) (long : ∀ j, j / 4 = i / 4 → (node j).length = 32) :
    Game.digAt (node (4 * (i / 4)) ++ node (4 * (i / 4) + 1) ++ node (4 * (i / 4) + 2) ++ node (4 * (i / 4) + 3)) (32 * (i % 4)) =
      Dig.ofBytes (node i) := by
  have a := long (4 * (i / 4)) (by omega)
  have b := long (4 * (i / 4) + 1) (by omega)
  have c := long (4 * (i / 4) + 2) (by omega)
  have d := long (4 * (i / 4) + 3) (by omega)
  have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  unfold Game.digAt
  rcases h with e | e | e | e <;> rw [e]
  · rw [List.drop_zero, List.append_assoc, List.append_assoc, List.take_left' a, show 4 * (i / 4) = i by omega]
  · rw [List.append_assoc, List.append_assoc, List.drop_left' a, List.take_left' b, show 4 * (i / 4) + 1 = i by omega]
  · rw [List.append_assoc, List.drop_left' (by rw [List.length_append, a, b]), List.take_left' c, show 4 * (i / 4) + 2 = i by omega]
  · rw [List.drop_left' (by rw [List.length_append, List.length_append, a, b, c]), List.take_of_length_le d.le,
      show 4 * (i / 4) + 3 = i by omega]

theorem checkLeaves_down {digests : List (ℕ × Bytes)} {u : Unit} (good : Good X H)
    (run : Reading.Does h (shape.checkLeaves root digests) file u rest qs) (logged : Logged h H qs)
    (once : (digests.map (·.1)).Nodup) (long : ∀ d ∈ digests, d.2.length = 32) :
    Silent qs ∧ ∀ d ∈ digests, d.1 < shape.leaves ∧ leafDown H shape (Dig.ofBytes root) d.1 = some (Dig.ofBytes d.2) := by
  unfold TreeShape.checkLeaves at run
  unfold leafDown
  by_cases c : shape.InFours
  swap
  · simp only [if_neg c] at run ⊢
    exact checkPaths_down good run logged once long
  simp only [if_pos c] at run ⊢
  rw [Reading.does_bind] at run
  obtain ⟨above, _, _, q3, run, r3, rfl⟩ := run
  rw [climbFours, Reading.does_bind] at run
  obtain ⟨nb, _, q1, q2, r1, r2, rfl⟩ := run
  obtain ⟨a1, a2⟩ := does_mapM (P := fun _ (b : ℕ × Bytes) q => b.2.length = 32 ∧ q = []) (fun a _ b _ q e => by
    simp only [Reading.does_bind, Reading.does_pure, Reading.does_read] at e
    obtain ⟨m, _, _, _, ⟨l, -, rfl⟩, ⟨rfl, -, rfl⟩, rfl⟩ := e
    exact ⟨l, rfl⟩) r1
  have all : ∀ e ∈ digests ++ nb, e.2.length = 32 := fun e m => (List.mem_append.1 m).elim (long e) fun m =>
    let ⟨_, _, _, _, l, _⟩ := forall₂_right a1 e m; l
  have at_known : ∀ d ∈ digests, ((digests ++ nb).lookup d.1).getD (littleEndian 32 0) = d.2 := fun d m => by
    rw [List.lookup_append, _root_.FlashProve.Compiler.lookup_of_nodup once (show (d.1, d.2) ∈ digests from m)]; rfl
  have len : ∀ j, (((digests ++ nb).lookup j).getD (littleEndian 32 0)).length = 32 := fun j => length_lookup_node all
  generalize hN : (fun j => ((digests ++ nb).lookup j).getD (littleEndian 32 0)) = node
  have hN' := fun i => congrFun hN i
  simp only [hN'] at r2 at_known len
  obtain ⟨b1, b2⟩ := does_mapM (P := fun p (b : ℕ × Bytes) q => b.1 = p ∧
    b.2 = (fn h (node (4 * p) ++ node (4 * p + 1) ++ node (4 * p + 2) ++ node (4 * p + 3))).bytes ∧
    q = [node (4 * p) ++ node (4 * p + 1) ++ node (4 * p + 2) ++ node (4 * p + 3)]) (fun a _ b _ q e => by
    simp only [Reading.does_bind, Reading.does_pure, Reading.does_liftM, Reading.does_lift, asks_hash, evaluate_hash'] at e
    obtain ⟨m, _, _, _, ⟨rfl, -, rfl⟩, ⟨rfl, -, rfl⟩, rfl⟩ := e
    simp) r2
  rw [logged_append, logged_append] at logged
  have keys := forall₂_map (g := (·.1)) (fun _ _ ⟨_, _, e, _⟩ => e) b1
  obtain ⟨s3, ih⟩ := checkPaths_down good r3 logged.2 (keys ▸ nodup_places_above _ _ le_rfl) fun d m => by
    obtain ⟨p, -, q, -, -, e, -⟩ := forall₂_right b1 d m
    rw [e, Dig.length_bytes]
  refine ⟨silent_append.2 ⟨silent_append.2 ⟨fun y m => ?_, fun y m => ?_⟩, s3⟩, fun d m => ?_⟩
  · obtain ⟨_, _, _, ⟨-, -, rfl⟩, m⟩ := a2 y m
    cases m
  · obtain ⟨p, _, _, ⟨-, -, -, rfl⟩, m⟩ := b2 y m
    rw [List.mem_singleton.1 m, use_even (by simp only [List.length_append, len]; omega)]; omega
  · obtain ⟨b, mb, q, sq, e1, e2, rfl⟩ := forall₂_left b1 (d.1 / 4)
      (List.mem_eraseDups.2 (List.mem_map.2 ⟨d.1, List.mem_map_of_mem m, rfl⟩))
    obtain ⟨lt, dn⟩ := ih b mb
    rw [e1] at lt dn
    have := c.2.1
    refine ⟨by omega, ?_⟩
    rw [dn, e2, Dig.ofBytes_bytes, Option.bind_some, good.pre (logged.1.2 _ (sq (List.mem_singleton.2 rfl))), Option.map_some,
      digAt_fours _ fun j _ => len j, at_known d m]

theorem mapM_of_forall₂ {α β γ : Type} {F : α → Option γ} {g : β → γ} : ∀ {l : List α} {r : List β},
    List.Forall₂ (fun a b => F a = some (g b)) l r → l.mapM F = some (r.map g)
  | _, _, .nil => rfl
  | _, _, .cons x t => by rw [List.mapM_cons, x, mapM_of_forall₂ t]; rfl

theorem forall₂_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {r : List β}, List.Forall₂ R l r →
    List.Forall₂ (fun a b => b ∈ r ∧ R a b) l r
  | _, _, .nil => .nil
  | _, _, .cons x t => .cons ⟨List.mem_cons_self, x⟩ ((forall₂_mem t).imp fun _ _ e => ⟨List.mem_cons_of_mem _ e.1, e.2⟩)

theorem opening_oracle {places : List ℕ} {contents : List Bytes} (good : Good X H) (ok : shape.Regular) (once : places.Nodup)
    (run : Reading.Does h (shape.opening root places) file contents rest qs) (logged : Logged h H qs) :
    Silent qs ∧ (places.mapM fun place => (oracleAt H shape (Dig.ofBytes root))[place]?) = some contents := by
  rw [TreeShape.opening] at run
  simp only [Reading.does_bind (x := List.mapM _ _), Reading.does_bind (x := shape.checkLeaves _ _), Reading.does_pure] at run
  obtain ⟨lv, _, q1, _, r1, ⟨_, _, q2, _, r2, ⟨rfl, -, rfl⟩, rfl⟩, rfl⟩ := run
  rw [List.append_nil] at logged ⊢
  rw [logged_append] at logged
  obtain ⟨a1, a2⟩ := does_mapM (P := fun p (b : Bytes × ℕ × Bytes) q => b.2.1 = p ∧ b.1.length = shape.leafLength ∧
      ∃ salt, b.2.2 = (shape.rule.hash p salt b.1).evaluate h ∧ q = asks h (shape.rule.hash p salt b.1)) (fun a _ b _ q e => by
    simp only [Reading.does_bind, Reading.does_pure, Reading.does_read, Reading.does_liftM, Reading.does_lift] at e
    obtain ⟨salt, _, _, _, ⟨-, -, rfl⟩, ⟨c, _, _, _, ⟨l, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨rfl, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e
    exact ⟨rfl, l, salt, rfl, by simp⟩) r1
  have b1 : List.Forall₂ (fun p (b : Bytes × ℕ × Bytes) => b.2.1 = p ∧ ∃ d : Dig, b.2.2 = d.bytes ∧
      leafAt (preAt H) shape (pre d H) = b.1) places lv := a1.imp fun p b ⟨q, sq, e, l, salt, e1, e2⟩ => by
    obtain ⟨-, d, x, y⟩ := leaf_back (place := p) (salt := salt) good ok l fun y m => logged.1 y (sq (e2 ▸ m))
    exact ⟨e, d, e1.trans x, y⟩
  have keys := forall₂_map (g := (·.2.1)) (fun _ _ e => e.1) b1
  obtain ⟨s2, dn⟩ := checkLeaves_down good r2 logged.2 (by rw [List.map_map]; exact keys ▸ once) fun d m => by
    obtain ⟨b, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, -, d, e, -⟩ := forall₂_right b1 b m'
    rw [e, Dig.length_bytes]
  have quiet : Silent q1 := fun y m => by
    obtain ⟨p, b, q, ⟨sq, -, l, salt, -, rfl⟩, m⟩ := a2 y m
    exact (leaf_back good ok l fun y m => logged.1 y (sq m)).1 y m
  refine ⟨silent_append.2 ⟨quiet, s2⟩, mapM_of_forall₂ ((forall₂_mem b1).imp fun p b ⟨m, e, d, e1, e2⟩ => ?_)⟩
  obtain ⟨lt, dn⟩ := dn b.2 (List.mem_map_of_mem m)
  rw [e] at lt dn
  rw [oracleAt_eq, List.getElem?_map, List.getElem?_range lt, Option.map_some, dn, e1, Dig.ofBytes_bytes, Option.bind_some, e2]

theorem levelAbove_spec : ∀ (l : List Bytes), (∀ e ∈ l, e.length = 32) → Logged h H (asks h (levelAbove l)) →
    ((levelAbove l).evaluate h).length = (l.length + 1) / 2 ∧ (∀ e ∈ (levelAbove l).evaluate h, e.length = 32) ∧
    ∀ p, if 2 * p + 1 < l.length then
      ((levelAbove l).evaluate h).getD p [] = (fn h (l.getD (2 * p) [] ++ l.getD (2 * p + 1) [])).bytes ∧
        (l.getD (2 * p) [] ++ l.getD (2 * p + 1) [], fn h (l.getD (2 * p) [] ++ l.getD (2 * p + 1) [])) ∈ H
      else ((levelAbove l).evaluate h).getD p [] = l.getD (2 * p) []
  | [], _, _ => ⟨rfl, fun _ m => (nomatch m), fun p => by simp [levelAbove]⟩
  | [a], long, _ => ⟨by simp [levelAbove], long, fun p => by cases p <;> simp [levelAbove]⟩
  | a :: b :: l, long, logged => by
    simp only [levelAbove, asks_bind, asks_hash, evaluate_bind, evaluate_pure, evaluate_hash', asks_pure, List.append_nil,
      logged_append, logged_cons] at logged ⊢
    obtain ⟨i1, i2, i3⟩ := levelAbove_spec l (fun e m => long e (by simp [m])) logged.2
    refine ⟨by simp only [List.length_cons, i1]; omega, List.forall_mem_cons.2 ⟨Dig.length_bytes _, i2⟩, fun p => ?_⟩
    cases p with
    | zero => simpa using logged.1.1
    | succ p =>
      have := i3 p
      simp only [List.length_cons, show 2 * (p + 1) = 2 * p + 1 + 1 by omega, List.getD_cons_succ, Nat.add_lt_add_iff_right]
      exact this

theorem rootAbove_down (good : Good X H) : ∀ (height : ℕ) (l : List Bytes), l.length ≤ 2 ^ height → (∀ e ∈ l, e.length = 32) →
    Logged h H (asks h (rootAbove height l)) → ((rootAbove height l).evaluate h).length = 32 ∧
      ∀ i < l.length, down H (Dig.ofBytes ((rootAbove height l).evaluate h)) height l.length i = some (Dig.ofBytes (l.getD i []))
  | 0, l, few, long, _ => by
    cases l with
    | nil => exact ⟨rfl, fun _ m => nomatch m⟩
    | cons a l =>
      refine ⟨long a List.mem_cons_self, fun i m => ?_⟩
      obtain rfl : i = 0 := by omega
      rfl
  | height + 1, l, few, long, logged => by
    simp only [rootAbove, asks_bind, evaluate_bind, logged_append] at logged ⊢
    obtain ⟨i1, i2, i3⟩ := levelAbove_spec l long logged.1
    obtain ⟨j1, j2⟩ := rootAbove_down good height _ (by rw [i1]; omega) i2 logged.2
    refine ⟨j1, fun i m => down_step (node := fun j => l.getD j []) good (fun j hj => long _ ?_) m
      (i1 ▸ j2 (i / 2) (by omega)) (i3 (i / 2))⟩
    simp [hj]

theorem levelOfFours_spec : ∀ (l : List Bytes), Logged h H (asks h (levelOfFours l)) →
    ((levelOfFours l).evaluate h).length = l.length / 4 ∧ (∀ e ∈ (levelOfFours l).evaluate h, e.length = 32) ∧
    ∀ p < l.length / 4, let x := l.getD (4 * p) [] ++ l.getD (4 * p + 1) [] ++ l.getD (4 * p + 2) [] ++ l.getD (4 * p + 3) []
      ((levelOfFours l).evaluate h).getD p [] = (fn h x).bytes ∧ (x, fn h x) ∈ H
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => by simp [levelOfFours]
  | a :: b :: c :: d :: l, logged => by
    simp only [levelOfFours, asks_bind, asks_hash, evaluate_bind, evaluate_pure, evaluate_hash', asks_pure, List.append_nil,
      logged_append, logged_cons] at logged ⊢
    obtain ⟨i1, i2, i3⟩ := levelOfFours_spec l logged.2
    refine ⟨by simp only [List.length_cons, i1]; omega, List.forall_mem_cons.2 ⟨Dig.length_bytes _, i2⟩, fun p hp => ?_⟩
    cases p with
    | zero => exact ⟨rfl, logged.1.1⟩
    | succ p =>
      have := i3 p (by simp only [List.length_cons] at hp; omega)
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_right_comm _ 4]
      exact this

/-- The leaves' digests lie under the root that is built over them. -/
theorem above_down (good : Good X H) {l : List Bytes} (hl : l.length = shape.leaves) (long : ∀ e ∈ l, e.length = 32)
    {x : DeterministicOracleAlgorithm Bytes} (hx : x = if shape.InFours then do rootAbove (Nat.clog 2 (shape.leaves / 4)) (← levelOfFours l)
      else rootAbove (Nat.clog 2 shape.leaves) l) (logged : Logged h H (asks h x)) :
    (x.evaluate h).length = 32 ∧ ∀ i < shape.leaves, leafDown H shape (Dig.ofBytes (x.evaluate h)) i = some (Dig.ofBytes (l.getD i [])) := by
  subst hx
  unfold leafDown
  by_cases c : shape.InFours
  swap
  · simp only [if_neg c] at logged ⊢
    simpa only [hl] using rootAbove_down good _ l (hl ▸ Nat.le_pow_clog one_lt_two _) long logged
  simp only [if_pos c, asks_bind, evaluate_bind, logged_append] at logged ⊢
  obtain ⟨i1, i2, i3⟩ := levelOfFours_spec l logged.1
  rw [hl] at i1 i3
  obtain ⟨a, b⟩ := rootAbove_down good _ _ (i1 ▸ Nat.le_pow_clog one_lt_two _) i2 logged.2
  have := c.2.1
  refine ⟨a, fun i m => ?_⟩
  obtain ⟨e1, e2⟩ := i3 (i / 4) (by omega)
  rw [i1] at b
  rw [b (i / 4) (by omega), e1, Dig.ofBytes_bytes, Option.bind_some, good.pre e2, Option.map_some,
    digAt_fours (node := fun j => l.getD j []) i fun j e => long _ (by simp [show j < l.length by omega])]

theorem root_oracle {leaf : ℕ → Bytes × Bytes} (good : Good X H) (ok : shape.Regular)
    (holds : shape.Holds ((List.range shape.leaves).map fun place => (leaf place).2))
    (logged : Logged h H (asks h (shape.root leaf))) :
    ((shape.root leaf).evaluate h).length = 32 ∧
      oracleAt H shape (Dig.ofBytes ((shape.root leaf).evaluate h)) = (List.range shape.leaves).map fun place => (leaf place).2 := by
  rw [TreeShape.root, asks_bind, asks_mapM, evaluate_mapM, logged_append] at logged
  rw [TreeShape.root, evaluate_bind, evaluate_mapM]
  have back := fun p (m : p ∈ List.range shape.leaves) => (leaf_back (place := p) (salt := (leaf p).1) good ok
    (holds.2 _ (List.mem_map_of_mem m)) fun y my => logged.1 y (List.mem_flatMap.2 ⟨p, m, my⟩)).2
  obtain ⟨a, b⟩ := above_down good (by simp) (fun e m => by
    obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨d, e, -⟩ := back p m'
    rw [e, Dig.length_bytes]) rfl logged.2
  refine ⟨a, ?_⟩
  rw [oracleAt_eq]
  refine List.map_congr_left fun p m => ?_
  obtain ⟨d, e, e'⟩ := back p m
  have lt := List.mem_range.1 m
  rw [b p lt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some, e,
    Dig.ofBytes_bytes, Option.bind_some, e']

end FlashProve.Compiler
