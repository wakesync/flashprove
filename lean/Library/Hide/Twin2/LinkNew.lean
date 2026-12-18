-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkNew.lean: the inputs that a link writes itself are new and differ, but for the start's errors. Over letters first (any law of what is held), then at
Honest.atLink with the commitments' randomness fixed, from HidesLinks.leaves.
About definitions, not programs.
-/
import Hide.Twin2.LinkLaid
import Hide.Twin2.StartGroveOk

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Weights Safeguard Verdict V : Type}

/-! ## 1. The others: roots of copies, first states -/

section others
variable (protocol : Protocol Weights Safeguard Verdict)

/-- The label that an other input holds: of a copy's root, or of the root over the copies; the two secrets in turn. -/
def otherAt (k : ℕ) : At := if k / 2 < protocol.model.copies then addrO (k % 2, some (.copy (k / 2 + 1))) (rootLoc (copyShape protocol (k % 2)))
  else addrO (k % 2, none) (rootLoc (upperShape protocol.model))

theorem otherAt_own (k : ℕ) : linkOwn (otherAt protocol k) ∧ otherAt protocol k ∉ startCoins protocol := by
  unfold otherAt
  split_ifs
  · exact ⟨trivial, by rintro (⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩) <;> cases e⟩
  · generalize rootLoc _ = l
    exact ⟨by cases l <;> trivial, by rintro (⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩) <;> cases l <;> cases e⟩

theorem otherAt_inj {k k' : ℕ} (a : k / 2 ≤ protocol.model.copies) (b : k' / 2 ≤ protocol.model.copies) (e : otherAt protocol k = otherAt protocol k') : k = k' := by
  unfold otherAt at e
  split_ifs at e <;> have := (addrO_inj e).1 <;> simp only [Prod.mk.injEq, Option.some.injEq, Tr.copy.injEq, reduceCtorEq, and_false, and_true] at this <;> omega

variable (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (hashes : Bytes × Bytes) (base : At → Digest)

/-- What stands before the root over the copies in the proof's first statement. -/
def linkHead (v : V) (c : startCoins protocol → Digest) (s : ℕ) : String × Bytes := (partAt protocol s).elim default fun p =>
  (p.2.label, p.2.configuration ++ hashAt hashes s ++ (((helds v (coinsFrom protocol (joinC protocol base c)))[s]?).map fun h => (h.attempts false).1).getD [] ++ HashCore.Hide.Twin2.sealAt base s p.2)

/-- The other input with this number, from its label. -/
def otherIn (v : V) (c : startCoins protocol → Digest) (k : ℕ) (d : Digest) : BitString := if k / 2 < protocol.model.copies then HashCore.Hide.Twin2.bits (tagged 21 (digestBytes d))
  else firstIn (linkHead protocol helds hashes base v c (k % 2)).1 ((linkHead protocol helds hashes base v c (k % 2)).2 ++ digestBytes d)

theorem otherIn_inj (v c k) {d d' : Digest} (e : otherIn protocol helds hashes base v c k d = otherIn protocol helds hashes base v c k d') : d = d' := by
  unfold otherIn at e
  split_ifs at e
  · exact digest_inj (tagged_use (by norm_num) (by norm_num) (bits_inj e)).2
  · exact digest_inj (List.append_cancel_left (List.append_cancel_left (tagged_use (by norm_num) (by norm_num) (bits_inj e)).2))

variable {protocol helds hashes base} {O N n : ℕ} {keys : List HeldKey} {σ₀ : Salts2} {S : Finset At} {z : Drawn V (ℕ × Tr) At}

theorem copyShape_at {s p} (h : p ∈ partAt protocol s) : copyShape protocol s = p.2.copy.2 := by
  unfold partAt at h
  split_ifs at h with a b
  · cases h; exact if_pos a
  · obtain ⟨part, e, rfl⟩ := Option.mem_map.1 h
    rw [copyShape, if_neg a, Option.mem_def.1 e]; rfl
  · cases h

theorem others_eq (pos : 0 < protocol.model.copies) (fits : Fits' protocol helds O N keys hashes n S (joinZ base σ₀ z)) {s : ℕ} (hs : s = 0 ∨ s = 1) :
    ∃ l : List ℕ, l.Nodup ∧ (∀ k ∈ l, k % 2 = s ∧ k / 2 ≤ protocol.model.copies ∧ otherAt protocol k ∈ S) ∧ ownOthersS protocol helds hashes (joinZ base σ₀ z) s =
      l.map fun k => otherIn protocol helds hashes base z.1 (coinsIn _ z.2.2) k (z.2.2 (otherAt protocol k)) := by
  cases hp : partAt protocol s with
  | none => exact ⟨[], .nil, nofun, by simp [ownOthersS, hp]⟩
  | some p =>
    obtain ⟨h, eh, like, -, copies, salted, -⟩ := fits.full s p hp
    have inS := (secret_facts fits hs).1
    have coins := coinsFrom_in protocol fits.pos (joinL linkOwn base z.2.2)
    have cp : ∀ j < protocol.model.copies, 0 < lowWidth p.2.copy.2 := fun j lt => lowWidth_pos (by
      have := (salted (j + 1) (by omega) (by omega)).2.1
      rwa [show (h.copy (j + 1)).2.1 = p.2.copy.2 from congrArg (·.2.1) (like.copy (j + 1) (by omega) (by omega))] at this)
    have up : upperShape p.2 = upperShape protocol.model := by simp only [upperShape, copies]
    have upos : 0 < lowWidth (upperShape protocol.model) := lowWidth_pos pos
    have md : ∀ j, (2 * j + s) % 2 = s ∧ (2 * j + s) / 2 = j := fun j => by omega
    refine ⟨(List.range (protocol.model.copies + 1)).map (2 * · + s), List.nodup_range.map fun a b e => by simpa using e, fun k m => ?_, ?_⟩
    · obtain ⟨j, lt, rfl⟩ := List.mem_map.1 m
      have lt := List.mem_range.1 lt
      refine ⟨(md j).1, by rw [(md j).2]; omega, ?_⟩
      rw [otherAt, (md j).1, (md j).2]
      split_ifs with c
      · refine inS _ (by simp [namesOf, c]) _ ?_ _ (below_mem _ _ 0 le_rfl (width_pos (copyShape_at hp ▸ cp j c) _))
        simp only [shapeO, shapeAt, hp, eh, Option.bind_some, trShape, copyShape_at hp]
        exact if_pos ⟨by omega, by omega⟩
      · refine inS _ (by simp [namesOf]) _ ?_ _ (below_mem _ _ 0 le_rfl (width_pos upos _))
        simp only [shapeO, hp, eh, Option.bind_some, Option.map_some, up]
        rfl
    · rw [List.map_map, List.range_succ, List.map_append]
      simp only [ownOthersS, hp, Option.elim_some, ownOthers, copies]
      refine congrArg₂ _ (List.map_congr_left fun j m => ?_) ?_
      · have c := List.mem_range.1 m
        simp only [Function.comp, otherIn, otherAt, (md j).1, (md j).2, if_pos c, copyRootAt, Nat.add_sub_cancel, copies, copyShape_at hp]
        rw [root_below _ _ (cp j c)]
        refine congrArg (fun d => HashCore.Hide.Twin2.bits (tagged 21 (digestBytes d))) ?_
        show _ = z.2.2 (At.copy s (j + 1) ((below _ _ _ _).ad 0))
        generalize below _ _ _ _ = l
        cases l <;> exact if_pos trivial
      · simp only [List.map_singleton, Function.comp, otherIn, otherAt, (md _).1, (md _).2, lt_irrefl, if_false, linkHead, hp, Option.elim_some]
        have r := root_below (tl fun l => (joinZ base σ₀ z).2.2 (upperLoc s l)) (upperShape p.2) (up ▸ upos)
        rw [get_tl] at r
        rw [upper_run, show top _ = _ from r, up, ← coins_join, coins,
          show HashCore.Hide.Twin2.sealAt (joinZ base σ₀ z).2.2 s p.2 = HashCore.Hide.Twin2.sealAt base s p.2 from congrArg (TL.root · _) (of_same 0 fun _ => if_neg id)]
        have own : (joinZ base σ₀ z).2.2 (upperLoc s (rootLoc (upperShape protocol.model))) = z.2.2 (upperLoc s (rootLoc (upperShape protocol.model))) := by
          generalize rootLoc _ = l
          cases l <;> exact if_pos trivial
        rw [show below _ _ _ _ = rootLoc (upperShape protocol.model) from rfl, own]
        rfl

variable {p : PMF V} {l : List ((ℕ × Tr) × ℕ)} {E : Set (Drawn V (ℕ × Tr) At)}

theorem others_new (pos : 0 < protocol.model.copies) (fits : ∀ z ∈ E, Twin.drawn p l S z ≠ 0 → Fits' protocol helds O N keys hashes n S (joinZ base σ₀ z)) (x : BitString) :
    eventProbability (Twin.drawn p l S) {z | z ∈ E ∧ x ∈ (linkLayout protocol helds O N keys hashes base σ₀).others z} ≤ (2 * (protocol.model.copies + 1) : ℕ) * ((1 : ℕ) / 2 ^ 256) := by
  refine event_cover _ _ (fun k => {z | otherAt protocol k ∈ S ∧ x = otherIn protocol helds hashes base z.1 (coinsIn _ z.2.2) k (z.2.2 (otherAt protocol k))}) (fun z m nz => ?_) fun k _ => ?_
  · have one : ∀ s, s = 0 ∨ s = 1 → x ∈ ownOthersS protocol helds hashes (joinZ base σ₀ z) s → ∃ k < 2 * (protocol.model.copies + 1), otherAt protocol k ∈ S ∧
        x = otherIn protocol helds hashes base z.1 (coinsIn _ z.2.2) k (z.2.2 (otherAt protocol k)) := fun s hs h => by
      obtain ⟨l, -, each, e⟩ := others_eq pos (fits z m.1 nz) hs
      obtain ⟨k, a, rfl⟩ := List.mem_map.1 (e ▸ h)
      exact ⟨k, by have := (each k a).2.1; omega, (each k a).2.2, rfl⟩
    exact (List.mem_append.1 m.2).elim (one 0 (.inl rfl)) (one 1 (.inr rfl))
  · rw [drawn_assoc]
    refine labels_new (C := startCoins protocol) (fun _ _ _ => otherAt protocol k) 1
      (fun w c => if h : ∃ d, x = otherIn protocol helds hashes base w.1 c k d then some (digestBytes h.choose) else none) fun w m _ => ⟨0, Nat.one_pos, m.1, (otherAt_own protocol k).2, ?_⟩
    have ex : ∃ d, x = otherIn protocol helds hashes base w.1.1 (coinsIn _ w.2) k d := ⟨_, m.2⟩
    rw [dif_pos ex, otherIn_inj _ _ _ _ _ _ _ (ex.choose_spec.symm.trans m.2)]

theorem others_apart (pos : 0 < protocol.model.copies) (fits : ∀ z ∈ E, Twin.drawn p l S z ≠ 0 → Fits' protocol helds O N keys hashes n S (joinZ base σ₀ z)) :
    eventProbability (Twin.drawn p l S) {z | z ∈ E ∧ ¬ ((linkLayout protocol helds O N keys hashes base σ₀).others z).Nodup} ≤
      (2 * (protocol.model.copies + 1) : ℕ) * ((2 * (protocol.model.copies + 1) : ℕ) * ((1 : ℕ) / 2 ^ 256)) := by
  refine event_cover _ (2 * (protocol.model.copies + 1)) (fun k => {z | ∃ k' < 2 * (protocol.model.copies + 1), k ≠ k' ∧ k / 2 ≤ protocol.model.copies ∧ otherAt protocol k' ∈ S ∧
    otherIn protocol helds hashes base z.1 (coinsIn _ z.2.2) k (z.2.2 (otherAt protocol k)) = otherIn protocol helds hashes base z.1 (coinsIn _ z.2.2) k' (z.2.2 (otherAt protocol k'))})
    (fun z m nz => ?_) fun k _ => ?_
  · obtain ⟨l0, n0, f0, e0⟩ := others_eq pos (fits z m.1 nz) (.inl rfl : (0 : ℕ) = 0 ∨ (0 : ℕ) = 1)
    obtain ⟨l1, n1, f1, e1⟩ := others_eq pos (fits z m.1 nz) (.inr rfl : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1)
    have dup := m.2
    simp only [linkLayout] at dup
    rw [e0, e1, ← List.map_append] at dup
    have nd : (l0 ++ l1).Nodup := List.nodup_append.2 ⟨n0, n1, fun a ma b mb e => by have := (f0 a ma).1; have := (f1 b mb).1; omega⟩
    have all : ∀ k ∈ l0 ++ l1, k / 2 ≤ protocol.model.copies ∧ otherAt protocol k ∈ S := fun k m => (List.mem_append.1 m).elim (fun m => (f0 k m).2) fun m => (f1 k m).2
    obtain ⟨k, a, k', a', ne, e⟩ := pair_of_dup nd dup
    exact ⟨k, by have := (all k a).1; omega, k', by have := (all k' a').1; omega, ne, (all k a).1, (all k' a').2, e⟩
  · refine event_cover _ _ (fun k' => {z : Drawn V (ℕ × Tr) At | k ≠ k' ∧ k / 2 ≤ protocol.model.copies ∧ otherAt protocol k' ∈ S ∧
      otherIn protocol helds hashes base z.1 (coinsIn _ z.2.2) k (z.2.2 (otherAt protocol k)) = otherIn protocol helds hashes base z.1 (coinsIn _ z.2.2) k' (z.2.2 (otherAt protocol k'))})
      (fun _ m _ => m.imp fun _ h => ⟨h.1, h.2⟩) fun k' lt => ?_
    rw [drawn_assoc]
    refine labels_new (C := startCoins protocol ∪ {otherAt protocol k}) (fun _ _ _ => otherAt protocol k') 1
      (fun w c => if h : ∃ d, otherIn protocol helds hashes base w.1 (fun a => c ⟨a.1, .inl a.2⟩) k (c ⟨_, .inr rfl⟩) = otherIn protocol helds hashes base w.1 (fun a => c ⟨a.1, .inl a.2⟩) k' d
        then some (digestBytes h.choose) else none) fun w m _ => ⟨0, Nat.one_pos, m.2.2.1, fun c => c.elim (otherAt_own protocol k').2 fun c => m.1 (otherAt_inj protocol m.2.1 (by omega) c.symm), ?_⟩
    have ex : ∃ d, otherIn protocol helds hashes base w.1.1 (coinsIn _ w.2) k (w.2 (otherAt protocol k)) = otherIn protocol helds hashes base w.1.1 (coinsIn _ w.2) k' d := ⟨_, m.2.2.2⟩
    exact (dif_pos ex).trans (congrArg (fun d => some (digestBytes d)) (otherIn_inj _ _ _ _ _ _ _ (ex.choose_spec.symm.trans m.2.2.2)))

end others

/-! ## 2. The grove, over letters -/

section grove
variable {protocol : Protocol Weights Safeguard Verdict} {helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)} {p : PMF V} {O : ℕ} {keys : List HeldKey} {base : At → Digest} {δ : ℝ≥0∞}

/-- What the link's grove asks of what is held: each tree's form, and Unguessable's new and apart at the coins that keep roots and points. -/
structure LinkHeld (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (p : PMF V) (O : ℕ) (base : At → Digest) (δ : ℝ≥0∞) : Prop where
  cases : ∀ v, p v ≠ 0 → ∀ coins t sh, shapeAt protocol (helds v coins) coins t = some sh →
    (t.1 = 0 ∨ t.1 = 1) ∧ ∃ held, (helds v coins)[t.1]? = some held ∧ Sends O (held.play (coins t.1).tosses) ∧
      sh.Carries (trLeaves held (coins t.1).tosses t.2) ∧ ((∃ k, t.2 = .proof k ∧ ∃ o ∈ (held.play (coins t.1).tosses).sent[k]?, sh = o.2.1) ∨
        sh.rule.saltLength ≠ 0 ∧ (t.2 = .anchor ∧ sh = anchorShapes protocol t.1 ∨ t.2 = .seal ∧ sh.leaves = 1 ∨ ∃ c ≤ protocol.model.copies, t.2 = .copy c))
  new : ∀ c (y : ℕ × ℕ × ℕ × ℕ) b, let coins := coinsFrom protocol (joinC protocol base c)
    eventProbability p {v | (∀ entry ∈ (helds v coins).zipIdx, (entry.1.play (coins entry.2).tosses).result.2 = true) ∧
      (((helds v coins)[y.1]?).map (Held.play · (coins y.1).tosses)).bind (Play.part · y.2) = some b} ≤ δ
  apart : ∀ c (y y' : ℕ × ℕ × ℕ × ℕ), y ≠ y' → let coins := coinsFrom protocol (joinC protocol base c)
    eventProbability p {v | (∀ entry ∈ (helds v coins).zipIdx, (entry.1.play (coins entry.2).tosses).result.2 = true) ∧
      (((helds v coins)[y.1]?).map (Held.play · (coins y.1).tosses)).bind (Play.part · y.2) ≠ none ∧
      (((helds v coins)[y.1]?).map (Held.play · (coins y.1).tosses)).bind (Play.part · y.2) = (((helds v coins)[y'.1]?).map (Held.play · (coins y'.1).tosses)).bind (Play.part · y'.2)} ≤ δ

theorem linkGrove_ok (h : LinkHeld protocol helds p O base δ) (covers : Covers keys protocol.model.copies O) (N : ℕ) :
    (linkGrove protocol helds O N base).Ok p (startKeys keys) (linkTrees protocol.model.copies O) (startPos O N) N δ := by
  have part : ∀ r c y b, p r ≠ 0 → (linkGrove protocol helds O N base).Part r c y b →
      ∃ k sh, y.1.2 = .proof k ∧ (y.1.1 = 0 ∨ y.1.1 = 1) ∧ k < O ∧ shapeAt _ (helds r (coinsFrom _ (joinC protocol base c))) (coinsFrom _ (joinC protocol base c)) y.1 = some sh ∧ sh.Regular ∧
        (∃ d, Twin.Bare (sh, ∅) d y.2.1 y.2.2 b) ∧
        (((helds r (coinsFrom _ (joinC protocol base c)))[y.1.1]?).map (Held.play · (coinsFrom _ (joinC protocol base c) y.1.1).tosses)).bind (Play.part · (k, y.2)) = some b := by
    rintro r c ⟨⟨s, t⟩, q, j⟩ b z ⟨sh, hs, bare⟩
    obtain ⟨two, held, hh, sends, ca, ⟨k, rfl, o, ho, rfl⟩ | ⟨salt, -⟩⟩ := h.cases r z _ _ _ hs
    · refine ⟨k, _, rfl, two, (List.getElem?_eq_some_iff.1 ho).1.trans_le sends.few, hs, ca.1, ⟨_, bare⟩, ?_⟩
      rw [hh]
      refine bare_play ho (sends.carries o (List.mem_of_getElem? ho)) ?_
      have e : (linkGrove protocol helds O N base).content r c (s, .proof k) = contentOf (held.play (coinsFrom _ (joinC protocol base c) s).tosses) k := funext fun _ => by
        simp only [linkGrove, startGrove, hh, Option.elim_some, trLeaves, contentOf, Option.mem_def.1 ho, Option.map_some, Option.getD_some]
      exact e ▸ bare
    · rcases bare.2.2 with ⟨r', -⟩ | ⟨_, r', -⟩ <;> exact absurd (by rw [show sh.rule = _ from r']; rfl) salt
  refine ⟨(startTrees_nodup ..).sublist (linkTrees_sub ..), fun r c z k => le_trans ?_ k.2, fun r c z k t sh hs => ?_, fun r c y b z k h' => ?_, fun c y b => ?_, fun c y y' ne => ?_⟩
  · refine le_trans ?_ (((((linkTrees_sub ..).map _).trans (trees_sub ..)).map _).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [List.map_map]
    refine List.sum_le_sum fun t _ => ?_
    simp only [linkGrove, startGrove, Function.comp, shapeO]
    cases shapeAt _ _ _ t with
    | none => exact le_rfl
    | some sh => exact HashCore.Hide.Twin2.leaves_le sh
  · obtain ⟨two, held, hh, sends, ca, kind⟩ := h.cases r z _ _ _ hs
    refine ⟨ca.2.1, fun q a r' => ?_, fun q a salt => ?_⟩
    · have reg := ca.1
      simp only [linkGrove, startGrove, hh, Option.elim_some, ca.2.2.2 q a]
      simpa only [TreeShape.Regular, r'] using reg
    · have lt := a.trans_le ca.2.1
      obtain ⟨s, t⟩ := t
      rcases kind with ⟨k, rfl, o, ho, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, one⟩ | ⟨n, le, rfl⟩⟩
      · exact key_mem two (covers.proof k ((List.getElem?_eq_some_iff.1 ho).1.trans_le sends.few) q lt)
      · exact key_mem two (covers.anchor q lt)
      · obtain rfl : q = 0 := by omega
        exact key_mem two covers.sealed
      · exact key_mem two (covers.copy n le q lt)
  · obtain ⟨n, sh, e, two, lt, hs, reg, ⟨d, bare⟩, -⟩ := part r c y b z h'
    obtain ⟨⟨s, t⟩, q⟩ := y
    obtain rfl : t = .proof n := e
    refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(s, n), Finset.mem_product.2 ⟨Finset.mem_range.2 (by rcases two with e | e <;> simp only at e <;> omega), Finset.mem_range.2 lt⟩, rfl⟩,
      bare_spots (s := (sh, ∅)) reg (le_trans ?_ k.2) bare⟩
    have m : ((s, some (.proof n)) : Nm) ∈ startNames protocol.model.copies O := by
      rcases two with e | e <;> simp only at e <;> subst e <;> simp [startNames, namesOf, lt]
    refine le_trans ?_ (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem m))
    rw [shapeO, hs]; rfl
  · cases e : y.1.2 with
    | proof n =>
      refine (event_support _ fun r z h' => ?_).trans (h.new c (y.1.1, n, y.2) b)
      obtain ⟨n', _, e', -, -, -, -, -, f⟩ := part r c y b z h'.2
      obtain rfl : n' = n := by rw [e] at e'; injection e' with e'; exact e'.symm
      exact ⟨h'.1.1, f⟩
    | _ =>
      refine (event_support (F := ∅) _ fun r z h' => ?_).trans (by simp [eventProbability])
      obtain ⟨_, _, e', -⟩ := part r c y b z h'.2
      rw [e] at e'; cases e'
  · by_cases both : ∃ n n', y.1.2 = .proof n ∧ y'.1.2 = .proof n'
    · obtain ⟨n, n', e, e'⟩ := both
      refine (event_support _ fun r z h' => ?_).trans (h.apart c (y.1.1, n, y.2) (y'.1.1, n', y'.2) fun q => ne ?_)
      · obtain ⟨k, b, g, g'⟩ := h'
        obtain ⟨m, _, a, -, -, -, -, -, f⟩ := part r c y b z g
        obtain ⟨m', _, a', -, -, -, -, -, f'⟩ := part r c y' b z g'
        obtain rfl : m = n := by rw [e] at a; injection a with a; exact a.symm
        obtain rfl : m' = n' := by rw [e'] at a'; injection a' with a'; exact a'.symm
        exact ⟨k.1, fun q => Option.some_ne_none _ (f.symm.trans q), f.trans f'.symm⟩
      · simp only [Prod.mk.injEq] at q
        exact Prod.ext (Prod.ext q.1 (by rw [e, e', q.2.1])) q.2.2
    · refine (event_support (F := ∅) _ fun r z h' => ?_).trans (by simp [eventProbability])
      obtain ⟨-, b, g, g'⟩ := h'
      obtain ⟨m, _, a, -⟩ := part r c y b z g
      obtain ⟨m', _, a', -⟩ := part r c y' b z g'
      exact both ⟨m, m', a, a'⟩

/-! ## 3. The bounds -/

variable {N n : ℕ} {hashes : Bytes × Bytes} {σ₀ : Salts2} {S : Finset At} {E : Set (Drawn V (ℕ × Tr) At)}

/-- The inputs that the link writes itself. -/
def linkInputs (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (keys : List HeldKey) (hashes : Bytes × Bytes) (base : At → Digest) (σ₀ : Salts2)
    (z : Drawn V (ℕ × Tr) At) : List BitString :=
  ((labRun (joinL linkOwn base z.2.2) (bothHeld protocol (saltedAt' protocol helds keys (joinZ base σ₀ z)) hashes)).2.filter fun e => linkOwn e.1).map (·.2.1)

/-- Where the release at the joined draws fits and is laid out. -/
def LinkFits (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (O N n : ℕ) (keys : List HeldKey) (hashes : Bytes × Bytes) (base : At → Digest)
    (σ₀ : Salts2) (S : Finset At) (z : Drawn V (ℕ × Tr) At) : Prop :=
  Fits' protocol helds O N keys hashes n S (joinZ base σ₀ z) ∧ ∃ m inputs, (startLayout protocol helds protocol.model.copies O N keys hashes).At (startTrees protocol.model.copies O) S N m inputs (joinZ base σ₀ z)

variable (h : LinkHeld protocol helds p O base δ) (covers : Covers keys protocol.model.copies O) (pos : 0 < protocol.model.copies)
  (fits : ∀ z ∈ E, Twin.drawn p (startKeys keys) S z ≠ 0 → LinkFits protocol helds O N n keys hashes base σ₀ S z)
include h covers pos fits

/-- **A given string is rarely an input of the link.** -/
theorem link_new (x : BitString) : eventProbability (Twin.drawn p (startKeys keys) S) {z | z ∈ E ∧ x ∈ linkInputs protocol helds keys hashes base σ₀ z} ≤
    startNew protocol.model.copies (2 * (n + 2)) (startTrees protocol.model.copies O).length (startPos O N).card N δ := by
  refine (file_new (linkLayout protocol helds O N keys hashes base σ₀) _ (linkGrove_ok h covers N) (fun z m nz => (fits z m nz).2.elim fun _ w => w.elim fun _ w => link_laid (fits z m nz).1 w) x).trans ?_
  have t := (linkTrees_sub protocol.model.copies O).length_le
  refine (add_le_add (others_new pos (fun z m nz => (fits z m nz).1) x) le_rfl).trans ?_
  rw [startNew, Nat.cast_one, mul_one_div]
  gcongr <;> omega

/-- **Two inputs of the link rarely meet.** -/
theorem link_apart : eventProbability (Twin.drawn p (startKeys keys) S) {z | z ∈ E ∧ ¬ (linkInputs protocol helds keys hashes base σ₀ z).Nodup} ≤
    startApart protocol.model.copies (2 * (n + 2)) (startTrees protocol.model.copies O).length (startPos O N).card N δ := by
  refine (file_apart (linkLayout protocol helds O N keys hashes base σ₀) _ (linkGrove_ok h covers N) fun z m nz => (fits z m nz).2.elim fun _ w => w.elim fun _ w => link_laid (fits z m nz).1 w).trans ?_
  have t := (linkTrees_sub protocol.model.copies O).length_le
  refine (add_le_add (others_apart pos fun z m nz => (fits z m nz).1) le_rfl).trans ?_
  rw [startApart, Nat.cast_one, mul_one_div, ← mul_div_assoc, ← Nat.cast_mul]
  gcongr <;> omega

omit pos in
/-- **The uses of the link's inputs**: none is 9, and all are quiet. -/
theorem link_uses {z} (m : z ∈ E) (nz : Twin.drawn p (startKeys keys) S z ≠ 0) : ∀ x ∈ linkInputs protocol helds keys hashes base σ₀ z,
    Quiet4 x ∧ ∀ b, x ≠ HashCore.Hide.Twin2.bits (tagged 9 b) := by
  obtain ⟨f, _, _, w⟩ := fits z m nz
  have a := link_laid f w
  have oth : ∀ x ∈ (linkLayout protocol helds O N keys hashes base σ₀).others z, ∃ u ∈ [2, 21], ∃ b, x = HashCore.Hide.Twin2.bits (tagged u b) := fun x mx => by
    have one : ∀ s, x ∈ ownOthersS protocol helds hashes (joinZ base σ₀ z) s → ∃ u ∈ [2, 21], ∃ b, x = HashCore.Hide.Twin2.bits (tagged u b) := fun s mx => by
      unfold ownOthersS at mx
      cases hp : partAt protocol s with
      | none => simp [hp] at mx
      | some q =>
        rw [hp, Option.elim_some] at mx
        rcases List.mem_append.1 mx with mx | mx
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 mx; exact ⟨21, by simp, _, rfl⟩
        · exact ⟨2, by simp, _, List.mem_singleton.1 mx⟩
    exact (List.mem_append.1 mx).elim (one 0) (one 1)
  intro x mx
  refine ⟨laid_quiet (linkGrove_ok h covers N) nz a (fun y my => ?_) x mx, fun b e => ?_⟩
  · obtain ⟨u, hu, c, rfl⟩ := oth y my
    exact quiet_tagged (by simp at hu; omega) (by simp at hu ⊢; omega) c
  · subst e
    have no : ∀ {w : ℕ} {c : Bytes}, w < 128 → w ≠ 9 → HashCore.Hide.Twin2.bits (tagged 9 b) ≠ HashCore.Hide.Twin2.bits (tagged w c) := fun lt ne e =>
      ne (tagged_use (by norm_num) lt (bits_inj e)).1.symm
    have mx := a.perm.subset mx
    simp only [List.mem_append] at mx
    rcases mx with ((mx | mx) | mx) | mx
    · obtain ⟨u, hu, c, e⟩ := oth _ mx
      exact no (by simp at hu; omega) (by simp at hu; omega) e
    · obtain ⟨_, -, -, -, o⟩ := a.owned _ mx
      rw [owner_other (by norm_num) (by simp [stateUses])] at o
      cases o
    · rcases fixed_form (linkGrove_ok h covers N) nz a.kept mx with ⟨c, ev, e⟩ | ⟨w, hw, c, e⟩
      · exact tagged_even ev (bits_inj e)
      · exact no (by simp at hw; omega) (by simp at hw; omega) e
    · obtain ⟨y, -, e⟩ := List.mem_map.1 mx
      obtain ⟨c, ev, f | f⟩ := y.2.input_form y.1.1 (tl fun l => z.2.2 (y.1.2 l))
      · exact tagged_even ev (bits_inj (e.symm.trans f))
      · exact no (by norm_num) (by norm_num) (e.symm.trans f)

end grove

/-! ## 4. At a link -/

section at_
variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}
  {later : LinkStrategies protocol Secrets Tape} {leak admits bounds sizes} {secrets : Secrets} {string : List Bytes}

theorem link_drawn (n : ℕ) {r : T.Randomness} (hr : r ∈ (lawOf honest.sample).support) {v : T.Randomness × later.Fresh} (nz : ((lawOf later.draw).map (r, ·)) v ≠ 0) :
    v ∈ (lawOf (honest.atLink later n).sample).support := by
  obtain ⟨fresh, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show v ∈ PMF.support _ from nz)
  show _ ∈ (lawOf (honest.sample.bind fun a => later.draw.bind fun b => .done (a, b))).support
  rw [lawOf_then]
  refine (PMF.mem_support_bind_iff ..).2 ⟨r, hr, ?_⟩
  rw [lawOf_then]
  exact (PMF.mem_support_bind_iff ..).2 ⟨fresh, m, (PMF.mem_support_pure_iff ..).2 rfl⟩

/-- **The premises at link n**, the commitments' randomness fixed and the setup's proofs kept at the kept labels. -/
theorem linkHeld_at {hides : honest.Hides leak admits bounds} {count opens n : ℕ} (links : honest.HidesLinks later hides count opens) (form : honest.FormLinks later count admits sizes)
    (inside : n ∈ Set.Icc 1 count) (starts : honest.Starts secrets string) {r : T.Randomness} (hr : r ∈ (lawOf honest.sample).support) {base : At → Digest}
    (pos : ∀ s, 0 < lowWidth (anchorShapes (later.after honest.first) s)) (kept : honest.KeptOffline honest.first secrets string (coinsOf (anchorShapes (later.after honest.first)) base) r) :
    LinkHeld (later.after honest.first) (heldsOf (honest.atLink later n) secrets string) ((lawOf later.draw).map (r, ·)) sizes.oracles base bounds.guess := by
  have before : ∀ c, honest.BeforeLink secrets string (coinsOf (anchorShapes (later.after honest.first)) base) (coinsFrom _ (joinC (later.after honest.first) base c)) r := fun c =>
    ⟨starts, hr, kept, fun i => by rw [← coinsFrom_in _ pos]; exact ⟨if_neg id, if_neg id⟩⟩
  refine ⟨fun v nz coins t sh h => shape_cases (form.after n inside).toSmall starts (link_drawn n hr nz) h, fun c y b => ?_, fun c y y' ne => ?_⟩
  · simp only [event_map]
    exact (links.leaves n inside secrets string _ _ r (before c)).new y b
  · simp only [event_map]
    exact (links.leaves n inside secrets string _ _ r (before c)).apart y y' ne
end at_

end FlashProve.Compiler.Twin2
