-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartGroveOk.lean: the start's grove and wood have the premises of file_new and file_apart, from Hides' leavesOffline and Small; the start's draws as the law of Hits.
About definitions, not programs.
-/
import Hide.Twin2.StartGrove
import Hide.Twin2.StartFit

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) {admits : T.Mode → List ClientRequest → Prop} {sizes : ProverSizes} (secrets : Secrets) (string : List Bytes)

/-- What the committers hold, by randomness and coins. -/
abbrev heldsOf (r : T.Randomness) (coins : ℕ → SetupCoins) := honest.held honest.first secrets string coins r

/-- **The start's draws, labels last.** -/
theorem startDraws_eq (S : Finset At) (keys : List HeldKey) :
    startDraws honest S keys = (Twin.drawn (lawOf honest.sample) (startKeys keys) S).map fun z => (z.2.2, z.1, ofSalts z.2.1) := by
  simp only [startDraws, saltsLaw_eq, Twin.drawn, both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun _ => PMF.bind_comm ..)

/-- The positions of parts: of the oracles of the two one-time proofs. -/
def startPos (O N : ℕ) : Finset ((ℕ × Tr) × ℕ × ℕ) := ((Finset.range 2 ×ˢ Finset.range O).image fun x => (x.1, Tr.proof x.2)) ×ˢ spots N

theorem card_startPos (O N : ℕ) : (startPos O N).card ≤ 2 * (3 * O * N) := by
  rw [startPos, Finset.card_product]
  refine (Nat.mul_le_mul (Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range, Finset.card_range])) (card_spots N)).trans_eq (by ring)

variable {honest secrets string}

theorem shape_cases (small : honest.Small admits sizes) (starts : honest.Starts secrets string) {r : T.Randomness} (hr : r ∈ (lawOf honest.sample).support) {coins : ℕ → SetupCoins}
    {t : ℕ × Tr} {sh : TreeShape} (h : shapeAt (protocol honest.first) (heldsOf honest secrets string r coins) coins t = some sh) :
    (t.1 = 0 ∨ t.1 = 1) ∧ ∃ held, (heldsOf honest secrets string r coins)[t.1]? = some held ∧ Sends sizes.oracles (held.play (coins t.1).tosses) ∧
      sh.Carries (trLeaves held (coins t.1).tosses t.2) ∧ ((∃ k, t.2 = .proof k ∧ ∃ o ∈ (held.play (coins t.1).tosses).sent[k]?, sh = o.2.1) ∨
        sh.rule.saltLength ≠ 0 ∧ (t.2 = .anchor ∧ sh = anchorShapes (protocol honest.first) t.1 ∨ t.2 = .seal ∧ sh.leaves = 1 ∨ ∃ c ≤ (protocol honest.first).model.copies, t.2 = .copy c)) := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨held, hh, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p', hp', like⟩ := like_at _ _ _ hh
  obtain rfl : p' = p := Option.mem_unique hp' hp
  obtain ⟨a, b, c, -, d, e⟩ := (small.offline secrets string coins starts r hr).2 held (List.mem_of_getElem? hh)
  have sends : Sends sizes.oracles (held.play (coins t.1).tosses) := ⟨play_sent _ _ _ [] [] rfl, regular_sent _ _ _ _ _ [] [] a.2.1 nofun, (a.2.2 _).2.2⟩
  refine ⟨(partAt_lt hp).1, held, hh, sends, ?_⟩
  obtain ⟨s, t⟩ := t
  cases t with
  | anchor =>
    obtain rfl := Option.some.inj h
    have q : held.anchor.2.1 = p'.2.anchor.2 := congrArg (·.2.1) like.anchor
    exact ⟨q ▸ b.2.2, .inr ⟨q ▸ b.1, .inl ⟨rfl, (partAt_lt hp).2.symm⟩⟩⟩
  | «seal» =>
    obtain rfl := Option.some.inj h
    have q : held.sealed.2.1 = p'.2.sealShape := congrArg (·.2.1) like.sealed
    exact ⟨q ▸ c.2.2, .inr ⟨q ▸ c.1, .inr (.inl ⟨rfl, rfl⟩)⟩⟩
  | proof k =>
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by simpa only [trLeaves, ho, Option.map_some, Option.getD_some] using sends.carries o (List.mem_of_getElem? ho), .inl ⟨k, rfl, o, ho, rfl⟩⟩
  | copy n =>
    simp only [trShape] at h
    split_ifs at h with m
    obtain rfl := Option.some.inj h
    have q : (held.copy n).2.1 = p'.2.copy.2 := congrArg (·.2.1) (like.copy n m.1 m.2)
    have f := e n m.1 (like.copies ▸ m.2)
    exact ⟨q ▸ f.2.2, .inr ⟨q ▸ f.1, .inr (.inr ⟨n, d ▸ like.copies ▸ m.2, rfl⟩)⟩⟩

theorem trees_sub (copies O : ℕ) : ((startTrees copies O).map fun t => ((t.1, some t.2) : Nm)).Sublist (startNames copies O) := by
  have sub : ∀ s, ((treesOf copies O s).map fun t => ((t.1, some t.2) : Nm)).Sublist (namesOf copies O s) := fun s => by
    simp only [treesOf, namesOf, List.map_cons, List.map_append, List.map_map, List.cons_append]
    exact .cons₂ _ ((List.Sublist.refl _).append (.cons _ (.refl _)))
  simp only [startTrees, startNames, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  exact (sub 0).append (sub 1)

theorem key_mem {keys : List HeldKey} {s : ℕ} (two : s = 0 ∨ s = 1) {k : HeldKey} (m : k ∈ keys) : ((s, (keyTr k).1), (keyTr k).2) ∈ startKeys keys := by
  rcases two with rfl | rfl
  exacts [List.mem_append_left _ (List.mem_map_of_mem m), List.mem_append_right _ (List.mem_map_of_mem m)]

/-- **The start's grove has the premises.** -/
theorem startGrove_ok {leak bounds} (hides : honest.Hides leak admits bounds) (small : honest.Small admits sizes) (starts : honest.Starts secrets string) {keys : List HeldKey}
    (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (N : ℕ) :
    (startGrove (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles N).Ok (lawOf honest.sample) (startKeys keys)
      (startTrees (protocol honest.first).model.copies sizes.oracles) (startPos sizes.oracles N) N bounds.guess := by
  have part : ∀ r c y b, lawOf honest.sample r ≠ 0 → (startGrove (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles N).Part r c y b →
      ∃ k sh, y.1.2 = .proof k ∧ (y.1.1 = 0 ∨ y.1.1 = 1) ∧ k < sizes.oracles ∧ shapeAt _ (heldsOf honest secrets string r (coinsFrom _ c)) (coinsFrom _ c) y.1 = some sh ∧ sh.Regular ∧
        (∃ d, Twin.Bare (sh, ∅) d y.2.1 y.2.2 b) ∧
        (((heldsOf honest secrets string r (coinsFrom _ c))[y.1.1]?).map (Held.play · (coinsFrom _ c y.1.1).tosses)).bind (Play.part · (k, y.2)) = some b := by
    rintro r c ⟨⟨s, t⟩, q, j⟩ b z ⟨sh, hs, bare⟩
    obtain ⟨two, held, hh, sends, ca, ⟨k, rfl, o, ho, rfl⟩ | ⟨salt, -⟩⟩ := shape_cases small starts z hs
    · refine ⟨k, _, rfl, two, (List.getElem?_eq_some_iff.1 ho).1.trans_le sends.few, hs, ca.1, ⟨_, bare⟩, ?_⟩
      rw [hh]
      refine bare_play ho (sends.carries o (List.mem_of_getElem? ho)) ?_
      have e : (startGrove (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles N).content r c (s, .proof k) =
          contentOf (held.play (coinsFrom _ c s).tosses) k := funext fun _ => by
        simp only [startGrove, hh, Option.elim_some, trLeaves, contentOf, Option.mem_def.1 ho, Option.map_some, Option.getD_some]
      exact e ▸ bare
    · rcases bare.2.2 with ⟨r', -⟩ | ⟨_, r', -⟩ <;> exact absurd (by rw [show sh.rule = _ from r']; rfl) salt
  refine ⟨startTrees_nodup .., fun r c z k => le_trans ?_ k.2, fun r c z k t sh hs => ?_, fun r c y b z k h => ?_, fun c y b => ?_, fun c y y' ne => ?_⟩
  · refine le_trans ?_ (((trees_sub ..).map _).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [List.map_map]
    refine List.sum_le_sum fun t _ => ?_
    simp only [startGrove, Function.comp, shapeO]
    cases shapeAt _ _ _ t with
    | none => exact le_rfl
    | some sh => exact HashCore.Hide.Twin2.leaves_le sh
  · obtain ⟨two, held, hh, sends, ca, kind⟩ := shape_cases small starts z hs
    refine ⟨ca.2.1, fun q a r' => ?_, fun q a salt => ?_⟩
    · have reg := ca.1
      simp only [startGrove, hh, Option.elim_some, ca.2.2.2 q a]
      simpa only [TreeShape.Regular, r'] using reg
    · have lt := a.trans_le ca.2.1
      obtain ⟨s, t⟩ := t
      rcases kind with ⟨k, rfl, o, ho, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, one⟩ | ⟨n, le, rfl⟩⟩
      · exact key_mem two (covers.proof k ((List.getElem?_eq_some_iff.1 ho).1.trans_le sends.few) q lt)
      · exact key_mem two (covers.anchor q lt)
      · obtain rfl : q = 0 := by omega
        exact key_mem two covers.sealed
      · exact key_mem two (covers.copy n le q lt)
  · obtain ⟨n, sh, e, two, lt, hs, reg, ⟨d, bare⟩, -⟩ := part r c y b z h
    obtain ⟨⟨s, t⟩, q⟩ := y
    obtain rfl : t = .proof n := e
    refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(s, n), Finset.mem_product.2 ⟨Finset.mem_range.2 (by rcases two with e | e <;> simp only at e <;> omega), Finset.mem_range.2 lt⟩, rfl⟩,
      bare_spots (s := (sh, ∅)) reg (le_trans ?_ k.2) bare⟩
    have m : ((s, some (.proof n)) : Nm) ∈ startNames (protocol honest.first).model.copies sizes.oracles := by
      rcases two with e | e <;> simp only at e <;> subst e <;> simp [startNames, namesOf, lt]
    refine le_trans ?_ (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem m))
    rw [shapeO, hs]; rfl
  · cases e : y.1.2 with
    | proof n =>
      refine (event_support _ fun r z h => ?_).trans ((hides.leavesOffline secrets string (coinsFrom _ c) starts).new (y.1.1, n, y.2) b)
      obtain ⟨n', _, e', -, -, -, -, -, f⟩ := part r c y b z h.2
      obtain rfl : n' = n := by rw [e] at e'; injection e' with e'; exact e'.symm
      exact ⟨h.1.1, f⟩
    | _ =>
      refine (event_support (F := ∅) _ fun r z h => ?_).trans (by simp [eventProbability])
      obtain ⟨_, _, e', -⟩ := part r c y b z h.2
      rw [e] at e'; cases e'
  · by_cases both : ∃ n n', y.1.2 = .proof n ∧ y'.1.2 = .proof n'
    · obtain ⟨n, n', e, e'⟩ := both
      refine (event_support _ fun r z h => ?_).trans ((hides.leavesOffline secrets string (coinsFrom _ c) starts).apart (y.1.1, n, y.2) (y'.1.1, n', y'.2) fun q => ne ?_)
      · obtain ⟨k, b, h, h'⟩ := h
        obtain ⟨m, _, a, -, -, -, -, -, f⟩ := part r c y b z h
        obtain ⟨m', _, a', -, -, -, -, -, f'⟩ := part r c y' b z h'
        obtain rfl : m = n := by rw [e] at a; injection a with a; exact a.symm
        obtain rfl : m' = n' := by rw [e'] at a'; injection a' with a'; exact a'.symm
        exact ⟨k.1, fun q => Option.some_ne_none _ (f.symm.trans q), f.trans f'.symm⟩
      · simp only [Prod.mk.injEq] at q
        exact Prod.ext (Prod.ext q.1 (by rw [e, e', q.2.1])) q.2.2
    · refine (event_support (F := ∅) _ fun r z h => ?_).trans (by simp [eventProbability])
      obtain ⟨-, b, h, h'⟩ := h
      obtain ⟨m, _, a, -⟩ := part r c y b z h
      obtain ⟨m', _, a', -⟩ := part r c y' b z h'
      exact both ⟨m, m', a, a'⟩

theorem joints_sum {β A : Type} (shape : β → Option TreeShape) (addr : β → Loc → A) : ∀ l : List β,
    (Wood.joints (l.filterMap fun t => (shape t).map (·, addr t))).length ≤ (l.map fun t => (shape t).elim 0 fun sh => (addrs sh).length).sum
  | [] => le_rfl
  | t :: l => by
    have := joints_sum shape addr l
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases shape t with
    | none => simpa using this
    | some sh =>
      have := HashCore.Hide.Twin2.split_length sh default
      simp only [Option.map_some, Option.elim_some, Wood.joints, List.flatMap_cons, List.length_append, List.length_map] at *
      omega

/-- **The start's wood has the premises**, where its addresses are listed. -/
theorem startWood_ok (small : honest.Small admits sizes) (starts : honest.Starts secrets string) {N : ℕ} (keys : List HeldKey) (hashes : Bytes × Bytes) {S : Finset At} {r : T.Randomness}
    (hr : r ∈ (lawOf honest.sample).support) {c} (kept : (startGrove (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles N).kept r c)
    (listed : ∀ t ∈ startNames (protocol honest.first).model.copies sizes.oracles, ∀ sh ∈ shapeO (protocol honest.first) (heldsOf honest secrets string r (coinsFrom _ c)) (coinsFrom _ c) t,
      ∀ l ∈ addrs sh, addrO t l ∈ S) :
    ((startLayout (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles N keys hashes).wood r c).Ok S (startCoins (protocol honest.first)) N := by
  have mem : ∀ w ∈ (startLayout (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles N keys hashes).wood r c,
      ∃ t ∈ startNames (protocol honest.first).model.copies sizes.oracles, shapeO (protocol honest.first) (heldsOf honest secrets string r (coinsFrom _ c)) (coinsFrom _ c) t = some w.1 ∧ w.2 = addrO t := by
    intro w m
    obtain ⟨t, a, e⟩ := List.mem_filterMap.1 m
    obtain ⟨sh, b, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨t, a, b, rfl⟩
  refine ⟨fun w m a b e => ?_, List.pairwise_filterMap.2 ((startNames_nodup ..).imp fun ne w a w' a' l l' e => ?_), fun w m => ?_, fun w m l a => ?_, fun w m x mx l ml hc => ?_,
    (joints_sum _ _ _).trans kept.2⟩
  · obtain ⟨t, -, -, q⟩ := mem w m
    rw [q] at e; exact (addrO_inj e).2
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a'
    exact ne (addrO_inj e).1
  · obtain ⟨⟨s, _ | t⟩, -, e, -⟩ := mem w m
    · obtain ⟨p, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
      rw [← e]; nofun
    · obtain ⟨-, _, -, -, ca, -⟩ := shape_cases small starts hr e
      exact ca.2.2.1
  · obtain ⟨t, a', e, q⟩ := mem w m
    rw [q]; exact listed t a' _ e l a
  · obtain ⟨t, -, e, q⟩ := mem w m
    rw [q] at hc
    rcases hc with ⟨s, a, b, hc⟩ | ⟨s, hc⟩ | ⟨s, hc⟩
    · obtain ⟨_, _ | (_ | _ | _ | _)⟩ := t <;> cases l <;> cases hc
    · obtain ⟨_, _ | (_ | _ | _ | _)⟩ := t <;> cases l <;> cases hc
    · obtain ⟨rfl, rfl⟩ := addrO_inj (t' := (s, some .anchor)) hc
      obtain ⟨-, _, -, -, -, ⟨_, k, -⟩ | ⟨-, ⟨-, sh⟩ | ⟨k, -⟩ | ⟨_, -, k⟩⟩⟩ := shape_cases small starts hr e
      · cases k
      · exact root_off w.1 x mx (by rw [sh]; exact sh ▸ ml)
      · cases k
      · cases k

end FlashProve.Compiler.Twin2
