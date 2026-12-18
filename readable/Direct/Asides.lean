-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Laws, rules and facts of a key, and the checks that read them. -/
import Direct.ScopedPapers
import Direct.Starts
import Direct.BatchDoors
set_option linter.unusedSimpArgs false
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll HashCore.F128
namespace Key
variable (K : Key) (N : Labels) (L : Bridge.Setup) (J : Roll.Job) (M : Meaning)
abbrev asides : Asides := J.asides K N L M listedCerts (listedCerts.map farOf) [K.batch.drawnFact K.kinds]
variable {K N L J M} (t : K.Tidy)
include t
theorem Tidy.numbers : (∀ q ∈ K.batch.drawn, Numbered q.1 ∧ q.1 ∉ [indexErrors, indexNought, indexZ, indexWord, indexRows, indexAns, indexColumns]) ∧ (K.batch.drawn.map (·.1)).Nodup :=
  ⟨fun q m => have := t.batch.1.new.2 q.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))); ⟨this, by revert this; unfold Numbered; simp [indexErrors, indexNought, indexZ, indexWord, indexRows, indexAns, indexColumns]; omega⟩, t.batch.1.new.1.of_append_left.of_append_left⟩
variable (all : ListsAll K.kinds (K.thin N (K.asides N L J M)).index)
include all
theorem Tidy.indexed (rows : 0 < K.safeguard.rows) : (K.thin N (K.asides N L J M)).pair.indexed := by
  have made {i} (m : i ∈ K.batch.drawn.map (·.1)) : i ∈ (K.thin N (K.asides N L J M)).pair.batch.book.base :=
    let ⟨_, m, e⟩ := List.mem_map.1 m; e ▸ List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)), rfl⟩
  refine decide_eq_true ⟨?_, t.numbers.2, fun q m => by have := t.drawn q m; split at this <;> cases this; rename_i e; rw [e]; rfl, List.forall_mem_map.2 fun c m => by erw [all.risk rfl c m]; rfl, fun f m => ?_,
    ⟨nofun, nofun⟩, Nat.lt_add_of_pos_left rows, nofun⟩
  · simp only [Index.named, Index.counts, show (K.thin N (K.asides N L J M)).pair.index.labels = _ from all.labels]; decide +kernel
  rcases List.mem_append.1 m with m | m
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨q, u, e⟩ := List.mem_filterMap.1 m; split at e <;> cases e; exact ⟨List.cons_subset.2 ⟨made (List.mem_map_of_mem u), nofun⟩, rfl⟩
    rcases List.mem_append.1 m with m | _ | ⟨_, ⟨⟩⟩; swap; · exact ⟨fun _ => made, rfl⟩
    simp only [thin, papersBy, Papers.pair, Papers.programs, Part.book] at m ⊢; revert m; cases K.batch.near <;> simp [keyFacts]
    rintro (rfl | rfl | rfl | rfl) <;> simp [Fact.ids, Fact.names, nilFact, Word.ids]
  · obtain ⟨c, u, rfl⟩ := List.mem_map.1 m; obtain ⟨i, k, -⟩ := certs_ok c u
    exact ⟨List.cons_subset.2 ⟨made (k.1 ▸ List.mem_map_of_mem (f := (·.1)) (mem_of_lookup (all.leaf i))), nofun⟩, rfl⟩
omit t in
theorem drawn_own : ∀ f ∈ (K.asides N L J M).granted, ¬Public.grants f := List.forall_mem_singleton.2 (by
  obtain ⟨l, e⟩ := all.made; rw [Program.drawnFact, show K.batch.drawn = _ from e.symm]; exact Bool.false_ne_true)
variable (c : K.Coded) (lists : J.Lists K N) (some : K.batch.index.isSome)
include c lists some
theorem Tidy.grants : grants (K.thin N (K.asides N L J M)) := by
  have data {i} (m : i ∈ K.batch.data.map (·.1)) : 2 ^ 44 ≤ i := let ⟨q, u, e⟩ := List.mem_map.1 m; e ▸ (t.batch.1.listed.2 q u).1
  have avoid {P : Props} (k : ∀ i ∈ P.ids, i < 16 ∨ 2 ^ 24 + 16 ≤ i) : P.avoids := decide_eq_true fun i m => by have := k i m; simp [indexErrors, indexZ]; omega
  obtain ⟨a, b⟩ := t.blank (N := N) (A := K.asides N L J M) c some (List.forall_mem_cons.2 ⟨⟨rfl, avoid fun i m => by have := data (oneOf_ids m); omega⟩,
      List.forall_mem_singleton.2 ⟨rfl, avoid fun i m => by cases List.mem_singleton.1 (anyProps_ids.1 m); exact .inl (show 5 < 16 by decide)⟩⟩) (avoid fun i m => by
    have := anyProps_ids.1 m; simp only [List.map_append, List.map_cons, Job.shared, List.mem_append, List.mem_cons] at this
    rcases this with (rfl | m) | rfl | rfl | m
    exacts [by decide, .inr (t.owns i (by erw [List.map_map] at m; exact m)).1, by decide, by decide, let ⟨q, u, e⟩ := List.mem_map.1 m; have := data (lists.sub q u); by omega])
    fun f m => ⟨drawn_own all f m, fun i u k => by cases List.mem_singleton.1 m; obtain ⟨q, v, rfl⟩ := List.mem_map.1 u; exact (t.numbers.1 q v).2 (by revert k; simp; tauto)⟩
  simp only [Klv.grants, granting, told_eq, Bool.and_eq_true, ListsAll.closed (T := K.thin N (K.asides N L J M)) all rfl (by decide +kernel), List.all_eq_true, Bool.or_eq_true]
  exact ⟨rfl, ⟨fun f m => (List.mem_append.1 m).symm.imp (fun m => Door.or_iff.2 (.inl ⟨Door.opened_lets.2 trivial, by cases List.mem_singleton.1 m; exact Program.drawnFact_true t.numbers.2⟩)) (b f), a⟩, (t.unfed (N := N)).1⟩
omit t all c lists some in
variable (K N L J M) in
/-- **What the pages prove**: one-time programs tie the copy and show format or shape, and the batch serves all who accept. -/
structure Sound : Prop where
  once : ∀ g l, let C := K.side g; let P := C.program l; let T := (K.thin N (K.asides N L J M)).pair.side g; ∃ x future, (x.owns = 0 ∧ x.Plain) ∧
    ∀ [S : Setting] G, P.Begun (K.onceGiven N x future g l) (T.cfg false) (T.start false) G → P.Enforces [P.result.1, P.result.2, copyRows] fun out _ =>
      C.Ties (S.start wts) out[0]! out[1]! out[2]! ∧ (l = false → (if g then M.Shaped else M.Format) (S.start wts))
  batch : ∃ x future, (K.batch.own.map (·.id) = (List.range' 1 x.owns).map ownNumber ∧ x.share = 0) ∧ J.Shown K N (K.asides N L J M) L (K.batchGiven N x future J.Fits)
theorem Tidy.runs (s : K.Sound N L J M) (placed : J.Placed (K.slim N).unfed L) (blind : Blind (K.slim N) M) (sized : (∀ g, (K.side g).Sized) ∧ K.slots < 2 ^ 32) (spare : K.safeguard.spare = 0) :
    let H := Roll.listing K N; let R := K.ready N H
    (K.slim N).pair.counted (fun g l _ => ((if g then R.guard else R.model) l).1) (fun _ => R.batch.1) (1 / 2 ^ 128) perCheck → K.Runs N H (K.asides N L J M) := fun count => by
  let A := K.asides N L J M
  obtain ⟨-, ids, -, own⟩ := batch_ids (K := K) (N := N) (A := A)
  have once g l := (t.once (N := N) (H := Roll.listing K N) (A := A) c g l (sized.1 g) (List.nil_sublist _) fun _ m => List.mem_singleton.1 (anyProps_ids.1 m) ▸ .head _).1
  have batch := (t.batched (N := N) (H := Roll.listing K N) (A := A) (fun _ => rfl) (.refl _) fun i m => by
    have := anyProps_ids.1 m; simp only [List.map_append, List.map_cons, Job.shared, List.mem_append, List.mem_cons] at this
    rw [ids]; rcases this with (rfl | m) | rfl | rfl | m
    exacts [.head _, List.mem_append_right _ (List.mem_append_right _ (by erw [List.map_map] at m; exact m)), by simp [wts], by simp [guardWts], let ⟨q, u, e⟩ := List.mem_map.1 m
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (e ▸ lists.sub q u)))))]).1
  refine ⟨⟨fun _ => rfl, rfl⟩, ⟨once, batch⟩, ⟨fun g l => ?_, ?_⟩, t.apart c, ⟨fun _ => anyProps_names, anyProps_names⟩, sized, t.indexed all (by have := (sized.1 true).2.2.2.1; erw [spare] at this; exact this),
    (congrArg₂ (Pair.counted _ · · _ _) (funext₃ fun g l b => by cases g <;> cases b <;> rfl) (funext fun b => by cases b <;> rfl)).trans count⟩
  · obtain ⟨x, future, ⟨a, z⟩, b⟩ := s.once g l; obtain ⟨u, -, -, v, -⟩ := t.each g l; have k := (t.side g).link
    exact onceSound (once_bound z.share) (once_starts ((t.apart c).1 g) a v (by cases l; exacts [List.Subset.refl _, by erw [k.1]; nofun]) (fun i => by
        cases l; swap; · cases k.2.symm ▸ (i :)
        obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((Option.isSome_map ..).trans i : (K.side g).commit.near.isSome)
        exact (Option.any_eq_true ..).2 ⟨y, e, (of_decide_eq_true (c.side g y e).1).1⟩) (.head _))
      (u.opens (u.off (t.once_begins (N := N) (A := A) c g l).1)) u.bare (once g l) (sized.1 g) rfl anyProps_names (fun G σ => ((Job.once_rule blind g).2 G σ 0 0).2) b
  · obtain ⟨x, future, ⟨a, z⟩, b⟩ := s.batch; have u := t.batch.1
    refine Job.batchSound (batch_bound z) (batch_starts (t.apart c).2 a (.head _) (.head _) some) (u.opens (u.off (t.batch_begins (N := N) (A := A)).1)) u.bare batch placed lists ⟨rfl, rfl⟩ (fun i => ?_) (fun q m k => ?_) b
    · erw [own, Program.brought, a]; simp only [List.mem_cons, List.mem_map, List.mem_range'_1]
      exact ⟨fun | .inl e => ⟨0, Nat.zero_le _, e⟩ | .inr ⟨n, k, e⟩ => ⟨n, Nat.le_of_lt_succ (k.2.trans_eq (add_comm ..)), e.symm⟩,
        fun ⟨n, k, e⟩ => (Nat.eq_zero_or_pos n).imp (fun z => by rw [e, z]; rfl) fun z => ⟨n, ⟨z, Nat.lt_one_add_iff.2 k⟩, e.symm⟩⟩
    · have w := u.new.2 14; have d := List.forall_mem_map.2 u.listed.2 14; have o := t.owns 14; have k := (u.checks q m).2.1 k
      have h : 14 ∈ K.batch.steps.flatMap (·.shows) → 14 ∈ K.batch.steps.flatMap (·.writes) := fun m => let ⟨y, a, b⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨y, a, by unfold Step.shows at b; split at b <;> first | exact b | cases b⟩
      simp only [Program.visible, seenBy, Program.found, Program.written, Program.base, start, Program.brought, u.tossed.1, List.flatMap_append, List.mem_append, List.mem_cons, Numbered, IsListed] at k w d
      grind
/-- **The checks of KL.** -/
theorem Tidy.passes {H} : let A := K.asides N L J M; let T := K.papers N H A
    K.Runs N H A → (∀ G : Ground p128, G.gen = K.kinds.gen _ → Certified G listedCerts) → (∀ M h, Listed.Good h → ((K.thin N A).guarded M).Far ((FlashProve.Compiler.drawString (K.thin N A).index.pieces).evaluate h)) →
    T.pair.calls ≤ 2 ^ 48 → tied T L ∧ (readsOf T).length ≤ 32 → K.safeguard.spare = 0 → Cards.shapeFaults T L ++ Cards.estates T L = [] ∧ K.terms.heats = 0 → K.Passes N H A L := fun r a b c' d e f =>
  ⟨r, all.total rfl, a, b, c', d, ⟨List.forall_mem_singleton.2 oneOf_plain, (t.unfed (N := N)).2, e⟩, t.grants all c lists some, f⟩
omit t all c lists some
variable {H : Hiding} {A : Asides} (door : A.batch.door = .opened)
include door
theorem agrees_plain : let U := (K.thin N A).unfed; (bif K.shared then packedSizes U L = [] ∧ PackedDebts U L else flatSizes U L = [] ∧ FlatDebts U L) →
    (K.terms.prompted = none ∧ K.terms.test.told = 0) → (∀ S ∈ (pairAt U L Ends.oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0) → K.Agrees N H A L none := fun a b c => by
  have o : (K.thin N A).unfed.part.door.lets True := show A.batch.door.lets _ from door ▸ Door.opened_lets.2 trivial
  unfold Agrees; revert a; cases K.shared <;> intro a <;>
    simp only [cond, pairFaults, packedFaults, ruleFaults, sideFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, Door.spares_open o] <;> exact ⟨⟨a.1, b, a.2, le_rfl⟩, c, le_rfl⟩
theorem told_rules {X : Says.Further} {B free Q} (debts : Q) : let U := (K.thin N A).unfed; let all := pairAt U L Ends.oneSlot; let cut := Says.Further.cut U L
    ((U.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = U.terms.bits + U.terms.prompted.isSome.toNat) ∧ ∀ P ∈ all, X.toFacts.ok P.ends cut ∧ X.marked U L = X.spots P.ends cut) →
    (∀ S ∈ all.map (·.ends), S.ok ∧ S.question ≠ 0) → (∀ P ∈ all, X.steps.shown ≠ [] → X.steps.ok P.ends) → X.ruleFaults U L [] [] B { Bridge.files U L with free } Q = [] := fun a b c => by
  have o : (K.thin N A).unfed.part.door.lets True := show A.batch.door.lets _ from door ▸ Door.opened_lets.2 trivial
  simp only [Says.Further.ruleFaults, sideFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, Door.spares_open o]
  exact ⟨⟨⟨⟨debts, le_rfl⟩, a⟩, b, le_rfl⟩, c⟩
end Key
end Readable
