-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- batch.rs, on the program that Low.batchProgram wrote, against Klv.onSealed. -/
import FV.Gen.Funs
import FV.Sound.Rounds
import FV.Proof.Head
import FV.Proof.Layout
import FV.Proof.Machine
import FV.Proof.Transcript
import FV.Proof.Own
import FV.Proof.Desk
open Aeneas Aeneas.Std Result Tie fv
open FV.ByteIo FV.TreeKit FV.Low.Batch
open KL.Klv (Papers Kept)
open KL.Hash (blake drawn)
open Quick.Run (L L_toByteArray)
namespace FV.Batch

theorem places_spec (given : Option (alloc.vec.Vec U8)) (shared : Usize) : batch.places given shared ⦃ b =>
    arr b.val = (given.map file).getD .empty ∧ (shared.val = 0 → given = none) ⦄ok := by
  cases given
  · oend; exact ⟨rfl, fun _ => rfl⟩
  · ob o_assert _ => _ rfl
    oend; exact ⟨rfl, by simp⟩

theorem first_state_spec (describe places weights safeguard proof : Slice U8) : batch.first_state describe places weights safeguard proof ⦃ s =>
    66 ≤ proof.val.length ∧ arr s.val = KL.File.chain (blake true) KL.File.zero32 "batch" (bytes describe.val ++ bytes places.val ++
      (bytes weights.val).take 96 ++ (bytes proof.val).take 66 ++ (bytes safeguard.val).take 96).toByteArray ⦄ok := by
  simp only [batch.first_state, lift, bind_tc_ok]
  ob o_extend _ _ => x0 h0
  ob o_extend _ _ => x1 h1
  ob o_srange' _ _ => a ⟨-, -, ha⟩
  ob o_extend _ _ => x2 h2
  ob o_srange' _ _ => b ⟨-, long, hb⟩
  ob o_extend _ _ => x3 h3
  ob o_srange' _ _ => c ⟨-, -, hc⟩
  ob o_extend _ _ => x4 h4
  refine ospec_mono (Chain.chain_spec _ _ _) fun s h => ⟨long, (h "batch" (by decide)).trans ?_⟩
  congr 1
  simp [arr, h4, h3, h2, h1, h0, ha, hb, hc]

theorem part_spec (x : Slice U8) (a b : Usize) : batch.part x a b ⦃ v => v.abs = .ofBytes (((bytes x.val).drop a.val).take (b.val - a.val)) ⦄ok := by
  ob o_srange' _ _ => s ⟨-, -, hs⟩
  ob o_extend _ _ => v hv
  oend; simp [value.Val.abs, hv, hs]
theorem rest_spec (x : Slice U8) (a : Usize) : batch.part x a x.len ⦃ v => v.abs = .ofBytes ((bytes x.val).drop a.val) ⦄ok :=
  ospec_mono (part_spec _ _ _) fun v h => by simp [h]

def headInputs (head : List UInt8) : List Val := [.ofBytes ((head.drop 96).take 32), .ofBytes (head.drop 128), .ofBytes ((head.drop 128).drop 32)]
theorem push_head_spec (all : alloc.vec.Vec value.Val) (head : Slice U8) :
    batch.push_head all head ⦃ r => r.val.map (·.abs) = all.val.map (·.abs) ++ headInputs (bytes head.val) ⦄ok := by
  ob part_spec _ _ _ => a ha
  ob o_push _ _ => r1 h1
  ob rest_spec _ _ => b hb
  ob o_push _ _ => r2 h2
  ob rest_spec _ _ => c hc
  exact ospec_mono (o_push _ _) fun r h => by simp [h, h2, h1, ha, hb, hc, headInputs]

theorem inputs_spec (proof : alloc.vec.Vec U8) (state weights safeguard : Slice U8) (e : Slice Usize) (spans : Usize) :
    batch.inputs proof state weights safeguard e spans ⦃ r => ∃ a b : Val,
      Tabled (e.val.map (·.val)) spans.val false a.f ∧ Tabled (e.val.map (·.val)) spans.val true b.f ∧ r.val.map (·.abs) =
        [.ofBytes (bytes proof.val), .ofBytes (bytes state.val), .numbers [66]] ++ headInputs (bytes weights.val) ++ headInputs (bytes safeguard.val) ++ [a, b] ⦄ok := by
  ob o_push _ _ => pos hp
  ob o_push _ _ => r0 h0
  ob rest_spec _ _ => s hs
  ob o_push _ _ => r1 h1
  ob o_push _ _ => r2 h2
  ob push_head_spec _ _ => r3 h3
  ob push_head_spec _ _ => r4 h4
  ob Layout.table_spec _ _ _ => a ha
  ob o_push _ _ => r5 h5
  ob Layout.table_spec _ _ _ => b hb
  refine ospec_mono (o_push _ _) fun r h => ⟨(value.Val.Prime a).abs, (value.Val.Prime b).abs, ?_, ?_, ?_⟩
  · rwa [← Value.zs_eq (l := a.val) rfl]
  · rwa [← Value.zs_eq (l := b.val) rfl]
  · simp only [h, h5, List.map_append, h4, h3, h2, h1, h0, List.map_singleton, hs]
    simp [value.Val.abs, hp]

variable {k : Kept} {program code : ByteArray} {own : Low.OwnPrograms} {s : Slice U8}

/-- s holds what batchProgram wrote. -/
structure Lowered (k : Kept) (code : ByteArray) (own : Low.OwnPrograms) (s : Slice U8) : Prop where
  compiled : Low.compile 11 (body k) = .ok (code, own)
  small : ∀ l ∈ [sizes k.papers, least k.papers], (Papers.entries (words l)).toList = l
  parts : ∀ (i : Usize) part, [words (sizes k.papers), words (least k.papers), k.papers.describe.toByteArray, code, own.client, own.opener][i.val]? = some part →
    sections.section s i ⦃ r => bytes r.val = L part ⦄ok

theorem Lowered.of (lowered : Low.batchProgram k = .ok program) (same : bytes s.val = L program) : ∃ code own, Lowered k code own s := by
  simp only [Low.batchProgram] at lowered
  split at lowered; swap; cases lowered
  rcases compiled : Low.compile 11 (body k) with _ | ⟨code, own⟩ <;> rw [compiled] at lowered; cases lowered
  exact ⟨code, own, compiled, ‹_›, fun i part e => ospec_mono (Machine.section_spec lowered same i) fun r ⟨_, e', h⟩ => Option.some.inj (e'.symm.trans e) ▸ h⟩

theorem Lowered.numbers (h : Lowered k code own s) {r : Slice U8} {l} (listed : l ∈ [sizes k.papers, least k.papers]) (same : bytes r.val = L (words l)) :
    layout.entries r ⦃ v => v.val.map (·.val) = l ⦄ok :=
  ospec_mono (Layout.entries_spec r) fun v e => by rw [e, arr_eq same, h.small l listed]

theorem body_ok {ν σ} (h : (start k.papers).Holds ν σ 0) (G : KL.Ground HashCore.F128.p128) : (body k).Post ν fun r => k.batch.1.ops.sane ∧ ∃ e, r.1 = e :: r.2.kept ∧
    ∀ last, Low.Ends (ν e) last → ∃ σ' ρ', (∃ known : Low.Known, known.Holds ν σ' ρ' ∧
        (Low.ownPrograms (seated k.papers (if k.papers.lists.isEmpty then none else some .empty)) k.batch.1.checks known).Returns ν r.2) ∧
      ∀ {α : Type} (out : KL.Leaves Z → KL.Coins Z → α) (q : KL.File.Q ℕ α),
        q.rounds = (k.batch.1.ops.verifier G out σ 0).dress (KL.Act.layout k.batch.1.works.toArray fun i => KL.treeOf (k.papers.cards.getD i 0)) 0 0 0 →
        q.run (blake true) (drawn true) (ν 0).bytes.toByteArray (ν 1).bytes.toByteArray .empty
          ((roots k.papers).map (fun t => (t.1, t.2.1, (ν t.2.2).bytes)) ++ k.papers.root) ((ν 2).nat 0) = some (out σ' ρ', last) := by
  mb Low.need_ok => _ sane
  mb Low.fixed_ok => index same
  mb Low.rounds_ok h G => r run
  rw [List.map_append, same] at run
  mb Low.M.Post.self => own made
  refine .pure ⟨sane, _, rfl, fun last e => ?_⟩
  obtain ⟨σ', ρ', holds, run⟩ := run last e
  exact ⟨σ', ρ', ⟨_, holds, made⟩, run⟩

theorem steps (lowered : Low.batchProgram k = .ok program) : k.batch.1.ops ≠ .reject := fun e => by
  simp only [Low.batchProgram] at lowered
  split at lowered; swap; cases lowered
  rcases compiled : Low.compile 11 (body k) with _ | ⟨code, own⟩ <;> rw [compiled] at lowered; cases lowered
  obtain ⟨l, -, -, sound⟩ := Low.Encode.compile_ok compiled
  obtain ⟨ν, _, returns, -⟩ := sound (.replicate l.inputs .none) (by simp)
  refine Low.M.Post.out (Q := fun _ => False) ?_ returns
  simp only [body, Low.rounds, e, bind_assoc]
  iterate 3 mb .any => _ -
  exact Low.M.Post.throw.bind (P := fun _ => False) nofun

theorem shared_spec (h : Lowered k code own s) {n : Slice Usize} (hn : n.val.map (·.val) = sizes k.papers) (weights safeguard : Slice U8) {places : Slice U8}
    {given : Option ByteArray} (kind : k.papers.lists.isEmpty = given.isNone) (laid : arr places.val = given.getD .empty) (proof : alloc.vec.Vec U8) :
    batch.shared s n weights safeguard places proof ⦃ r => let S := seated k.papers given; given.all (k.papers.Fits ·) ∧ ∃ q,
      KL.File.batch (blake true) (drawn true) S.describe (Head.link k false (bytes weights.val))
        (k.papers.rooted (Head.link k false (bytes weights.val), Head.link k true (bytes safeguard.val))).2
        (KL.Klv.online S true false k.batch) (file proof) = some (bytes r.1.val, q) ∧
      ∀ code kept, kept.val = r.2.val.drop 1 → (bytes code.val = L own.client → Own.Holds code kept q) ∧ (bytes code.val = L own.opener → Own.Reads code kept q) ⦄ok := by
  simp only [batch.shared, lift, bind_tc_ok]
  ob o_sidx _ _ => slots h0
  ob o_sidx _ _ => spans' h2
  replace h0 : k.papers.slots = slots.val := by rw [← Layout.getD_val h0, hn]; rfl
  replace h2 : spans k.papers = spans'.val := by rw [← Layout.getD_val h2, hn]; rfl
  ob h.parts 1#usize _ rfl => s1 h1
  ob h.numbers (by simp) h1 => low hlow
  ob Layout.checked_spec _ _ _ _ => e ⟨he, fit⟩
  rw [o_deref, hlow, ← h0, ← h2, laid] at fit
  ob h.parts 2#usize _ rfl => describe hd
  ob first_state_spec _ _ _ _ _ => state ⟨long, hstate⟩
  ob o_vidx _ _ => second hsecond
  ob o_assert _ => _ first
  ob take_spec _ _ _ => root ⟨-, hroot⟩
  ob h.parts 3#usize _ rfl => s3 h3
  ob inputs_spec _ _ _ _ _ _ => inputs ⟨a, b, ha, hb, hin⟩
  ob Machine.run_spec h.compiled h3 _ => outputs ⟨ν, rs, returns, ins, outs⟩
  ob o_vidx _ _ => v hv
  ob Value.transcript_spec _ => last hlast
  ob o_assert _ => _ ended
  ob o_assert _ => _ -
  oend
  simp only [o_deref, he, ← h2, laid] at ha hb hroot long hstate
  simp only [hin, headInputs, List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_cons, List.nil_append, List.cons_append, List.cons.injEq, and_true] at ins
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, rfl, rfl⟩ := ins
  have known := start_holds (ν := ν) Own.noMeaning given kind (congrArg Val.bytes i4.symm) (congrArg Val.bytes i5.symm) (congrArg Val.bytes i7.symm)
    (congrArg Val.bytes i8.symm) fit (Bool.forall_bool.2 ⟨ha, hb⟩)
  obtain ⟨sane, e, hrs, run⟩ := (body_ok known ((seated k.papers given).guarded Own.noMeaning).toGround).out returns
  dsimp only at hrs; subst hrs
  have size : (file proof).size = proof.val.length := size_arr _
  obtain ⟨σ, ρ, ⟨known, holds, made⟩, run⟩ := run (file proof).size (by
    have : v.abs = ν e := Option.some.inj <| (congrArg (Option.map value.Val.abs) hv).symm.trans (List.getElem?_map.symm.trans (congrArg (·[0]?) outs))
    exact ⟨_, this.symm.trans hlast, (congrArg UScalar.val ended).trans (by simp [size])⟩)
  have same : Own.tests (seated k.papers (if k.papers.lists.isEmpty then none else some .empty)) = Own.tests (seated k.papers given) := by
    rw [kind]; cases given <;> rfl
  refine ⟨?_, Own.tests (seated k.papers given) k.batch.1.checks σ ρ, ?_, fun code kept e => same ▸ (Own.ownPrograms_ok holds).out made code kept ?_⟩
  · cases given; rfl
    rw [show spans k.papers = k.papers.spans from if_neg (by simp [kind])] at fit
    exact decide_eq_true fit.fits
  · have text : L (file proof) = bytes proof.val := L_arr _
    refine (batch_accepts (size ▸ long) ?_).trans (by rw [text, hroot, bytes_take, bytes_drop]; rfl)
    have options : FlashProve.Iop.isSecond ((L (file proof)).take 2) = false := by
      have : u8 second ≠ 1 := fun e => by simp [(u8_inj (y := 1#u8)).1 e] at first
      simpa [FlashProve.Iop.isSecond, text, bytes, show proof.val[1]? = some second from hsecond] using this
    have rounds := online_rounds (seated k.papers given) Own.noMeaning k.batch _ ((bytes weights.val).drop 128) ((bytes safeguard.val).drop 128) options sane
    rw [show (seated k.papers given).cards = k.papers.cards by cases given <;> rfl] at rounds
    refine Eq.trans ?_ (run _ _ rounds)
    have described : (seated k.papers given).describe = bytes describe.val ++ bytes places.val := by
      rw [hd, L_toByteArray, ← L_arr, laid]; cases given
      exacts [(List.append_nil _).symm, rfl]
    simp only [roots, List.map_cons, List.map_nil, ← i0, ← i1, ← i2, ← i3, ← i6, Val.bytes_ofBytes, Array.val_to_slice]
    rw [show (bytes state.val).toByteArray = _ from hstate, KL.File.Q.start, described, text]
    rfl
  · rw [e, List.map_drop, outs]; rfl

theorem allowed_spec {T : Papers} {n : Slice Usize} (hn : n.val.map (·.val) = sizes T) (c : files.Client) : batch.allowed n c ⦃ _ => T.allows c.request.prompt ⦄ok := by
  simp only [batch.allowed, lift, bind_tc_ok]
  ob o_vidx _ _ => heat hheat
  ob o_sidx _ _ => most hmost
  ob o_assert _ => _ low
  ob o_vidx _ _ => score hscore
  ob o_add _ _ => place hplace
  ob o_sidx _ _ => word hword
  refine ospec_mono (o_assert _) fun _ one => ?_
  replace hmost : T.hottest = most.val := by rw [← Layout.getD_val hmost, hn]; rfl
  have listed : (sizes T)[score.val + 5]? = some 1 := by
    rw [← hn, List.getElem?_map, show score.val + 5 = place.val by scalar_tac, hword, one]; rfl
  simp only [sizes, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff, Bool.toNat_eq_one, List.getElem?_eq_some_iff, List.getElem_range] at listed
  obtain ⟨_, ⟨-, rfl⟩, listed⟩ := listed
  simp only [Papers.allows, files.Client.request, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    show c.prompt.val[0]? = _ from hscore, show c.prompt.val[9]? = _ from hheat, Option.map_some, Option.getD_some, listed, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by simpa using List.ne_nil_of_mem (List.mem_of_getElem? hscore), by scalar_tac⟩

theorem all_allowed_spec {T : Papers} {n : Slice Usize} (hn : n.val.map (·.val) = sizes T) (all : Slice files.Client) :
    batch.all_allowed n all ⦃ _ => ∀ c ∈ all.val, T.allows c.request.prompt ⦄ok := by
  refine for_inv0 (fun i => ∀ c ∈ all.val.take i, T.allows c.request.prompt) (by simp) fun i _ _ inv => ?_
  unfold batch.all_allowed_loop.body
  for_next lt
  · ob o_sidx _ _ => c hc
    ob allowed_spec hn c => _ passes
    oend
    refine ⟨lt, ‹_›, rfl, ?_⟩
    rw [List.take_add_one, hc]
    exact List.forall_mem_append.2 ⟨inv, List.forall_mem_singleton.2 passes⟩
  · oend
    rwa [List.take_of_length_le (by simpa using lt)] at inv

/-- There is a request. Behind these heads the batch passes, under the layout that klv takes, and each request meets what it leaves. -/
def Passes (k : Kept) (heads : Option (FlashProve.Compiler.Link ℕ × FlashProve.Compiler.Link ℕ)) (given : files.Batch) : Prop := (given.clients.val ≠ [] ∨ given.veiled.val ≠ []) ∧ ∃ (places : Option ByteArray) (found : _),
  (places.getD .empty = given.places ∧ k.papers.lists.isEmpty = places.isNone ∧ places.all (k.papers.Fits ·) ∧ (places = none → given.layout = none)) ∧
  (∀ [KL.Klv.SlotsRead] all evidence, KL.Klv.onSealed false (some (k, heads)) (file given.proof) places all evidence =
    (KL.Klv.clients k.papers true (some found) all, KL.Klv.readingsBy k.papers (some found) evidence)) ∧
  (∀ c ∈ given.clients.val, Desk.Met k.papers.slots (16 * KL.volume k.papers.maskShape) found c) ∧
  ∀ x ∈ given.veiled.val, Desk.Opens k.papers.slots (16 * KL.volume k.papers.maskShape) found x.asked

theorem unlisted_spec {k program} (lowered : Low.batchProgram k = .ok program) {s : Slice U8} (same : bytes s.val = L program) (weights safeguard : Slice U8) (given : files.Batch) :
    batch.unlisted s weights safeguard given ⦃ _ => Passes k (some (Head.link k false (bytes weights.val), Head.link k true (bytes safeguard.val))) given ⦄ok := by
  obtain ⟨code, own, h⟩ := Lowered.of lowered same
  unfold batch.unlisted
  ob o_add _ _ => _ count
  ob o_assert _ => _ pos
  ob h.parts 0#usize _ rfl => s0 h0
  ob h.numbers (by simp) h0 => n hn
  ob o_vidx _ _ => shared h3
  ob places_spec _ _ => places ⟨read, absent⟩
  obtain ⟨seats, kind, laid, bare⟩ : ∃ seats : Option ByteArray, k.papers.lists.isEmpty = seats.isNone ∧ arr places.val = seats.getD .empty ∧ (seats = none → given.layout = none) := by
    have : (if k.papers.lists.isEmpty then 0 else 1) = shared.val := by rw [← Layout.getD_val h3, hn]; rfl
    split_ifs at this with c
    exacts [⟨none, c, by rw [read, absent this.symm]; rfl, fun _ => absent this.symm⟩, ⟨some _, Bool.eq_false_iff.2 c, rfl, nofun⟩]
  ob shared_spec h (by rw [o_deref, hn]) _ _ kind (by rw [o_deref, laid]) _ => ⟨root, outputs⟩ ⟨fits, q, accepts, tests⟩
  ob o_vrange _ _ => kept ⟨-, -, hkept⟩
  replace hkept : kept.val = outputs.val.drop 1 := by simpa using hkept.trans (List.take_of_length_le (by simp))
  ob o_vidx _ _ => slots hslots
  ob o_vidx _ _ => masks hmasks
  replace hslots : k.papers.slots = slots.val := by rw [← Layout.getD_val hslots, hn]; rfl
  replace hmasks : 16 * KL.volume k.papers.maskShape = masks.val := by rw [← Layout.getD_val hmasks, hn]; rfl
  ob h.parts 5#usize _ rfl => opener hopener
  ob h.parts 4#usize _ rfl => client hclient
  ob Desk.clients_spec _ _ _ ((tests _ _ hkept).1 hclient) ((tests _ _ hkept).2 hopener) _ => _ met
  ob Desk.veiled_spec _ _ _ ((tests _ _ hkept).2 hopener) _ => _ opened
  refine fun _ _ => ⟨by simp only [← List.length_pos_iff]; scalar_tac, seats, _, ⟨laid.symm.trans read, kind, fits, bare⟩, fun all evidence => ?_, by
      rw [hslots, hmasks, ← o_deref, ← o_deref]; exact ⟨met, opened⟩⟩
  rw [← accepts]
  simp only [KL.Klv.onSealed, KL.Klv.onOpened, Option.map_some, Option.filter_some, kind, decide_true, if_true, fits, Option.bind_some, KL.Klv.told_eq]
  cases seats <;> rfl

theorem check_spec {k program} (lowered : Low.batchProgram k = .ok program) {s : Slice U8} (same : bytes s.val = L program) (weights safeguard : Slice U8) (given : files.Batch) :
    batch.check s weights safeguard given ⦃ r => (∀ c ∈ given.clients.val, k.papers.allows c.request.prompt) ∧ batch.unlisted s weights safeguard given = ok r ⦄ok := by
  obtain ⟨code, own, h⟩ := Lowered.of lowered same
  unfold batch.check
  ob h.parts 0#usize _ rfl => s0 h0
  ob h.numbers (by simp) h0 => n hn
  ob all_allowed_spec (by rw [o_deref, hn]) _ => _ allowed
  exact fun _ yes => ⟨by rwa [← o_deref], yes⟩
end FV.Batch
