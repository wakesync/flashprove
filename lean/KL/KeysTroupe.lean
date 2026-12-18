-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysTroupe.lean: several troupes on one commitment to the weights, each with a safeguard's commitment of its own, as KL/Keys; its premises hold. -/
import KL.KeysStack
import KL.KeysShadow
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Keys (Desk Data)
open _root_.KL.Guarded
variable {p : ℕ} [Big p]
/-- Copies as trees. -/
def clothe (words : Iop.Words ℕ) : Oracles ℕ := words.map fun q => (q.1, q.2.1.tree (.salted 2 false, false), fun i => ([], q.2.2 i))
theorem kept_only {Ω V Q : Type} {law : PMF Ω} {kept kept' : Ω → Prop} {view view' : Ω → V} {part part' : Ω → Q → Option Bytes} {Opens Opens' sim e} (a : Dominated law kept view sim) (b : Unguessable law kept view part Opens e)
    (k : ∀ ω, kept' ω → kept ω ∧ view' ω = view ω ∧ part' ω = part ω ∧ Opens' ω = Opens ω) : Dominated law kept' view' sim ∧ Unguessable law kept' view' part' Opens' e := by
  refine ⟨fun y => le_trans ?_ (a y), fun x y => le_trans ?_ (b.1 x y), fun x y z => le_trans ?_ (b.2 x y z), fun x y => le_trans ?_ (b.3 x y)⟩ <;> refine Iop.Proof.event_mono fun ω _ m => ?_ <;>
    obtain ⟨u, v, w, z⟩ := k ω m.1 <;> exact ⟨u, by simpa only [v, w, z] using m.2⟩
theorem Reads.twice {α : Type} {cfg z ms cards work} {U : Iop.Verifier ℕ α} (h : Reads cfg z ms U) : ∀ {i j k}, Keys.Costs (U.dress (treed cards work) i j k) (2 * effort ms) := by
  induction h with
  | done => exact trivial
  | skip _ _ _ ih => exact ih.mono (by simp only [effort, List.map_cons, List.sum_cons]; omega)
  | message _ _ ih => exact fun x => (ih x).mono (by simp only [effort, List.map_cons, List.sum_cons]; omega)
  | oracle _ _ ih => exact ⟨by simp only [effort, List.map_cons, List.sum_cons, Move.effort]; omega, ih.mono (by simp only [effort, List.map_cons, List.sum_cons, Move.effort]; omega)⟩
  | query _ _ _ ih => exact ⟨by simp only [effort, List.map_cons, List.sum_cons, Move.effort]; omega, fun x => (ih x).mono (by simp only [effort, List.map_cons, List.sum_cons, Move.effort]; omega)⟩
  | @toss _ _ bits counts made watch ms U _ _ ih =>
    intro i j k
    have e : effort (.draw bits counts made watch :: ms) = 2 ^ (bits + 9) + counts.sum + 4 + effort ms := rfl
    have toss : Keys.Costs (.draw ((List.range counts.sum).map .place) fun c => (U c).dress (treed cards work) i (j + 1) k) (counts.sum + 3 + 2 * effort ms) := ⟨by simp, fun c => (ih c).mono (by simp)⟩
    rw [e]; generalize 2 ^ (bits + 9) = y; unfold Iop.Verifier.dress; dsimp only; split
    exacts [toss.mono (by omega), ⟨by omega, toss.mono (by omega)⟩]
namespace Troupe
variable {I : Type} (C : Troupe p I)
abbrev bareAt (m : C.Mode) := (C.strings.at (T := C.kinds (C.S.Both C.H)) m).dress (C.laidAll m)
abbrev Tries : Type := C.Mode → C.Secrets → C.S.Both C.H → C.S.Reel C.H → Texts → List Bytes → Bytes → Bytes → Bool → Iop.Prover ℕ (System.Outcome p)
/-- The honest prover of a batch, and the copies that it opens. -/
def real : C.Tries := fun m x d t l s => ((C.crew s x).at m.1).attemptBoth (C.plan m.1) ((C.crew s x).wit m.1) false m.2 (C.W.load s x) d t l
abbrev words (x : C.Secrets) (d : C.S.Both C.H) (s : List Bytes) := (C.S.at s).copies C.H (C.W.load s x) d
abbrev Indexed (x : C.Secrets) (d : C.S.Both C.H) (s : List Bytes) := (C.S.at s).Indexed C.H (C.W.load s x) d
variable {X D : Type} (mix : X → C.Secrets) (join : D → C.S.Both C.H) (pick : List Bytes → List Bytes) (admits : C.Mode → List ClientRequest → Prop)
def desk (tries : C.Tries) : Desk X D ℕ ℕ where
  Mode := C.Mode
  Tape _ := C.S.Reel C.H
  Q m := Kits.on (C.bareAt m) (fun _ _ _ _ => .reject) [] (Keys.hollow 0) (Keys.hollow 0)
  rounds m s := (C.bareAt m).rounds (pick s)
  tape _ := CodeToy.uniform _
  seat m x t l slot := let e := C.entry m (mix x) t l slot; ⟨e.prompt, e.output, [], e.masks, [], e.replyMask, [], e.verdictMasks, []⟩
  attempts m x d t l s a b second := ([0, second.toUInt8], (tries m (mix x) (join d) t l (pick s) a.1 b.1 second).dress ((C.room m.1).batchLayout second) 0 0 0 true)
  slot _ i := i
  relation x := C.relation (mix x).1
  reports x := C.reports (mix x)
  masks m outcome slot prompt output := ((C.room m.1).input m.2 slot prompt output).map fun mine => ((C.room m.1).unsealed (C.plan m.1) outcome mine, List.replicate 20 0)
  verdictMasks m outcome slot verdict := (C.room m.1).unsealed (C.plan m.1) outcome ((C.room m.1).reading m.2 slot (verdict.getD 0))
  admits := admits
/-- These provers follow the schedules, and where tables and indices fit they are twins of the honest prover. -/
structure Near (tries : C.Tries) : Prop where
  follows : ∀ m x d t l s a b second, Follows (C.room m.1).config (C.room m.1).begin ((C.room m.1).online second) (tries m x d t l s a b second)
  same : ∀ m x d t requests s a b second, C.Met x m requests → C.Indexed x d s a b → let laid (f : C.Tries) := (f m x d t (System.texts requests) s a b second).dress ((C.room m.1).batchLayout second) 0 0 0 true
    Keys.Twin (¬second) (laid C.real) (laid tries)
/-- The verifier without its last check, and the shadows along it. -/
def lax (m : C.Mode) (s : List Bytes) (a b : Bytes) (second : Bool) := let S := (C.fed s).at m.1
  loose S.config S.toGround (fun σ ρ => (second, σ, ρ)) (S.online second) S.begin (S.seenBoth m.2 a b) 0
def shade : C.Tries := fun m x d t l s a b second => Keys.shadow (C.lax m s a b second) (C.real m x d t l s a b second) (C.words x d s)
variable {C mix join pick admits} {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε)
include r
theorem Steady.masked {tries} {m : C.Mode} {x d s' u v members} (met : C.Met (mix x) m (members.map (·.1))) (t s) {σ ρ}
    (served : ((C.crew s (mix x)).at m.1).Served (C.plan m.1) ((C.crew s (mix x)).wit m.1) m.2 (C.W.load s (mix x)) t (System.texts (members.map (·.1))) (false, σ, ρ)) :
    Desk.Before.Masked (B := C.desk mix join pick admits tries) some ⟨x, d, s', u, v, m, members⟩ t (false, σ, ρ) := by
  have yes : (C.room m.1).passes := (r.one.each m.1).passes
  have plans : (C.plan m.1).passes (C.room m.1).toPair := (r.one.plans m.1).1
  rw [Guarded.Served] at served
  erw [r.entry_at s m (mix x)] at served
  refine ⟨fun member mem => ?_, fun slot (lt : slot < (C.room m.1).slots) => ?_⟩
  · have found := List.mem_zipIdx_iff_getElem?.1 mem
    have lt : member.2 < (C.room m.1).slots := by
      have : member.2 < members.length := (List.getElem?_eq_some_iff.1 found).1
      have : _ ≤ (C.room m.1).slots := (met []).1
      rw [List.length_map] at this; omega
    have text : (System.texts (members.map (·.1))).getD member.2 ([], []) = (member.1.1.prompt, member.1.1.output) := by
      rw [System.texts, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, found]; rfl
    refine ⟨lt, fun _ h => ne_of_lt h, fun rel => ⟨congrArg Prod.fst text, congrArg Prod.snd text, ?_⟩⟩
    obtain ⟨mine, input⟩ : ∃ mine, (C.room m.1).input m.2 member.2 member.1.1.prompt member.1.1.output = some mine := Option.isSome_iff_exists.1 (rel.2.2 _ lt)
    have := (served _ lt).1
    change _ → (C.room m.1).client .. = true at this
    change ((C.room m.1).input _ member.2 _ _).map _ = some ((C.entry m (mix x) t (System.texts (members.map (·.1))) member.2).masks, List.replicate 20 0)
    simp only [entry, Guarded.entry, text, client, input] at this ⊢
    exact congrArg (fun x => some (x, List.replicate 20 0)) (Guarded.unsealed_eq _ _ yes plans (of_decide_eq_true (this rel)).2)
  · have pass := List.find?_some (served _ lt).2
    refine (Guarded.unsealed_eq _ _ yes plans pass).symm.trans (congrArg (fun v => (C.room m.1).unsealed (C.plan m.1) _ ((C.room m.1).reading m.2 slot v)) ?_)
    show C.verdict .. = Option.getD ((C.reports (mix x) m (members.map (·.1)))[slot]?.bind some) 0
    simp [reports, lt]
theorem Steady.rare {m x d s a a' requests} (met : C.Met x m requests) (e : C.Indexed x d s a a') : ∑' t, PMF.uniformOfFintype _ t * (C.real m x d t (System.texts requests) s a a' false).dropped ≤ ε := by
  have k := r.1 s x
  obtain ⟨plans, -, certs, tails, ok, far, le⟩ := k.plans m.1
  have c := k.each m.1; have := c.fed
  exact ((tails.tails.mean true (C.W.model.branch x.1) fun tape => (CpEnds.dropped (ends_at c.passes plans c.settled (k.branch _ _) tape false (met s) e)).trans
    (Guarded.hazard_at _ _ _ c.passes plans ok c.settled far (k.branch _ _) (met s) tape e)).trans (up_mono le_self_add)).trans le
theorem Steady.laid (m : C.Mode) (x d s l) (u v : Data) (τ) (table : ℕ → ℕ → Bytes) (shown : ∀ q ∈ C.words x d s, ∀ place ∈ ((C.fed s).at m.1).openedOf τ q.1, place < q.2.1.symbols → table q.1 place = q.2.2 place) :
    let L := (C.room m.1).batchLayout false; let laid t := ((C.real m x d t l s u.1 v.1 false).dress L 0 0 0 true).play τ (clothe (C.words x d s)) [] []; let view t := (([0, 0] : Bytes), (laid t).moves, (laid t).result.1)
    Dominated (PMF.uniformOfFintype (C.S.Reel C.H)) (fun t => (laid t).result.2) view
      (((((C.fed s).at m.1).simulateBoth (C.plan m.1).view C.H.size m.2 τ [u, v] [table KL.given, table guardWord]).map (·.2)).map fun z => ([0, 0], Iop.Proof.dressMoves L z.1 0 0 0, z.2)) ∧
    Unguessable (PMF.uniformOfFintype (C.S.Reel C.H)) (fun t => (laid t).result.2) view (fun t => (laid t).part) (fun t => (laid t).Opens) g ∧
    ∀ t, (laid t).result.2 → ∃ σ ρ, (laid t).result.1 = (false, σ, ρ) ∧ ((C.crew s x).at m.1).Served (C.plan m.1) ((C.crew s x).wit m.1) m.2 (C.W.load s x) t l (false, σ, ρ) := by
  intro L laid view
  have k := r.1 s x
  let play t := (C.real m x d t l s u.1 v.1 false).play τ (C.words x d s) [] []
  have alike t : (laid t).Alike ⟨[] ++ Iop.Proof.dressMoves L (play t).moves 0 0 0, ((play t).result, (play t).kept), Iop.Proof.dressSent L (play t).sent 0⟩ :=
    Iop.Proof.Bares.self.play τ (first := []) rfl (.inr fun _ => Iop.Proof.look_cons rfl fun _ => Iop.Proof.look_cons rfl fun _ => rfl)
  have kept {t} (y : (laid t).result.2) : (play t).kept := (congrArg Prod.snd (alike t).2.1).symm.trans y
  obtain ⟨dom, shut, served⟩ := beside (W := (C.crew s x).wit m.1) (mode := m.2) (x := C.W.load s x) (k.each m.1).passes (k.plans m.1).1 (k.branch m.1 _) τ d u v l (table KL.given) (table guardWord)
    (List.forall_mem_cons.2 ⟨shown _ (.head _), List.forall_mem_singleton.2 (shown _ (.tail _ (.head _)))⟩)
  let f (z : List (Iop.Move ℕ) × System.Outcome p) := (([0, 0] : Bytes), Iop.Proof.dressMoves L z.1 0 0 0, z.2)
  have seen t : view t = f ((play t).moves, (play t).result) := congrArg₂ (fun a b => (([0, 0] : Bytes), a, b)) (alike t).1 (congrArg Prod.fst (alike t).2.1)
  refine ⟨Iop.Proof.dominated_map f dom (fun _ => kept) seen, (Iop.Proof.unguessable_of f shut (fun _ => kept) seen (fun t => (Iop.Proof.leaves_alike (alike t)).1) fun t _ => (Iop.Proof.leaves_alike (alike t)).2).more (k.small.2 m.1).2.2.1, fun t y => ?_⟩
  obtain ⟨a, z⟩ := served t (kept y)
  have e : (play t).result = (false, (play t).result.2.1, (play t).result.2.2) := Prod.ext z rfl
  exact ⟨_, _, (congrArg Prod.fst (alike t).2.1).trans e, (congrArg (Guarded.Served _ _ _ _ _ _ _) e).mp a⟩
set_option maxHeartbeats 800000 in
def Steady.deskGood {tries} (near : C.Near tries) {copies : X → D → Oracles ℕ} (lent : ∀ x d s, copies x d = clothe (C.words (mix x) (join d) s)) {Runs : (C.desk mix join pick admits tries).Before → Prop}
    (runs : ∀ v, Runs v → C.Met (mix v.x) v.batch.mode (v.batch.members.map (·.1)) ∧ C.Indexed (mix v.x) (join v.d) (pick v.string) v.a.1 v.b.1)
    {opens trees start asks : ℕ} (wide : C.H.opens ≤ opens) (room : w + n ≤ trees) (few : ∀ i second, effort ((C.room i).online second) ≤ asks) :
    (C.desk mix join pick admits tries).Good some copies Runs opens ε g ⟨2 * w + 1, 4 * w + 2, w, n, start, asks + 1⟩ trees (2 ^ 35) asks where
  places m s τ name := ((C.fed (pick s)).at m.1).openedOf τ (if name = KL.given then KL.given else guardWord)
  online m s τ a b table := ((((C.fed (pick s)).at m.1).simulateBoth (C.plan m.1).view C.H.size m.2 τ [a, b] [table KL.given, table guardWord]).map (·.2)).map fun z => ([0, 0], Iop.Proof.dressMoves ((C.room m.1).batchLayout false) z.1 0 0 0, z.2)
  few m _ τ i := ((((C.room m.1).openedOf_le τ (if i = KL.given then KL.given else guardWord)).trans ((of_decide_eq_true (r.one.plans m.1).1).2.2.1 _ (by split <;> simp [Pair.begin]))).trans (r.one.small.2 _).2.2.2).trans wide
  hides v τ run := by
    obtain ⟨met, fit⟩ := runs v run
    obtain ⟨x, d, s, a, b, m, members⟩ := v
    intro kept
    let B := C.desk mix join pick admits tries; let v : B.Before := ⟨x, d, s, a, b, m, members⟩
    obtain ⟨dom, shut, served⟩ := r.laid m (mix x) (join d) (pick s) (System.texts (members.map (·.1))) a b τ (fun name place => if place ∈ ((C.fed (pick s)).at m.1).openedOf τ (if name = KL.given then KL.given else guardWord) then
      ((copies x d).lookup name).elim [] fun o => if place < o.1.leaves then (o.2 place).2 else [] else []) (by
        rw [lent _ _ (pick s)]; exact List.forall_mem_cons.2 ⟨fun _ a b => (if_pos a).trans (if_pos b), List.forall_mem_singleton.2 fun _ a b => (if_pos a).trans (if_pos b)⟩)
    rw [← lent] at dom shut served
    have same {t} (y : (v.play copies t τ).result.2) := (((near.same m (mix x) (join d) t _ (pick s) _ _ false met fit).play τ (copies x d) [] []).resolve_left fun u => u.2.2 y).symm
    obtain ⟨dom, shut⟩ := kept_only (kept' := fun t => (v.play copies t τ).result.2) (view' := (v.view copies · τ)) (part' := fun t => (v.play copies t τ).part) (Opens' := fun t => (v.play copies t τ).Opens) dom shut
      fun t y => have e := same y; ⟨(congrArg (·.result.2) e).symm.trans y, congrArg (fun z : Play ℕ _ => (([0, 0] : Bytes), z.moves, z.result.1)) e, congrArg (·.part) e, congrArg (·.Opens) e⟩
    refine ⟨Iop.Proof.dominated_at (law_uniform (C.S.Reel C.H)) dom, Iop.Proof.unguessable_at (law_uniform (C.S.Reel C.H)) shut, fun t y => ?_⟩
    obtain ⟨σ, ρ, e, u⟩ := served t ((congrArg (·.result.2) (same y)).symm.trans y)
    have e' : (v.play copies t τ).result.1 = (false, σ, ρ) := (congrArg (fun z : Play ℕ _ => z.result.1) (same y)).trans e
    show v.Masked some t (v.play copies t τ).result.1
    rw [e']; exact r.masked (tries := tries) (x := x) (m := m) (members := members) met t (pick s) u
  drops v run := have ⟨met, fit⟩ := runs v run
    Iop.Proof.tsum_at (law_uniform (C.S.Reel C.H)) (fun t => (near.same _ _ _ t _ _ _ _ false met fit).dropped.trans (Iop.Proof.dropped_dress (by rintro _ _ ⟨⟩; exact fun _ _ => Cell.place.inj) ..)) (r.rare met fit)
  quiet _ _ := trivial
  plain m := have k := (r.one.small.2 m.1).1.1; ⟨rfl, k.1, k.2, k.2.trans (by omega)⟩
  small v t := by
    let m := v.batch.mode; let S := C.room m.1; have yes : S.passes := (r.one.each m.1).passes
    have f := near.follows m (mix v.x) (join v.d) t (Desk.texts (v.batch.members.map (·.1))) (pick v.string) v.a.1 v.b.1 false
    rw [lent _ _ []]
    refine ⟨⟨rfl, f.regular' (fun j => (S.work_le _ j).1) (S.trees_begin yes rfl rfl), fun τ => ?_⟩, rfl⟩
    have index := f.play' (cards := (S.cards.getD · 0)) (work := (S.batchLayout false).work) τ
    have le : spokenIn (S.online false) ≤ w := S.lengths.2.2.trans (r.one.small.2 m.1).1.2.1
    refine ⟨(index ..).1.trans ?_, (states_le _ _).trans ((Nat.mul_le_mul_left 2 (index ..).1).trans ?_), (index ..).2.trans ?_⟩
    exacts [show 0 + 2 * spokenIn (S.online false) ≤ 2 * w + 1 by omega, show 2 * (0 + 2 * spokenIn (S.online false)) ≤ 4 * w + 2 by omega, show 0 + spokenIn (S.online false) ≤ w by omega]
  sends m := ⟨_, shapes_fit' (((C.room m.1).lengths.2.2.trans (r.one.small.2 m.1).1.2.1).trans (by omega)) (Option.isSome_of_eq_some (Pair.ran (r.one.each m.1).passes false).1), fun _ _ _ _ _ _ _ => (near.follows ..).sends'⟩
  turn m x d t l s a b c := by
    have f := near.follows m (mix x) (join d) t l (pick s) a.1 b.1 c
    cases c <;> exact ⟨f.aside, fun _ _ _ => few_le (f.runs' (fun x => by rw [Nat.zero_add]; rfl) _ _ _) (few ..)⟩
  quick := le_rfl
/-- The verifier accepts the honest prover's result, unless a first attempt is dropped. -/
theorem Steady.takes {m x d s a a' requests} (met : C.Met x m requests) (e : C.Indexed x d s a a') (t later) {agree : _ → _ → Prop}
    (hp : ∀ out, ((C.crew s x).at m.1).Served (C.plan m.1) ((C.crew s x).wit m.1) m.2 (C.W.load s x) t (System.texts requests) out → agree out out) :
    (((C.fed s).at m.1).proofBatch m.2 later a a').Accepts (¬later) agree (C.real m x d t (System.texts requests) s a a' later) (C.words x d s) := by
  have k := r.1 s x; have c := k.each m.1; have := c.fed; have plans := (k.plans m.1).1; have hd := k.branch m.1 x.1
  obtain ⟨fin, y, done, last, -⟩ := final_of c.passes plans later hd
  obtain ⟨core, -, words⟩ := both_core (S := (C.crew s x).at m.1) (H := C.plan m.1) (W := (C.crew s x).wit m.1) (x := C.W.load s x) (drawn := d) (texts := System.texts requests) (rand := tapeLeaf t) (mode := m.2) c.passes later e
  have none := (((of_decide_eq_true plans).2.2.2.2.2.2 _ hd).2 later).1
  have drop {σ} {K A : Prop} (h : ((C.crew s x).at m.1).hoped ((C.plan m.1).plan true later (((C.crew s x).wit m.1).model.branch x.1)) σ → K) (a : K → A) : ¬later ∧ ¬K ∨ A := by
    by_cases k : K
    exacts [.inr (a k), .inl ⟨fun s => k (h fun d hd => absurd (none s ▸ hd) List.not_mem_nil), k⟩]
  exact Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) (both_visible (S := (C.crew s x).at m.1) c.passes)))
    (core.accepts (c.settled.1.2 m.2) y done (last ▸ (Pair.ran c.passes _).2.1) words ((ends_at c.passes plans c.settled hd t _ (met s) e).mono fun z σ ρ h => drop h fun k => ⟨k.1, hp _ k.2⟩))
theorem Steady.near : C.Near C.shade where
  follows _ _ _ _ _ _ _ _ _ := (loose_reads ..).follows ..
  same m x _ t _ s _ _ second met e := Keys.shadow_twin _ _ _ _ _ _ (Guarded.both_follows _ _ _ ((r.1 s x).each m.1).passes ..).long (Keys.Under.accepts _ (under_loose ..) (r.takes met e t second fun _ _ => rfl))
def Steady.formed {copies : X → D → Oracles ℕ} (lent : ∀ x d s, copies x d = clothe (C.words (mix x) (join d) s)) {asks} (few : ∀ i second, 2 * effort ((C.room i).online second) ≤ asks) :
    (C.desk mix join pick admits C.shade).Formed copies asks where
  form m s o a b := (C.lax m (pick s) a.1 b.1 (Iop.isSecond o)).dress ((C.room m.1).batchLayout (Iop.isSecond o)) 0 0 0
  tracks v t c := by
    have yes : (C.room v.batch.mode.1).passes := (r.one.each _).passes
    rw [lent _ _ (pick v.string)]
    cases c <;> exact (loose_reads ..).tracks (given := clothe (C.words (mix v.x) (join v.d) (pick v.string))) (fun j => ((C.room v.batch.mode.1).work_le _ j).1) ((C.room v.batch.mode.1).trees_begin yes rfl rfl)
      (List.forall_mem_cons.2 ⟨(C.S.model.salted_word (sides r.one.base.1.passes).1 2 _).2.2.2.2.2, List.forall_mem_singleton.2 (C.S.safe.salted_word (sides r.one.base.1.passes).2 2 _).2.2.2.2.2⟩)
  costs m _ _ _ _ := (loose_reads ..).twice.mono (few ..)
end Troupe

/-- Troupes on one first stack, each with a second stack of its own. Each picks its string from a common one. -/
structure Band (p : ℕ) [Big p] where
  n : ℕ
  I : Fin n → Type
  C : ∀ k, Troupe p (I k)
  model : Stack p
  guard : Fin n → Stack p
  mix : ∀ k, model.Root × (guard k).Root → (C k).Secrets
  join : ∀ k, model.Drawn × (guard k).Drawn → (C k).S.Both (C k).H
  pieces : List Bytes
  pick : Fin n → List Bytes → List Bytes
  trees : ℕ
namespace Band
variable (B : Band p)
abbrev Admits : Type := ∀ k, (B.C k).Mode → List ClientRequest → Prop
def keys (admits : B.Admits) (tries : ∀ k, (B.C k).Tries) : Keys ℕ ℕ :=
  ⟨B.n, B.model.store, fun k => (B.guard k).store, fun k => (B.C k).desk (B.mix k) (B.join k) (B.pick k) (admits k) (tries k), some, B.pieces, guardWord, B.trees, 2 ^ 35⟩
/-- The stacks hold the copies that the troupes open, at every string, and their one-time proofs pass the troupes' checks. -/
structure Lends : Prop where
  sides : B.model.guard = false ∧ ∀ k, (B.guard k).guard = true
  copies : ∀ k x d s, [B.model.store.copy x.1 d.1, (B.guard k).store.copy x.2 d.2] = clothe ((B.C k).words (B.mix k x) (B.join k d) s)
  index : ∀ k x d s a b, B.model.store.Fit x.1 d.1 a → (B.guard k).store.Fit x.2 d.2 b → (B.C k).Indexed (B.mix k x) (B.join k d) s a.1 b.1
  string : ∀ k (g : Bytes → Bytes), B.pick k (B.pieces.map g) = (B.C k).S.index.pieces.map g
  hands : ∀ k x d, let S : Spun p := (B.C k).S; ∃ c, S.Hands (B.C k).H (B.C k).W c (B.mix k x) (B.join k d) ∧ (c.model.secret = (B.mix k x).1 ∧ (c.safeguard _ rfl).secret = (B.mix k x).2) ∧
    ∀ s σ, S.stack (B.C k).H c false s σ = B.model.store.release x.1 (d.1, σ) ∧ S.stack (B.C k).H c true s σ = (B.guard k).store.release x.2 (d.2, σ)
variable {B} {admits : B.Admits} {w b n start asks opens serves spare : ℕ} {g ε : ℝ≥0∞}
def Lends.good (lends : B.Lends) (r : ∀ k, (B.C k).Steady w b n g ε) (firm : B.model.Firm w start ε ∧ ∀ k, (B.guard k).Firm w start ε) (x : (B.keys admits fun k => (B.C k).shade).Secrets)
    (met : ∀ k m, (∀ l, admits k m l → (B.C k).Met (B.mix k (x.1, x.2 k)) m l) ∧ ∀ s, (B.C k).Met (B.mix k (B.model.blank, s)) m [])
    (wide : (∀ k, (B.C k).H.opens ≤ opens) ∧ opens * serves ≤ B.model.H.opens * B.model.H.serves ∧ ∀ k, opens * serves ≤ (B.guard k).H.opens * (B.guard k).H.serves) (room : w + n + 2 ≤ B.trees)
    (few : ∀ k i second, 2 * effort (((B.C k).room i).online second) ≤ asks) (pieces : B.pieces.length ≤ start) (some : ∀ k, Nonempty (B.C k).Mode) :
    (B.keys admits fun k => (B.C k).shade).Good x ⟨opens, serves, spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, asks + 1⟩ ⟨2 * w + 1, 4 * w + 2, w, 1, start, 0⟩ asks where
  model := firm.1.good (show w + 2 ≤ B.trees by omega) wide.2.1
  guard k := (firm.2 k).good (show w + 2 ≤ B.trees by omega) (wide.2.2 k)
  names := ⟨show guardWord ≠ B.model.name by rw [Stack.name, lends.sides.1]; decide, fun k => show (B.guard k).name = guardWord by rw [Stack.name, lends.sides.2]; rfl⟩
  desk k := (r k).deskGood (r k).near (lends.copies k) (fun v ⟨a, _, b, c⟩ => ⟨by
    obtain ⟨e, a⟩ | ⟨e | e, a⟩ := a <;> rw [e]
    exacts [(met k _).1 _ a, a ▸ (met k _).2 _, a ▸ (met k _).2 _], lends.index k _ _ _ _ _ b c⟩) (wide.1 k) (show w + n ≤ B.trees by omega) fun i c => (Nat.le_mul_of_pos_left _ two_pos).trans (few k i c)
  formed k := (r k).formed (lends.copies k) (few k)
  pieces := pieces
  some := some
end Band
end KL
