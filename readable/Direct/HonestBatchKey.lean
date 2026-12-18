-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key's batch has an honest twin. -/
import Direct.HonestBatch
import Direct.HonestBatchText
import Direct.HonestTop
import Direct.BatchKind
import Direct.BatchModed
import Direct.Keyed
import Direct.BookingLaid
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll Model
theorem Committed.On.stores [Setting] {C : Committed} {f word source secret} {D : Programs} {L : Direct.Ledger} (h : C.On f) (z : C.Sized)
    (e : D.code = C.code C.symbols ∧ D.rows = C.rows + C.spare ∧ D.tail = C.tails)
    (kept : keptRows word C.copySymbols (C.rows + C.spare) (C.columns + C.tails) 0 C.skipped source ∈ L.words word)
    (right : ∀ h, L.path h → VowCopied D (Setting.start (word + 1)) (Setting.start (word + 2)) (h.leaves source) (h.leaves secret)) :
    L.Stores f.copy word source secret := by
  obtain ⟨_, _, rfl⟩ := h
  refine ⟨by rw [Frame.kept, add_comm]; exact kept, z.2.2.1, fun h p => ?_⟩
  have := right h p
  simp only [VowCopied, Programs.shape, e, ← kept_answers (id := word) (n := f.copy.n) _ z.2.2.2.1.ne', Committed.code, codeOf, Nat.add_sub_cancel, add_comm f.length,
    Nat.add_sub_cancel_left] at this
  exact this
variable {seating : P Seating} {body : [Seating] → (String → Own) → F (List OwnCheck)} {K : Key} {file passes p choices names rows recv N L J X q w l}
theorem laid_reads [M : Model] [Setting] {o : Oracles.V} {L : Direct.Ledger} (eight : M.cards = 8 ∧ cardCount = 8) (a : L.Reads o.stack[0]! M.rowLength wts)
    (b : L.Reads o.stack[1]! (2 ^ 23) guardWts) (i : ℕ) : ∀ q ∈ (stock.zip (modelLayout ++ [guardLayout]))[i]?, let z := o.stack[q.2.stack]!
      q.1 ≠ [] ∧ z.limbs = 1 ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ part n, stocked (h.leaves wts) (h.leaves guardWts) i [part, n] =
        stackRows z (q.2.entry cardCount (z.oracle.code.length / cardCount) part (Readable.volume q.1[part]!.columns) n) := fun q m => by
  obtain ⟨u, v⟩ := List.getElem?_zip_eq_some.1 m
  obtain ⟨some, e, k, -, c⟩ := kept_at (i := i) (q := (q.1, q.2.plain)) (List.getElem?_zip_eq_some.2 ⟨u, by
    rw [show modelLayout.V ++ [guardLayout.V] = (modelLayout ++ [guardLayout]).map Kept.plain by rw [List.map_append]; rfl, List.getElem?_map, v]; rfl⟩)
  have len : modelLayout.length = modelOracles.length := by simp [modelLayout, layOracles]
  obtain rfl : q.2 = k := by
    split at c <;> rw [c.1]
    · rw [List.getElem?_append_left (by omega)] at v; simp [v]
    · rw [List.getElem?_append_right (by omega)] at v; exact List.mem_singleton.1 (List.mem_of_getElem? v)
  dsimp only at e ⊢; unfold stocked; rw [← e, eight.1, eight.2]
  split at c <;> rename_i lt <;> simp only [c.2, a.1, a.2.1, b.1, b.2.1, lt, if_true, if_false] <;> rw [← c.1] <;>
    refine ⟨some, trivial, fun h D μ p _ _ => .symm ?_⟩
  exacts [a.2.2 h D μ p .., b.2.2 h D μ p ..]
section
variable [M : Outline] [U : Stored]
/-- The prover completes the stages if it has a filling. -/
def Roll.Job.Completes [Setting] (J : Roll.Job) (L : Bridge.Setup) (m : J.M.Mode) (Q : Seating.V) (body : FV (List OwnCheck.V))
    (aim : Aim → Direct.Ledger → Prop := (Caters · Q (ownOf Q) ·)) : Prop :=
  ∀ A (o : Oracles.V) (L' : Direct.Ledger), L'.own = {} → L'.Reads o.stack[0]! U.frame.length wts U.limbs → L'.Reads o.stack[1]! (2 ^ 23) guardWts →
  (∀ h, L'.path h → (J.b.Format (weightsAt L (h.leaves wts)) ∧ ∃ x, Rolled Q (h.leaves 14) x) ∧ ServesIf J.kept
    { J.b with data := J.b.data ++ J.E m, rules := J.b.rules ++ J.H.promised } (weightsAt L (h.leaves wts)) (guardAt L (h.leaves guardWts)) (Rolled Q (h.leaves 14))) →
  aim A L' → Direct.Completes A body (ownOf Q "verdict") o L'
/-- The prover is one of those named. -/
def BatchHinted [Setting] (x : Inputs) (file : ℕ) (sv : V Seating.V) (bv : Seating.V → (String → Own) → FV (List OwnCheck.V)) : Prop :=
  Hinted (.batch x) (checkedByReaders.V (proveBatch.V (U.frame.copy.stackV 1 U.width) (guardFrame.copy.stackV 8 guardWidth) (indexFrom file) sv bv file none U.limbs))
/-- Whom a plan with these masks serves has S. -/
def Roll.Job.Aims [Setting] (J : Roll.Job) (m : J.M.Mode) (Q : Seating.V) (masks : (ℕ → ℕ → Direct.F) → Leaves Direct.F → Direct.Values)
    (S : Direct.Hid → Holder → Prop) : Prop :=
  let own := Roll.numbered M.terms (tops <| ownOf Q · |>.shape); let listed := Roll.Listed (requests.V Q * (42 + verdicts)) own
  ∀ R τ h a mine, Rigged R M.terms own → M.terms.question ≠ 0 → R.maskOf = masks → Inside J.lists (Ken.cut ⟨R.maskKen, []⟩ (R.P.mix τ a)) (J.M.data m) →
    (listed (h.leaves roll) a → ∃ y, OneSeat (requests.V Q) (∃ m t, J.places m t ∧ · < t.length) y ∧ Inside own (leavesOf M.terms (own.map (·.1)) y) a) →
    R.whom (fun σ => listed (σ roll) σ) τ h a → (∀ n, ownNumber n ∈ R.P.own → mine n = a (ownNumber n)) → S h mine
variable (k : K.Batched seating @body file passes p choices) (f : K.listing.Formed N L) (moded : Job.Moded J K.listing N) (eight : M.cards = 8)
  (cut : U.limbs = 1 ∨ 8 * U.limbs * U.width ∣ U.frame.length)
include k f moded eight cut
theorem Key.Batched.proved_by {y n masks} {p' : Parameters} (par : p'.cards = M.cards ∧ p'.folds = 1) (none : p'.share = 0 ∧ p'.forms = [])
    (seated : RunsTo seating fun Q => Q.names = names ∧ Q.rows = rows ∧ Q.parts = n)
    (twins : ∀ [Setting], ∃ sv bv, ((∀ ω, den ω seating sv ∧ den ω @body bv) ∧ BatchHinted y file sv bv) ∧ ∀ m, Setting.layout = J.lay m → cardCount = 8 → Paging → Unclassed →
      Makes sv fun Q => Q.Like names rows recv n ∧ ∃ S, J.Aims m Q (masks Setting.future) S ∧
        J.Completes L m Q (bv Q (ownOf Q)) fun A L => ∀ h, L.good h → ∀ mine, A.serves h mine → S h mine) :
    BatchProved y K N L J X masks ⟨p', batchRun seating @body file >>= finishBatch⟩ choices := by
  obtain ⟨shape, eq, numbers⟩ := k.numbered seated; have slots := (k.owns seated).2
  have twinned [Setting] {p future sv bv} (o : (K.listing.batchGiven N p future J.Fits).Frames) h := have a := k.starts f.indexed o.2.2.1 o.2.2.2.1
    den_proof (n := U.limbs) (file := file) (sv := sv) (bv := bv) (seating := seating) (body := @body) (den_stack (width := U.width) a.1) (den_stack (f := guardFrame.copy) (width := guardWidth) a.2.1)
      (den_startIndex (file := file) (ω := .bare) a.2.2) h
  refine ⟨none.1, _, rfl, fun _ o => let ⟨_, _, h, _⟩ := twins; ⟨_, twinned o (h.1 _)⟩, fun z u _ => ?_⟩
  intro future K' W R wit
  have ids : K.batch.own.map (·.id) = (Roll.numbered M.terms fun k => tops (shape k)).map (·.1) := by rw [← numbers, List.map_map]; rfl
  have told : M.terms.keys[(K.batch.own.map (·.id)).idxOf K.batch.told]? = some "verdict" := by rw [ids, ← numbers, ← k.terms]; exact f.told.1
  change (K'.slim N).part.own = _ at numbers
  have low i (m : i ∈ K.batch.data.map (·.1)) : 2 ^ 44 ≤ i := (List.forall_mem_map.2 f.tidy.batch.1.listed.2 i m).1
  have rig : Rigged R M.terms (Roll.numbered M.terms fun k => tops (shape k)) := ⟨numbers ▸ rfl, rfl, by
      obtain ⟨_, _, _, _, -, fin, e⟩ := k.ran (c := ⊤) fun _ _ _ _ => trivial
      obtain ⟨-, -, _, _, -, -, rfl⟩ := finish_ok fin; show tops K.batch.mask = []; rw [e, Program.arranged_eq]; rfl,
    fun m => by
      obtain ⟨y, m, e⟩ := List.mem_map.1 m; obtain m | m := List.mem_append.1 m
      · obtain ⟨x, n, rfl⟩ := List.mem_map.1 m; exact absurd (e ▸ low _ (List.mem_map_of_mem n)) (by decide)
      · obtain ⟨_, _, u, rfl⟩ := mem_numbered.1 (numbers ▸ List.mem_of_mem_filter m); rw [(own_number u).1] at e; simp [mask] at e; omega,
    fun y u ne => List.mem_append_right _ (List.mem_filter.2 ⟨numbers ▸ u, decide_eq_true fun e => ne (ids ▸ e ▸ told)⟩)⟩
  have many : holders (K'.slim N).unfed = K.slots * (42 + Readable.verdicts) := by rw [mul_add, ← k.verdicts, ← show (K'.slim N).classes = 42 from if_pos f.indexed]; rfl
  have held : W.held = fun σ => Roll.Listed (K.slots * (42 + Readable.verdicts)) (Roll.numbered M.terms fun k => tops (shape k)) (σ roll) σ := many ▸ numbers ▸ rfl
  refine ⟨fun τ h _ => held ▸ rig.served τ h, fun o => ?_⟩
  obtain ⟨sv, bv, means, seats⟩ := twins
  refine ⟨_, _, _, den_app checkedByReaders.den (twinned o (means.1 _)), ⟨means.2, rfl⟩, fun opened => ?_⟩
  obtain ⟨m, lay⟩ := opened.fits
  have sizes : cardCount = M.cards ∧ Setting.parameters.folds = 1 := by rw [cardCount, o.1]; rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact par
  have cards := sizes.1.trans eight
  have lists y (u : y ∈ J.lists) : 2 ^ 44 ≤ y.1 ∧ Setting.start y.1 = J.M.data m y.1 := ⟨low _ (moded.sub y u), by
    obtain ⟨r, v, e⟩ := List.mem_map.1 (moded.sub y u); rw [← e, moded.data m r v, opened.listed r v, ← lay]; exact congrArg (valueOf · _ _) o.2.2.2.2⟩
  refine hp_batch (cards ▸ cut) (Ledger.fresh_start (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨nofun, fun _ _ e => by simp [keptRows, e]⟩)) ⟨rfl, rfl⟩
    (k.weights.stores (f.budget.once false).1 ⟨rfl, rfl, rfl⟩ rfl fun _ p => p.1.2.1) (k.safeguard.stores (f.budget.once true).1 ⟨rfl, rfl, rfl⟩ rfl fun _ p => p.1.2.2)
    ⟨by omega, sizes.2 ▸ .head _⟩ (cards ▸ Matrix.listed_fit) ⟨rfl, opened.errors⟩ (seats m lay cards
      (by rw [Paging, o.1]; rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact none.2 ▸ nofun)
      ⟨by rw [classed, o.1]; rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact congrArg (· != 0) none.1⟩) ?_
  rintro Q ⟨⟨rfl, rfl, parts, -⟩, _, aims, done⟩ o' v L' a b
  have asks : M.terms.question ≠ 0 := fun e => by have := List.mem_of_getElem? told; simp [Ends.Terms.keys, e] at this
  have all : requests.V Q = K.slots := by rw [requests.V, parts, slots]
  have same : (Roll.numbered M.terms fun k => tops (shape k)) = Roll.numbered M.terms (tops <| ownOf Q · |>.shape) := by
    rw [← numbers]; show K.batch.own.map _ = _; rw [(k.owns seated).1, ← ownArrays_eq parts, ownOf_eq.1]; erw [Roll.numbered, Ends.Terms.keys, if_neg asks]; rfl
  rw [same] at rig numbers ids held; rw [← all] at held
  have filled h (p : L'.path h) : let own := Roll.numbered M.terms (tops <| ownOf Q · |>.shape); let ids := own.map (·.1)
      let listed := Roll.Listed (requests.V Q * (42 + Readable.verdicts)) own (h.leaves roll)
      ServesIf J.kept { J.b with data := J.b.data ++ J.E m, rules := J.b.rules ++ J.H.promised } (weightsAt L (h.leaves wts)) (guardAt L (h.leaves guardWts))
        (listed <| leavesOf M.terms ids ·) ∧ ∀ a, listed a → ∃ y, OneSeat (requests.V Q) (∃ m t, J.places m t ∧ · < t.length) y ∧ Inside own (leavesOf M.terms ids y) a := by
    obtain ⟨-, ⟨n, near, serves⟩, seat⟩ := p.1.1.1
    rw [rig.secret (i := roll) (by decide)] at serves seat; rw [rig.secret (i := wts) (by decide), rig.secret (i := guardWts) (by decide)] at serves
    rw [(moded.mode m n fun y u l v => .trans (by rw [Rig.blend, if_neg fun c => absurd (lists y u).1 ((by decide : ∀ i ∈ _, ¬2 ^ 44 ≤ i) _ (rig.held ▸ c)),
      (lists y u).2]) (near y u l v)).1, all, ← many, ← numbers, ← k.terms]
    exact ⟨serves, seat⟩
  rw [show ((ownArrays.V Q).map (·.2)).getLast! = ownOf Q "verdict" by simp only [ownOf, ownArrays.V, Ends.Terms.keys, if_neg asks]; rfl]
  refine done _ _ _ rfl a b (fun h p => ⟨⟨by have := p.1.1.1.1; rwa [rig.secret (i := wts) (by decide)] at this, ?_⟩, ?_⟩) fun h p mine ⟨a, x, y⟩ => ?_
  · obtain ⟨a, x, -⟩ := rig.served 0 h
    exact ⟨fun k => a (ownNumber (M.terms.keys.idxOf k + 1)), (rolled_iff fun _ _ u _ _ => by rw [(own_number (T := M.terms) u).2]).2 (rig.listed.1 x)⟩
  · exact (filled h p).1.mono fun a => (rolled_iff fun _ _ u _ _ => (congrFun (leavesOf_at u a) _).symm).1
  · refine aims _ _ _ _ _ rig asks (by rw [o.2.1]; rfl) (fun y u l v => ?_) ((filled h p.1).2 a) (held ▸ x) y
    rw [Ken.cut, if_pos ⟨_, List.mem_append_left _ (moded.shapes u), v⟩, Play.mix, if_neg fun c => ?_, (lists y u).2]
    obtain ⟨n, -, e⟩ := brought_iff.1 (rig.own ▸ c); have := (lists y u).1; unfold ownNumber mask at e; split at e <;> omega
theorem Key.Batched.proved {y} (even : M.terms.prompted.isSome → 2 ∣ M.slots) (seated : RunsTo seating fun Q => Q.names = names ∧ Q.rows = rows ∧ Q.parts = 1)
    (twins : ∀ [Setting], ∃ sv bv, ((∀ ω, den ω seating sv ∧ den ω @body bv) ∧ BatchHinted y file sv bv) ∧ ∀ m, Setting.layout = J.lay m → cardCount = 8 → Paging → Unclassed →
      Makes sv fun Q => Q.Like names rows recv ∧ J.Completes L m Q (bv Q (ownOf Q))) : BatchProved y K N L J X
      (readerMask · M.terms M.slots (sizes names) (recv <| J.layoutIn ·))
      ⟨{ U, batchParameters M.cards q w l with owns := M.terms.keys.length }, batchRun seating @body file >>= finishBatch⟩ choices := by
  refine k.proved_by (recv := recv) f moded eight cut ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ seated (twins.imp fun _ => .imp fun _ => .imp_right fun h m lay c g n => (h m lay c g n).mono ?_)
  rintro Q ⟨like, done⟩; obtain ⟨rfl, rfl, parts, receives⟩ := id like; have slots := (k.own seated).2
  refine ⟨like, _, fun R τ h a mine rig asks e i => rig.aimed asks parts (receiving := (recv <| J.layoutIn ·)) e (fun i lt ⟨n, t, x, y⟩ => ?_)
    fun t s lt is box => by rw [receives t s lt is box, lay, moded.layoutIn i], done⟩
  unfold clientSlots; split; swap; · rwa [requests.V, parts, Nat.div_one] at lt
  obtain ⟨j, e⟩ := even ‹_›; have := moded.few (k.terms ▸ ‹_›) n t x
  rw [show K.listing.slots = _ from slots, e, mul_assoc] at this; rw [show Outline.slots = _ from e, Nat.mul_div_cancel_left _ two_pos]; omega
end
attribute [local instance] books
theorem BatchKind.proved [M : Model] {y} (kind : BatchKind seating @body names rows recv L J y) (k : K.Batched seating @body y.batchFile passes p choices)
    (f : K.listing.Formed N L) (moded : J.Moded K.listing N) (coherent : ∀ m, Coherent (J.b.data ++ J.E m)) :
    BatchProved y K N L J X (readerMask · M.terms M.slots (sizes names) (recv <| J.layoutIn ·)) (batchOf modelFrame 512 seating @body q y.batchFile w l) choices := by
  have eight : M.cards = 8 := (of_decide_eq_true kind.fit.2).2.1.1
  refine k.proved f moded eight (.inl rfl) kind.even kind.seats ?_
  intro _; obtain ⟨sv, bv, mv, start, means, named, begins, runs, seats⟩ := kind.twins
  refine ⟨sv, bv, ⟨means, by rw [show bv = _ from funext₂ fun _ _ => funext₂ (runs _ _)]; exact .batch named⟩, fun m lay cards paging _ => (seats m lay).mono fun Q => .imp_right ?_⟩
  rintro ⟨G, T, promised, hears, sched, more⟩ A o L' - a b filled aim least spare widest lastMasks i s opens _
  obtain ⟨c, d, e⟩ := begins { Stages.start.V spare with widest, lastMasks }; let _ := A.judge
  refine hp_state.2 (runs .. ▸ e ▸ hp_state.1 (completes_stages (weights := weightsAt L) (guard := guardAt L) sched hears (coherent m) (eight.trans cards.symm)
    paging kind.bare (fun _ _ _ _ _ _ a b => ?_) (laid_reads ⟨eight, cards⟩ a b) (fun h p => ⟨(filled h p).1.2, (filled h p).2.imp fun _ x => ⟨x.1, x.2.1, fun a y =>
      (x.2.2 a y).1.imp_right fun z => have z := Ends.Model.hold_append z; Bridge.hold_append z.1 (more _ z.2)⟩⟩) aim least spare c d i s opens zero_le))
  rw [kind.read.1, kind.read.2]; exact a.lodged kind.bare kind.fit b kind.named
theorem Inputs.Kinded.proved {x : Inputs} (kind : x.Kinded L J) (k : x.Keyed passes K N L) (moded : J.Moded K.listing N)
    (coherent : ∀ m, Coherent (J.b.data ++ J.E m)) : ∃ mask, x.Masks J mask ∧ ∀ T, x.texts = .ok T → BatchProved x K N L J X mask T.batch (x.choices "proof") :=
  let ⟨_, _, _, r, _, _, _, kind⟩ := kind; let ⟨⟨_, b⟩, _⟩ := batched k.key r; let ⟨_, _, _, _, u⟩ := r
  ⟨_, .inl ⟨_, _, _, _, let ⟨_, _, _, _, _, f, _, _, b⟩ := kind.twins; ⟨_, _, _, f, fun m e => (b m e).mono fun _ => And.left⟩, rfl⟩, fun T e => by rw [(u T e).1]; exact kind.proved b k.formed moded coherent⟩
variable {x : Inputs} {S : Ends.Model} {Y : Ends.Honesty} {d : Dsl.Inputs} {text : String} (k : x.Keyed passes K N L)
include k
theorem Inputs.Keyed.stock_proved (c : K.listing.Constant N L S Y d text) (kind : x.Kinded L (K.listing.job N L S Y)) : ∃ mask, x.Masks (K.listing.job N L S Y) mask ∧ ∀ T, x.texts = .ok T →
    BatchProved x K N L (K.listing.job N L S Y) X mask T.batch (x.choices "proof") := by
  obtain ⟨⟨snug, -⟩, sizes, ⟨p, -⟩, -, -, data, -⟩ := c
  have := full_moded (S := S) (Y := Y) k.formed snug fun _ e => (congrArg (bif · then _ else _) e).symm.trans sizes
  rw [Key.fullJob, p] at this; exact kind.proved k this data.1
theorem Inputs.Keyed.told_proved {Z} (c : K.listing.ToldConstant N L S Y Z d text) (kind : x.Kinded L (K.listing.toldJob N L S Y Z)) :
    ∃ mask, x.Masks (K.listing.toldJob N L S Y Z) mask ∧ ∀ T, x.texts = .ok T → BatchProved x K N L (K.listing.toldJob N L S Y Z) X mask T.batch (x.choices "proof") := by
  obtain ⟨⟨snug, -⟩, tells, -, data, -⟩ := c
  exact kind.proved k (full_moded k.formed snug fun p e => by have := tells.sizes; rw [p, e] at this; exact this).told data.1
end Readable
