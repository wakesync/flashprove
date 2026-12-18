-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The batch of a class has an honest twin. -/
import Direct.ClassRun
import Direct.HonestClassStages
import Direct.HonestBatchKey
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable
open KL KL.Klv KL.Bridge KL.Spec Direct Roll Model
variable {C : Menu.Class} {Y recv L} {J : Roll.Job} (kind : ClassKind C Y recv L J)
theorem Frame.copy_size (f : Frame) {c} (e : f.cards = c) : f.copy.cards * f.copy.rows.sum = c * f.rows.sum := e ▸ rfl
include kind
theorem ClassKind.complete [S : Setting] (sets : C.Sets) {A m file} {Z : Direct.Ledger} (lay : S.layout = J.lay m) (coherent : Coherent (J.b.data ++ J.E m))
    (fresh : Z.Fresh) (blank : Z.mind.get "table" = 0 ∧ Z.mind.get "stage" = 0) (a : Z.Stores (C.frame Y).copy 1 givenVal wts)
    (a' : Z.Stores C.guard.copy 8 guardVal guardWts) (folds : S.parameters.folds = 1) (right : S.start indexErrors = 0) (asks : C.terms.question ≠ 0)
    (member : ∀ h, Z.path h → C.Member Y L J.b.Format (h.leaves wts)) : let _ := C.ends
    (∀ Q : Seating.V, Q.Like C.names C.rows recv → Caters A Q (ownOf Q) Z ∧ ∀ h, Z.path h → (∃ a, Rolled Q (h.leaves 14) a) ∧
      ServesBranch { J.b with data := J.b.data ++ J.E m, rules := J.b.rules ++ J.H.promised } (weightsAt L (h.leaves wts)) (guardAt L (h.leaves guardWts))
        (Rolled Q (h.leaves 14))) → hp A (checkedByReaders.V (C.runV Y file)) .start Z fun _ _ Z => Z.Closed := fun filled => hp_some fun h p => by
  let _ := C.ends; let _ := A.judge
  obtain ⟨_, lodges, functions⟩ := kind sets; obtain ⟨eight, _, par, cards⟩ := id sets; replace cards : cardCount = 8 := (congrArg (·.cards) par).trans cards
  have share : S.parameters.share = C.share := congrArg (·.share) par
  refine hp_bind (hp_bind (hp_of wp_stored ?_)); rintro x _ ⟨rfl, kx⟩
  refine hp_bind (hp_of wp_stored ?_); rintro y _ ⟨rfl, ky⟩
  refine hp_then (hp_startIndex (cards ▸ Matrix.listed_fit) rfl right) ?_; rintro i _ Z' ⟨rfl, index⟩
  refine hp_bind (hp_wp ((Menu.Class.gives_plan sets (functions _ (member h p) m lay) lodges.shaped _).wp
    fun x n _ ⟨like, keeps, G, T, _, hears, more, r, _, l, P⟩ => ?_))
  unfold V.classOnly; split; swap; · exact hp_bind (hp_wp wp_fail)
  refine hp_proveBatch (Seated := (· = x.seating)) (.inl rfl) fresh blank a a' ⟨by omega, folds ▸ .head _⟩ ⟨h, p⟩ (wp_pure ⟨rfl, kx⟩) (wp_pure ⟨rfl, ky⟩)
    (hp_pure ⟨rfl, index⟩) (.pure rfl) ?_ ?_
  · rintro _ rfl o v Z' first second; obtain ⟨aim, filled⟩ := filled _ like
    rw [show ((ownArrays.V x.seating).map (·.2)).getLast! = ownOf x.seating "verdict" by erw [ownOf, ownArrays.V, Ends.Terms.keys, if_neg asks]; rfl]
    exact P.completes hears keeps coherent ⟨eight, cards⟩ (lodges.sane _ (member h p)).2 first second (fun h p => ⟨fun _ =>
      lodges.lodged _ _ _ _ _ _ _ P.filed P.low (member h p), (filled h p).imp_right (.imp fun _ x => ⟨x.1, x.2.1, fun a y => (x.2.2 a y).imp_right
        fun z => have z := Ends.Model.hold_append z; Bridge.hold_append z.1 (more _ z.2)⟩)⟩) aim
  · rintro _ ⟨⟩ o h _ p ⟨z, k, limbs, length, rows, e⟩
    exact hasWords (run := 2 ^ 25) k (limbs ▸ one_pos) (by rw [length, cards]; rfl) (by rw [rows, cards, share, Frame.copy_size _ eight]; exact P.words)
      (by rw [cards, share]; exact (member h p).2) fun | _, _, .cons _ (.cons _ .nil) => e ..
theorem ClassKind.proved {K : Key} {N X q file choices role} (hint : ∀ [Setting], Hinted role (paging C Y file)) (named : role.Words (C.wordsIn Y)) (k : K.OfClass C Y) (f : K.listing.blinded.Formed N L) (moded : J.Moded K.listing.blinded N)
    (plain : C.terms.prompted = none) (coherent : ∀ m, Coherent (J.b.data ++ J.E m)) : BatchWorded K N L J X
      (readerMask · C.terms C.ends.slots (sizes C.names) (recv <| J.layoutIn ·)) (C.batch Y q file) role choices := by
  let _ := C.ends; obtain ⟨shape, eq, numbers⟩ := k.numbered
  refine ⟨_, _, C.wordsIn Y, ⟨Menu.Class.blinds, named⟩, rfl, rfl, fun z u _ => ?_⟩
  intro future B W R wit X
  have twinned [Setting] (o : X.Frames) := Menu.Class.den_run (file := file) (k.starts f.indexed (fun _ i => o.2.2.1.ge (.tail _ i)) o.2.2.2.1)
  have ids : K.batch.own.map (·.id) = (Roll.numbered C.terms fun k => tops (shape k)).map (·.1) := by rw [← numbers, List.map_map]; rfl
  have told : C.terms.keys[(K.batch.own.map (·.id)).idxOf K.batch.told]? = some "verdict" := by rw [ids, ← numbers, ← k.terms]; exact f.told.1
  change (B.slim N).part.own = _ at numbers
  have low i (m : i ∈ K.batch.data.map (·.1)) : 2 ^ 44 ≤ i := (List.forall_mem_map.2 f.tidy.batch.1.listed.2 i m).1
  have rig : Rigged R C.terms (Roll.numbered C.terms fun k => tops (shape k)) := ⟨numbers ▸ rfl, rfl, congrArg tops k.owns.2.2.1,
    fun m => by
      obtain ⟨y, m, e⟩ := List.mem_map.1 m; obtain m | m := List.mem_append.1 m
      · obtain ⟨x, n, rfl⟩ := List.mem_map.1 m; exact absurd (e ▸ low _ (List.mem_map_of_mem n)) (by decide)
      · obtain ⟨_, _, u, rfl⟩ := mem_numbered.1 (numbers ▸ List.mem_of_mem_filter m); rw [(own_number u).1] at e; simp [mask] at e; omega,
    fun y u ne => List.mem_append_right _ (List.mem_filter.2 ⟨numbers ▸ u, decide_eq_true fun e => ne (ids ▸ e ▸ told)⟩)⟩
  have many : holders (B.slim N).unfed = K.slots * (42 + verdicts) := by rw [mul_add, ← k.verdicts, ← show (B.slim N).classes = 42 from if_pos f.indexed]; rfl
  have held : W.held = fun σ => Roll.Listed (K.slots * (42 + verdicts)) (Roll.numbered C.terms fun k => tops (shape k)) (σ roll) σ := many ▸ numbers ▸ rfl
  refine ⟨fun o => ⟨_, twinned o⟩, fun τ h _ => held ▸ rig.served τ h, fun o => ⟨_, _, _, den_app checkedByReaders.den (twinned o), ⟨hint, rfl⟩, fun opened => ?_⟩⟩
  obtain ⟨m, lay⟩ := opened.fits
  have sets : C.Sets ∧ Setting.parameters.folds = 1 ∧ Setting.parameters.share = C.share := by
    rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨⟨k.cards, X.parameters, o.1, k.cards⟩, congrArg (·.folds) o.1, congrArg (·.share) o.1⟩
  have lists y (u : y ∈ J.lists) : 2 ^ 44 ≤ y.1 ∧ Setting.start y.1 = J.M.data m y.1 := ⟨low _ (moded.sub y u), by
    obtain ⟨r, v, e⟩ := List.mem_map.1 (moded.sub y u); rw [← e, moded.data m r v, opened.listed r v, ← lay]; exact congrArg (valueOf · _ _) o.2.2.2.2⟩
  have asks : C.terms.question ≠ 0 := fun e => by have := List.mem_of_getElem? told; simp [Ends.Terms.keys, e] at this
  refine kind.complete sets.1 lay (coherent m) (Ledger.fresh_start (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨nofun, fun _ _ e => by simp [keptRows, e]⟩))
    ⟨rfl, rfl⟩ (k.weights.stores (f.budget.once false).1 ⟨rfl, rfl, rfl⟩ rfl fun _ p => p.1.1.2.1)
    (k.safeguard.stores (f.budget.once true).1 ⟨rfl, rfl, rfl⟩ rfl fun _ p => p.1.1.2.2) sets.2.1 opened.errors asks (fun h p => ⟨?_, ?_⟩) ?_
  · have := p.1.1.1.imp_left And.left; rwa [rig.secret (i := wts) (by decide)] at this
  · rw [wordsV, if_pos (by simpa [classed, sets.2.2] using C.share_pos)]; exact p.1.2
  rintro Q ⟨names, rows, parts, receives⟩
  have all : requests.V Q = K.slots := by rw [requests.V, parts, Nat.div_one, k.slots, names]
  have same : (Roll.numbered C.terms fun k => tops (shape k)) = Roll.numbered C.terms (tops <| ownOf Q · |>.shape) := by
    rw [← numbers]; show K.batch.own.map _ = _
    rw [k.owns.1, Menu.Class.own, ← names, ← rows, ← ownArrays_eq parts, ownOf_eq.1]; erw [Roll.numbered, Ends.Terms.keys, if_neg asks]; rfl
  rw [same] at rig numbers ids held; rw [← all] at held
  have filled (h : Hid) (p : wit Setting.start h.leaves) : let own := Roll.numbered C.terms (tops <| ownOf Q · |>.shape); let ids := own.map (·.1)
      let listed := Roll.Listed (requests.V Q * (42 + verdicts)) own (h.leaves roll)
      ServesBranch { J.b with data := J.b.data ++ J.E m, rules := J.b.rules ++ J.H.promised } (weightsAt L (h.leaves wts)) (guardAt L (h.leaves guardWts))
        (listed <| leavesOf C.terms ids ·) ∧ ∀ a, listed a → ∃ y, OneSeat (requests.V Q) (∃ m t, J.places m t ∧ · < t.length) y ∧ Inside own (leavesOf C.terms ids y) a := by
    obtain ⟨-, ⟨n, near, serves⟩, seat⟩ := p.1.1
    rw [rig.secret (i := roll) (by decide)] at serves seat; rw [rig.secret (i := wts) (by decide), rig.secret (i := guardWts) (by decide)] at serves
    rw [(moded.mode m n fun y u l v => .trans (by rw [Rig.blend, if_neg fun c => absurd (lists y u).1 ((by decide : ∀ i ∈ _, ¬2 ^ 44 ≤ i) _ (rig.held ▸ c)),
      (lists y u).2]) (near y u l v)).1, all, ← many, ← numbers, ← k.terms]
    exact ⟨serves.imp fun _ x => ⟨x.1, x.2.1, fun a y => (x.2.2 a y).1⟩, seat⟩
  refine ⟨fun h p mine ⟨a, x, y⟩ => ?_, fun h p => ⟨?_, (filled h p.1.1).1.mono fun a => (rolled_iff fun _ _ u _ _ => (congrFun (leavesOf_at u a) _).symm).1⟩⟩; swap
  · obtain ⟨a, x, -⟩ := rig.served 0 h
    exact ⟨fun k => a (ownNumber (C.terms.keys.idxOf k + 1)), (rolled_iff fun _ _ u _ _ => by rw [(own_number (T := C.terms) u).2]).2 (rig.listed.1 x)⟩
  refine rig.aimed asks parts (receiving := (recv <| J.layoutIn ·)) (by rw [o.2.1, names]; rfl) (fun i lt _ => ?_) (fun t s lt is box => ?_) ((filled h p.1.1.1).2 a) (held ▸ x) y
  · rwa [clientSlots, if_neg (by simp [show Outline.terms.prompted = _ from plain]), names, ← k.slots, ← all]
  · rw [receives t s lt is (names ▸ box), lay]; refine congrArg (recv · t s is) (moded.layoutIn fun y u l v => ?_).symm
    rw [Ken.cut, if_pos ⟨_, List.mem_append_left _ (moded.shapes u), v⟩, Play.mix, if_neg fun c => ?_, (lists y u).2]
    obtain ⟨n, -, e⟩ := brought_iff.1 (rig.own ▸ c); have := (lists y u).1; unfold ownNumber mask at e; split at e <;> omega
end Readable
