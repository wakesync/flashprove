-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules and laws of a key's programs; the batch's soundness and the function's debts from the texts' theorems. -/
import Direct.BatchDoorKinds
import Direct.Join
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Bridge KL.Klv Function
open Direct (ServesIf Holder Setting Values)
local notation "Z" => ZMod HashCore.F128.p128
/-- The rule of a one-time program. -/
def secretRule (shape : List ℕ) (R : (List ℕ → Z) → Prop) : Props := anyProps [(wts, shape)] fun σ : Leaves Z => R (σ wts)
theorem secretRule_iff {shape R} (blind : ∀ w, R (clip shape w) ↔ R w) {G σ ρ now} : (secretRule shape R).Holds G σ ρ now ↔ R (σ wts) :=
  anyProps_iff fun _ _ h k => (blind _).1 (clip_congr (h _ (.head _)) ▸ (blind _).2 k)
/-- The arrays of those among hs who accept, inside their shapes. -/
def Accepts (owns : ℕ) (own : Shapes) (hs : List Holder) (S : Holder → Prop) (a : Leaves Z) : Prop :=
  ∃ h ∈ hs, (∃ h', S h' ∧ ∀ n ≤ owns, h' n = h n) ∧ ∀ n ≤ owns, ∀ s, (ownNumber n, s) ∈ own → ∀ l, In l s → a (ownNumber n) l = h n l
variable (J : Job) (K : Key) (N : Labels) (H : Hiding) (A : Asides) (L : Setup) (M : Meaning)
def Job.Fits (layout : Bool → Array ℕ) : Prop := ∃ m, layout = J.lay m
/-- Rules and laws. -/
def Job.asides (certs : List Cert) (far granted : List Fact) : Asides := let T := (K.slim N).unfed
  ⟨fun g => ⟨[(K.side g).commit.dataLaw N.files ⊤], secretRule (T.pair.side g).shape (if g then M.Shaped else M.Format), .opened⟩,
    ⟨[K.batch.dataLaw N.files J.Fits, J.law T L], J.rule T L, .opened⟩, certs, far, granted⟩
def listing : Hiding := let T := K.slim N; { batch.last := [(roll, rollShape (holders T) T.part.own)] }
/-- The listed arrays are those of the layouts. -/
structure Job.Lists : Prop where
  (data : ∀ m, ∀ q ∈ K.batch.data, J.M.data m q.1 = valueOf N.files (J.lay m) q) (sub : ∀ q ∈ J.lists, q.1 ∈ K.batch.data.map (·.1))
  apart : ∀ q ∈ K.batch.data, q.1 ∉ K.batch.drawn.map (·.1)
def goods : Props := let S := (K.slim N).pair; ⟨[], [.good S.word 0 S.rows, .good S.other 0 S.guard.rows]⟩
/-- **What the batch's text shows.** -/
def Job.Shown (X : Given) : Prop := let T := K.thin N A
  ∀ [S : Setting] G (hs : List Holder) m, K.batch.Begun X T.pair.config T.pair.begin G → hs.length ≤ holders T → S.layout = J.lay m →
    (G.Format (S.start wts) → J.b.Format (weightsAt L (S.start wts))) → (G.Format (S.start wts) → Tidy L.tidy (S.start wts)) →
    K.batch.Enforces [] fun _ R => (goods K N).Holds G S.start 0 0 ∧
      ServesIf J.met { J.b with data := J.b.data ++ J.E m } (weightsAt L (S.start wts)) (guardAt L (S.start guardWts))
        (Accepts X.parameters.owns T.part.own hs R <| leavesOf T.terms T.own ·)
variable {J K N L M} {certs far granted}
theorem Job.batchSound {X : Given} (bound : X.Bound) : let A := J.asides K N L M certs far granted; let T := (K.thin N A).pair
    K.batch.Starts K.batch X T.config T.begin → K.batch.Opens → K.batch.Bare → K.BatchScoped N (listing K N) A → J.Placed (K.slim N).unfed L → J.Lists K N →
    X.Fits = J.Fits ∧ X.files = N.files → (∀ i, i ∈ T.config.own ↔ ∃ n ≤ X.parameters.owns, i = ownNumber n) → (∀ c ∈ K.batch.checks, roll ∉ ids c.terms) →
    J.Shown K N A L X → K.BatchSound N (listing K N) A := by
  intro A T start opens bare form a lists x own new shown
  refine Key.batchSound bound start opens bare form (fun _ => rfl) anyProps_names fun {S} G clients b ⟨u, v, e, p, q, _⟩ => ?_
  obtain ⟨m, lay⟩ := x.1 ▸ b.given.2.2.2.2.2
  have few : clients.length ≤ holders (K.thin N A) := by rw [e, List.length_append]; exact add_le_add p q
  obtain ⟨data, ρ, one, t⟩ := b.standing
  have law f := formatLaw_gives (p := HashCore.F128.p128) one (.tail _ (.head _)) t.based.2 f
  refine ⟨_, _, shown G (clients.map fun c n => c (ownNumber n)) m b (by rwa [List.length_map]) lay (fun f => a.cut (σ := S.start) ▸ (law f).1)
    fun f => a.tidy_cut.1 (law f).2, fun σ ρ same k => ?_⟩
  have pass {c} := Program.passing (P := K.batch) (σ := σ) (mine := c) (ρ := ρ) fun i h => by rw [own, ← b.given.1] at h; exact h
  refine (pick_roll (G := G) (more := goods K N) a.reads a.apart few ⟨(by decide : 14 ∉ [1, 2, 3, 8, 9, 10]), new⟩ fun c _ y => ?_).elim fun x h => ⟨fun _ => x, h⟩
  obtain ⟨R, ⟨good, serves⟩, le⟩ := k ⟨_, pass y⟩
  have fixed (i) (h : i ∈ [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5]) : σ i = S.start i := same i (List.mem_of_mem_take (i := 11) h)
  refine ⟨((goods K N).congr fun i h => (if_neg fun z => ?_).trans (fixed i ((by decide : [1, 2, 3, 8, 9, 10] ⊆ _) h))).2 good, m, fun q z l _ => ?_, ?_⟩
  · obtain ⟨n, -, rfl⟩ := (own i).1 z; replace h : ownNumber n ∈ [1, 2, 3, 8, 9, 10] := h
    unfold ownNumber at h; split at h <;> simp at h; omega
  · obtain ⟨r, w, z⟩ := List.mem_map.1 (lists.sub q z)
    rw [← z, lists.data m r w, same _ (start.fixed _ (by simp only [List.mem_append]; exact .inl (.inr (List.mem_map_of_mem w)))).1, b.listed r w, ← lay,
      ← x.2, ← b.given.2.2.2.2.1]; rfl
  · rw [fixed wts (by decide), fixed guardWts (by decide)]
    exact serves.mono fun _ ⟨c, u, y, i⟩ => ⟨_, List.mem_map_of_mem u, ⟨_, le _ (pass y), fun n h => if_pos ((own _).2 ⟨n, h, rfl⟩)⟩,
      fun n _ s z l j => (i _ z l j).symm⟩
/-- Format and shape read the rows inside their shapes. -/
def Blind (T : Papers) (M : Meaning) : Prop := (∀ w, M.Format (clip T.pair.shape w) ↔ M.Format w) ∧ ∀ s, M.Shaped (clip T.pair.guard.shape s) ↔ M.Shaped s
/-- A commit proof shows format or shape. -/
theorem Job.once_rule (blind : Blind (K.slim N) M) (g) : let R := ((J.asides K N L M certs far granted).once g).rule
    R.names = [] ∧ ∀ G σ ρ now, R.Holds G σ ρ now ↔ (if g then M.Shaped else M.Format) (σ wts) :=
  ⟨anyProps_names, fun _ _ _ _ => by cases g; exacts [secretRule_iff blind.1, secretRule_iff blind.2]⟩
theorem Job.debts : let T := (K.thin N (J.asides K N L M certs far granted)).unfed
    J.Placed T L → J.Means T L M → J.Lists K N → Blind T M → (∀ g, ((K.side g).commit.data.map (·.1)).Nodup ∧ (K.side g).commit.lists = []) →
    (∀ q ∈ K.safeguard.commit.data, q.1 ∉ K.batch.drawn.map (·.1)) → Debts (J.system T M) := by
  intro T a f lists blind once apart
  have kept {l : Shapes} {q} (u : q ∈ l) (v : q.1 ∉ K.batch.drawn.map (·.1)) : q ∈ l.filter (·.1 ∉ K.batch.drawn.map (·.1)) := List.mem_filter.2 ⟨u, decide_eq_true v⟩
  have law g {G : Ground prime} {part : KL.Part} {σ} (p : part.data.Sublist (K.side g).commit.shapes) (s : (K.side g).commit.shapes ⊆ part.data)
      (c : ∀ i ∈ part.book.base, σ i = Data.leaves ((K.side g).commit.listed N.files) part i) : ((K.side g).commit.dataLaw N.files ⊤).gives.Holds G σ 0 0 :=
    Program.dataLaw_iff.2 ⟨fun _ => #[], trivial, fun q u => (c _ (List.mem_map_of_mem (s (List.mem_map_of_mem u)))).trans (Program.data_true (more := []) (once g).1
      (fun q u => lookup_of_mem (.sublist (p.map _) (by simpa [Program.shapes, comp_def] using (once g).1)) (s u)) _ (by simp [(once g).2]) q u)⟩
  refine a.debts f rfl rfl (fun m σ c => List.forall_mem_cons.2 ⟨.inr (Program.dataLaw_iff.2 ⟨_, ⟨m, rfl⟩, fun q u => (c _ ?_).trans (lists.data m q u)⟩),
    List.forall_mem_singleton.2 (.inl rfl)⟩) ⟨⟨fun σ c => ⟨nofun, List.forall_mem_singleton.2 fun _ => law false (.refl _) (.refl _) c⟩, nofun⟩,
      fun σ _ => List.forall_mem_singleton.2 (secretRule_iff blind.1).1, nofun⟩
    ⟨⟨fun σ c => ⟨nofun, List.forall_mem_singleton.2 fun _ => law true List.filter_sublist (fun q u => kept u ?_) c⟩, nofun⟩,
      fun σ _ => List.forall_mem_singleton.2 (secretRule_iff blind.2).1, nofun⟩
  · exact List.mem_map_of_mem (kept (List.mem_append_right _ (List.mem_map_of_mem u)) (lists.apart q u))
  · obtain ⟨q, v, rfl⟩ := List.mem_map.1 u; exact apart q v
theorem Job.backed {P : PairPlans} : let T := (K.papers N H (J.asides K N L M certs far granted)).unfed
    Blind T M → (∀ m, Direct.Coherent (J.b.data ++ J.E m)) → ownInside T.terms T.part.own (J.b.rules ++ J.H.promised) →
    P.promised = [(J.vow T L).add (mine T)] ∧ P.promisedOnce = [] ∧ P.guard.promisedOnce = [] → J.Backed T L M P := fun blind data near p =>
  ⟨data, near, rfl, p.1, ⟨nofun, nofun⟩, fun w => ⟨0, Props.holds_add.2 ⟨(secretRule_iff blind.1).2 w.2.2, by erw [p.2.1]; exact ⟨nofun, nofun⟩⟩⟩,
    fun s => ⟨0, Props.holds_add.2 ⟨(secretRule_iff blind.2).2 s.2.2, by erw [p.2.2]; exact ⟨nofun, nofun⟩⟩⟩⟩

/-! ## How the arrays lie -/
theorem tensors_clip {kind E shape} (h : ∀ x ∈ E, x.n.kind = kind → x.inside shape) (s : List ℕ → Z) : tensors kind E (clip shape s) = tensors kind E s := by
  let f (x : Entry) : Entry := { x with n := { x.n with kind := if x.n.kind = kind then .guard else .cell } }
  have e (w : List ℕ → Z) : tensors kind E w = tensors .guard (E.map f) w := funext₃ fun i key l => by
    simp only [tensors, Bridge.read, List.find?_map]
    rw [show _ ∘ f = fun x : Entry => decide (x.n = ⟨kind, i, key⟩) from funext fun ⟨⟨a, _, _⟩, _, _⟩ => by by_cases c : a = kind <;> simp [f, c]]
    cases E.find? _ <;> rfl
  rw [e, e]; exact Bridge.tensors_clip (fun _ m k => by
    obtain ⟨x, u, rfl⟩ := List.mem_map.1 m; exact h x u (by by_contra c; simp [f, c] at k)) s
theorem tidy_clip {E shape} (h : ∀ x ∈ E, x.n.kind = .weight → x.inside shape) (w : List ℕ → Z) : Tidy (neat E) (clip shape w) ↔ Tidy (neat E) w := by
  refine forall₂_congr fun q m => forall₂_congr fun e he => exists_congr fun n => and_congr_right' (and_congr_right' (Eq.congr_left ?_))
  obtain ⟨x, u, v⟩ := List.mem_filterMap.1 m; obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 v
  refine congrArg List.sum (List.map_congr_left fun t m => congrArg _ (sumOver_congr _ he fun e he _ => congrArg List.prod (List.map_congr_left fun ⟨hd, as⟩ n => ?_)))
  rcases (of_decide_eq_true (h x u k.1)).2 t m _ n with a | a <;> cases hd <;> first | rfl | exact clip_in _ (RulesKit.inShape_val a.2 he) | simp [Head.ids] at a
/-- One branch without blanks, whose tensors read rows inside the shapes. -/
structure Snug (T : Papers) (L : Setup) : Prop where
  (word : L.word = []) (tidy : L.tidy = [] ∨ L.lineup matches .menu ..) (empty : ∀ d, L.empty d = [])
  fits : ∀ E ∈ L.laid, ∀ x ∈ E, (x.n.kind = .weight → x.inside T.pair.shape) ∧ (x.n.kind = .guard → x.inside T.pair.guard.shape)
theorem all_getD {α} {l : List (List α)} {P : α → Prop} (h : ∀ E ∈ l, ∀ x ∈ E, P x) (d) : ∀ x ∈ l.getD d [], P x := fun x m => by
  rw [List.getD_eq_getElem?_getD] at m; cases g : l[d]? <;> rw [g] at m; exacts [absurd m nofun, h _ (List.mem_of_getElem? g) x m]
variable {T : Papers} (s : Snug T L)
include s
theorem Snug.lies : Lies L.toLayout T.pair.shape T.pair.guard.shape :=
  ⟨s.word, tensors_clip fun x m => (all_getD s.fits 0 x m).1, tensors_clip fun x m => (all_getD s.fits 0 x m).2,
    tidy_clip fun x m => (all_getD s.fits 0 x (by simpa [List.head?_eq_getElem?] using m)).1⟩
theorem Snug.blind : Blind T (pairMeaning T L) := have e d := tensors_clip fun x m => (all_getD s.fits d x m).2
  ⟨fun w => by simp only [pairMeaning, meaning, Whole, Format, Branched, Layout.at, s.lies.branch, s.lies.weights, s.word, s.lies.tidy, s.empty, sumT]; simp,
    fun w => by simp only [pairMeaning, meaning, guards, Guards, e]⟩
theorem Snug.blind_told {X : Says.Further} : Blind T (X.meaning T L) := by
  have e d := tensors_clip (E := (Says.Further.widened L).laid.getD d []) (all_getD (List.forall_mem_map.2 fun E m => List.forall_mem_append.2
    ⟨fun x u => (s.fits E m x u).2, fun x u => (all_getD s.fits 0 x (by simpa [List.head?_eq_getElem?] using List.mem_of_mem_filter u)).2⟩) d)
  exact ⟨fun w => and_congr (s.blind.1 w) (by simp only [Layout.at, s.lies.branch, s.lies.weights]), fun w => and_congr (s.blind.2 w) (by simp only [Guards, e])⟩
omit s
theorem Job.Lists.placed (h : J.Lists K N) (s : Snug (K.slim N) L) (told : K.terms.keys[(K.slim N).own.idxOf K.batch.told]? = some "verdict")
    (apart : (roll :: (K.slim N).pair.begin.ids).Nodup) : J.Placed (K.slim N).unfed L := by
  let T := (K.slim N).part
  replace apart : ([14, 8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ (T.data ++ T.own).map Prod.fst).Nodup := apart
  rw [List.map_append] at apart; obtain ⟨-, a, b⟩ := List.nodup_append.1 apart
  have out i (m : i ∈ [14, 5, 12]) : i ∉ T.data.map (·.1) ∧ i ∉ mask :: T.own.map (·.1) := have := b i (by revert i; decide) i
    ⟨fun k => this (List.mem_append_left _ k) rfl, fun k => (List.mem_cons.1 k).elim (by clear * - m; revert i; decide) fun k => this (List.mem_append_right _ k) rfl⟩
  have sub : (K.slim N).unfed.part.book.base ⊆ T.data.map (·.1) := List.map_subset _ (List.filter_subset_self _)
  have base q (m : q ∈ J.lists) : q.1 ∈ (K.slim N).unfed.part.book.base := let ⟨r, u, e⟩ := List.mem_map.1 (h.sub q m)
    List.mem_map.2 ⟨(_, _), List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem u), decide_eq_true (h.apart r u)⟩, e⟩
  refine ⟨s.lies, told, base, ⟨(out _ (by decide)).2, fun q m => .tail _ (List.mem_map_of_mem m), List.forall_mem_cons.2 ⟨⟨(out 5 (by decide)).2, nofun⟩,
    List.forall_mem_cons.2 ⟨⟨(out 12 (by decide)).2, nofun⟩, fun q m => have u := sub (base q m); ⟨fun k => ?_, fun e => (out _ (by decide)).1 (e ▸ u)⟩⟩⟩⟩,
    fun i m k => (out i m).1 (sub k)⟩
  exact (List.mem_cons.1 k).elim (fun e => b mask (by decide) _ (List.mem_append_left _ u) e.symm) fun k => (List.nodup_append.1 a).2.2 _ u _ k rfl
variable {S : Ends.Model} {Y : Ends.Honesty} (apart : (K.slim N).pair.begin.ids.Nodup)
include apart
theorem data_apart : (K.batch.data.map (·.1)).Nodup ∧ (∀ q ∈ K.batch.data, q.1 ∉ K.batch.drawn.map (·.1)) ∧
    ∀ q ∈ K.batch.shapes, (K.slim N).unfed.part.data.lookup q.1 = some q.2 := by
  replace apart : ([8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ ((K.slim N).part.data ++ (K.slim N).part.own).map Prod.fst).Nodup := apart
  rw [List.map_append] at apart; replace apart := (List.nodup_append.1 (List.nodup_append.1 apart).2.1).1
  have := apart; simp only [Key.slim, Key.papersBy, Program.shapes, List.map_append, List.nodup_append, List.map_map, List.mem_append] at this
  have b q (m : q ∈ K.batch.data) k := this.2.2 _ (.inr k) _ (List.mem_map_of_mem m) rfl
  exact ⟨this.2.1, b, List.forall_mem_map.2 fun q m => lookup_of_mem (apart.sublist (List.filter_sublist.map _))
    (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem m), decide_eq_true (b q m)⟩)⟩
theorem flat_lists (none : K.batch.lists = []) : (flatJob (K.slim N).unfed L S Y).Lists K N := have a := data_apart apart
  ⟨fun _ => Program.data_true (more := []) a.1 a.2.2 _ (by simp [none]), nofun, a.2.1⟩
theorem behind_lists {n} (none : K.batch.lists = []) (p : K.terms.prompted.isSome) (far : ∀ q ∈ K.batch.data, q.1 ≠ 2 ^ 40) :
    (behindJob (K.slim N).unfed L S Y n).Lists K N := have a := data_apart apart
  ⟨fun _ => Program.data_true a.1 a.2.2 _ fun q m => by simpa [none, Papers.unfed, Key.slim, Key.papersBy, p] using far q m, nofun, a.2.1⟩
theorem packed_lists (p : K.terms.prompted = none) : (packedJob (K.slim N).unfed S Y).Lists K N := by
  have a := data_apart apart; have e : (K.slim N).unfed.lists = K.batch.lists := if_neg (by simp [p])
  refine ⟨fun m => Program.data_true a.1 a.2.2 _ fun q _ => ?_, List.forall_mem_map.2 fun q u => ?_, a.2.1⟩
  · rw [← e]; induction (K.slim N).unfed.lists with
    | nil => rfl
    | cons x l ih => obtain ⟨_, _⟩ := x; simp only [List.map_cons, List.lookup_cons]; split; exacts [rfl, ih]
  · obtain ⟨r, w, v⟩ := List.mem_filterMap.1 (e ▸ u : q ∈ K.batch.lists)
    split at v <;> cases v <;> exact List.mem_map_of_mem w
end Readable.Roll
