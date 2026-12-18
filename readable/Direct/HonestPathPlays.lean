-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The induction along a run. -/
import Direct.HonestPathRun
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
variable [Setting] {A : Aim} {last c : Script} {result : List ℕ} {K : ℕ → Option Rows} {L : Ledger} {ω : World} {t : Tree}
attribute [local simp] Script.loud Script.nums Script.all Script.emit Script.named Script.noted Script.cover Script.run Script.owed Record.after Record.cover Step.loud Step.num List.filter_cons List.filterMap_cons draws

variable (A last) in
structure Foreseen : Prop extends last.Veiled where
  keyed : last.Keyed
  noted : ∀ l ∈ last.notes.toList, A.noted l
  future : ∀ key, ∀ l ∈ last.foretold key, Setting.future key = l
  start : (∀ i ∈ Setting.shown, ¬Brought i) ∧ ∀ n rows, (indexWord, n, rows) ∉ Setting.words
theorem kept_first (F : Foreseen A last) (first : ∀ a, ω.seen a → a.first) (e : c.tosses.size = draws c.loud) : KeptPath last c ω :=
  ⟨e, fun _ _ u => (first _ u).elim, fun i u => u.elim (F.start.1 i ∘ first _) fun u => (first _ u).elim, fun _ _ u => (first _ u).elim, fun n r u => absurd (first _ u) (F.start.2 n r)⟩
/-- What a step without a message asks of a point. -/
theorem up_define {vs body v} {c' : Script} (g : c'.Grows last) {id} (m : .define id vs body ∈ c'.all) (free : ¬Brought id) (k : KeptPath last c ω) (s : ω.Scopes vs body)
    (e : ∀ x, ω.has x → bodyVal x.τ x.ρ vs [] body = v) (x) (a : ω.has x) (b : last.Meets x) : x.τ id = v :=
  (b.defined id vs body (g.all m) (List.forall_mem_cons.2 ⟨free, fun i u => k.leaf i (.inl ((s.1 i u).resolve_right nofun))⟩)).trans (e x a)
theorem up_ghost {g v} {c' : Script} (grows : c'.Grows last) (m : .ghost c.computed g ∈ c'.all) (k : KeptPath last c ω) (s : ∀ i ∈ g.ids, ω.seen (.leaf i))
    (told : ((Fact.is 0 g).told fun _ => true).isSome) (e : ∀ x, ω.has x → g.val x.τ = v) (x) (a : ω.has x) (b : last.Meets x) : x.τ c.computed = v :=
  (b.ghosts _ g (grows.all m) (by simp only [Fact.told, Option.isSome_ite] at told; exact told.1)
    (List.forall_mem_cons.2 ⟨computed_free, fun i u => k.leaf i (.inl (s i u))⟩)).trans (e x a)
theorem up_made {n y} {how : Made} (plain : ¬how matches .matrix ..) {q : KL.Name} (grows : Script.Grows { c.named with record := c.record.make (c.next, how), tosses := c.tosses.modify q.1 fun t => { t with made := t.made.push (c.next, q.2, how) } } last)
    (k : KeptPath last c ω) (s : ω.seen (.coin q n)) (e : ∀ x, ω.has x → x.raw q = y) (x) (a : ω.has x) (b : last.Meets x) :
    x.τ c.next = how.val Setting.ground.gen y := by
  obtain ⟨u, hu, sub⟩ := grows.made q.1 _ (by rw [Option.mem_def, Array.getElem?_modify, if_pos rfl, Array.getElem?_eq_getElem (k.coin q n s)]; rfl)
  exact e x a ▸ b.made q.1 u hu (c.next, q.2, how) (sub (by simp)) (next_free _) plain
theorem index_back {c' : Script} (g : c'.Grows last) {a : Array Step} {s} (e : c'.indexSteps = a.push s) : last.indexSteps.back? = some s ∧ last.kinds = c'.kinds ∧ last.positions = c'.positions :=
  have := g.index (by simp [e]); ⟨by simp [this.1, e], this.2⟩
theorem Plays.passes (F : Foreseen A last) (h : Plays last result c ω t) : KeptPath last c ω → last.nums ⊆ c.nums → ∀ y, ω.has y → last.Meets y → last.Passes y → t.Passes := by
  have none {c c' : Script} {id} (g : c'.Grows last) (e : c'.nums = c.nums ++ [id]) (sub : last.nums ⊆ c.nums) : False := have le : c'.nums.Sublist last.nums := g.loud.sublist.filterMap _
    (List.nodup_append.1 (e ▸ F.apart.sublist le)).2.2 id (sub (le.subset (by rw [e]; simp))) id (by simp) rfl
  induction h <;> intro k sub y a b p
  case accept => trivial
  case any x _ ih => exact ⟨x, ih k sub y a b p⟩
  case tag ih => exact ih { k with } sub y a b p
  case know ih => exact ⟨0, ih k sub y a b p⟩
  case tie ih => exact ih (k.more k.draws le_rfl (by simp)) sub y ⟨a, trivial⟩ b p
  case send h _ | commit h _ | query h _ => exact none (h 0).grows (by simp <;> rfl) sub
  case reveal s _ _ ih => exact ⟨_, ih _ (k.shows rfl rfl (k.leaf _ (.inr s))) sub y ⟨a, rfl⟩ b p⟩
  case pick ih => exact ⟨_, ih _ (k.more (by simpa using k.draws) le_rfl (by simp)) (by simpa using sub) y ⟨a, rfl⟩ b p⟩
  case note ih | foretell ih | hint ih | own ih | vouch ih | feed ih | list ih | mark ih => exact ih { k with } sub y a b p
  case draw ih => exact ih ⟨by simpa using k.draws, fun q n u => by have := k.coin q n u; simp; omega, k.3, k.4, k.5⟩ (by simpa using sub) y a b p
  case strings ne _ _ _ _ ih => exact ⟨_, ih _ (k.more (by simpa using k.draws) (by simp) (by simpa using Array.size_pos_iff.2 ne)) sub y ⟨a, rfl, b.coins _⟩ b p⟩
  case made s _ plain e h ih =>
    exact ih (k.more (by simpa using k.draws) (by simp) (by simpa using ⟨next_free _, fun _ u => ⟨_, u⟩⟩)) sub y ⟨a, up_made plain.1 h.grows k s e y a b⟩ b p
  case define s e h ih => exact ih (k.shows rfl (by simp) computed_free) (by simpa using sub) y ⟨a, up_define h.grows (by simp) computed_free k s e y a b⟩ b p
  case ghost s told e h ih => exact ih (k.shows rfl (by simp) computed_free) (by simpa using sub) y ⟨a, up_ghost h.grows (by simp) k s told e y a b⟩ b p
  case check s e h ih =>
    exact ⟨(e y a).1 (p _ (h.grows.checks (by simp)) fun i u => k.leaf i (.inl ((s.1 i u).resolve_right nofun))), ih { k with } sub y a b p⟩
  case listed m h ih => exact ⟨_, ih _ (k.shows rfl rfl (F.data _ (by simpa using (h 0).grows.data (by simpa using m)))) sub y ⟨a, rfl⟩ b p⟩
  case drawn ih | handOver ih => exact ⟨_, ih _ (k.shows rfl rfl (by first | exact next_free _ | exact computed_free)) sub y ⟨a, rfl⟩ b p⟩
  case index e le q _ _ h ih =>
    have := index_back (h 0 0).grows rfl
    exact ⟨_, _, ih _ _ ((kept_first F le.2.1 (by simp [e.1])).more (by simp [e.1]) le_rfl (by simpa using ⟨⟨this.2.2.symm, _, _, this.1⟩, not_brought (by decide)⟩))
      (by unfold Script.nums at sub; rw [Script.quiet_loud q] at sub; exact sub) y ⟨le.1.2.1 y a, rfl, rfl⟩ b p⟩
theorem BookedPath.same (b : BookedPath last K c L) {c' : Script} (e : c'.nums = c.nums) (f := id) : BookedPath last K c' (L.think f) :=
  ⟨⟨b.1.1, b.1.2, b.1.3, b.1.4⟩, b.2, e ▸ b.3, b.4, b.5⟩
theorem new_of (F : Foreseen A last) (b : BookedPath last K c L) {c' : Script} (g : c'.Grows last) {narrow} (e : c'.nums = c.nums ++ [c.next narrow]) :
    L.new (c.next narrow) ∧ L.masked (2 ^ 34 + c.next narrow) = none ∧ L.late (c.next narrow) = none :=
  (b.used _ ⟨(next_range _).1, (next_range _).2.1⟩ fun u => (List.nodup_append.1 (e ▸ F.apart.sublist
    (show c'.nums.Sublist _ from g.loud.sublist.filterMap _))).2.2 _ u _ (by simp) rfl).imp_left (⟨(next_range _).1, (next_range _).2.1, ·⟩)
theorem last_modify (k f) (same : ∀ t : Toss, (f t).runs = t.runs) : (Script.last { c with tosses := c.tosses.modify k f }).runs = c.last.runs := by
  simp only [Script.last, Array.size_modify, getElem!_def, Array.getElem?_modify]
  split_ifs <;> cases c.tosses[c.tosses.size - 1]? <;> simp [same]
theorem owed_push {k y} (m : y ∈ Script.owed { c with checks := c.checks.push k }) : y ∈ c.owed ∨ y = .inl k := by
  simp only [Script.owed, Array.toList_push, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at m ⊢; tauto
/-- A node that reads nothing. -/
theorem Proved.pass (F : Foreseen A last) {c' : Script} {ω' : World} {t'} (f := id) (rest : Proved A last K c' ω'.has (L.think f) t') (grows : c'.Grows last)
    (tells : ∀ {x h i v now run k}, SaysOn last x h i v t' now run k (f L.mind) L.words → SaysOn last x h i v t now run k L.mind L.words)
    (up : ∀ x, ω.has x → last.Meets x → ω'.has x := by exact fun _ a _ => a)
    (checks : ∀ x h, On last ω.has L x h → ∀ k, (k.isLeft → Script.Served A last L x h) → k ∈ c'.owed → k ∈ c.owed ∨ Settles x k := by exact fun _ _ _ _ _ => .inl)
    (same : c'.loud = c.loud ∧ c'.revealed = c.revealed ∧ c'.tosses.size = c.tosses.size ∧ c'.last.runs = c.last.runs := by simp [Script.last]) :
    Proved A last K c ω.has L t :=
  .calm (fun _ => ()) [] f (has' := fun _ => ω'.has) (fun _ => rest) (by rw [same.1, List.append_nil]) (.inl rfl) grows F.apart same.2.1 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) up checks
    fun _ _ _ _ _ _ u => tells (same.2.2.1 ▸ same.2.2.2 ▸ u)
/-- A public array. -/
theorem Proved.given (F : Foreseen A last) {c' : Script} {i fact next} (rest : ∀ y, fact y → Proved A last K c' (ω.shows i y).has L (next y)) (grows : c'.Grows last)
    (holds : ∀ x, ω.has x → last.Meets x → fact (x.τ i)) (early : ∀ a x y, c'.loud <+: a → last.Early a x y → x.τ i = y.τ i)
    (alike : ∀ x y, last.Alike x y → last.Equal c.loud x y → x.τ i = y.τ i) (one : (∀ y z, fact y → fact z → z = y) ∨ ∀ x, x.τ i = last.inputs x := by exact .inl fun _ _ a b => b.trans a.symm)
    (same : c'.loud = c.loud ∧ c'.revealed = c.revealed ∧ c'.tosses = c.tosses ∧ c'.owed = c.owed := by simp) : Proved A last K c ω.has L (.given fact next) :=
  .calm (·.τ i) [] id (has' := fun y => (ω.shows i y).has) (fun y => (em _).elim (rest y) fun n => .void fun x _ a => n ((show x.τ i = y from a.has.2) ▸ holds x a.has.1 a.meets))
    (by rw [same.1, List.append_nil]) (.inl rfl) grows F.apart same.2.1 early alike (fun _ a _ => ⟨a, rfl⟩) (fun _ _ _ _ _ u => .inl (same.2.2.2 ▸ u))
    fun x _ _ _ a b u => .given _ (holds x a b) (one.imp (fun o z => o _ z (holds x a b)) (· x)) (by simpa [Script.last, same.2.2.1] using u)
omit [Setting] in
theorem lately_congr {m : Mind} {narrow z n k k'} (pos : 0 < n) (e : ∀ j < n, k j = k' j) : m.lately narrow z n k = m.lately narrow z n k' := by
  refine congrArg (cond _ _) (funext₂ fun h l => ite_congr rfl (fun u => ?_) fun _ => rfl)
  rcases u with _ | ⟨u, _ | _⟩; rw [List.headD_cons, e _ (by omega)]
theorem Plays.reached (F : Foreseen A last) (h : Plays last result c ω t) : ∀ {L}, KeptPath last c ω → BookedPath last K c L → t.Honest A L → Proved A last K c ω.has L t := by
  induction h <;> intro L k b H
  all_goals refine (em (∃ h, L.path h)).elim (fun some => ?_) fun some => .void fun _ h a => some ⟨h, a.path⟩
  case accept =>
    have none {i v} (n : i ∉ last.nums) (u : last.Covers i v) : False := let ⟨s, a, e⟩ := covered_step F.keyed u; n (List.mem_filterMap.2 ⟨s, a, said_num e⟩)
    exact ⟨0, fun _ => L, fun _ _ _ _ _ _ _ _ _ _ => rfl, shaped_zero, fun _ _ _ _ _ => id, fun x h a _ => ⟨⟨b.tidy, H, a.path⟩, ⟨fun _ _ => id, .of⟩,
      ⟨fun _ _ n _ u => (none n u).elim, fun _ _ _ _ _ n _ u => (none n u).elim, fun _ _ _ n u => (none n u).elim, fun _ _ _ n _ u => (none n u).elim⟩, fun _ _ => .inl, fun _ _ n u => (none n u).elim,
      fun y u _ => ⟨rfl, u.equal, fun _ _ _ => .inl⟩⟩⟩
  case any x h ih => exact .pass F id (ih k b (H x)) h.grows (.any x)
  case tag ih => exact ih { k with } b H
  case know P _ f h ih => exact (em P).elim (fun p => .pass F id (ih k b (H 0 ⟨p, rfl⟩)) h.grows (.given 0 ⟨p, rfl⟩ (.inl fun _ => And.right))) fun p => .void fun x _ a => p (f x a.has)
  case hint f _ h ih => exact .pass F f (ih k (b.same rfl f) H) h.grows .ghost
  case note h ih => exact .pass F id (ih { k with } { b with } (H (F.noted _ (h.grows.notes (by simp))))) h.grows .note
  case foretell h ih => exact .pass F id (ih { k with } { b with } (H (F.future _ _ (h.grows.foretold _ _ (by simp))))) h.grows .foretell
  case tie h ih => exact .pass F id (ih (k.more k.draws le_rfl (by simp)) b H) h.grows id fun _ a _ => ⟨a, trivial⟩
  case feed h ih | list h ih | mark h ih => exact .pass F id (ih { k with } { b with } H) h.grows id
  case check e h ih =>
    exact .pass F id (ih { k with } { b with } H.2) h.grows .check (checks := fun x h a _ s m => (owed_push m).imp_right (by rintro rfl; exact (e x a.has).2 (H.1 h ⟨a.path, (s rfl).1⟩)))
  case vouch e h ih =>
    exact .pass F id (ih { k with } { b with } H.2) h.grows .vouch (checks := fun x h a y _ m => (List.mem_cons.1 (List.perm_middle.subset m)).symm.imp
      id (by rintro rfl; exact ⟨e.1 x a.has ▸ H.1 h a.path, fun l u => k.leaf _ (.inl (e.2 l u))⟩))
  case own e h ih =>
    exact .pass F id (ih { k with } { b with } H.2) h.grows .own (checks := fun x h a _ s m => (owed_push m).imp_right (by rintro rfl; exact (e x a.has).2 (H.1 h ⟨a.path, (s rfl).1⟩ _ (s rfl).2.1)))
  case define s e h ih =>
    exact .pass F id (ih (k.shows rfl (by simp) computed_free) (b.same (by simp)) H) h.grows id fun y a u => ⟨a, up_define h.grows (by simp) computed_free k s e y a u⟩
  case ghost s told e h ih =>
    exact .pass F id (ih (k.shows rfl (by simp) computed_free) (b.same (by simp)) H) h.grows id fun y a u => ⟨a, up_ghost h.grows (by simp) k s told e y a u⟩
  case made s _ plain e h ih =>
    exact .pass F id (ih (k.more (by simpa using k.draws) (by simp) (by simpa using ⟨next_free _, fun _ u => ⟨_, u⟩⟩)) { b with } H) h.grows id
      (fun y a u => ⟨a, up_made plain.1 h.grows k s e y a u⟩) (same := ⟨rfl, rfl, by simp, last_modify _ _ fun _ => rfl⟩)
  case draw ω _ _ _ h ih =>
    exact .calm (fun _ => ()) [.draw] id (has' := fun _ => ω.has)
      (fun _ => ih ⟨by simpa using k.draws, fun q n u => by have := k.coin q n u; simp; omega, k.3, k.4, k.5⟩ (b.same (by simp)) H) (by simp) (.inr rfl) h.grows F.apart rfl
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ a _ => a) (fun _ _ _ _ _ => .inl) fun _ _ _ _ _ _ u => .toss (by simpa [Script.last] using u)
  case strings c _ _ _ _ _ _ ne _ _ _ h ih =>
    have pos := Array.size_pos_iff.2 ne
    refine .calm (·.raw (c.tosses.size - 1, c.last.runs.size)) [] id (fun x => ih x (k.more (by simpa using k.draws) (by simp) (by simpa using pos)) { b with } (H x))
      (by simp) (.inl rfl) (h 0).grows F.apart rfl (fun a _ _ pre e => e.raw _ ?_) (fun _ _ e _ => congrFun e.raw _) (fun _ a u => ⟨a, rfl, u.coins _⟩) (fun _ _ _ _ _ => .inl)
      fun _ _ _ _ _ _ u => .strings ?_
    · have : draws c.loud ≤ draws a := pre.sublist.countP_le; have := k.draws; dsimp only; omega
    · simpa [Script.last, getElem!_def, Array.getElem?_modify, Array.getElem?_eq_getElem (Nat.sub_lt pos one_pos)] using u
  case pick i _ _ _ _ _ h ih =>
    exact .calm (·.hid i) [] id (fun x => ih x (k.more (by simpa using k.draws) le_rfl (by simp)) (b.same (by simp)) (H x)) (by simp) (.inl rfl) (h 0).grows F.apart rfl
      (fun _ _ _ _ e => congrFun e.hid _) (fun _ _ e _ => congrFun e.hid _) (fun _ a _ => ⟨a, rfl⟩) (fun _ _ _ _ _ => .inl) fun _ _ _ _ _ _ => .pick
  case listed m h ih =>
    have m := (h 0).grows.data (Array.mem_toList_iff.2 m); have fixed : last.fixed _ := .tail _ (List.mem_append_left _ (List.mem_map_of_mem m))
    exact .given F (fun y u => ih y (k.shows rfl rfl (F.data _ (Array.mem_toList_iff.1 m))) b (H y u)) (h 0).grows (fun _ _ u => u.listed _ (Array.mem_toList_iff.1 m))
      (fun _ _ _ _ e => e.fixed _ fixed) fun _ _ e _ => e.fixed _ fixed
  case drawn c _ run how _ _ h ih =>
    have m : (c.computed, run, how) ∈ _ := (h 0).grows.drawn (by simp); have fixed : last.fixed _ := .tail _ (List.mem_append_right _ (List.mem_map_of_mem m))
    exact .given F (fun y u => ih y (k.shows rfl rfl computed_free) { b with } (H y u)) (h 0).grows (fun _ _ u => u.drawn _ (Array.mem_toList_iff.1 m) computed_free)
      (fun _ _ _ _ e => e.fixed _ fixed) fun _ _ e _ => e.fixed _ fixed
  case handOver c ω X ids more o _ _ _ _ e all out h ih =>
    obtain ⟨d, pre⟩ := (h 0).grows.delegated _ rfl
    have ahead : last.ahead c.steps.size = c.loud := congrArg _ (List.prefix_iff_eq_take.1 pre).symm
    refine .given F (fun y u => ih y (k.shows rfl rfl (next_free _)) { b with } (H y u)) (h 0).grows (fun x a u => ?_)
      (fun _ _ _ p u => by simpa [e] using u.inputs _ d (ahead ▸ p.length_le)) (fun _ _ u v => by simpa [e] using u.inputs _ d (ahead ▸ v))
      (.inr fun x => by rw [Script.inputs, show last.delegated = _ from d]; simp [e])
    have : (∀ i ∈ ids, ¬Brought i) ∧ ids.map x.τ = more := by
      clear * - all a k; induction all <;> simp_all
      rename_i u _ _; exact ⟨k.leaf _ (.inl u.1), u.2 x a⟩
    simpa [e, this.2, out.2 x a] using u.circuit _ d (by simpa [e] using ⟨k.leaf _ (.inl out.1), next_free _, this.1⟩)
  case index c ω ω₀ n length rows body v kinds next e le q pos s h ih =>
    have back := index_back (h 0 0).grows rfl; have loud := Script.quiet_loud q
    have fact x (a : ω.has x) (u : last.Meets x) := up_define (h 0 0).grows (id := indexRows) (by simp) (not_brought (by decide)) k s.1 s.2 x a u ▸ back.2.1 ▸ back.2.2 ▸
      u.index _ _ _ back.1 ⟨back.2.2 ▸ pos.1, pos.2.1, pos.2.2.1⟩
    refine .calm (fun x => (x.hid indexWord, x.τ indexAns)) [] id (t' := fun q => next q.1 q.2) (has' := fun q x => (ω₀.has x ∧ x.hid indexWord = q.1 ∧ x.τ indexAns = q.2) ∧
      ∃ y, ω.has y ∧ last.Meets y ∧ q = (y.hid indexWord, y.τ indexAns)) (fun q => ?_) (by rw [loud]; rfl) (.inl rfl) (h 0 0).grows F.apart rfl
      (fun _ _ _ _ u => by rw [u.hid, u.fixed _ (.head _)]) (fun _ _ u _ => by rw [u.hid, u.fixed _ (.head _)]) (fun x a u => ⟨⟨le.1.2.1 x a, rfl, rfl⟩, x, a, u, rfl⟩)
      (fun _ _ _ _ _ => .inl) fun x _ _ _ a u w => .given _ (fact x a u).1 (.inl fun _ z => z.1.trans (fact x a u).1.1.symm) (.given _ (fact x a u).2 (.inl fun _ z => z.trans (fact x a u).2.symm) w)
    by_cases u : ∃ y, ω.has y ∧ last.Meets y ∧ q = (y.hid indexWord, y.τ indexAns); swap; · exact .void fun _ _ a => u a.has.2
    simp only [eq_true u, and_true]
    obtain ⟨y, a, u, rfl⟩ := u
    exact ih _ _ ((kept_first F le.2.1 (by simp [e.1])).more (by simp [e.1]) le_rfl (by simpa using ⟨⟨back.2.2.symm, _, _, back.1⟩, not_brought (by decide)⟩))
      (b.same (by rw [Script.nums, Script.nums, loud]; rfl)) (H _ (fact y a u).1 _ (fact y a u).2)
  case reveal c ω i _ _ next s _ h ih =>
    obtain ⟨closed, q, hq, one, H⟩ := H some
    have k' y := k.shows (c' := { c with revealed := i :: c.revealed }) (x := y) (sealed := false) rfl rfl (k.leaf _ (.inr s))
    choose say ledger R using fun y => ih y (k' y) (L := { L.said q.1 y with ended := True }) ⟨⟨b.1.1, b.1.2, b.1.3, b.1.4⟩, b.2, b.3, b.4, b.5⟩ (H y)
    have up {x h} (a : On last ω.has L x h) : On last (ω.shows i (x.τ i)).has { L.said q.1 (x.τ i) with ended := True } x h :=
      ⟨⟨a.has, rfl⟩, a.meets, ⟨a.path, (a.held i q hq).symm⟩, a.held⟩
    refine ⟨0, fun _ => L, fun _ _ _ _ _ _ _ _ _ _ => rfl, shaped_zero, fun _ x h a => (R _).quiet trivial x h (up a), fun x g a _ => ?_⟩
    have sub : last.nums ⊆ c.nums := (R _).quiet trivial x g (up a)
    have none {i v} (n : i ∉ c.nums) (u : last.Covers i v) : False := let ⟨s, a, e⟩ := covered_step F.keyed u; n (sub (List.mem_filterMap.2 ⟨s, a, said_num e⟩))
    obtain ⟨-, -, -, checks, -, two⟩ := (R _).run x g (up a) ⟨fun _ _ n u => (none n u).elim, fun _ _ _ _ _ _ n u => (n (sub (List.mem_filterMap.2 ⟨_, u, rfl⟩))).elim⟩
    refine ⟨⟨b.tidy, closed, a.path⟩, ⟨fun _ _ => id, .of⟩, ⟨fun _ _ n _ u => (none n u).elim, fun _ _ _ _ _ n _ u => (none n u).elim,
      fun _ _ _ n u => (none n u).elim, fun _ _ _ n _ u => (none n u).elim⟩, checks, fun _ _ n u => (none n u).elim, fun y u _ => ⟨rfl, fun j m => u.equal j ?_, fun px py j m => ?_⟩⟩
    · obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 m
      have num : s.num = .some j := by cases s <;> first | exact e | cases e
      obtain ⟨s', hs', e'⟩ := List.mem_filterMap.1 (sub (List.mem_filterMap.2 ⟨s, hs, num⟩))
      exact List.mem_filterMap.2 ⟨s, one_step F.apart hs ((h 0).grows.loud.subset hs') num e' ▸ hs', e⟩
    have e := one _ _ (u.sealed i q hq) ((h _).passes F (k' _) sub x ⟨a.has, rfl⟩ a.meets px) ((h _).passes F (k' _) sub y ⟨u.has, rfl⟩ u.meets py)
    exact ((two y ⟨⟨u.has, e.symm⟩, u.meets, u.alike, u.equal, u.sealed⟩ fun _ n v => (none n v).elim).2.2 px py j m).elim
      (fun v => (List.mem_cons.1 v).symm.imp_right fun u : j = i => u ▸ e) .inr
  case commit c ω n rows rule narrow veil next pos h ih =>
    have g := (h 0).grows; have ⟨new, _⟩ := new_of F b g (narrow := narrow) (by simp); have going := (H some).1; replace H := (H some).2 _ new
    have ⟨r1, r2, r3⟩ := next_range (c := c) narrow
    have hs : .commit (c.next narrow) n rows rule ∈ last.loud := g.loud.subset (by simp)
    have hv : last.Covers (c.next narrow) (.oracle veil) := g.covers (by simp)
    have at' := num_at (c := c) (id := c.next narrow) g (by simp)
    have small := F.small _ _ _ _ _ hs hv
    generalize c.next narrow = i at *
    set w := L.oracle veil i n rows narrow
    have N : (· ∈ [Step.commit i n rows rule].filterMap Step.num) = (· = i) := by simp
    refine .step (·.hid i) [.commit i n rows rule] (w.word · Setting.ground) (L' := fun _ => L.keep w) (fun f => ih f (k.more (by simpa using k.draws) le_rfl (by simp [indexWord]; omega))
      ⟨⟨b.1.1, b.1.2, fun j u m => (of_update m).elim (b.1.3 j u) ?_, b.1.4⟩, b.2, fun j le m => ?_, fun f u m => Ledger.mem_update new.2.2.1 _ _ _ (b.kept f u m),
        fun f u m v cov => (of_update m).elim (b.veil f u · v cov) fun e => by cases e.1; cases one_cover F.apart F.keyed hv cov; exact e.2 ▸ rfl⟩ (H f))
      (by simp) le_rfl g.loud F.apart rfl (fun _ _ _ _ e => congrFun e.hid i) (N ▸ ⟨?_, ?_⟩) (absurd · going)
      (fun _ => ⟨⟨Ledger.mem_update new.2.2.1 _, .of⟩, fun _ _ _ => And.left, fun f u m => (of_update m).imp_right fun e : f = i ∧ u = w => ⟨by simp [e.1], e.1 ▸ ⟨_, hv⟩, e.2 ▸ fun _ => rfl⟩⟩)
      fun x h a _ => ⟨⟨⟨a.has, rfl⟩, a.meets, a.path, a.held⟩, N ▸ ⟨?_, ?_, ?_, ?_⟩, fun _ _ => .inl, fun j _ _ v u => ?_,
        fun y u _ => ⟨congrFun u.alike.hid i, ⟨u.has, (congrFun u.alike.hid i).symm⟩, u.meets, u.alike, by simpa [Script.Equal, Step.told] using u.equal, u.sealed⟩⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨rfl, r2, ⟨small.1, small.2.1, fun h l (e : narrow = true) => ?_⟩, small.2.2⟩
      simp only [w, Ledger.oracle, narrowed, e, if_true, ZMod.val_natCast]; exact (Nat.mod_le ..).trans_lt (Nat.mod_lt _ (by decide))
    · simp only [Script.nums, Script.loud, Script.cover, Script.emit, Script.named, Array.toList_push, List.filter_append, List.filterMap_append, List.mem_append, not_or] at m
      exact (b.used j le m.1).imp_left (.imp_left (update_of_ne (show j ≠ i by simpa using m.2) ..).trans)
    · rintro s m j shape e rfl - h
      cases one_step F.apart hs m rfl (by cases s <;> cases e <;> rfl); cases e
      unfold Rows.word; split; exacts [⟨clip_clip .., fun _ => clip_short _⟩, ⟨clip_clip .., fun u => absurd (r3.trans (decide_eq_true u)) ‹_›⟩]
    · rintro _ rfl u; cases one_cover F.apart F.keyed hv u
    · rintro _ _ rfl - u; cases one_cover F.apart F.keyed hv u
    · rintro _ _ _ _ _ rfl m u; cases one_cover F.apart F.keyed hv u; cases one_step F.apart hs m rfl rfl
      exact ⟨w, update_self .., ⟨rfl, rfl, rfl, r3⟩, rfl⟩
    · rintro _ _ _ rfl u; cases one_cover F.apart F.keyed hv u
    · rintro _ _ _ rfl - u; cases one_cover F.apart F.keyed hv u
    · simp only [congrFun N j] at u; split at u; exacts [‹j = i› ▸ .word at' u, .commit i at' (by rwa [show Script.nums _ = c.nums ++ [i] by simp, List.length_append] at u)]
  case query c ω o M how f m t n rows sealed next pos word hid made holds _ index h ih =>
    have g := (h 0).grows; have ⟨new, _⟩ := new_of F b g (narrow := false) (by simp); have going := (H some).1; replace H := (H some).2 _ new
    have hs : .query c.next o M (t - 1) (n - 1) (rows - 1) ∈ last.loud := g.loud.subset (by simp)
    have none {v} (u : last.Covers c.next v) : False := let ⟨s, a, e⟩ := covered_step F.keyed u; by cases one_step F.apart hs a rfl (said_num e); cases e
    have shaped {u} : ShapedPath last u (· = c.next) := ⟨(by rintro s m j shape e rfl; cases one_step F.apart hs m rfl (by cases s <;> cases e <;> rfl); cases e),
      by rintro _ rfl u; cases none u⟩
    have backed {u E x h} : Backed last u (· = c.next) E x h := ⟨(by rintro _ _ rfl - u; cases none u), (by rintro _ _ _ _ _ rfl - u; cases none u), (by rintro _ _ _ rfl u; cases none u),
      by rintro _ _ _ rfl - u; cases none u⟩
    have col W : opened W m (t - 1) (n - 1) (rows - 1) = V.columns W m t n rows := by rw [opened, Nat.sub_add_cancel pos.2.1]; rfl
    have k' y := k.shows (c' := c.named.emit (.query c.next o M (t - 1) (n - 1) (rows - 1))) (x := y) (sealed := sealed) rfl (by simp) (next_free (c := c) false)
    have met {x} (u : last.Meets x) := u.opened _ _ _ _ _ _ hs (next_free _) (k.leaf _ (.inl holds.1))
    split at H
    · subst o; obtain ⟨rfl, -⟩ := index rfl
      have value x (a : ω.has x) (u : last.Meets x) : x.τ c.next = V.columns f m t n rows := by
        rw [(met u).2 rfl (by rw [Nat.sub_add_cancel pos.1, Nat.sub_add_cancel pos.2.1]; exact k.made _ _ made x a)
          (by rw [Nat.sub_add_cancel pos.2.2, Nat.sub_add_cancel pos.2.1]; exact k.index _ _ word), hid x a, holds.2 x a, col]
      exact .told sealed (fun _ => V.columns f m t n rows) ⊥ (L' := fun _ => L) (fun y u => ih y (k' y) (b.more (by simp <;> rfl) rfl rfl rfl fun _ _ => rfl) ((u H.1).choose_spec.2 ▸ H.2))
        ⟨rfl, rfl⟩ (by simp <;> rfl) g F.apart going shaped (fun _ => ⟨⟨rfl, .inl rfl, rfl⟩, .of, fun _ a _ => a, fun _ => id, fun _ _ => .inl⟩) fun x h a _ =>
        ⟨value x a.has a.meets, fun _ => backed, fun _ _ _ e => ⟨fun _ u => (none u).elim, fun _ _ => .query _ e⟩,
          fun y u _ => ⟨nofun, fun _ => (value x a.has a.meets).trans (value y u.has u.meets).symm⟩⟩
    obtain ⟨w, hw, -, -, whole, H⟩ := H
    exact .told sealed _ _ (fun y _ => ih y (k' y) (b.more (by simp <;> rfl) (shows_led (p := True) y).1.1.1 (shows_led (p := True) y).2.1 (shows_led (p := True) y).2.2.1 (shows_led (p := True) y).2.2.2) (H y))
      ⟨rfl, rfl⟩ (by simp <;> rfl) g F.apart going shaped (fun y => (shows_led y).1) fun x h a fol =>
      ⟨by rw [fol.opened _ _ _ _ _ _ rfl hs ‹_› _ (.inl ⟨w, hw, rfl⟩), holds.2 x a.has, col], fun _ => backed,
        fun _ _ _ e => ⟨fun _ u => (none u).elim, fun _ _ => .query _ e⟩,
        fun y u _ => shown_alike b hw whole (met a.meets).1 (met u.meets).1 (u.alike.columns _ _ _ _ _ _ hs ‹_›) (F.columns _ _ _ _ _ _ hs)⟩
  case send c ω shape narrow sealed by' cover next pos tells h ih =>
    have g := (h 0).grows; have ⟨new, unused⟩ := new_of F b g (narrow := narrow) (by simp); have going := (H some).1; replace H := (H some).2 _ new
    have r3 := (next_range (c := c) narrow).2.2; have free := next_free (c := c) narrow
    have hs : .send (c.next narrow) (tops shape) ∈ last.loud := g.loud.subset (by simp)
    have hv : last.Covers (c.next narrow) by' := g.covers (by simp)
    generalize c.next narrow = i at *
    have k' y := k.shows (c' := (c.named.emit (.send i (tops shape))).cover i by') (x := y) (sealed := sealed) rfl (by simp) free
    have nums : ((c.named.emit (.send i (tops shape))).cover i by').nums = c.nums ++ [i] := by simp
    have shaped {m : Hid → Values} (u : ∀ h, clip (tops shape) (m h) = m h ∧ (narrow → ∀ l, (m h l).val < 2 ^ 64)) (v : by' = .bare → ∀ h h', m h = m h') :
        ShapedPath last (fun _ _ => m) (· = i) := ⟨by
      rintro s e j _ e' rfl - h; cases one_step F.apart hs e rfl (by cases s <;> cases e' <;> rfl); cases e'
      exact (u h).imp_right fun a w => a (r3.trans (decide_eq_true w)), by rintro _ rfl w -; exact v (one_cover F.apart F.keyed w hv)⟩
    have plain h : clip (tops shape) (L.message shape narrow h) = L.message shape narrow h ∧ (narrow → ∀ l, (L.message shape narrow h l).val < 2 ^ 64) :=
      ⟨clip_clip .., fun e => e ▸ narrowed_short _ _⟩
    have backed {u E x h} (p : by' = .masked → ∃ q ∈ Ledger.masked E i, tops shape = tops q.1 ∧ (width i ≠ 16 → q.1 = [(tops shape).headD 0 + 1, 2]))
        (q : ∀ f z, by' = .answers f z → ∃ w ∈ E.words f, x.τ i = w.answers h (x.τ z))
        (r : ∀ z, by' = .late z → E.Lates i (tops shape) (x.τ z) (x.τ i) h := by nofun) : Backed last u (· = i) E x h :=
      ⟨by rintro _ _ rfl m u; cases one_step F.apart hs m rfl rfl; exact p (one_cover F.apart F.keyed u hv),
        (by rintro _ _ _ _ _ rfl m; cases one_step F.apart hs m rfl rfl), by rintro _ _ _ rfl u; exact q _ _ (one_cover F.apart F.keyed u hv),
        by rintro _ _ _ rfl m u; cases one_step F.apart hs m rfl rfl; exact r _ (one_cover F.apart F.keyed u hv)⟩
    have other {j} (m : j ∉ ((c.named.emit (.send i (tops shape))).cover i by').nums) : j ∉ c.nums ∧ j ≠ i := by simpa only [nums, List.mem_append, not_or, List.mem_singleton] using m
    have met {x} (u : last.Meets x) := u.sent _ _ hs free
    cases by' <;> cases cover <;> try exact tells.elim
    · obtain ⟨open', two, cells, fr, H⟩ := H
      refine .told sealed (L.message shape narrow) ⊥ (L' := (L.mask i shape cells).said (L.message shape narrow)) (fun y _ => ih y (k' y) ⟨⟨fun j q m => (of_update m).elim (b.1.1 j q) ?_,
        b.mask fr.1 fun l u => mt (b.2.1 _) (fr.2 l u).1, b.1.3, fun j x m => Ledger.mem_update new.2.2.2.1 _ _ _ (b.1.4 j x m)⟩,
        ⟨fun d m => (Ledger.masks_mask m).imp_left (b.2.1 d), b.2.2⟩, fun j le m => ?_, b.4, b.5⟩ (H y)) ⟨rfl, rfl⟩ (by simp <;> rfl) g F.apart going (shaped plain nofun)
        (fun _ => ⟨⟨rfl, .inl rfl, rfl⟩, ⟨Ledger.mem_update new.2.2.2.1 _, fun _ _ => id⟩, fun _ a e => ⟨a, e open'⟩, fun _ => And.left, fun _ _ => .inl⟩) fun x h a fol =>
        ⟨(fol.sent _ _ rfl hv trivial).resolve_right nofun, fun _ => backed (fun _ => ⟨_, update_self .., rfl, fun w => ?_⟩) nofun,
          fun _ _ _ e => ⟨fun _ _ => .message e rfl rfl, fun _ _ => .send _ e⟩, fun y u _ => ⟨nofun, fun _ => u.alike.masked _ hv⟩⟩
      · rintro ⟨rfl, rfl⟩ l m; exact r3 ▸ (fr.2 l m).2.imp_right .inl
      · obtain ⟨⟨u, v, w⟩, y, z⟩ := b.used j le (other m).1
        exact ⟨⟨u, (update_of_ne (other m).2 ..).trans v, w⟩, (update_of_ne (by have := new.2.1; omega) ..).trans y, z⟩
      · have := two (r3.trans (decide_eq_true w))
        obtain _ | ⟨a, l⟩ := shape <;> cases this
        simp [tops] at pos ⊢; omega
    · obtain ⟨open', v, known, H⟩ := H
      exact .told sealed (fun _ => v) ⊥ (L' := fun _ => L) (fun y u => ih y (k' y) (b.more nums rfl rfl rfl fun _ _ => rfl) ((u open').choose_spec.2 ▸ H)) ⟨rfl, rfl⟩ (by simp <;> rfl)
        g F.apart going (shaped (fun _ => known _ some.choose_spec ▸ plain _) fun _ _ _ => rfl) (fun _ => ⟨⟨rfl, .inl rfl, rfl⟩, .of, fun _ a _ => a, fun _ => id, fun _ _ => .inl⟩)
        fun x h a fol => have e := (fol.sent _ _ rfl hv trivial).resolve_right nofun
        ⟨e, fun _ => backed nofun nofun, fun _ _ _ e => ⟨fun _ _ => .message e rfl (known h a.path).symm, fun _ _ => .send _ e⟩,
          fun y _ u => ⟨nofun, fun _ => (u _ rfl hv h).elim (e.trans ·.symm) .symm⟩⟩
    · exact .told sealed _ _ (L' := fun _ => L.seal i (L.message shape narrow) (¬In · (tops shape))) (fun y _ => ih y (k' y) (b.more nums rfl rfl rfl fun _ n => update_of_ne n ..) (H.2 y)) ⟨rfl, rfl⟩ (by simp <;> rfl)
        g F.apart going (shaped plain nofun) (fun _ => ⟨⟨rfl, .inl rfl, rfl⟩, .of, fun _ a _ => a, fun _ => id, fun _ _ => of_update⟩)
        fun x h a fol => ⟨(fol.sent _ _ rfl hv trivial).resolve_right nofun, fun _ => backed nofun nofun,
          fun _ _ _ e => ⟨fun _ _ => .message e rfl rfl, fun _ _ => .send _ e⟩,
          fun y u _ => ⟨fun _ => eq_of_clip (met a.meets) (met u.meets), fun e => (e.elim (· H.1) (· (F.solved _ hv))).elim⟩⟩
    · obtain ⟨rfl, -, at'⟩ := tells
      obtain ⟨w, hw, rfl, rfl, whole, H⟩ := H
      refine .told sealed _ _ (fun y _ => ih y (k' y) (b.more nums (shows_led (p := True) y).1.1.1 (shows_led (p := True) y).2.1 (shows_led (p := True) y).2.2.1 (shows_led (p := True) y).2.2.2) (H y))
        ⟨rfl, rfl⟩ (by simp <;> rfl) g F.apart going (shaped (fun h => ?_) nofun) (fun y => (shows_led y).1) fun x h a fol => ?_
      · unfold Rows.answers Rows.shape; split
        · rw [mul_comm]; exact ⟨clip_clip .., fun _ => clip_short _⟩
        · exact ⟨clip_clip .., (absurd · ‹_›)⟩
      have e := (fol.sent _ _ rfl hv trivial).elim id (by rintro ⟨_, _, ⟨⟩, u, m, e⟩; cases (b.kept _ u m).symm.trans hw; rwa [at' x a.has, met a.meets] at e)
      exact ⟨e, fun y => backed nofun (by rintro _ _ ⟨⟩; exact ⟨w, (congrFun (shows_led (p := True) y).1.1.1 _).trans hw, at' x a.has ▸ e⟩),
        fun _ _ _ e => ⟨fun _ _ => .answers e hw rfl, fun _ _ => .send _ e⟩,
        fun y u _ => shown_alike b hw whole (met a.meets) (met u.meets) (u.alike.answers _ _ _ hv) (F.answers _ _ _ hv)⟩
    · obtain ⟨-, -, at'⟩ := tells
      obtain ⟨open', n, keys, rfl, fr, H⟩ := H
      rename_i z v
      have pos : 0 < n := by simp at pos; omega
      have two {l} (u : In l (tops [n, 6])) : ∃ a < n, ∃ w < 6, l = [a, w] := let ⟨a, x, w, y, e⟩ := u.two; ⟨a, by dsimp only at x; omega, w, Nat.lt_succ_of_le y, e⟩
      let m := L.mind.lately narrow v n keys
      refine .told sealed m ⊥ (L' := (L.maskLate i (lateMod narrow v) n keys).said m) (fun y _ => ih y (k' y) ⟨⟨fun j q m => (of_update m).elim
        (fun u l x => (b.1.1 j q u l x).imp_right (.imp_right (.imp_right (.imp_left fun ⟨a, y, d, e⟩ => ⟨a, y, Ledger.mem_update unused.2 _ _ _ d, e⟩)))) ?_,
        b.mask (fun l u l' u' e => ?_) fun l u ⟨j, q, d, l', u', e⟩ => ?_, b.1.3, fun j x u => ?_⟩, ⟨fun d m => (Ledger.masks_mask (L := L) m).imp_left (b.2.1 d),
        fun key w m => (Ledger.masksLate_maskLate (L := L) m).imp (b.2.2 key w) fun ⟨a, lt, _, _, e⟩ => ⟨a, lt, (Ledger.long_inj e).1⟩⟩, fun j le m => ?_, b.4, b.5⟩ (H unused.2 y)) ⟨rfl, rfl⟩ (by simp <;> rfl) g F.apart going (shaped (fun _ => by cases narrow; exacts [⟨clip_clip .., nofun⟩, ⟨clip_clip .., fun _ => storeG_short _ _⟩]) nofun)
        (fun _ => ⟨⟨rfl, .inr fun x h a s => ⟨s.1, fun j lt => ?_⟩, rfl⟩, ⟨Ledger.mem_update unused.1 _, Ledger.mem_update unused.2 _⟩,
          fun _ a e => ⟨a, e open'⟩, fun _ => And.left, fun _ _ => .inl⟩) fun x h a fol => ?_
      · rintro ⟨rfl, rfl⟩ l u; obtain ⟨a, lt, w, hw, rfl⟩ := two u; have := (fr.2 a lt).2
        exact ⟨⟨show 2 ^ 36 + 2 * keys a + 1 < _ by omega, show w < _ by omega⟩, .inr ⟨by rw [width, if_neg (by omega)]; decide, ⟨i, _, update_self .., a, lt, w, hw, rfl⟩, _, _, rfl⟩⟩
      · obtain ⟨a, lt, w, -, rfl⟩ := two u; obtain ⟨a', lt', w', -, rfl⟩ := two u'
        rw [fr.1 lt lt' (Ledger.long_inj e).1, show w = w' from (Ledger.long_inj e).2]
      · obtain ⟨a, lt, w, -, rfl⟩ := two u
        exact (b.1.1 j q d l' u').2.elim (fun ⟨_, _, g⟩ => Ledger.long_ne _ _ _ _ _ (e.symm.trans g)) fun g => (fr.2 a lt).1 (b.2.2 _ w (e ▸ g.2.1 :))
      · obtain u | ⟨rfl, rfl⟩ := of_update u; exacts [Ledger.mem_update unused.1 _ _ _ (b.1.4 j x u), update_self ..]
      · obtain ⟨⟨u, v, w⟩, y, z⟩ := b.used j le (other m).1; have := (other m).2
        exact ⟨⟨u, (update_of_ne (by omega) ..).trans v, w⟩, (update_of_ne (by omega) ..).trans y, (update_of_ne this ..).trans z⟩
      · cases narrow; swap; · rw [lateMod, cond_true]; exact Hid.fair_pair ..
        refine s.2.2.imp_right fun u => ?_
        obtain ⟨large, low⟩ := at' x a ▸ u i z hv (by simpa using r3)
        have : Hid.long _ (longCell (keys j)) + _ ≤ _ := low _ (by have := (fr.2 j lt).2; omega)
        have := Nat.div_add_mod (2 ^ 352) (oddPart (v [0])); have := Nat.mod_lt (2 ^ 352) large.1.pos; have := (odd_small (v [0])).2
        exact ⟨.inl large, show _ < oddPart _ * (_ / oddPart _) by omega⟩
      have e := (fol.sent _ _ rfl hv trivial).resolve_right nofun
      refine ⟨e, fun _ => backed nofun nofun ?_, fun _ _ _ e => ⟨fun _ _ => .late keys e (congrFun (lately_congr pos fun j lt => (Nat.mod_eq_of_lt (fr.2 j lt).2).symm) h), fun _ _ => .send _ e⟩, fun y u _ => ⟨nofun, fun _ => u.alike.late _ _ hv⟩⟩
      rintro _ ⟨⟩; rw [at' x a.has, e]
      refine ⟨n, _, by rw [← r3]; exact update_self .., pos, ?_⟩
      cases narrow; swap; · exact (if_pos (of_decide_eq_true r3.symm)).mpr ⟨rfl, _, rfl⟩
      refine (if_neg (of_decide_eq_false r3.symm)).mpr ⟨rfl, fun first j lt => ?_⟩
      simp only [m, Mind.lately, cond_false, Mind.residues, clip_in _ (In.single (Nat.le_sub_one_of_lt lt)), val_residue (Hid.residue_lt _ (odd_small _).1 ..)]
      exact Hid.lands _ first (odd_small _).1 ..
end Readable.Direct
