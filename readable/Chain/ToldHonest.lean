-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What clients of long requests are told, for the honest prover. -/
import Chain.Told
import Chain.LastingHonest
import Direct.HonestRunStage
import Direct.TellFirm
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Chain
open KL hiding State Ghost Drew
open Direct Model Finset
local notation "𝔽" => Direct.F
variable [M : Far]
theorem shareOf_congr {a b : Values} (e : ∀ j < clients, a [j] = b [j]) {i m} : shareOf a i m = shareOf b i m := by
  have this c s f : heldAt a c s f = heldAt b c s f := sum_congr rfl fun r u => by rw [e r (mem_range.1 u)]
  simp only [shareOf, this]
variable [Setting] [Unclassed] (A : Aim) (Q : Seating.V) (own : String → Own) (x : Told.V) (L : Ledger)
abbrev tapeOf (h : Hid) (key : String) := noted Setting.future (fun s i => h.tape (false, s, i)) (own key).number
def Serving (P : Hid → Holder → Prop) : Prop := ∀ h, L.good h → ∀ mine, A.serves h mine → P h mine
/-- Each reader holds one request, and has its mask. -/
def Matched : Prop := Serving A L fun h mine => let o := mine.arrays own; let hold k := ∑ r ∈ range clients, o k [r]
  (hold "reveal" + hold "number" = 1 ∧ hold "reveal" * o "verdict" [] = o "verdict" []) ∧
    hold "number" * mine 0 [] = ∑ i ∈ range (turns + 1), shareOf (o "number") i (tapeOf own h "number" i) ∧
    hold "reveal" * mine 0 [] = shareOf (o "reveal") turns (tapeOf own h "reveal" 0)
def CheckOf (key : String) (c : OwnCheck.V) : Prop := (c.holder = own key ∧ c.first = 0 ∧ c.size = clients) ∧ (key = "number" → c.coin.size = 0)
/-- **Between steps**: the checks pass, also the one to come. -/
structure Told.V.Kept : Prop where
  (formed : x.Formed own) (masks : ∀ i, ∀ q ∈ x.masks[i]?, Lasts Q own i q)
  kinds : List.Forall₂ (CheckOf own) (["reveal", "number"].take x.checks.length) x.checks
  pass : Serving A L fun h mine => (∀ c ∈ x.checks, Passes (own "verdict") c mine) ∧ (x.masks ≠ [] → x.rest own (tapeOf own h "number") mine = 0)
variable {A Q own x L} {L' : Ledger} {a : Spot'} {g : Aside} {d d₁ : Descent.V} {w : All × Ledger} {y : Output.V} {z : SecretV} {first : ℕ}
theorem Serving.mono {P} (h : Serving A L P) (le : L ≤ L') : Serving A L' P := fun u p => h u (le.good u p)
theorem Told.V.Kept.mono (h : x.Kept A Q own L) (le : L ≤ L') : x.Kept A Q own L' := { h with pass := h.pass.mono le }
theorem kept_start : Told.V.Kept A Q own ⟨[], [], []⟩ L := ⟨⟨nofun, by simp⟩, nofun, .nil, fun _ _ _ _ => ⟨nofun, nofun⟩⟩
theorem matched_of (numbers : ∀ k ∈ ["number", "reveal"], (own k).number = M.terms.keys.idxOf k + 1)
    (h : Serving A L fun h mine => let o := mine.arrays own; (∃ i < clients, ∃ bits : Bool, (∀ j < clients,
      o "number" [j] = (if j = i ∧ ¬bits then 1 else 0) ∧ o "reveal" [j] = if j = i ∧ bits then 1 else 0) ∧ (¬bits → o "verdict" [] = 0)) ∧
      mine 0 [] = (["number", "reveal"].map fun k => ∑ r ∈ range clients,
        o k [r] * maskShare Setting.future (fun s i => h.tape (false, s, i)) k r).sum) : Matched A own L := fun u p mine s => by
  obtain ⟨⟨r, lt, bits, hot, none⟩, e⟩ := h u p mine s
  have zero i m : shareOf (fun _ => 0) i m = 0 := by simp [shareOf, heldAt]
  have a (f : ℕ → 𝔽) := sum_congr rfl fun j m => congrArg (· * f j) (hot j (mem_range.1 m)).1
  have b (f : ℕ → 𝔽) := sum_congr rfl fun j m => congrArg (· * f j) (hot j (mem_range.1 m)).2
  simp only [e, List.map, a, b, sum_congr rfl fun j m => (hot j (mem_range.1 m)).1, sum_congr rfl fun j m => (hot j (mem_range.1 m)).2,
    shareOf_congr (b := fun l => if l = [r] ∧ ¬bits then 1 else 0) fun j m => by simpa using (hot j m).1,
    shareOf_congr (b := fun l => if l = [r] ∧ bits then 1 else 0) fun j m => by simpa using (hot j m).2]
  cases bits <;> simp [lt, none, zero, maskShare, tapeOf, numbers]
/-- **All is told.** -/
theorem Told.V.Kept.pleased (h : x.Kept A Q own L) (aim : Matched A own L) (two : x.checks.length = 2) :
    Serving A L fun _ => Pleased (own "verdict") x.checks := fun u p mine s => by
  obtain ⟨b, c, e⟩ := List.length_eq_two.1 two; have k := h.kinds; have v := (aim u p mine s).1
  refine ⟨(h.pass u p mine s).1, ?_⟩; rw [e] at k ⊢
  obtain _ | ⟨k, _ | ⟨l, -⟩⟩ := k
  simpa [OwnCheck.hold.V, k.1, l.1, l.2 rfl, Holder.read, Holder.arrays] using v.imp_right fun v _ => v
variable (h : Afoot A a g d₁ d w)
include h
theorem afoot_idle {β} {m : Direct.V β} {P : β → Prop} (step : ∀ [Judge] s, s.Fine → wp m s fun b s' => Gains s s' 0 ∧ P b) :
    A.Goes (StateT.lift (fromP m)) d w fun b d' w' => P b ∧ Afoot A a g d₁ d' w' ∧
      ∀ {z cells}, Taken w.1.2.o w.1.2.s w.2 z cells → Taken w'.1.2.o w'.1.2.s w'.2 z cells := by
  let _ := A.walk; let _ := A.judge; obtain ⟨_, -, f, k, back⟩ := h.anew
  exact .lift (A.walk.mono ((f True).idle fun s u => hp_of (step s u) fun _ _ q => ⟨rfl, q⟩) fun _ _ q =>
    ⟨q.1, back _ _ { k with firm := q.2.heavy }, let ⟨_, p, _⟩ := q.2; fun t => t.light p.after (p.light trivial)⟩)
theorem afoot_makes {β} {m : Direct.V β} {P : β → Prop} (step : Makes m P) : A.Goes (StateT.lift (fromP m)) d w fun b d' w' => P b ∧ Afoot A a g d₁ d' w' ∧
    ∀ {z cells}, Taken w.1.2.o w.1.2.s w.2 z cells → Taken w'.1.2.o w'.1.2.s w'.2 z cells :=
  afoot_idle h fun _ f => (step _).wp fun _ _ le q => ⟨f.more le, q⟩
theorem afoot_pass {β} {m : OV β} {facts} (step : Serves A m w.1.2.o w.1.2.s w.2 0 0 facts) :
    A.Goes (StateT.lift (fromO m)) d w fun b d' w' => facts b w'.1.2.o w'.1.2.s w'.2 ∧ Afoot A a g d₁ d' w' :=
  letI := A.walk; .lift (A.walk.mono (h.firm.pass step nofun) fun _ _ q => ⟨q.1, { h with firm := q.2 }⟩)
variable (fit : Tellers Q own) (cards : cardCount = 8)
include fit cards
theorem afoot_draws (n : Proper y.groups.flatten) : A.Goes (StateT.lift (fromP (Output.draw.V Q y))) d w fun k d' w' =>
    (k.1.size = y.parts.length ∧ ∃ v, Drew y k.2 v) ∧ Afoot A a g d₁ d' w' ∧
      ∀ {z cells}, Taken w.1.2.o w.1.2.s w.2 z cells → Taken w'.1.2.o w'.1.2.s w'.2 z cells := afoot_idle h fun _ f =>
  wp_mono (wp_drawn catches_none n 0 0) fun _ _ ⟨⟨_, _, e⟩, a, v, b, _⟩ => ⟨e ▸ (Gains.refl f).to_at .., a, v, b⟩
theorem afoot_tells {t key u} (good : t.Good) (p : Proper [Model.card, y.slots]) (s : Noted Q u (own key).number z first) (slots : u.slots = y.slots)
    (taken : Taken w.1.2.o w.1.2.s w.2 z (cellsFrom z first)) : A.Goes (tell.V t (Output.told.V Q y) z) d w fun sent d' w' => Afoot A a g d₁ d' w' ∧
      ∀ h, w'.2.path h → SentAs t Model.card [y.slots] sent (a.θ h) (tapeOf own h key u.first) := by
  let _ := A.walk; have shape := s.shape; have note := s.noted; rw [fit.told] at shape ⊢; rw [NotedOutput, slots] at *
  refine (goes_tell_firm (fun _ => Firm.floor) good p (fit.cards.trans cards.symm)
    ⟨fun _ _ => funext fun _ => by simp [s.entry], fun _ _ => funext fun _ => by simp [s.entry]⟩
    (fun _ p => (h.supplied.past p).taking) taken shape h.stands).mono fun sent d' w' ⟨like, f, said⟩ =>
      ⟨h.next like.near f, fun v m η r => (said v m η r).trans (congrArg _ ?_)⟩
  simp [noted, note _ (r _ (p.2.2 _ (by simp))), cellsFrom, shape, fit.seating, maskCell, digits.V, sizes, add_comm (η y.slots), add_assoc]
theorem afoot_totals {k earlier u} (G : Sayable y) (size : k.size = y.parts.length) (plain : ∀ u ∈ earlier, Plain own u)
    (s : Noted Q u (own y.holder).number z first) (slots : y.slots = slot → u.slots = slot) (taken : Taken w.1.2.o w.1.2.s w.2 z (cellsFrom z first))
    (le : L ≤ w.2) (right : Serving A L fun h mine => Said y (a.θ h) (mine.arrays own) ∧ let holder := mine (own y.holder).number
      (∑ r ∈ range clients, holder [r]) * mine 0 [] + (earlier.map (· mine.read)).sum = shareOf holder turns (tapeOf own h y.holder u.first)) :
    A.Goes (tellTotals.V Q own y k z earlier) d w fun c d' w' => Afoot A a g d₁ d' w' ∧ w.2 ≤ w'.2 ∧ CheckOf own y.holder c ∧
      Serving A w'.2 fun _ => Passes (own "verdict") c := by
  let _ := A.walk; obtain ⟨_, p₀, -, h, back⟩ := h.anew
  unfold tellTotals.V; refine .bind (.require fun e => ?_); replace e := of_decide_eq_true e; replace G := G.total e
  have p := (G.proper fit).1
  refine (afoot_makes h (G.makes fit)).then fun t _ _ ⟨has, h, k⟩ => (afoot_tells h fit cards (has 0).1 (e ▸ p.of_sub (p.1.sublist (by simp)) (by simp)) s
    ((slots e).trans e.symm) (k taken)).then fun sent _ w₁ ⟨h, said⟩ => ?_
  obtain ⟨_, -, -, h, back'⟩ := h.anew
  refine (afoot_makes h (makes_inSlot fit)).then fun at' _ _ ⟨u, h, _⟩ => .pure ⟨back _ _ (back' _ _ h), (back' _ _ h).le,
    ⟨⟨rfl, rfl, fit.requests⟩, fun e => by simp [e, default]⟩, fun v good mine s => ?_⟩
  obtain ⟨a, b⟩ := right.mono (le.trans (back' _ _ h).le) v good mine s
  exact (G.passes fit (w := 0) size (has _) (e ▸ said v (h.le.path good.1)) u plain).2 (by rw [b, sub_self, Spot'.θ, p₀.tables, a.lacking])
theorem afoot_piece {more} (kept : x.Kept A Q own w.2) (number : ∀ u ∈ y :: more, u.holder ≠ "reveal")
    (said : ∀ u ∈ y :: more, Sayable u ∧ Serving A a.L fun h mine => Said u (a.θ h) (mine.arrays own)) :
    A.Goes (Told.piece.V Q own x y more) d w fun b d' w' => Afoot A a g d₁ d' w' ∧ b.Kept A Q own w'.2 := by
  let _ := A.walk; have le := h.le; obtain ⟨_, p₀, -, h, back⟩ := h.anew
  unfold Told.piece.V; refine .bind (.require fun e => ?_); obtain ⟨lt, some, len, first, few, -⟩ := of_decide_eq_true e
  replace some : x.masks ≠ [] := by simpa using some
  have G := (said y (.head _)).1.piece (number y (.head _)) few; have p := (proper_piece fit.toSizes).1; have count := (if_neg some).mp kept.formed.count
  have lasts i (u : i ≤ turns) : Lasts Q own i x.masks[i]! := kept.masks i _ (by simp [show i < x.masks.length by omega])
  refine (afoot_draws h fit cards (G.groups ▸ p.of_sub (List.nodup_cons.1 p.1).2 (by simp))).then ?_
  rintro ⟨k, _ | ⟨_ | ⟨b, c⟩, e⟩⟩ _ _ ⟨⟨size, v, drew⟩, h, -⟩ <;> try exact .fail
  refine (afoot_makes h (G.makes fit drew)).then fun t _ _ ⟨has, h, _⟩ => (Goes.mapM_each (Afoot A _ g d) (fun z q => q.1 = z ∧ q.2.size = z.parts.length) h
    fun z _ _ _ h => (afoot_idle h (P := (·.size = z.parts.length)) fun _ f => wp_coins_all fun _ _ _ u _ => ⟨(Gains.refl f).to_at .., u⟩).then
      fun _ _ _ q => .pure ⟨⟨rfl, q.1⟩, q.2.1⟩).then fun last _ _ ⟨all, h⟩ => (afoot_pass h (serves_useMasks (lasts _ lt.le))).then ?_
  rintro _ _ _ ⟨⟨rfl, taken⟩, h⟩
  refine (afoot_tells h fit cards (has 0).1 (few ▸ p.of_sub ((p.1.sublist (l₁ := [_, _]) (by simp)).perm (.swap ..)) (by simp)) (lasts _ lt.le).2
    ((if_pos lt).trans few.symm) taken).then fun sent _ w₁ ⟨h, told⟩ => ?_
  have le₁ := h.le; obtain ⟨_, p₁, -, h, back₁⟩ := h.anew
  refine (afoot_makes h (makes_inSlot fit)).then fun at' _ w₂ ⟨u, h, _⟩ => ?_
  generalize hs : (fun read : Own → LeafV => at' _ read _) = share
  have now : Told.V.Kept A Q own { x with shares := share :: x.shares } w₁.2 := { kept with
    formed := ⟨List.forall_mem_cons.2 ⟨hs ▸ first ▸ G.plain fit (first ▸ lt) u (f := fun c _ z => -sent [c, 0] + b c * z) (g := fun part i p o =>
      k i * weighedBy.V _ fun is => o (is.modifyHead (positions * part + y.first % steps * M.piece + ·))), kept.formed.shares⟩, kept.formed.count⟩
    pass r good mine s := (kept.pass.mono le₁ r good mine s).imp_right fun n _ => by
      have := G.share fit (h := mine) drew (first ▸ lt) (has _) (few ▸ told r good.1) u
      rw [Spot'.θ, p₀.tables, ((said y (.head _)).2.mono (le.trans le₁) r good mine s).lacking, first] at this
      rw [rest_cons lt ((congrFun hs _).symm.trans this), n some, sub_zero] }
  obtain _ | @⟨_, ⟨z, k⟩, _, _, ⟨rfl, size⟩, _ | _⟩ := all <;> try exact .pure ⟨back _ _ (back₁ _ _ h), now.mono h.le⟩
  have turn : x.shares.length + 1 = turns := by have := Nat.div_eq_of_lt (a := x.shares.length + 1) (b := turns); simp at len; omega
  have Z := said z (by simp); have holder : z.holder = "number" := (Z.1.1.resolve_left (number z (by simp) ·.1)).1
  refine (afoot_pass h (serves_useMasks (lasts _ le_rfl))).then ?_
  rintro _ _ _ ⟨⟨rfl, taken⟩, h⟩
  refine (afoot_totals h fit cards Z.1 size now.formed.shares (holder ▸ (lasts _ le_rfl).2) (fun _ => if_neg (lt_irrefl _)) taken h.le fun r good mine s =>
    ⟨by rw [Spot'.θ, p₁.tables, p₀.tables]; exact Z.2.mono (le.trans le₁) r good mine s, ?_⟩).then fun check _ _ ⟨h, _, kind, passes⟩ => ?_
  · simpa [Told.V.rest, turn, holder, sub_eq_zero] using (now.pass r good mine s).2 some
  have le₂ := h.le; obtain ⟨_, -, -, h, back₂⟩ := h.anew; have old := kept.kinds; rw [count.2] at old
  exact (afoot_pass h serves_dropMasks).then fun _ _ _ ⟨_, h⟩ => .pure ⟨back _ _ (back₁ _ _ (back₂ _ _ h)), ⟨nofun, by simp [count]⟩, nofun,
    by simpa [count] using List.rel_append old (.cons (holder ▸ kind) .nil), fun r good mine s =>
      ⟨List.forall_mem_append.2 ⟨(now.pass.mono (le₂.trans h.le) r good mine s).1, List.forall_mem_singleton.2 (passes.mono h.le r good mine s)⟩, nofun⟩⟩
/-- **A step.** -/
theorem afoot_step {outputs} (aim : Matched A own a.L) (kept : x.Kept A Q own a.L)
    (said : ∀ y ∈ outputs, Sayable y ∧ Serving A a.L fun h mine => Said y (a.θ h) (mine.arrays own)) :
    A.Goes (Told.step.V Q own x outputs) d w fun b d' w' => Afoot A a g d₁ d' w' ∧ b.Kept A Q own w'.2 := by
  let _ := A.walk; unfold Told.step.V; simp only [List.partition_eq_filter_filter]
  refine (Goes.foldlM (fun _ x d w => Afoot A a g d₁ d w ∧ x.Kept A Q own w.2) ⟨h, kept.mono h.le⟩ ?_).then fun x _ _ ⟨h, kept⟩ => ?_; swap
  · cases e : List.filter _ outputs; · exact .pure ⟨h, kept⟩
    exact afoot_piece h fit cards kept (fun u m => by simpa using (List.mem_filter.1 (e ▸ m :)).2) fun u m => said u (List.mem_of_mem_filter (e ▸ m))
  rintro _ y _ x d w e ⟨h, -⟩
  obtain ⟨m, bits⟩ := List.mem_filter.1 (e ▸ List.mem_append_right _ (.head _)); replace bits := of_decide_eq_true bits
  obtain ⟨G, right⟩ := said y m; have none := (G.1.resolve_right (by simp [bits])).2.1
  refine .bind (.require fun e => .bind ((afoot_pass h serves_sealed).then fun z _ _ ⟨⟨_, sealed, taken, _⟩, h⟩ =>
    (afoot_draws h fit cards (none ▸ ⟨.nil, nofun, nofun⟩)).then fun k _ _ ⟨size, h, t⟩ => (afoot_totals h fit cards G size.1 (by simp) sealed id (t taken) h.le
      fun r good mine s => ⟨right r good mine s, by simpa [bits, Holder.arrays, (of_decide_eq_true e).2.2] using (aim r good mine s).2.2⟩).mono ?_))
  rintro check _ _ ⟨h, -, kind, passes⟩; have le := h.le; obtain ⟨_, -, -, h, back⟩ := h.anew
  exact (afoot_pass h serves_lasting).then fun l _ _ ⟨⟨len, all⟩, h⟩ => .pure ⟨back _ _ h, ⟨nofun, by simp [len, List.ne_nil_of_length_eq_add_one len]⟩, all,
    .cons (bits ▸ kind) .nil, fun r good mine s => ⟨List.forall_mem_singleton.2 (passes.mono h.le r good mine s), fun _ => by
      simpa [Told.V.rest, sub_eq_zero, Holder.arrays] using (aim.mono (le.trans h.le) r good mine s).2.1⟩⟩
end Readable.Chain
