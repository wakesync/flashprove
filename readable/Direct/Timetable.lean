-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Stages: what they take off the log, and the words that count clamps (KL.Ends.Model.limitRules). -/
import Direct.Halved
import Direct.Twins.Schedule
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
open Ends.Model (cell)
variable [Setting]
def Event.Inside : Event → Prop | .hashed .. | .taken .. => False | _ => True
/-- The stages so far, and the tables for the root ahead of the next one. -/
inductive Staged : Log → List Table.V → List Planned.V → Prop
  | nil : Staged [] [] []
  | other {l a ps v} : Staged l a ps → v.Inside → Staged (l ++ [v]) a ps
  | apart {l a ps among ts} : Staged l a ps → Staged (l ++ [.hashed among ts]) (a ++ ts) ps
  | stage {l ps p} : Staged l p.lasting ps → Staged (l ++ [.hashed (fun _ =>
      true) p.hashed] ++ [.taken p.closing p.due]) [] (ps ++ [p])
variable {l l' : Log} {a : List Table.V} {ps : List Planned.V} {c : Noted}
theorem Staged.append (h : Staged l a ps) (g : ∀ v ∈ l', v.Inside) : Staged (l ++ l') a ps := by
  induction l' generalizing l with
  | nil => simpa
  | cons v l' ih => simpa using ih (h.other (g v (by simp))) fun v m => g v (by simp [m])
theorem Clamps.inside (h : Clamps l c) : ∀ v ∈ l, v.Inside := by
  induction l generalizing c with
  | nil => simp
  | cons v l ih =>
    rw [forall_mem_cons]; cases v <;> first | exact ⟨trivial, ih h⟩ | exact h.elim | skip
    obtain ⟨_, _, -, p, -⟩ := h; exact ⟨trivial, ih p⟩

variable [Booked] (H : Known) (tabs : List Tab) (rank : Nm → ℕ)
/-- The log says R with names of ranks under ρ, in these stages. -/
structure Sofar (l : Log) (ρ : ℕ) (R : Known) (a : List Table.V) (ps : List Planned.V) : Prop where
  told : ∃ names, Says H l names R tabs ∧ names.Nodup ∧ ∀ n ∈ names, n.kind = .cell ∧ rank n < ρ
  staged : Staged l a ps
def Knows (l : Log) (P : Known) : Prop := ∀ x, H.after l x → P x
variable {H tabs rank} {K P R R' : Known} {ρ ρ' : ℕ}
theorem Knows.mono (h : Knows H l P) (s : l ⊆ l') : Knows H l' P := fun x a => h x ⟨a.1, fun v m => a.2.1 v (s m), fun v m =>
    a.2.2 v (s m)⟩
theorem Knows.more (h : Knows H l P) : Knows H (l ++ l') P := h.mono (subset_append_left ..)
theorem Knows.and (h : Knows H l P) (g : Knows H l K) : Knows H l fun x => P x ∧ K x := fun x a => ⟨h x a, g x a⟩
theorem Sofar.congr (h : Sofar H tabs rank l ρ R a ps) (le : ρ ≤ ρ') (e : ∀ x, R x ↔ R' x) : Sofar H tabs rank l ρ' R' a ps :=
  let ⟨n, x, y, z⟩ := h.told; ⟨⟨n, x.mono (fun _ => id) .rfl (fun x _ => e x) fun _ => id, y, fun k m =>
    (z k m).imp_right (·.trans_le le)⟩, h.2⟩
theorem Sofar.tell {names tabs' a' ps'} (h : Sofar H tabs rank l ρ R a ps) (t : Tells K l' names R' tabs' P) (k :
    Knows H l K) (u : tabs' ⊆ tabs)
    (n : names.Nodup ∧ ∀ n ∈ names, n.kind = .cell ∧ rank n = ρ') (le : ρ ≤ ρ') (s : Staged (l ++ l') a' ps') :
    Sofar H tabs rank (l ++ l') (ρ' + 1) (fun x => R x ∧ R' x) a' ps' ∧ Knows H (l ++ l') P := by
  obtain ⟨_, x, y, z⟩ := h.told
  refine ⟨⟨⟨_, x.append (t.1.mono k .rfl (fun _ _ => .rfl) u), nodup_append.2 ⟨y, n.1, ?_⟩, forall_mem_append.2 ⟨fun k m =>
    ?_, fun k m => ?_⟩⟩, s⟩,
    fun x m => have m := Known.after_append.1 m; t.2 x ⟨k x m.1, m.2⟩⟩
  · rintro k m _ m' rfl; have := z k m; have := n.2 k m'; omega
  · exact (z k m).imp_right (by omega)
  · exact (n.2 k m).imp_right (by omega)
theorem Sofar.skip {v a' ps'} (h : Sofar H tabs rank l ρ R a ps) (s : Staged (l ++ v) a' ps')
    (p : ∀ y ∈ v, y.name = none ∧ y.Laid ∧ y.Good ∧ ∀ x, y.Holds x := by
      simp [Event.name, Event.Laid, Event.Good, Event.Holds, Event.Kept, Event.At]) :
    Sofar H tabs rank (l ++ v) ρ R a' ps' := by
  have t : Tells (H.after l) v [] (fun _ => True) tabs fun _ => True := by
    clear s; induction v with
    | nil => exact .nil fun _ _ => trivial
    | cons y v ih => exact (ih fun y m => p y (by simp [m])).skip (p y (by simp))
  obtain ⟨n, x, y⟩ := h.told
  exact ⟨⟨n, (x.append t.1).mono (fun _ => id) (by simp) (by simp) fun _ => id, y⟩, s⟩

variable [M : Model] {r₀ r : Relation.V} {n₀ k : ℕ} {T : Timetable.V} {more outputs}
theorem Since.stage {Q : Option Grid.V → Log → Noted → Prop} (mono : ∀ o l l' c, Q o l c → Q o (l ++ l') c)
    (h : Since r₀ n₀ l r (countClamps.V T.stages.length (tablesAt (beside.V T.waiting more) 0) T.clamps) fun o l s =>
      Sofar H tabs rank l ρ R T.lasting T.stages ∧ Q o l s.clamps) :
    Since r₀ n₀ l r (Timetable.stage.V T more outputs) fun U l s =>
      ∃ o p, U = ⟨T.stages ++ [p], o <|> T.clamps, (beside.V T.waiting more).tail, []⟩ ∧
      p.outputs = outputs ∧ Sofar H tabs rank l ρ R [] U.stages ∧ Q o l s.clamps := by
  have e (w : List Closing.V) : tablesAt w 0 = w.head!.tables := by cases w <;> rfl
  rw [e] at h; refine h.bind fun o l s ⟨x, q⟩ => .does .spend fun _ _ _ ⟨e, _⟩ ⟨_, _, a⟩ => ?_
  subst e; refine .does .takeUnhashed fun _ _ _ ⟨e, _⟩ ⟨_, _, b⟩ => ?_
  subst e; refine .does .take fun y _ _ ⟨e, _⟩ ⟨_, _, c⟩ => ?_
  subst e; obtain _ | ⟨-, rfl, _ | _⟩ := a; obtain _ | ⟨-, ⟨rfl, -⟩, _ | _⟩ := b; obtain _ | ⟨-, ⟨_, _, -, -, -, rfl⟩, _ | _⟩ := c
  refine .pure ⟨o, _, rfl, rfl, ?_, mono _ _ _ _ (mono _ _ _ _ (mono _ _ _ _ q))⟩
  rw [append_assoc, append_assoc]; refine x.skip ?_
  rw [← append_assoc, ← append_assoc]; exact .stage (p := ⟨_, _, _, _, _, _⟩) (x.2.other trivial)
theorem Since.uncounted {ts : List Grid.V} {o Q} (e : (ts.filterMap fun t => (r.clamps.lookup t.table.id).map (t, ·)) = []) (h :
    Q none l r) :
    Since r₀ n₀ l r (countClamps.V k ts o) Q := by
  unfold countClamps.V; refine .get ?_; simp only [e, isEmpty_nil, if_true]; exact .pure h

variable (E : Ends.Model) [X : Fit E] [Timed]
def limit (k : ℕ) (x : Both) : Prop := x.Bits (E.rowCell "safeguard/limits" 40 [] k, 116) ∧ x.Zero (E.limiting k)
/-- The last word so far. -/
def Gathered (l : Log) : ℕ → Option Grid.V → Prop
  | 0, o => o = none
  | k + 1, o => ∃ t, o = some t ∧ Fields t [("value", 116)] true ∧ .table t (cell "safeguard/limits" k) (rowGroups E ++ []) ∈ l
variable {E}
omit [Timed] in
theorem Gathered.mono {o} (h : Gathered E l k o) (s : l ⊆ l') : Gathered E l' k o := by
  cases k; exacts [h, let ⟨t, a, b, c⟩ := h; ⟨t, a, b, s c⟩]
omit [Timed] in
theorem Gathered.is {o D ixs x} (h : Gathered E l k o) (s : Spells D ixs (rowGroups E ++ [])) (g : ∀ v ∈ l, v.Given x) :
    Is x D (o.elim 0 (Grid.field.V · "value")) ((Ends.Model.gathered ixs k).val x.W) := by
  cases k with
  | zero => cases h; exact .ofNat
  | succ => obtain ⟨t, rfl, b, c⟩ := h; rw [Option.elim, b.field]; exact .run (Spread.sits (g _ c) b.good s) b.width.ge
/-- The stage counts clamps. The words ahead of a stage. -/
def active (k : ℕ) : Bool := ∃ q ∈ Ten.sites M.settings, stageOf q = k ∧ counts q
def wordsTo : ℕ → ℕ := Nat.count (active ·)
section
omit [Setting] [Booked]
theorem sum_counts {B W e} (us : Sites) : ((us.filter counts).map (markOf B · |>.val W e)).sum = (us.map
    (markOf B · |>.val W e)).sum := by
  induction us with
  | nil => rfl
  | cons q us ih => by_cases c : (Ten.site M.settings q.1 q.2).base = 1 <;>
      simp [c, ih]; simp [markOf, Every.markOn, Tally.mark, c]
omit M in
theorem begun_mono : StrictMono begun := strictMono_nat_of_lt_succ fun _ => by rw [begun_succ]; omega
theorem active_lt (h : active k) : k < begun layers + 2 := by
  obtain ⟨q, m, rfl, -⟩ := of_decide_eq_true h
  have : begun q.1 ≤ begun layers := begun_mono.monotone <| by
    simp only [Ten.sites, mem_cons, mem_flatMap, mem_range, not_mem_nil, or_false] at m
    obtain rfl | ⟨i, a, rfl | rfl | rfl⟩ := m; exacts [zero_le, a, a, a]
  unfold stageOf; split <;> omega
theorem wordsTo_late (h : begun layers + 2 ≤ k) : wordsTo k = wordsTo (begun layers + 2) := by
  induction h with
  | refl => rfl
  | step le ih => exact (Nat.count_succ_eq_count fun a => (active_lt a).not_ge le).trans ih
variable (E) in
/-- The words of the rules are those of the stages. -/
def Ticks : Prop := E.ticks = wordsTo (begun layers + 2) ∧ ∃ word : ℕ × ℕ → ℕ, (∀ q ∈ Ten.sites M.settings, counts q →
    word q = wordsTo (stageOf q)) ∧
  ∀ j, E.limits.marks E.toBatch j = .total (((Ten.sites M.settings).filter (word · = j)).map (markOf E.toBatch))
omit [Timed] in
include X in
theorem gatherings_eq : E.gatherings = E.ticks := by
  simp only [Ends.Model.gatherings, Ends.Model.merged, X.plain, Nat.zero_sub, ite_self]; omega
include X in
theorem Ticks.limiting {W e} (h : Ticks E) (a : active k) : let j := wordsTo k; let T := E.toBatch.token
    (E.limiting j).val W e = (Ends.Model.gathered T (j + 1)).val W e - ((Ends.Model.gathered T j).val W e +
      (((Ten.sites M.settings).filter (stageOf · = k)).map (markOf E.toBatch · |>.val W e)).sum) := by
  obtain ⟨t, word, w, m⟩ := h; intro j T
  have : j < E.ticks := t ▸ Nat.count_strict_mono a (active_lt a)
  rw [Ends.Model.limiting, show E.reached (j + 1) - j = 1 by rw [Ends.Model.reached, gatherings_eq]; split <;> omega]
  simp only [range'_one, map_singleton, m, Ex.val_sub, Ex.val_add, Ex.val_total, map_map, Function.comp_def, sum_singleton]
  rw [← sum_counts, ← sum_counts (List.filter (stageOf · = k) _), filter_filter, filter_filter, filter_congr fun q u => ?_]
  by_cases c : counts q <;> simp only [c, Bool.true_and, Bool.false_and, decide_eq_decide]
  exact w q u c ▸ ⟨Nat.count_injective (decide_eq_true ⟨q, u, rfl, c⟩) a, congrArg _⟩
end
omit M [Timed] in
theorem added_axes {A} {ys : List Tensor.V} (h : ∀ y ∈ ys, y.axes ⊆ A) : (added.V ys).axes ⊆ A :=
  foldlRecOn (motive := fun y : Tensor.V => y.axes ⊆ A) _ _ (nil_subset _) fun _ a y m _ v => (mem_add.1 v).elim (a ·) (h y m ·)
theorem Since.counted {ts o qs n time} (on : Ticks E) (lt : active time) (hk : wordsTo time = k) (h :
    Sofar H tabs rank l ρ R a ps)
    (le : ρ ≤ rank (cell "safeguard/limits" k)) (tag : Tagged E.toBatch l r.clamps ts qs) (only : Only E.toBatch l r.clamps) (g :
      Gathered E l k o)
    (p : qs.Perm ((Ten.sites M.settings).filter (stageOf · = time))) : Since r₀ n₀ l r (countClamps.V n ts o) fun o l' s =>
      Sofar H tabs rank l' (rank (cell "safeguard/limits" k) + 1) (fun x => R x ∧ limit E k x) a ps ∧
        l ⊆ l' ∧ Gathered E l' (k + 1) o ∧ s.clamps = r.clamps.filter (·.1 ∉ ts.map (·.table.id)) := .single fun one => by
  have F := tag.found one only
  unfold countClamps.V; refine .get ?_; dsimp only; generalize filterMap _ ts = found at F ⊢
  obtain ⟨q, m, w, b⟩ := of_decide_eq_true lt
  have : q ∈ qs.filter counts := mem_filter.2 ⟨p.symm.subset (mem_filter.2 ⟨m, decide_eq_true w⟩), b⟩
  rw [if_neg (by rintro e; rw [isEmpty_iff.1 e, forall₂_nil_left_iff] at F; simp [F] at this)]
  refine .does (.setClamps _) fun _ _ s ⟨_, e⟩ ⟨_, _, a⟩ => ?_
  subst e; obtain _ | ⟨-, ⟨rfl, rfl⟩, _ | _⟩ := a
  generalize List.filter _ r.clamps = c'
  have each : Does (found.mapM fun y => halvings.V y.1 y.2) fun ys log => (log = [] ∧ ∀ y ∈ ys, y.axes ⊆ tokens) ∧
    ∀ x, (∀ v ∈ l, v.Given x) →
      Forall₂ (Is x (Seats.dict E.toBatch)) ys ((qs.filter counts).map fun q => (markOf E.toBatch q).val x.W) := by
    clear this; generalize qs.filter counts = us at F; induction F with
    | nil => exact .pure ⟨⟨rfl, by simp⟩, fun _ _ => .nil⟩
    | cons y _ ih =>
      obtain ⟨-, one, _, named, y⟩ := y; rw [if_neg (of_decide_eq_true one)] at y; obtain ⟨_, ⟨⟩, y⟩ := y
      rw [mapM_cons]; refine Does.bind y fun _ _ ⟨⟨e, a⟩, b⟩ => ih.bind fun _ _ ⟨⟨f, c⟩, d⟩ => .pure ?_
      exact ⟨⟨by simp [e, f], forall_mem_cons.2 ⟨a, c⟩⟩, fun x u => .cons (b x (u _ named)) (d x u)⟩
  refine .then' each fun ys _ s ⟨⟨e, ax⟩, is⟩ u => ?_
  subst e; have bare := Seats.bare E.toBatch
  refine .then' (.lay (cell "safeguard/limits" k) (rowGroups E ++ []) bare (by simp [tokens])) fun t _ s' ⟨e, F, ax'⟩ u' =>
    .pure ?_
  subst e; have tok : Grid.axes.V t = tokens := ax'
  have sp : Spells (Seats.dict E.toBatch) E.toBatch.token (rowGroups E ++ []) := by rw [append_nil]; exact Seats.spells
  have G : Gathered E [.table t (cell "safeguard/limits" k) (rowGroups E ++ [])] (k + 1) t := ⟨t, rfl, F, mem_cons_self⟩
  have h := h.skip (h.2.other (v := .clamps r.clamps c') trivial)
  rw [append_nil]
  refine ⟨((h.tell (P := fun _ => True) (K := fun x => ∀ v ∈ l, v.Given x) (tabs' := []) (.table (n :=
    cell "safeguard/limits" k) (Dict.valid (rowDict E)) (.row (fun _ => id) .nil) F.good
    (Seats.covers E.toBatch F.good.axes.1 (by simp [tok])) F.width (.rule (Dict.valid (Seats.dict E.toBatch)) (E.limiting k)
      (fun x y => ?_) (.nil fun _ _ => trivial))
    (by simp [F.hashed])) (fun x y v m => y.2.1 v (by simp [m])) (by simp) (by simp) le (h.2.append (by
      simp [Event.Inside]))).1.congr le_rfl
    fun _ => and_congr_right' (and_congr_right' (and_iff_left trivial))), by simp, G.mono (by simp), by
      rw [u' [] rfl, u [] rfl]; rfl⟩
  have all := Is.added' (is x y.1)
  have n := all.of_has fun _ _ z => z.named (tok ▸ F.good.axes) (fun v m _ => added_axes ax m) (name := "limits")
  refine ((G.is sp (forall_mem_singleton.2 y.2.1)).sub (n.add (g.is sp y.1))).congr fun _ e _ => ?_
  subst hk; simp [on.limiting lt, Function.comp_def, sum_counts, (p.map _).sum_eq, add_comm]

variable (E) in
/-- Between stages. -/
structure BetweenTurns (H tabs rank) (l : Log) (c : Noted) (T : Timetable.V) (k ρ : ℕ) (R : Known) (w : List Closing.V) (qs :
    Sites) : Prop where
  sofar : Sofar H tabs rank l ρ (fun x => R x ∧ ∀ j < wordsTo k, limit E j x) T.lasting T.stages
  (waits : Waits E.toBatch l c k w qs) (only : Only E.toBatch l c)
  gathered : Gathered E l (wordsTo k) T.clamps
variable {w : List Closing.V} {qs : Sites}
theorem BetweenTurns.congr (h : BetweenTurns E H tabs rank l c T k ρ R w qs) (le : ρ ≤ ρ') (e : ∀ x, R x ↔ R' x) :
    BetweenTurns E H tabs rank l c T k ρ' R' w qs :=
  { h with sofar := h.sofar.congr le fun x => and_congr_left' (e x) }
theorem BetweenTurns.tell {names tabs' c' s} (h : BetweenTurns E H tabs rank l c T k ρ R w qs) (t :
    Tells K l' names R' tabs' P) (known : Knows H l K)
    (u : tabs' ⊆ tabs) (n : names.Nodup ∧ ∀ n ∈ names, n.kind = .cell ∧ rank n = ρ') (le : ρ ≤ ρ') (C : Clamps l' c')
    (e : ∀ c', Clamps l' c' → s = c' ++ c) (o : Only E.toBatch l' c' := by exact nofun) :
    BetweenTurns E H tabs rank (l ++ l') s T k (ρ' + 1) (fun x => R x ∧ R' x) w qs ∧ Knows H (l ++ l') P :=
  have a := h.sofar.tell t known u n le (h.sofar.2.append C.inside)
  e _ C ▸ ⟨⟨a.1.congr le_rfl fun _ => and_right_comm, h.waits.mono (subset_append_left ..) (subset_append_right ..),
    forall_mem_append.2 ⟨o.mono (subset_append_right ..) fun _ => id, h.only.mono (subset_append_left ..) fun _ => id⟩,
    h.gathered.mono (subset_append_left ..)⟩, a.2⟩
theorem BetweenTurns.skip {v a} (h : BetweenTurns E H tabs rank l c T k ρ R w qs)
    (s : Sofar H tabs rank (l ++ v) ρ (fun x => R x ∧ ∀ j < wordsTo k, limit E j x) a T.stages) :
    BetweenTurns E H tabs rank (l ++ v) c { T with lasting := a } k ρ R w qs :=
  ⟨s, h.waits.mono (subset_append_left ..) fun _ => id, h.only.mono (subset_append_left ..) fun _ =>
    id, h.gathered.mono (subset_append_left ..)⟩
theorem BetweenTurns.weight {β name n g S} {f : _ → RV β} (h : BetweenTurns E H tabs rank l r.clamps T k ρ R w qs) (b :
    Booked.has name n g)
    (go : ∀ y : Atom.V, (y : Tensor.V).Good ∧ y.name = name → y.axes = g.flatten →
      BetweenTurns E H tabs rank (l ++ [.weight y]) r.clamps T k ρ R w qs →
      Knows H (l ++ [.weight y]) (Named · n g y) → Since r₀ n₀ (l ++ [.weight y]) r (f y) S) :
        Since r₀ n₀ l r (weight.V name >>= f) S :=
  .does .weight fun y _ _ ⟨e, u, G, a⟩ ⟨_, _, s⟩ => by
    subst e u; obtain _ | ⟨-, ⟨-, rfl⟩, _ | _⟩ := s
    exact go y ⟨G _ _ b, rfl⟩ (a _ _ b) (h.skip (h.sofar.skip (h.sofar.2.other trivial))) fun x m =>
      ⟨G _ _ b, m.2.1 (.weight y) (by simp) _ _ (.inl b)⟩
theorem BetweenTurns.beside {w' ps} (h : BetweenTurns E H tabs rank l c T k ρ R w qs) (g : Waits E.toBatch l c k w' ps) :
    BetweenTurns E H tabs rank l c T k ρ R (beside.V w w') (qs ++ ps) := { h with waits := h.waits.beside g }
theorem BetweenTurns.stage (on : Ticks E) (h : BetweenTurns E H tabs rank l r.clamps T k ρ R (beside.V T.waiting more) qs) (le :
    ρ ≤ ρ')
    (now : active k → rank (cell "safeguard/limits" (wordsTo k)) = ρ') (p :
      (qs.filter (stageOf · = k)).Perm ((Ten.sites M.settings).filter (stageOf · = k))) :
    Since r₀ n₀ l r (Timetable.stage.V T more outputs) fun U l' s => (l ⊆ l' ∧
      U.stages.flatMap (·.outputs) = T.stages.flatMap (·.outputs) ++ outputs) ∧
      BetweenTurns E H tabs rank l' s.clamps U (k + 1) (ρ' + 1) R U.waiting qs := .single fun one => by
  obtain ⟨x, w, o, g⟩ := h
  refine (Since.stage (H := H) (tabs := tabs) (rank := rank) (ρ := ρ' + 1) (R := fun x => R x ∧
    ∀ j < wordsTo (k + 1), limit E j x)
    (Q := fun y l' c => l ⊆ l' ∧ Gathered E l' (wordsTo (k + 1)) (y <|> T.clamps) ∧
      Waits E.toBatch l c (k + 1) (beside.V T.waiting more).tail qs ∧ c ⊆ r.clamps)
    (fun _ _ _ _ a => ⟨fun _ m => mem_append_left _ (a.1 m), a.2.1.mono (subset_append_left ..), a.2.2⟩) ?_).mono ?_
  · by_cases lt : active k
    · rw [show wordsTo (k + 1) = wordsTo k + 1 from Nat.count_succ_eq_succ_count lt, ← now lt]
      refine (Since.counted on lt rfl x (now lt ▸ le) (w 0) o g p).mono fun y _ _ ⟨a, b, c, d⟩ =>
        ⟨a.congr le_rfl fun _ => ?_, b, ?_, d ▸ w.next one, d ▸ filter_subset_self _⟩
      · rw [Nat.forall_lt_succ_right, and_assoc]
      · obtain ⟨t, rfl, -⟩ := id c; exact c
    · have F := (w 0).found one o
      rw [add_zero, filter_eq_nil_iff.2 fun q m c => lt
        (have := mem_filter.1 (p.subset m); decide_eq_true ⟨q, this.1, of_decide_eq_true this.2, c⟩),
        forall₂_nil_right_iff] at F
      rw [show wordsTo (k + 1) = wordsTo k from Nat.count_succ_eq_count lt]
      exact .uncounted F ⟨x.congr (by omega) fun _ => .rfl, fun _ => id, g, w.tail, fun _ => id⟩
  · rintro _ _ _ ⟨y, p, rfl, e, a, b, c, d, f⟩
    exact ⟨⟨b, by simp [e]⟩, a, d.mono b fun _ => id, o.mono b f, c⟩
/-- A stage behind a layer's own. -/
theorem BetweenTurns.behind {y} (h : BetweenTurns E H tabs rank l r.clamps T k ρ R T.waiting qs) (idle :
    ∀ t ∈ y.tables, Idle l t) :
    Since r₀ n₀ l r (Timetable.stage.V { T with waiting := y :: T.waiting } [] []) fun U l' s =>
      (l ⊆ l' ∧ U.stages.flatMap (·.outputs) = T.stages.flatMap (·.outputs)) ∧
        BetweenTurns E H tabs rank l' s.clamps U k ρ R U.waiting qs := .single fun one => by
  have F := (Tagged.idles idle).found one h.only
  refine (Since.stage (T := { T with waiting := y :: T.waiting }) (Q := fun o l' c => l ⊆ l' ∧ o = none ∧
    c = r.clamps) (fun _ _ _ _ a => ⟨fun _ m => mem_append_left _ (a.1 m), a.2⟩)
    (.uncounted ?_ ⟨h.sofar, fun _ => id, rfl, rfl⟩)).mono ?_
  · rw [tablesAt_beside]; simpa [tablesAt] using F
  · rintro _ _ _ ⟨_, p, rfl, e, a, b, rfl, c⟩
    refine ⟨⟨b, by simp [e]⟩, a, fun j => ?_, c ▸ h.only.mono b fun _ => id, h.gathered.mono b⟩
    rw [show tablesAt (tail _) j = tablesAt (beside.V (y :: T.waiting) []) (j + 1) by simp [tablesAt], tablesAt_beside, c]
    simpa [tablesAt] using (h.waits j).mono b fun _ => id
end Readable.Direct
