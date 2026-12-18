-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Weakest preconditions for the honest prover. -/
import Direct.Honest
import Direct.HonestLedger
import Prover.Mind
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
variable [Setting] {A : Aim} {α β : Type} {s : State} {L : Ledger}

theorem Tree.Honest.free : ∀ {t : Tree} {L : Ledger} {B : (Cell → Prop) × (ℕ → Prop)}, t.Honest A L → (∀ c, B.1 c → L.barred c) ∧ (∀ k, B.2 k → L.own.spent k) →
    t.Honest A { L with barred := B.1, own.spent := B.2 } := by
  intro t
  induction t <;> intro L B h le
  case fail => exact h
  case accept => exact fun _ _ u v => h _ _ { u with } fun x => { v x with }
  case any ih | strings ih | pick ih => exact fun x => (ih x (h x) le :)
  case given ih => exact fun x u => (ih x (h x u) le :)
  case toss ih => exact ih h le
  case ghost f _ ih => exact (ih (L := L.think f) h le :)
  case note ih | foretell ih => exact fun n => (ih (h n) le :)
  case check ih | own ih | vouch ih => exact ⟨h.1, (ih h.2 le :)⟩
  all_goals intro some; replace h := h some
  case commit ih => exact ⟨h.1, fun id new f => (ih id f (h.2 id new f) le :)⟩
  case reveal ih => exact ⟨fun _ _ u v => h.1 _ _ { u with } fun x => { v x with }, let ⟨q, a⟩ := h.2; ⟨q, a.1, a.2.1, fun x => (ih x (a.2.2 x) le :)⟩⟩
  case query sealed _ ih =>
    refine ⟨h.1, fun id new => ?_⟩
    have := h.2 id new; split at this <;> rename_i e
    · rw [if_pos e]; exact ⟨this.1, (ih _ _ this.2 le :)⟩
    · rw [if_neg e]; exact this.imp fun w a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun x => by cases sealed <;> exact (ih _ _ (a.2.2.2.2 x) le :)⟩
  case send sealed cover _ ih =>
    refine ⟨h.1, fun id new => ?_⟩
    have := h.2 id new; cases cover
    · exact ⟨this.1, this.2.1, let ⟨c, a⟩ := this.2.2; ⟨c, ⟨a.1.1, fun l m => (a.1.2 l m).imp_left (mt (le.1 _))⟩,
        fun x => (ih id x (B := (fun d => B.1 d ∨ _, B.2)) (a.2 x) ⟨fun c => Or.imp_left (le.1 c), le.2⟩ :)⟩⟩
    · exact ⟨this.1, let ⟨x, a⟩ := this.2; ⟨x, a.1, (ih _ _ a.2 le :)⟩⟩
    · exact ⟨this.1, fun x => (ih _ _ (this.2 x) le :)⟩
    · exact this.imp fun w a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun x => by cases sealed <;> exact (ih _ _ (a.2.2.2.2 x) le :)⟩
    · exact ⟨this.1, let ⟨n, c, e, a⟩ := this.2; ⟨n, c, e, ⟨a.1.1, fun l m => (a.1.2 l m).imp_left (mt (le.2 _))⟩,
        fun u x => (ih id x (B := (fun d => B.1 d ∨ _, fun d => B.2 d ∨ _)) (a.2 u x) ⟨fun c => Or.imp_left (le.1 c), fun c => Or.imp_left (le.2 c)⟩ :)⟩⟩
theorem Tree.Honest.unbar {t : Tree} {L : Ledger} {B : Cell → Prop} (h : t.Honest A L) (le : ∀ c, B c → L.barred c) : t.Honest A { L with barred := B } :=
  h.free (B := (B, _)) ⟨le, fun _ => id⟩
theorem Tree.Honest.unspend {t : Tree} {L : Ledger} {K} (h : t.Honest A (L.spend K)) : t.Honest A L := h.free (B := (_, L.own.spent)) ⟨fun _ => id, fun _ => .inl⟩
/-- The entries of x are unused mask cells. -/
def Ledger.Masks (L : Ledger) (x : SecretV) (cells : List ℕ → Cell) : Prop :=
  L.Free false x.shape cells ∧ ∀ h l, In l (tops x.shape) → L.mind.of x h l = h.tape (cells l)
/-- A gadget has run, and has used up at most these cells. -/
structure Ledger.Spent (L L' : Ledger) (cells : Cell → Prop) : Prop where
  (le : L ≤ L') (calm : L'.Calm) (barred : ∀ c, L'.barred c → L.barred c ∨ cells c)
theorem Ledger.Spent.trans {L' L'' C C'} (a : L.Spent L' C) (b : L'.Spent L'' C') : L.Spent L'' fun c => C c ∨ C' c :=
  ⟨a.le.trans b.le, b.calm, fun c m => (b.barred c m).elim (fun m => (a.barred c m).imp_right .inl) fun m => .inr (.inr m)⟩
/-- Registers that last: all but those of the next message and of operands. -/
def Mind.Keeps (m m' : Mind) : Prop := ∀ name, name ≠ "next" → name ≠ "operand" → m'.get name = m.get name
section
open Layer
variable {M : Type → Type} {S σ : Type} [Monad M] [Layer M S] {s : S}
section
variable [Judge] {L : Judge.Goal}
/-- wp with a goal that changes along the run. -/
def wpg (m : M β) (s : S) (L : Judge.Goal) (Q : β → S → Judge.Goal → Prop) : Prop :=
  ∀ k, (∀ b s' L', Q b s' L' → Judge.holds L' (k b s')) → Judge.holds L (run m k s)
theorem hp_wp {m : M β} {Q} (h : wp m s fun b s' => Q b s' L) : wpg m s L Q := fun k a => h L k fun _ _ => a _ _ _
theorem hp_of {m : M β} {P Q} (h : wp m s P) (g : ∀ b s', P b s' → Q b s' L) : wpg m s L Q := hp_wp (wp_mono h g)
theorem wp_wpg {m : M β} {Q} (h : ∀ L, wpg m s L fun b s' L' => L' = L ∧ Q b s') : wp m s Q := fun L k a => h L k fun _ _ _ q => q.1 ▸ a _ _ q.2
theorem hp_mono {m : M β} {Q Q'} (h : wpg m s L Q) (g : ∀ b s' L', Q b s' L' → Q' b s' L') : wpg m s L Q' := fun k a => h k fun b s' L' q => a b s' L' (g b s' L' q)
theorem hp_pure {b : β} {Q} (h : Q b s L) : wpg (pure b : M β) s L Q := fun _ a => run_pure (M := M) b _ ▸ a _ _ _ h
theorem hp_bind {m : M α} {f : α → M β} {Q} (h : wpg m s L fun a s' L' => wpg (f a) s' L' Q) : wpg (m >>= f) s L Q :=
  fun k a => run_bind m f k ▸ h _ fun _ _ _ q => q k a
/-- A lemma on m, and what follows. -/
theorem hp_then {m : M α} {f : α → M β} {P Q} (h : wpg m s L P) (g : ∀ a s' L', P a s' L' → wpg (f a) s' L' Q) : wpg (m >>= f) s L Q := hp_bind (hp_mono h g)
theorem hp_ite {c} [Decidable c] {m m' : M β} {Q} (h : c → wpg m s L Q) (g : ¬ c → wpg m' s L Q) : wpg (if c then m else m') s L Q := by split <;> simp [*]
theorem hp_elim {o : Option α} {m : M β} {f Q} (h : o = none → wpg m s L Q) (g : ∀ a, o = some a → wpg (f a) s L Q) : wpg (o.elim m f) s L Q := by
  cases o; exacts [h rfl, g _ rfl]
theorem hp_listCases {l : List α} {m : M β} {f Q} (h : l = [] → wpg m s L Q) (g : ∀ a t, l = a :: t → wpg (f a t) s L Q) :
    wpg (List.casesOn l m f : M β) s L Q := by cases l; exacts [h rfl, g _ _ rfl]
theorem hp_getDM {o : Option β} {m : M β} {Q} (h : o = none → wpg m s L Q) (g : ∀ a, o = some a → Q a s L) : wpg (o.getDM m) s L Q := by
  cases o; exacts [h rfl, hp_pure (g _ rfl)]
section
variable {x : σ} {Q : β → σ × S → Judge.Goal → Prop}
theorem hp_state {m : StateT σ M β} : wpg m (x, s) L Q ↔ wpg (m x) s L fun p s' => Q p.1 (p.2, s') :=
  ⟨fun h k a => h (fun b p => k (b, p.1) p.2) fun b p l q => a (b, p.1) p.2 l q, fun h k a => h _ fun _ _ _ q => a _ _ _ q⟩
theorem hp_lift {m : M β} (h : wpg m s L fun b s' => Q b (x, s')) : wpg (StateT.lift m) (x, s) L Q := hp_state.2 (hp_then h fun _ _ _ q => hp_pure q)
theorem hp_get {Q} (h : Q x (x, s) L) : wpg (StateT.get : StateT σ M σ) (x, s) L Q := hp_state.2 (hp_pure h)
theorem hp_set {y Q} (h : Q () (y, s) L) : wpg (StateT.set y : StateT σ M PUnit) (x, s) L Q := hp_state.2 (hp_pure h)
theorem hp_modifyGet {f : σ → β × σ} (h : Q (f x).1 ((f x).2, s) L) : wpg (StateT.modifyGet f : StateT σ M β) (x, s) L Q := hp_state.2 (hp_pure h)
theorem hp_run {m : StateT σ M β} {Q} (h : wpg m (x, s) L fun b p => Q (b, p.1) p.2) : wpg (m.run x) s L Q := hp_state.1 h
end
variable [LawfulMonad M] {l : List α}
theorem hp_map {m : M α} {f : α → β} {Q} (h : wpg m s L fun a => Q (f a)) : wpg (f <$> m) s L Q := by
  rw [← bind_pure_comp]; exact hp_then h fun _ _ _ => hp_pure
theorem hp_run' {m : StateT σ M β} {x Q} (h : wpg m (x, s) L fun b p => Q b p.2) : wpg (m.run' x) s L Q := hp_map (hp_state.1 h)
theorem hp_optionMapM {o : Option α} {f : α → M β} {Q} (h : o = none → Q none s L) (g : ∀ a, o = some a → wpg (f a) s L fun b => Q (some b)) :
    wpg (o.mapM f) s L Q := by cases o; exacts [hp_pure (h rfl), hp_map (g _ rfl)]
theorem hp_forIn {b : β} {f : α → β → M (ForInStep β)} {Q} (I : List α → β → S → Judge.Goal → Prop) (start : I [] b s L)
    (step : ∀ done a rest b s L, l = done ++ a :: rest → I done b s L → wpg (f a b) s L fun
      | .yield b => I (done ++ [a]) b | .done b => Q b) (fin : ∀ b s L, I l b s L → Q b s L) : wpg (forIn l b f) s L Q := by
  suffices ∀ rest done b s L, l = done ++ rest → I done b s L → wpg (forIn rest b f) s L Q from this l [] b s L rfl start
  intro rest; induction rest with
  | nil => exact fun done b s L e h => hp_pure (fin b s L (by simpa [e] using h))
  | cons a rest ih =>
    intro done b s L e h; rw [List.forIn_cons]
    exact hp_then (step _ _ _ _ _ _ e h) fun r s' L' q => by cases r; exacts [hp_pure q, ih _ _ _ _ (by simp [e]) q]
theorem hp_foldlM {b : β} {f : β → α → M β} (I : List α → β → S → Judge.Goal → Prop) (start : I [] b s L)
    (step : ∀ done a rest b s L, l = done ++ a :: rest → I done b s L → wpg (f b a) s L (I (done ++ [a]))) : wpg (l.foldlM f b) s L (I l) := by
  suffices ∀ rest done b s L, l = done ++ rest → I done b s L → wpg (rest.foldlM f b) s L (I l) from this l [] b s L rfl start
  intro rest; induction rest with
  | nil => exact fun done b s L e h => hp_pure (by simpa [e] using h)
  | cons a rest ih => exact fun done b s L e h => hp_then (step _ _ _ _ _ _ e h) fun r s' L' => ih _ _ _ _ (by simp [e])
/-- Any loop that gathers a list. -/
theorem hp_gather {γ} {f : α → M γ} {loop : List α → M (List β)} (g : γ → List β) (nil : loop [] = pure [])
    (cons : ∀ a l, loop (a :: l) = f a >>= fun c => (g c ++ ·) <$> loop l) (I : List α → List β → S → Judge.Goal → Prop) (start : I [] [] s L)
    (step : ∀ done a rest bs s L, l = done ++ a :: rest → I done bs s L → wpg (f a) s L fun c => I (done ++ [a]) (bs ++ g c)) : wpg (loop l) s L (I l) := by
  suffices ∀ rest done bs s L, l = done ++ rest → I done bs s L → wpg (loop rest) s L fun cs => I l (bs ++ cs) from this l [] [] s L rfl start
  intro rest; induction rest with
  | nil => exact fun done b s L e h => nil ▸ hp_pure (by simpa [e] using h)
  | cons a rest ih =>
    intro done b s L e h; rw [cons]
    exact hp_then (step _ _ _ _ _ _ e h) fun r s' L' q => hp_map (by simpa using ih (done ++ [a]) _ _ _ (by simp [e]) q)
theorem hp_mapM {f : α → M β} (I : List α → List β → S → Judge.Goal → Prop) (start : I [] [] s L)
    (step : ∀ done a rest bs s L, l = done ++ a :: rest → I done bs s L → wpg (f a) s L fun b => I (done ++ [a]) (bs ++ [b])) :
    wpg (l.mapM f) s L (I l) := hp_gather (loop := (·.mapM f)) ([·]) (by simp) (by simp) I start step
theorem hp_flatMapM {f : α → M (List β)} (I : List α → List β → S → Judge.Goal → Prop) (start : I [] [] s L)
    (step : ∀ done a rest bs s L, l = done ++ a :: rest → I done bs s L → wpg (f a) s L fun b => I (done ++ [a]) (bs ++ b)) :
    wpg (l.flatMapM f) s L (I l) := hp_gather (loop := (·.flatMapM f)) id (by simp) (by simp) I start step
theorem hp_filterMapM {f : α → M (Option β)} (I : List α → List β → S → Judge.Goal → Prop) (start : I [] [] s L)
    (step : ∀ done a rest bs s L, l = done ++ a :: rest → I done bs s L → wpg (f a) s L fun b => I (done ++ [a]) (bs ++ b.toList)) :
    wpg (l.filterMapM f) s L (I l) := hp_gather (loop := (·.filterMapM f)) Option.toList (by simp)
      (fun _ _ => by rw [List.filterMapM_cons]; exact bind_congr fun c => by cases c <;> simp) I start step
theorem hp_forM {f : α → M PUnit} (I : List α → S → Judge.Goal → Prop) (start : I [] s L)
    (step : ∀ done a rest s L, l = done ++ a :: rest → I done s L → wpg (f a) s L fun _ => I (done ++ [a])) : wpg (l.forM f) s L fun _ => I l := by
  suffices ∀ rest done s L, l = done ++ rest → I done s L → wpg (rest.forM f) s L fun _ => I l from this l [] s L rfl start
  intro rest; induction rest with
  | nil => exact fun done s L e h => hp_pure (by simpa [e] using h)
  | cons a rest ih => exact fun done s L e h => hp_then (step _ _ _ _ _ e h) fun r s' L' => ih _ _ _ (by simp [e])
/-- A loop without a variable and without break. -/
theorem hp_for {f : α → PUnit → M (ForInStep PUnit)} (I : List α → S → Judge.Goal → Prop) (start : I [] s L)
    (step : ∀ done a rest s L, l = done ++ a :: rest → I done s L → wpg (f a ⟨⟩) s L fun r s' L' => r = .yield ⟨⟩ ∧ I (done ++ [a]) s' L') :
    wpg (forIn l ⟨⟩ f) s L fun _ => I l := hp_forIn (fun l _ => I l) start
  (fun _ _ _ _ _ _ e h => hp_mono (step _ _ _ _ _ e h) fun _ _ _ q => q.1 ▸ q.2) fun _ _ _ => id
/-- One relation for each entry, under an invariant. -/
theorem hp_mapM_each {f : α → M β} (I : S → Judge.Goal → Prop) (R : α → β → Prop) (start : I s L)
    (step : ∀ a ∈ l, ∀ s L, I s L → wpg (f a) s L fun b s' L' => R a b ∧ I s' L') : wpg (l.mapM f) s L fun bs s' L' => List.Forall₂ R l bs ∧ I s' L' :=
  hp_mapM (fun l bs s L => List.Forall₂ R l bs ∧ I s L) ⟨.nil, start⟩ fun _ a _ _ _ _ e h =>
    hp_mono (step a (by simp [e]) _ _ h.2) fun _ _ _ q => ⟨List.rel_append h.1 (.cons q.1 .nil), q.2⟩
end
@[reducible] def Aim.judge (A : Aim) : Judge := ⟨Ledger, fun L t => t.Honest A L, trivial, id, id, id, id⟩
/-- With the honest prover, the checks of m pass, its messages are covered, and it ends in Q. -/
abbrev hp (A : Aim) (m : M β) (s : S) (L : Ledger) (Q : β → S → Ledger → Prop) : Prop := @wpg _ _ _ _ _ A.judge m s L Q
/-- Cells may be given up at any time. -/
theorem hp_bar {m : M β} {Q} (C) (h : hp A m s (L.bar C) Q) : hp A m s L Q := fun k a => (Tree.Honest.unbar (h k a) (B := L.barred) fun _ => Or.inl :)
theorem hp_spend {m : M β} {Q} (K) (h : hp A m s (L.spend K) Q) : hp A m s L Q := fun k a => Tree.Honest.unspend (h k a)
/-- Some state gives the path. -/
theorem hp_some {m : M β} {Q} (h : ∀ h, L.path h → hp A m s L Q) : hp A m s L Q := fun k a =>
  (em _).elim (fun ⟨x, p⟩ => h x p k a) (Tree.Honest.of_empty A _)
end
theorem hp_ghost {f Q} (h : Q () s (L.think f)) : hp A (V.ghost f) s L Q := fun _ a => a _ _ _ h
theorem hp_check {a : ArrV} {Q} (pass : ∀ h, L.good h → ∀ l, In l (tops a.shape) → a l = 0) (h : Q () s L) : hp A (V.check a) s L Q :=
  fun _ k => ⟨pass, k _ _ _ h⟩
variable {shape : List ℕ} {narrow : Bool} {Q : LeafV → State → Ledger → Prop}
@[simp] theorem narrowed_false (x) : narrowed false x = x := rfl
theorem narrowed_eq {x l} (h : narrow → (x l).val < 2 ^ 64) : narrowed narrow x l = x l := by
  unfold narrowed; split; exacts [by rw [Nat.mod_eq_of_lt (h ‹_›), ZMod.natCast_zmod_val], rfl]
theorem message_eq {h} (short : Narrow narrow (clip (tops shape) (L.mind.next h))) : L.message shape narrow h = clip (tops shape) (L.mind.next h) :=
  clip_congr fun l m => narrowed_eq fun n => clip_in (L.mind.next h) m ▸ short n l
theorem honest_ite {c} [Decidable c] {t : Tree} (h : ¬c → t.Honest A L) : Tree.Honest A (if c then .fail else t) L := by split; exacts [trivial, h ‹_›]
theorem honest_if {c} [Decidable c] {t : Tree} (h : c → t.Honest A L) : Tree.Honest A (if c then t else .fail) L := by split; exacts [h ‹_›, trivial]
theorem hp_message (going : ¬L.ended) (two : narrow → shape.tail = [2]) {cells} (free : L.Free narrow shape cells) (h : ∀ id (y : LeafV), y.shape = shape →
    Q y (s.at none s.opened) ((L.mask id shape cells).said (L.message shape narrow) y)) : hp A (V.send shape narrow .masked) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨going, fun id _ => ⟨nofun, two, cells, free, fun _ => a _ _ _ (h id _ rfl)⟩⟩
theorem hp_masked (going : ¬L.ended) (two : narrow → shape.tail = [2]) (short : ∀ h, Narrow narrow (clip (tops shape) (L.mind.next h))) {cells}
    (free : L.Free narrow shape cells) (h : ∀ id (y : LeafV), y.shape = shape →
      Q y (s.at none s.opened) ((L.mask id shape cells).said (fun h => clip (tops shape) (L.mind.next h)) y)) :
    hp A (V.send shape narrow .masked) s L Q := hp_message going two free (by rwa [show L.message shape narrow = _ from funext fun h => message_eq (short h)])
theorem hp_late (going : ¬L.ended) {z n keys} (free : L.Unspent n keys) (h : ∀ id (y : LeafV), y.shape = [n] → L.late id = none →
    Q y (s.at none s.opened) ((L.maskLate id (oddPart (z [0])) n keys).said (L.mind.residues (oddPart (z [0])) n keys) y)) :
    hp A (V.send [n] false (.late z)) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨going, fun id _ => ⟨nofun, n, keys, rfl, free, fun new _ => a _ _ _ (h id _ rfl new)⟩⟩
/-- A message in G. -/
theorem honest_third (going : ¬L.ended) {z n keys next} (free : L.Unspent n keys) (h : ∀ id, L.late id = none → ∀ x,
    (next id x).Honest A ((L.maskLate id (2 ^ 127) n keys).said (L.mind.pairs n) x)) : (Tree.send [n, 2] true false (.late z) next).Honest A L :=
  fun _ => ⟨going, fun id _ => ⟨nofun, n, keys, rfl, free, by rw [lateMod, Mind.lately, cond_true, cond_true]; exact h id⟩⟩
theorem hp_bare (going : ¬L.ended) {x} (known : ∀ h, L.path h → L.mind.next h = x)
    (h : ∀ y : LeafV, y.shape = shape → y.entry = clip (tops shape) x → Q y (s.at none s.opened) L) : hp A (V.send shape false .bare) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨going, fun _ _ => ⟨nofun, _, fun h p => congrArg (clip _) (known h p), a _ _ _ (h _ rfl rfl)⟩⟩
theorem hp_answers (going : ¬L.ended) {o z w} (hw : w ∈ L.words o) (fit : shape = w.shape ∧ narrow = w.narrow) (whole : ∀ r, w.covers r)
    (h : ∀ y : LeafV, y.shape = shape → Q y (s.at none s.opened) (L.said (w.answers · z) y)) : hp A (V.send shape narrow (.answers o z)) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨going, fun _ _ => ⟨w, hw, fit.1, fit.2, .inr whole, fun _ => a _ _ _ (h _ rfl)⟩⟩
theorem hp_sealAnswers {Q} (going : ¬L.ended) {o z w} (hw : w ∈ L.words o) (fit : shape = w.shape ∧ false = w.narrow) (h : ∀ y : SealedV, y.shape = shape → L.new y.id →
    Q y (s.at none s.opened) (L.seal y.id (w.answers · z) fun l => w.covers (l.getD 1 0) ∨ ¬In l (tops shape))) : hp A (V.sendSealed shape (.answers o z)) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨going, fun _ new => ⟨w, hw, fit.1, fit.2, .inl rfl, fun _ => a _ _ _ (h _ rfl new)⟩⟩
theorem hp_solved {Q} (going : ¬L.ended) (h : ∀ y : SealedV, y.shape = shape → L.new y.id →
    Q y (s.at none s.opened) (L.seal y.id (fun h => clip (tops shape) (L.mind.next h)) (¬In · (tops shape)))) : hp A (V.sendSealed shape .solved) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨going, fun _ new => ⟨rfl, fun _ => a _ _ _ (h _ rfl new)⟩⟩
theorem hp_commit {Q n rows veil} (going : ¬L.ended) (h : ∀ y : WordV, y.toCodeword = { id := y.id, n, rows } → 0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows → L.new y.id →
    Q y (s.at none s.opened) (L.keep (L.oracle veil y.id n rows narrow))) : hp A (V.commit n rows veil narrow) s L Q := fun _ a =>
  honest_if fun pos _ => ⟨going, fun _ new _ => a _ _ _ (h _ rfl pos new)⟩
theorem hp_queryAs {Q} {sealed : Bool} {o : WordV} {M : LeafV} {w} (going : ¬L.ended) (own : o.id ≠ indexWord) (hw : w ∈ L.words o.id) (fit : o.n = w.n ∧ o.rows = w.rows)
    (whole : sealed ∨ ∀ r, w.covers r) (h : ∀ t (y : SealedV), M.shape = [t, o.n] → y.shape = [t, o.rows] → L.new y.id → Q y (s.at s.unread true)
      (L.shows sealed y.id [t, o.rows] w (fun h => V.columns (w.word h Setting.ground) M t o.n o.rows) y.entry)) : hp A (V.queryAs sealed o M) s L Q := fun _ a =>
  honest_if fun e _ => ⟨going, fun _ new => (if_neg own).mpr ⟨w, hw, fit.1, fit.2, whole, fun _ => a _ _ _ (h _ _ e.1 rfl new)⟩⟩
theorem hp_query {o : WordV} {M : LeafV} {w} (going : ¬L.ended) (own : o.id ≠ indexWord) (hw : w ∈ L.words o.id) (fit : o.n = w.n ∧ o.rows = w.rows)
    (whole : ∀ r, w.covers r) (h : ∀ t (y : LeafV), M.shape = [t, o.n] → y.shape = [t, o.rows] → Q y (s.at s.unread true)
      (L.said (fun h => V.columns (w.word h Setting.ground) M t o.n o.rows) y)) : hp A (V.query o M) s L Q := fun _ a =>
  hp_queryAs (sealed := false) (Q := fun y => Q { toArrV := y.toArrV }) going own hw fit (.inr whole) (fun t _ u v _ => h t _ u v) _ fun _ => a _
/-- The index is public. -/
theorem hp_queryIndex {o : WordV} {M : LeafV} (going : ¬L.ended) (index : o.id = indexWord) (h : ∀ t (y : LeafV), M.shape = [t, o.n] → y.shape = [t, o.rows] →
    y.entry = V.columns o.word M t o.n o.rows → Q y (s.at s.unread true) L) : hp A (V.query o M) s L Q := fun _ a =>
  honest_if fun e _ => ⟨going, fun _ _ => (if_pos index).mpr ⟨nofun, a _ _ _ (h _ _ e.1 rfl rfl)⟩⟩
/-- A sealed array is revealed and checked at once. The check leaves one value. -/
theorem hp_reveal {x : SealedV} {q} {test : LeafV → ArrV} {Q} (closed : L.Closed) (hq : q ∈ L.sealed x.id)
    (one : ∀ y z : LeafV, y.shape = x.shape → z.shape = x.shape → (∀ l, q.2 l → y l = z l) → (∀ l, In l (tops (test y).shape) → test y l = 0) →
      (∀ l, In l (tops (test z).shape) → test z l = 0) → y.entry = z.entry)
    (pass : ∀ h (y : LeafV), L.good h → y.shape = x.shape → y.entry = q.1 h → ∀ l, In l (tops (test y).shape) → test y l = 0)
    (h : ∀ y, Q () s { L.said q.1 y with ended := True }) : hp A (V.reveal x >>= fun y => V.check (test y)) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨closed, q, hq, fun _ _ e u v => one _ _ rfl rfl e u.1 v.1, fun y => ⟨fun g u => pass g _ ⟨u.1.1, u.2⟩ rfl u.1.2.symm, a _ _ _ (h y)⟩⟩
theorem Ledger.Closed.reveal (a : L.Closed) (m y) : Ledger.Closed { L.said m y with ended := True } :=
  fun h h' u v => a h h' { u with left := u.left.1, right := u.right.1 } fun x => { v x with left := u.left.1, right := u.right.1 }
theorem hp_checkOwn {a Q} (pass : ∀ h, L.good h → ∀ mine, A.serves h mine →
    let b : ArrV := a fun o => { shape := o.shape, entry := mine (o.number % (Setting.parameters.owns + 1)) }; ∀ l, In l (tops b.shape) → b l = 0)
    (h : Q () s L) : hp A (V.checkOwn a) s L Q := fun _ k => ⟨pass, k _ _ _ h⟩
theorem hp_vouch {x Q} (right : ∀ h, L.path h → x.Right) (h : Q () s L) : hp A (V.vouch x) s L Q := fun _ k => ⟨right, k _ _ _ h⟩
theorem hp_note {l Q} (h : A.noted l → Q () s L) : hp A (V.note l) s L Q := fun _ k n => k _ _ _ (h n)
theorem hp_foretell {key l Q} (h : Setting.future key = l → Q () s L) : hp A (V.foretell key l) s L Q := fun _ k n => k _ _ _ (h n)
theorem hp_hide {id Q} (h : ∀ x, Q (some x) s L) : hp A (V.hide id shape) s L Q := fun _ k x => k _ _ _ (h x)
theorem hp_given {fact} (h : ∀ y : LeafV, y.shape = shape → fact y.entry → Q y s L) : hp A (V.fixedArray shape fact) s L Q := fun _ k _ u => k _ _ _ (h _ rfl u)
/-- Structural steps. -/
macro "hp_step" : tactic => `(tactic| repeat (with_reducible_and_instances first
  | refine hp_bind ?_ | refine hp_map ?_ | refine hp_pure ?_ | refine hp_lift ?_ | refine hp_get ?_ | refine hp_set ?_
  | refine hp_modifyGet ?_ | refine hp_run ?_ | refine hp_run' ?_ | refine hp_ghost ?_ | dsimp only [LiftSem.lift, id]
  | exact hp_wp wp_fail | refine hp_wp (wp_define fun _ _ _ => ?_) | refine hp_wp (wp_made fun _ _ _ _ _ => ?_) | refine hp_wp (wp_divideBy ?_)
  | refine hp_wp (wp_require fun _ => ?_) | refine hp_wp (wp_choice fun _ => ?_) | refine hp_wp (wp_toss ?_) | refine hp_wp (wp_newWork ?_)
  | refine hp_wp (wp_work fun _ _ => ?_)))
/-- h is an honest lemma on the next action, or with hp_sure one under any judge. -/
macro "hp_use " h:term : tactic => `(tactic| (hp_step; refine hp_mono $h ?_))
macro "hp_sure " h:term : tactic => `(tactic| (hp_step; refine hp_of $h ?_))
end Readable.Direct
