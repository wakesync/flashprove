-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysShadow.lean: the shadow of a prover, which keeps to the verifier's schedule also where the prover is dropped. -/
import KL.Keys
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Iop
variable {α : Type}

theorem values_coins (τ : Tosses) (moves : List (Compiler.Move ℕ)) (count : ℕ) : Coins count (Strategy.play.values τ moves count) :=
  ⟨by simp [Strategy.play.values], List.forall_mem_map.2 fun _ _ => by simp [digestBytes, littleEndian]⟩
theorem always_played {property : α → Prop} (τ : Tosses) (given : Oracles ℕ) (s : Strategy ℕ α) : ∀ moves sent, s.Always property → property (s.play τ given moves sent).result := by
  induction s with
  | done => exact fun _ _ h => h
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ h => ih _ _ h
  | coins _ _ ih | draw _ _ ih => exact fun _ _ h => ih _ _ _ (h _ (values_coins ..))
  | work _ _ ih => exact fun _ _ h => ih _ _ _ (h true)
theorem filterMap_of_map {γ δ : Type} {f : γ → Option δ} {l : List γ} {l' : List δ} (e : l.map f = l'.map some) : l.filterMap f = l' := by
  simpa [List.filterMap_map] using congrArg (List.filterMap id) e

/-! ## Strategies that make the same moves until a relation holds -/
inductive Like (R : Strategy ℕ α → Strategy ℕ α → Prop) : Strategy ℕ α → Strategy ℕ α → Prop
  | stop {s t} : R s t → Like R s t
  | done {r} : Like R (.done r) (.done r)
  | message {b s t} : Like R s t → Like R (.message b s) (.message b t)
  | oracle {name shape leaves s t} : Like R s t → Like R (.oracle name shape leaves s) (.oracle name shape leaves t)
  | coins {n s t} : (∀ c, Coins n c → Like R (s c) (t c)) → Like R (.coins n s) (.coins n t)
  | draw {cells s t} : (∀ c, Coins cells.length c → Like R (s c) (t c)) → Like R (.draw cells s) (.draw cells t)
  | answer {names places marked s t} : Like R s t → Like R (.answer names places marked s) (.answer names places marked t)
  | work {bits s t} : (∀ found, Like R (s found) (t found)) → Like R (.work bits s) (.work bits t)
abbrev Lost (s : Strategy ℕ (α × Bool)) : Prop := s.Always (¬ ·.2)
/-- The same moves and result, or both are dropped, if they may be. -/
abbrev Twin (mayDrop : Prop) (s t : Strategy ℕ (α × Bool)) : Prop := Like (fun s t => mayDrop ∧ Lost s ∧ Lost t) s t
namespace Like
variable {R R' : Strategy ℕ α → Strategy ℕ α → Prop} {s t : Strategy ℕ α} (h : Like R s t)
include h
theorem salted (k : ∀ s t salts, R s t → R' (s.salted salts) (t.salted salts)) : ∀ salts, Like R' (s.salted salts) (t.salted salts) := by
  induction h with
  | stop r => exact fun _ => .stop (k _ _ _ r)
  | done => exact fun _ => .done
  | message _ ih => exact fun _ => .message (ih _)
  | oracle _ ih => exact fun _ => .oracle (ih _)
  | coins _ ih => exact fun _ => .coins fun c g => ih c g _
  | draw _ ih => exact fun _ => .draw fun c g => ih c g _
  | answer _ ih => exact fun _ => .answer (ih _)
  | work _ ih => exact fun _ => .work fun c => ih c _
theorem play (τ given) {T : Play ℕ α → Play ℕ α → Prop} (k : ∀ s t moves sent, R s t → T (s.play τ given moves sent) (t.play τ given moves sent)) :
    ∀ moves sent, T (s.play τ given moves sent) (t.play τ given moves sent) ∨ s.play τ given moves sent = t.play τ given moves sent := by
  induction h with
  | stop r => exact fun _ _ => .inl (k _ _ _ _ r)
  | done => exact fun _ _ => .inr rfl
  | message _ ih | oracle _ ih | answer _ ih => exact fun _ _ => ih _ _
  | coins _ ih | draw _ ih => exact fun _ _ => ih _ (values_coins ..) _ _
  | work _ ih => exact fun _ _ => ih _ _ _
theorem run (hash : Hash) {T : Bytes × α → Bytes × α → Prop} (k : ∀ s t u trees file, R s t → T ((s.run u trees file).evaluate hash) ((t.run u trees file).evaluate hash)) :
    ∀ u trees file, T ((s.run u trees file).evaluate hash) ((t.run u trees file).evaluate hash) ∨ (s.run u trees file).evaluate hash = (t.run u trees file).evaluate hash := by
  induction h with
  | stop r => exact fun _ _ _ => .inl (k _ _ _ _ _ r)
  | done => exact fun _ _ _ => .inr rfl
  | message _ ih => exact fun _ _ _ => ih _ _ _
  | oracle _ ih | answer _ ih => intro _ _ _; simp only [Strategy.run, evaluate_bind]; exact ih _ _ _
  | work _ ih => intro _ _ _; simp only [Strategy.run, evaluate_bind]; exact ih _ _ _ _
  | draw _ ih => intro _ _ _; simp only [Strategy.run, evaluate_bind, evaluate_mapM]; exact ih _ (coins_values hash _ id _) _ _ _
  | coins _ ih => intro _ _ _; simp only [Strategy.run, evaluate_bind, evaluate_mapM]; exact ih _ (Compiler.coins_range hash _ _ _) _ _ _
end Like
theorem coins_attach {L : Type} (names : List L) (v : {name // name ∈ names} → Digest) : Coins names.length (names.attach.map fun name => digestBytes (v name)) :=
  ⟨by simp, List.forall_mem_map.2 fun _ _ => by simp [digestBytes, littleEndian]⟩
theorem mean_same {L : Type} {names : List L} {f g : List Bytes → ℝ≥0∞} (h : ∀ c, Coins names.length c → f c = g c) : mean names f = mean names g :=
  tsum_congr fun v => congrArg _ (h _ (coins_attach names v))
theorem Lost.dropped : ∀ {s : Strategy ℕ (α × Bool)}, Lost s → s.dropped = 1
  | .done _, h => if_neg h
  | .message _ s, h | .oracle _ _ _ s, h | .answer _ _ _ s, h => Lost.dropped (s := s) h
  | .coins _ s, h => (mean_same fun c g => Lost.dropped (s := s c) (h c (by simpa using g))).trans (by rw [mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  | .draw _ s, h => (mean_same fun c g => Lost.dropped (s := s c) (h c g)).trans (by rw [mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  | .work _ s, h => Lost.dropped (s := s true) (h true)
section
variable {mayDrop : Prop} {s t : Strategy ℕ (α × Bool)}
theorem Twin.salted (h : Twin mayDrop s t) (salts) : Twin mayDrop (s.salted salts) (t.salted salts) :=
  Like.salted h (fun _ _ _ k => ⟨k.1, (Strategy.always_salted ..).2 k.2.1, (Strategy.always_salted ..).2 k.2.2⟩) salts
theorem Twin.play (h : Twin mayDrop s t) (τ given moves sent) :
    (mayDrop ∧ ¬ (s.play τ given moves sent).result.2 ∧ ¬ (t.play τ given moves sent).result.2) ∨ s.play τ given moves sent = t.play τ given moves sent :=
  Like.play h τ given (T := fun a b => mayDrop ∧ ¬ a.result.2 ∧ ¬ b.result.2) (fun s t _ _ k => ⟨k.1, always_played τ given s _ _ k.2.1, always_played τ given t _ _ k.2.2⟩) moves sent
theorem Twin.dropped (h : Twin mayDrop s t) : t.dropped = s.dropped := by
  induction h with
  | stop r => exact r.2.2.dropped.trans r.2.1.dropped.symm
  | done => rfl
  | message _ ih | oracle _ ih | answer _ ih => exact ih
  | coins _ ih => exact mean_same fun c g => ih c (by simpa using g)
  | draw _ ih => exact mean_same ih
  | work _ ih => exact ih true
theorem Twin.run (h : Twin mayDrop s t) (hash : Hash) (u trees file) :
    (mayDrop ∧ ¬ ((s.run u trees file).evaluate hash).2.2 ∧ ¬ ((t.run u trees file).evaluate hash).2.2) ∨ (s.run u trees file).evaluate hash = (t.run u trees file).evaluate hash :=
  Like.run h hash (T := fun a b => mayDrop ∧ ¬ a.2.2 ∧ ¬ b.2.2) (fun _ _ _ _ _ k => ⟨k.1, Strategy.Always.run hash k.2.1 _ _ _, Strategy.Always.run hash k.2.2 _ _ _⟩) u trees file
/-- **With a retry both write the same.** -/
theorem write_twin {A B : Attempts ℕ α} (h : ∀ second, (A second).1 = (B second).1 ∧ Twin (¬ second) (A second).2 (B second).2) (hash : Hash) (label statement trees) :
    (A.write true label statement trees).evaluate hash = (B.write true label statement trees).evaluate hash := by
  have two := fun u => ((h true).2.run hash u trees []).resolve_left fun k => k.1 rfl
  simp only [Attempts.write, evaluate_bind, evaluate_pure, true_and, ← (h false).1, ← (h true).1]
  generalize (chain _ label (statement (A false).1)).evaluate hash = u
  obtain ⟨-, a, b⟩ | e := (h false).2.run hash u trees []
  · rw [if_pos a, if_pos b]; simp only [evaluate_bind, evaluate_pure, two]
  · rw [e]; split <;> simp only [evaluate_bind, evaluate_pure, two]
end

/-! ## The shadow -/
def last : Prover ℕ α → α
  | .done r _ => r
  | .message _ next | .oracle _ _ _ next | .answer _ _ next => last next
  | .toss _ next => last (next [])
def lost (P : Prover ℕ α) : Prover ℕ α := .done (last P) false
@[irreducible] def pick {β : Type} (good : β → Prop) (other : β) : β := if h : ∃ q, good q then h.choose else other
theorem pick_all {β : Type} {good : β → Prop} {other : β} (Q : β → Prop) (a : ∀ q, good q → Q q) (b : Q other) : Q (pick good other) := by
  unfold pick; split; exacts [a _ (Exists.choose_spec ‹_›), b]
theorem pick_eq {β : Type} {good : β → Prop} {other q : β} (h : good q) (one : ∀ r, good r → r = q) : pick good other = q := by
  unfold pick; rw [dif_pos ⟨q, h⟩]; exact one _ (Exists.choose_spec _)
def utters (P : Prover ℕ α) (n : ℕ) := pick (fun q : Bytes × Prover ℕ α => P = .message q.1 q.2 ∧ q.1.length = n) (List.replicate n 0, lost P)
def commits (P : Prover ℕ α) (name : ℕ) (size : Size) :=
  pick (fun q : (ℕ → Bytes) × Prover ℕ α => P = .oracle name size q.1 q.2 ∧ ∀ i, (q.1 i).length = size.symbolLength) (fun _ => List.replicate size.symbolLength 0, lost P)
def hears (P : Prover ℕ α) (count : ℕ) := pick (fun q => P = .toss count q) fun _ => lost P
def shows (P : Prover ℕ α) (names places : List ℕ) := pick (fun q => P = .answer names places q) (lost P)
/-- It sends what the prover sends while the moves match, else zeros, and is then dropped. Its result is the verifier's. -/
def shadow : Verifier ℕ α → Prover ℕ α → Iop.Words ℕ → Prover ℕ α
  | .accept r, P, _ => .done r (P = .done r true)
  | .reject, P, _ => lost P
  | .message n rest, P, w => .message (utters P n).1 (shadow (rest (utters P n).1) (utters P n).2 w)
  | .oracle name size rest, P, w => .oracle name size (commits P name size).1 (shadow rest (commits P name size).2 ((name, size, (commits P name size).1) :: w))
  | .toss count rest, P, w => .toss count fun c => shadow (rest c) (hears P count c) w
  | .query names places rest, P, w => .answer names places (shadow (rest ((names.filterMap (w.lookup ·)).map (places.map ·.2))) (shows P names places) w)
theorem utters_length (P : Prover ℕ α) (n) : (utters P n).1.length = n := pick_all (fun q : Bytes × Prover ℕ α => q.1.length = n) (fun _ h => h.2) (by simp)
theorem commits_length (P : Prover ℕ α) (name size i) : ((commits P name size).1 i).length = size.symbolLength :=
  pick_all (fun q : (ℕ → Bytes) × Prover ℕ α => (q.1 i).length = size.symbolLength) (fun _ h => h.2 i) (by simp)
theorem lost_drops (P : Prover ℕ α) : (lost P).Drops := Bool.false_ne_true
theorem utters_or (P : Prover ℕ α) (n) : P = .message (utters P n).1 (utters P n).2 ∨ (utters P n).2.Drops :=
  pick_all (fun q : Bytes × Prover ℕ α => P = .message q.1 q.2 ∨ q.2.Drops) (fun _ h => .inl h.1) (.inr (lost_drops P))
theorem commits_or (P : Prover ℕ α) (name size) : P = .oracle name size (commits P name size).1 (commits P name size).2 ∨ (commits P name size).2.Drops :=
  pick_all (fun q : (ℕ → Bytes) × Prover ℕ α => P = .oracle name size q.1 q.2 ∨ q.2.Drops) (fun _ h => .inl h.1) (.inr (lost_drops P))
theorem hears_or (P : Prover ℕ α) (n) : P = .toss n (hears P n) ∨ ∀ c, (hears P n c).Drops :=
  pick_all (fun q : List Bytes → Prover ℕ α => P = .toss n q ∨ ∀ c, (q c).Drops) (fun _ h => .inl h) (.inr fun _ => lost_drops P)
theorem shows_or (P : Prover ℕ α) (names places) : P = .answer names places (shows P names places) ∨ (shows P names places).Drops :=
  pick_all (fun q : Prover ℕ α => P = .answer names places q ∨ q.Drops) (fun _ h => .inl h) (.inr (lost_drops P))
theorem shadow_drops : ∀ (U : Verifier ℕ α) {P : Prover ℕ α} (w), P.Drops → (shadow U P w).Drops
  | .accept _, _, _, h => fun e => by rw [of_decide_eq_true e] at h; exact h rfl
  | .reject, P, _, _ => lost_drops P
  | .message n rest, P, _, h => shadow_drops (rest _) _ ((utters_or P n).elim (fun e => by rw [e] at h; exact h) id)
  | .oracle name size rest, P, _, h => shadow_drops rest _ ((commits_or P name size).elim (fun e => by rw [e] at h; exact h) id)
  | .toss n rest, P, _, h => fun c g => shadow_drops (rest _) _ ((hears_or P n).elim (fun e => by rw [e] at h; exact h c g) (· c))
  | .query names places rest, P, _, h => shadow_drops (rest _) _ ((shows_or P names places).elim (fun e => by rw [e] at h; exact h) id)
theorem like_toss {R} {L : Layout} {n} {P Q : List Bytes → Prover ℕ α} {i j k found} (h : ∀ c found, Coins n c → Like R ((P c).dress L i (j + 1) k found) ((Q c).dress L i (j + 1) k found)) :
    Like R ((Prover.toss n P).dress L i j k found) ((Prover.toss n Q).dress L i j k found) := by
  unfold Prover.dress; dsimp only
  cases L.cells j <;> split
  exacts [.coins fun c => h c _, .work fun _ => .coins fun c => h c _, .draw fun c g => h c _ (Iop.Proof.coins_range.1 g), .work fun _ => .draw fun c g => h c _ (Iop.Proof.coins_range.1 g)]
/-- All symbols have their length. -/
def Long : Prover ℕ α → Prop
  | .done .. => True
  | .message _ next | .answer _ _ next => Long next
  | .oracle _ size symbols next => (∀ i, (symbols i).length = size.symbolLength) ∧ Long next
  | .toss _ next => ∀ c, Long (next c)
/-- **Where the verifier accepts with the prover's result, shadow and prover are twins.** -/
theorem shadow_twin (L : Layout) {mayDrop : Prop} : ∀ (P : Prover ℕ α) {U : Verifier ℕ α} {w} (i j k found), Long P → U.Accepts mayDrop (· = ·) P w →
    Twin mayDrop (P.dress L i j k found) ((shadow U P w).dress L i j k found) := by
  have stop {U P w i j k found} (h : mayDrop ∧ Prover.Drops (α := α) P) : Twin mayDrop (P.dress L i j k found) ((shadow U P w).dress L i j k found) :=
    .stop ⟨h.1, Iop.Proof.always_dropped L _ _ _ _ _ (.inr h.2), Iop.Proof.always_dropped L _ _ _ _ _ (.inr (shadow_drops U w h.2))⟩
  intro P
  induction P with
  | done r kept =>
    intro U w i j k found _ h; rw [Verifier.Accepts] at h
    obtain h | ⟨_, rfl, rfl⟩ := h; · exact stop h
    cases kept <;> simp only [shadow, Prover.done.injEq, true_and, decide_true, Bool.false_eq_true, decide_false] <;> exact .done
  | message b next ih =>
    intro U w i j k found long h; rw [Verifier.Accepts] at h
    obtain h | ⟨_, rfl, h⟩ := h; · exact stop h
    rw [shadow, show utters _ _ = (b, next) from pick_eq ⟨rfl, rfl⟩ fun ⟨_, _⟩ e => by cases e.1; rfl]
    exact .message (ih _ _ _ _ long h)
  | oracle name size symbols next ih =>
    intro U w i j k found long h; rw [Verifier.Accepts] at h
    obtain h | ⟨_, rfl, h⟩ := h; · exact stop h
    rw [shadow, show commits _ _ _ = (symbols, next) from pick_eq ⟨rfl, long.1⟩ fun ⟨_, _⟩ e => by cases e.1; rfl]
    exact .oracle (ih _ _ _ _ long.2 h)
  | toss n next ih =>
    intro U w i j k found long h; rw [Verifier.Accepts] at h
    obtain h | ⟨_, rfl, h⟩ := h; · exact stop h
    rw [shadow, show hears _ _ = next from pick_eq rfl fun _ e => by cases e; rfl]
    exact like_toss fun c _ g => ih c _ _ _ _ (long c) (h c g)
  | answer names places next ih =>
    intro U w i j k found long h; rw [Verifier.Accepts] at h
    obtain h | ⟨_, opened, rfl, e, -, h⟩ := h; · exact stop h
    rw [shadow, show shows _ _ _ = next from pick_eq rfl fun _ e => by cases e; rfl, filterMap_of_map e]
    exact .answer (ih _ _ _ _ long h)
/-- The second verifier goes on where the first rejects. -/
def Under : Verifier ℕ α → Verifier ℕ α → Prop
  | .accept r, U => U = .accept r
  | .reject, _ => True
  | .message n rest, U => ∃ q, U = .message n q ∧ ∀ x, Under (rest x) (q x)
  | .oracle name size rest, U => ∃ q, U = .oracle name size q ∧ Under rest q
  | .toss n rest, U => ∃ q, U = .toss n q ∧ ∀ x, Under (rest x) (q x)
  | .query names places rest, U => ∃ q, U = .query names places q ∧ ∀ x, Under (rest x) (q x)
theorem Under.accepts {β : Type} {mayDrop : Prop} {agree : β → α → Prop} : ∀ (P : Prover ℕ β) {V U : Verifier ℕ α} {w}, Under V U → V.Accepts mayDrop agree P w → U.Accepts mayDrop agree P w := by
  intro P
  induction P with
  | done => intro V U w u h; rw [Verifier.Accepts] at h ⊢; refine h.imp_right ?_; rintro ⟨_, rfl, g⟩; exact ⟨_, u, g⟩
  | message _ _ ih => intro V U w u h; rw [Verifier.Accepts] at h ⊢; refine h.imp_right ?_; rintro ⟨_, rfl, g⟩; obtain ⟨_, rfl, u⟩ := u; exact ⟨_, rfl, ih (u _) g⟩
  | oracle _ _ _ _ ih => intro V U w u h; rw [Verifier.Accepts] at h ⊢; refine h.imp_right ?_; rintro ⟨_, rfl, g⟩; obtain ⟨_, rfl, u⟩ := u; exact ⟨_, rfl, ih u g⟩
  | toss _ _ ih => intro V U w u h; rw [Verifier.Accepts] at h ⊢; refine h.imp_right ?_; rintro ⟨_, rfl, k⟩; obtain ⟨_, rfl, u⟩ := u; exact ⟨_, rfl, fun c g => ih c (u _) (k c g)⟩
  | answer _ _ _ ih => intro V U w u h; rw [Verifier.Accepts] at h ⊢; refine h.imp_right ?_; rintro ⟨_, o, rfl, a, b, g⟩; obtain ⟨_, rfl, u⟩ := u; exact ⟨_, o, rfl, a, b, ih (u _) g⟩
/-- The words in trees. -/
def unclad (given : Oracles ℕ) : Iop.Words ℕ := given.map fun o => (o.1, ⟨o.2.1.leaves, o.2.1.leafLength⟩, fun place => (o.2.2 place).2)
theorem Costs.mono : ∀ {U : Rounds ℕ α} {q q'}, Costs U q → q ≤ q' → Costs U q'
  | .accept _, _, _, _, _ | .reject, _, _, _, _ => trivial
  | .message _ _, _, _, h, le => fun x => (h x).mono le
  | .oracle _ _ _, _, _, h, le | .work _ _, _, _, h, le => ⟨h.1.trans le, h.2.mono (by omega)⟩
  | .coins _ _, _, _, h, le | .draw _ _, _, _, h, le | .query _ _ _ _, _, _, h, le => ⟨h.1.trans le, fun x => (h.2 x).mono (by omega)⟩
end FlashProve.Compiler.Keys

namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference FlashProve.Compiler.Keys
variable {α : Type} {cfg : Config}
/-- Without the last check. -/
def Ops.lenient : Ops → Ops
  | .reject | .check _ => .check []
  | .draw now counts made o => .draw now counts made o.lenient
  | .send id shape o => .send id shape o.lenient
  | .commit id n rows o => .commit id n rows o.lenient
  | .query id f M s i r o => .query id f M s i r o.lenient
  | .define id params body o => .define id params body o.lenient
  | .ghost id g o => .ghost id g o.lenient
  | .routine id R o => .routine id R o.lenient
/-- The verifier reads the moves of the schedule, up to where it accepts. It never rejects. -/
inductive Reads (cfg : Config) : State → List Move → Iop.Verifier ℕ α → Prop
  | done {z ms r} : Reads cfg z ms (.accept r)
  | skip {z z' m ms U} (h : step cfg z m = some z') (quiet : m.silent) (next : Reads cfg z' ms U) : Reads cfg z (m :: ms) U
  | toss {z z' work counts made watch ms U} (h : step cfg z (.draw work counts made watch) = some z') (next : ∀ c, Reads cfg z' ms (U c)) : Reads cfg z (.draw work counts made watch :: ms) (.toss counts.sum U)
  | message {z z' id shape ms n U} (h : step cfg z (.send id shape) = some z') (next : ∀ x, Reads cfg z' ms (U x)) : Reads cfg z (.send id shape :: ms) (.message n U)
  | oracle {z z' id n rows ms U} (h : step cfg z (.commit id n rows) = some z') (next : Reads cfg z' ms U) : Reads cfg z (.commit id n rows :: ms) (.oracle id ⟨n, width id * rows⟩ U)
  | query {z z' id f M s i r ms places U} (h : step cfg z (.query id f M s i r) = some z') (low : ∀ x ∈ places, x < i.top + 1) (next : ∀ x, Reads cfg z' ms (U x)) :
      Reads cfg z (.query id f M s i r :: ms) (.query [f] places U)
section
variable {p : ℕ} [Big p] (G : Ground p) (out : Leaves (ZMod p) → Coins (ZMod p) → α)
variable (cfg) in
/-- The verifier of a schedule with the last check removed. -/
def loose (ms : List Move) (z : State) := (opsOf cfg ms z).lenient.verifier G out
theorem Ops.under : ∀ (o : Ops) σ ρ, Under (o.verifier G out σ ρ) (o.lenient.verifier G out σ ρ)
  | .reject, _, _ => trivial
  | .check _, _, _ => by rw [Ops.verifier]; split; exacts [rfl, trivial]
  | .draw _ _ _ o, _, _ | .send _ _ o, _, _ | .query _ _ _ _ _ _ o, _, _ => ⟨_, rfl, fun _ => o.under _ _⟩
  | .commit _ _ _ o, _, _ => ⟨_, rfl, o.under _ _⟩
  | .define _ _ _ o, _, _ | .ghost _ _ o, _, _ | .routine _ _ o, _, _ => o.under _ _
theorem under_loose (ms z σ ρ) : Under (verifier cfg G out ms z σ ρ) (loose cfg G out ms z σ ρ) := verifier_ops (G := G) (out := out) ms z σ ρ ▸ Ops.under G out ..
theorem loose_reads : ∀ ms z σ ρ, Reads cfg z ms (loose cfg G out ms z σ ρ)
  | [], z, _, _ => by unfold loose opsOf; split <;> exact .done
  | m :: ms, z, _, _ => by
    have ih := loose_reads ms
    unfold loose opsOf
    cases e : step cfg z m with
    | none => exact .done
    | some z' =>
      cases m with
      | draw => exact .toss e fun _ => ih ..
      | send => exact .message e fun _ => ih ..
      | commit => exact .oracle e (ih ..)
      | query => exact .query e (placesOf_lt (Nat.succ_pos _)) fun _ => ih ..
      | define => refine .skip e rfl ?_; simp only [Move.ops]; split <;> exact ih ..
      | ghost f => refine .skip e rfl ?_; simp only [Move.ops]; cases Fact.told _ _ <;> exact ih ..
      | _ => exact .skip e rfl (ih ..)
end
variable {z : State} {ms : List Move} {U : Iop.Verifier ℕ α} {cards work : ℕ → ℕ}
theorem Follows.long {P : Iop.Prover ℕ α} (h : Follows cfg z ms P) : Long P := by
  induction h with
  | done => trivial
  | skip _ _ _ ih | message _ _ ih | answer _ _ _ ih | toss _ _ ih => exact ih
  | oracle _ long _ ih => exact ⟨long, ih⟩
/-- **The shadow follows the schedule.** -/
theorem Reads.follows (h : Reads cfg z ms U) : ∀ P w, Follows cfg z ms (shadow U P w) := by
  induction h with
  | done => exact fun _ _ => .done
  | skip h quiet _ ih => exact fun _ _ => .skip h quiet (ih ..)
  | toss h _ ih => exact fun _ _ => .toss h fun _ => ih ..
  | message h _ ih => exact fun _ _ => .message h (ih ..)
  | oracle h _ ih => exact fun _ _ => .oracle h (commits_length _ _ _) (ih ..)
  | query h low _ ih => exact fun _ _ => .answer h low (ih ..)
theorem lookup_map {β γ : Type} (f : β → γ) (a : ℕ) : ∀ l : List (ℕ × β), (l.map fun o => (o.1, f o.2)).lookup a = (l.lookup a).map f
  | [] => rfl
  | (b, _) :: l => by simp only [List.map_cons, List.lookup_cons, lookup_map f a l]; cases a == b <;> rfl
/-- **The laid out shadow makes the moves that the laid out verifier reads**, on all paths. -/
theorem Reads.tracks (h : Reads cfg z ms U) (low : ∀ j, work j ≤ 55) : ∀ {given : Oracles ℕ} {P i j k found}, Trees z (given.map fun o => (o.1, o.2.1)) →
    (∀ o ∈ given, ∀ place < o.2.1.leaves, (o.2.2 place).2.length = o.2.1.leafLength) →
    Tracks ((shadow U P (unclad given)).dress (treed cards work) i j k found) (U.dress (treed cards work) i j k) given := by
  induction h with
  | done => exact fun _ _ => rfl
  | skip h quiet _ ih => exact fun t => ih (t.keep (step_cases h) (by cases step_cases h <;> first | rfl | cases quiet))
  | @message _ _ _ _ _ n _ h _ ih => exact fun {_ P _ _ _ _} t full => ⟨_, by rw [utters_length]; rfl, ih _ (t.keep (step_cases h) (by cases step_cases h; rfl)) full⟩
  | @query _ _ _ f _ _ _ _ _ places _ h small _ ih =>
    intro given P i j k found t full
    have t' := t.keep (step_cases h) (by cases step_cases h; rfl)
    cases step_cases h
    obtain ⟨shape, m, lt⟩ := t.wide _ ‹_› _ _ ‹_›
    rw [Option.mem_def, lookup_map (fun o : TreeShape × Compiler.Leaves => o.1)] at m
    obtain ⟨o, m', rfl⟩ := Option.map_eq_some_iff.1 m
    replace m := m'
    have e : (unclad given).lookup f = some (⟨o.1.leaves, o.1.leafLength⟩, fun place => (o.2 place).2) :=
      (lookup_map (fun o : TreeShape × Compiler.Leaves => ((⟨o.1.leaves, o.1.leafLength⟩ : Iop.Size), fun place => (o.2 place).2)) f given).trans (by rw [m]; rfl)
    refine ⟨_, [o], rfl, congrArg (· :: []) m, List.forall_mem_singleton.2 fun x hx => ?_, ?_⟩
    · have := small x hx
      exact ⟨by omega, full (f, o) (mem_of_lookup m) x (by show x < o.1.leaves; omega)⟩
    · simp only [List.filterMap_cons, e, List.filterMap_nil]; exact ih _ t' full
  | @oracle _ _ id n rows _ _ h _ ih =>
    intro given P i j k found t full
    have s := step_cases h
    cases step_cases h with | commit new hn hn' hr => ?_
    refine ⟨_, rfl, by simpa [lookup_map (fun o : TreeShape × Compiler.Leaves => o.1)] using t.names _ new,
      ih (given := (id, Iop.Size.tree ⟨n, width id * rows⟩ ((treed cards work).tree i), fun place => ([], (Keys.commits P id ⟨n, width id * rows⟩).1 place)) :: given) ⟨fun id' new' => ?_, ?_, ?_⟩ (List.forall_mem_cons.2 ⟨fun _ _ => commits_length .., full⟩)⟩
    · rw [List.map_cons, List.lookup_cons, show (id' == _) = false from beq_false_of_ne fun e => new' (e ▸ List.mem_cons_self)]
      exact t.names _ fun old => new' (s.ids old)
    · exact List.cons_subset.2 ⟨List.mem_cons_self, fun _ a => s.ids (t.old a)⟩
    · refine List.forall_mem_cons.2 ⟨fun a b e => ⟨_, List.lookup_cons_self, ?_⟩, fun f a x y e => ?_⟩
      · simp only [List.lookup_cons_self, Option.some.injEq, List.cons.injEq] at e
        show a < n; omega
      · rw [List.map_cons, List.lookup_cons, show (f == _) = false from beq_false_of_ne fun e => new (by subst e; exact t.old a)]
        exact t.wide f a x y (s.lookup (t.old a) ▸ e)
  | @toss _ _ _ counts _ _ _ U h _ ih =>
    intro given P i j k found t full
    have toss (now) : Tracks (.draw ((List.range counts.sum).map .place) fun c => (shadow (U c) (hears P counts.sum c) (unclad given)).dress (treed cards work) i (j + 1) k (found && now))
        (.draw ((List.range counts.sum).map .place) fun c => (U c).dress (treed cards work) i (j + 1) k) given := ⟨_, rfl, fun c _ => ih c (t.keep (step_cases h) (by cases step_cases h; rfl)) full⟩
    rw [shadow]; unfold Iop.Prover.dress Iop.Verifier.dress; dsimp only; split
    exacts [toss _, ⟨_, rfl, low j, toss⟩]
end KL
