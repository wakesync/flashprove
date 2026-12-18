-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The provers of the commit proofs. -/
import Direct.HonestFormatRows
import Direct.HonestTop
import Direct.HonestCircuit
import Direct.IndexStartHonest
import Direct.OnceKey
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Model
theorem kept_matrix {f : Frame} (pos : 0 < f.length) (h) (l : List ℕ) : (f.kept KL.given f.randomness wts).value h ((f.randomness + l.headD 0) :: l.tail) =
    clip [f.length - 1, f.cards * f.rows.sum - 1] (h.leaves wts) l := by
  have (a : ℕ) : f.randomness + a ≤ f.randomness + f.length - 1 ↔ a ≤ f.length - 1 := by omega
  obtain _ | ⟨a, l⟩ := l <;> simp [Rows.value, Frame.kept, keptRows, clip, this]
theorem Ledger.Keeps.index [Setting] {L : Ledger} {x v} (h : L.Keeps x) (ne : x.word.id ≠ indexWord) : (L.think (·.index v)).Keeps x := by
  have r : (L.think (·.index v)).mind.rows x.word.id = L.mind.rows x.word.id := (congrFun Mind.get_set _).trans (Function.update_of_ne ne ..)
  have k : (L.think (·.index v)).Knows x := (if_neg ne).mpr ((if_neg ne).mp h.known.2.1)
  refine ⟨⟨h.known.1, k, r ▸ h.known.2.2.mono (Ledger.le_think _)⟩, h.cards, fun g D μ u => ?_⟩
  obtain ⟨⟨a, b, -⟩, d⟩ := h.fine _ _ _ (L.allows u.path)
  exact ⟨⟨a, b, (u.plain · |>.elim), (u.plain · |>.elim)⟩, fun p i j m => by rw [k.value u, r]; exact d p i j m⟩
variable {f : Frame} {width file limbs : ℕ} {C R : Values → Prop}
variable (f limbs C) in
/-- From the first stacks, the proof v comes to the delegation. -/
def Delivers [Setting] (v : FV Tie.V) : Prop := ∀ A i (o : Oracles.V) s (L : Ledger), o.Sure s L → (∀ h (D : Decoding) μ, L.Allows h D μ → o.Holds μ s 0) →
  (∀ h, L.path h → C (L.matrix f h)) → let z := o.stack[0]!
  z.oracle.word.id = KL.given ∧ z.oracle.code.length = f.length ∧ z.oracle.code.randomness = f.randomness ∧ z.limbs = limbs →
  L.Known z.oracle → L.Copies z.oracle → (∀ y ∈ o.stack, 0 < y.oracle.code.randomness → y.oracle = z.oracle) →
  hp A (toDelegation.V v 0 0) (i, o, s) L fun _ p L' => p.1 = i ∧ Beyond o s L p.2.1 p.2.2 L' ∧ Paid p.2.1 p.2.2 L' 0
theorem hp_toTheEnd [Setting] [Outline] {A v} {i : IndexState.V} {o s} {L : Ledger} {words} (laid : ∀ h (D : Decoding) μ, L.Allows h D μ → i.Laid o)
    (h : hp A (toDelegation.V v 0 0) (i, o, s) L fun _ p L' => p.1 = i ∧ Beyond o s L p.2.1 p.2.2 L' ∧ Paid p.2.1 p.2.2 L' 0)
    (held : ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ q ∈ words, HasWords o q.2 q.1 := by nofun) : hp A (toTheEnd.V file v words) (i, o, s) L fun _ _ L' => L'.Closed := by
  let _ := A.judge
  refine hp_then h ?_
  rintro _ ⟨_, o₁, s₁⟩ L₁ ⟨rfl, far, paid⟩
  hp_use serves_flush far.sure; rintro _ ⟨o₂, s₂⟩ L₂ ⟨u₂, a₂, -, -, k₂⟩
  have far := far.after u₂ a₂
  hp_use hp_delegate u₂ (fun h D μ p => (laid h D μ (far.allows h D μ p).1).later far.stacks) fun h D μ p q m => (held h D μ (far.allows h D μ p).1 q m).later far.stacks
  rintro _ ⟨_, o₃, s₃⟩ L₃ ⟨-, -, k₃⟩
  hp_use hp_openAll k₃.sure ((paid.step (r' := 0) a₂ fun h D μ p v z => by simpa using k₂ h D μ p v 0 (by simpa using z)).step (r' := 0) k₃.after
    fun h D μ p v z => by simpa using k₃.holds h D μ p v 0 z)
  exact fun _ _ _ q => hp_pure q.2.1
theorem stack_proved [Outline] {proof role} (cards : f.cards = 8) (cut : limbs = 1 ∨ 8 * limbs * width ∣ f.length)
    (h : ∀ [Setting], cardCount = 8 → ∃ v, (den .bare proof v ∧ Hinted role (stackSteps.V (f.stackV 1 width) (indexFrom file) file v limbs none)) ∧ Delivers f limbs C v) :
    OnceProved ⟨.seldom f.cards true true, onStack f width file proof limbs⟩ role f C := by
  refine ⟨⟨rfl, rfl⟩, _, rfl, fun P X Q notes e given index pos long kept _ o => ?_⟩
  replace e : X.parameters.cards = f.cards ∧ X.parameters.folds = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e; rcases e with e | e <;> rw [e] <;> exact ⟨rfl, rfl⟩
  have c : cardCount = 8 := by rw [cardCount, o.1, e.1, cards]
  obtain ⟨v, a, delivers⟩ := h c
  refine ⟨_, _, _, stack_twin (starts o (by decide) given) (o.2.2.1.ge (index rfl)) a.1, ⟨a.2, rfl⟩, fun opened => hp_some fun h p => ?_⟩
  let _ := (aimAt Q ⊤ notes Setting.start).judge
  generalize hL : firstLedger .. = L at p
  have fresh : L.Fresh := hL ▸ Ledger.fresh_start (by simp +contextual [kept, Frame.kept, keptRows])
  subst hL
  have m : f.kept 1 f.randomness wts ∈ Q.keptAt 1 ∧ f.copy.kept KL.copy f.randomness wts ∈ Q.keptAt KL.copy := by
    rw [Play.keptAt, Play.keptAt, kept]; exact ⟨rfl, rfl⟩
  refine hp_bind (hp_of (wp_keptStack fresh m.1 le_rfl fun h p => p.2 (f.kept 1 _ wts) (by rw [kept]; exact .head _) _ _ (.head _)) ?_)
  rintro z _ ⟨rfl, stands, wide, id, rows, t, code⟩
  refine hp_then (hp_startIndex (c ▸ Matrix.listed_fit) rfl opened.errors) ?_
  rintro ⟨y, i⟩ _ _ ⟨rfl, ⟨u, rfl⟩, -, -, begins, keeps, laid⟩
  replace fresh := fresh.index u; have kz := (stands.2 (rows ▸ pos)).imp_left (·.index (v := u) (by rw [id]; decide))
  obtain ⟨sure, holds⟩ := sure_start (stack := #[{ z with limbs }, default, y]) (s := .start) fresh ⟨h, p⟩ ⟨rfl, rfl, rfl⟩ (link_sized pos e o) (by
    simp only [List.mem_toArray, List.forall_mem_cons]
    refine ⟨⟨stands.1, fun _ => ⟨kz.1, kz.2.1, ?_, kz.2.2.2⟩⟩, ⟨⟨rfl, rfl, rfl⟩, (absurd rfl ·)⟩, ⟨begins.idle.1, fun _ => ⟨keeps, begins.idle.2⟩⟩,
      List.forall_mem_nil _⟩
    obtain rfl | cut := cut; · exact (mul_dvd_mul_right (mul_dvd_mul_left _ (one_dvd _)) _).trans kz.2.2.1
    rwa [c, wide, code]) (o := ⟨_, _, _, _, _, _, _, _, _, _, _, _, {}, _, _, _, _⟩) rfl
  refine hp_run' (hp_run' (hp_toTheEnd (words := none) (laid _ · · · rfl) (delivers _ _ _ _ _ sure holds (fun h p => ?_) ⟨id, congrArg (·.length) code, congrArg (·.randomness) code, rfl⟩ kz.1.known
    (fresh.copies (x := z.oracle) (by rw [id, rows, code]; exact m.1) (rows ▸ pos) (by rw [code]) (by rw [code]; exact Nat.sub_le ..)
      (by rw [rows, code]; exact m.2)) ?_)))
  · convert p.1.1; funext l; rw [Ledger.matrix, (fresh.rows _ _ m.1).1, ← p.1.2]; exact kept_matrix long ..
  · simp only [List.push_toArray, List.mem_toArray, List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨fun _ => rfl, (absurd · (lt_irrefl 0)), by rw [begins.code.1]; exact (absurd · (lt_irrefl 0)), List.forall_mem_nil _⟩
theorem commit_proved [M : Outline] {oracles format role} (cards : M.cards = 8 ∧ f.cards = 8) (right : ∀ w, R w → C w)
    (h : ∀ [Setting], den .bare oracles (plainly oracles) ∧ ∃ v, (den .bare format v ∧ Hinted role (committing f width file oracles v)) ∧ States f oracles v C) :
    OnceProved (commitProof f width oracles format file) role f R := stack_proved cards.2 (.inl rfl) fun c => let ⟨a, _, b, st⟩ := h
  ⟨_, ⟨format_twin a b.1, b.2⟩, fun _ _ _ _ _ sure holds p z => hp_proveFormat st ⟨c.trans cards.1.symm, cards.2.trans cards.1.symm⟩ sure holds
    (fun h u => right _ (p h u)) ⟨z.1, z.2.1, z.2.2.1, z.2.2.2 ▸ one_pos⟩⟩
/-- **Both commit proofs have a prover**, who passes and hides. -/
theorem _root_.Readable.Texts.State.proved {T : Texts} {x R} (h : T.State x R) :
    OnceProved T.modelProof (.commit x false) T.modelFrame R.Format ∧ OnceProved T.guardProof (.commit x true) T.guardFrame R.Shaped := by
  obtain ⟨_, m, _, rfl, h⟩ := h
  have c := (of_decide_eq_true h.fit.2).2.1.1
  exact ⟨commit_proved ⟨c, c⟩ (fun w => (h.format w).1) ⟨den_modelRows, _, ⟨Format.model.den, .model m⟩, states_model h.fit.1⟩,
    commit_proved ⟨c, c⟩ (fun s => (h.shaped s).1) ⟨.cons guardRows.den .nil, _, ⟨guardFormat.den, .guard m⟩, states_guard h.fit.2 h.vocabulary⟩⟩
end Readable.Direct
