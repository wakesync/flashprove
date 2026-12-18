-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The closing of a late claim, with the honest prover. -/
import Floats.Spell
import Floats.IdentityHonest
import Direct.HonestRunStage
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
variable {A : Aim} {a : Spot'} {y y' : Owing} {w : All × Ledger} {g : Aside} {d d₁ : Descent.V} {β : Type}
theorem Firm.lateRows {t u₀ K} {r : Rider} (h : Firm a False y K w r) :
    A.walk.go (lateRows.V t u₀) w fun z w' => Firm a False y ((z, t.slab.read cardCount u₀) :: K) w' r := by
  let _ := A.judge
  obtain ⟨ν, past, b, k, n⟩ := h; obtain ⟨⟨S, B, d, i, o, s⟩, L⟩ := w; obtain ⟨_, _, fine⟩ := b.sure.shape
  unfold lateRows.V Table.newRowValues.V keep.V; change hp A _ _ _ _
  hp_sure wp_newSecret fine.state.1
  rintro z s' ⟨g, shape, whole, odd, new, fixed⟩
  replace new (m : s.Fixed z.key) := m.1.not_ge new
  replace fixed : s'.Fixed z.key := ⟨fixed, fun m => Nat.not_even_iff.2 odd (fine.pending _ (g.pending ▸ m)).1⟩
  hp_step
  let x : RowValues.V := ⟨t, z, u₀, true⟩
  refine (fun (S' : Stages.V) (e : S' = { S with rowValues := S'.rowValues }) (has : ∀ id y, S'.Has id y ↔ S.Has id y ∨ id = t.id ∧ y = x) =>
    show Firm a False y ((x.z, x.read) :: K) ((S', B, d, i, o, s'), L) r from ?_) _ rfl fun id y => ?_
  swap; · change (∃ l ∈ (S.rowValues.alter t.id _)[id]?, _) ↔ (∃ l ∈ S.rowValues[id]?, _) ∨ _
          rw [Assoc.get?_alter]; split <;> rename_i e; · subst e; cases S.rowValues[t.id]? <;> simp [x]
          simp [e]
  obtain ⟨u, v, f, l⟩ := sure_gains b.sure g; obtain ⟨p', b'⟩ := b.below (light := False) u v f fun _ => l
  let ν' h := Function.update (ν h) z.key (x.read (L.tables h))
  have keep h j (m : s.Fixed j) : ν' h j = ν h j := Function.update_of_ne (by rintro rfl; exact new m) ..
  obtain ⟨h, -⟩ := b.sure.some
  have one id y (m : S.Has id y) : z.key ≠ y.z.key := fun e => new (e ▸ ((b.rows _ _ m).2.1 h).z.2.2.1)
  have step : Spot'.Past ⟨_, L, ν⟩ ⟨(S', B, d, i, o, s'), L, ν'⟩ False := { p' with S := e, rows := fun _ _ m => (has ..).2 (.inl m), odd := keep }
  refine ⟨ν', past.trans step, { b' with rows := fun id y m => ?_ }, fun h D μ m t => ?_,
    List.forall_mem_cons.2 ⟨⟨_, x, (has ..).2 (.inr ⟨rfl, rfl⟩), rfl⟩, fun q m => let ⟨i, x, u, v⟩ := n q m; ⟨i, x, step.rows _ _ u, v⟩⟩⟩
  · obtain m | ⟨rfl, rfl⟩ := (has ..).1 m
    · exact ⟨(b.rows _ _ m).1, fun h => { (b'.rows id y m).2.1 h with means := (keep h _ ((b.rows id y m).2.1 h).z.2.2.1).trans ((b.rows id y m).2.1 h).means },
        fun _ _ n e => ((has ..).1 n).elim ((b.rows _ _ m).2.2 _ _ · e) fun n => (one _ _ m (n.2 ▸ e.symm :)).elim⟩
    · exact ⟨rfl, fun _ => ⟨⟨whole, odd, fixed, shape⟩, Function.update_self ..⟩, fun _ _ n e => ((has ..).1 n).elim (one _ _ · e |>.elim) (·.2.symm)⟩
  · exact (holds_gains (b.sure.fine h D μ m.1).1 g).2 ((add_zero (_ : F)).symm ▸ k h D μ (step.means m) t)
theorem Firm.shift {K} {r r' : Rider} (h : Firm a False y K w r)
    (e : ∀ x D μ, a.Means x D μ → a.L.valid x → y' x D μ + r' (a.θ x) = y x D μ + r (a.θ x)) : Firm a False y' K w r' :=
  h.imp fun _ q => ⟨q.1, q.2.1, fun x D μ m v => by dsimp only; rw [e x D μ (q.1.means m) (q.1.valid m v)]; exact q.2.2.1 x D μ m v, q.2.2.2⟩
/-- From a on, with y owed above and the load r. -/
def Borne (a : Spot') (y : Owing) (w : All × Ledger) (r : Load) : Prop := Firm a False (fun h D μ => y h D μ + r (a.θ h) μ) [] w 0
variable {r : Load}
theorem borne_iff {t : Rider} : Borne a y w (fun θ μ => r θ μ + t θ) ↔ Firm a False (fun h D μ => y h D μ + r (a.θ h) μ) [] w t :=
  ⟨(·.shift fun _ _ _ _ _ => by simp [add_assoc]), (·.shift fun _ _ _ _ _ => by simp [add_assoc])⟩
theorem Borne.serves {m : OV β} {taken : Load} {left : β → Load} {facts} (h : Borne a y w fun θ μ => r θ μ + taken θ μ)
    (step : Serves A m w.1.2.o w.1.2.s w.2 (fun h => taken (a.θ h)) (fun b h => left b (a.θ h)) facts) :
    A.walk.go (fromO m) w fun b w' => facts b w'.1.2.o w'.1.2.s w'.2 ∧ Borne a y w' fun θ μ => r θ μ + left b θ μ := by
  let _ := A.judge
  obtain ⟨ν, p, b, k, -⟩ := h; obtain ⟨⟨S, B, d, i, o, s⟩, L⟩ := w
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (step b.sure) ?_))))
  rintro x q L' ⟨u, v, f, t, e⟩; obtain ⟨p', b'⟩ := b.below (light := False) u v f nofun
  refine ⟨t, ν, p.trans p', b', fun z D μ m n => ?_, nofun⟩
  convert e z D μ m.1 n (y z D μ + r (a.θ z) μ + d.owed μ) (by convert k z D μ (p'.means m) (p'.valid m n) using 1; simp [Low.d]; ring) using 1
  simp [Low.d]; ring
open Sumcheck in
theorem Borne.move {ss} {u : ℕ → Operands} (h : Borne a y w fun θ μ => r θ μ + valueAll ss (u · · θ)) :
    A.walk.go (fromP (V.operands u)) w fun _ w₁ => A.walk.go (fromO (move.V ss none false 1)) w₁ fun x w' =>
      Moved ss x.point x.left ∧ Borne a y w' fun θ μ => r θ μ + owedAll ss (u · · θ) x.left := by
  refine A.walk.mono (Firm.operands h) fun _ w q => ?_
  have := serves_move (A := A) (ss := ss) (bits := none) (bare := false) (least := 1) (o := w.1.2.o) (s := w.1.2.s) (L := w.2)
    fun g g' e n _ i _ l _ => congrFun ((q.2 n i).2 g g' e) l
  simp only [(q.2 _ _).1] at this
  replace := Borne.serves (a := a) (y := y) (w := w) (m := move.V ss none false 1) (r := r)
    (taken := fun θ _ => valueAll ss (u · · θ)) (left := fun x θ _ => owedAll ss (u · · θ) x.left) q.1 this
  exact A.walk.mono this fun _ _ z => ⟨z.1.2.2.2, z.2⟩
def Vault.honest (A : Aim) (a : Spot') (y : Owing) : @Vault _ A.judge A.walk := letI := A.judge; letI := A.walk; {
  I _ := Borne a y
  θ := 0
  μ := 0
  Old _ := True
  Opens _ := True
  Given E := ∀ h D μ, a.Means h D μ → a.L.valid h → E (a.θ h) μ
  mono h _ := h
  hence h e _ _ _ m v := e _ _ (h _ _ _ m v)
  swap u e h := h.shift fun _ _ _ m v => by rw [e _ _ (u _ _ _ m v)]
  gains := fun {_ _ w r m Q} δ step _ h => Walk.mono (Borne.serves (r := r) (taken := fun _ _ => 0) (left := fun b _ μ => -δ b μ) (facts := fun b _ _ _ => Q b)
    (by simpa using h) (serves_of fun u => let ⟨_, _, f⟩ := u.shape; hp_lift (hp_of (step _ f.state.1) fun b _ q =>
      ⟨by simpa using (went_gains u q.2).ride fun _ μ => -δ b μ, q.1⟩))) fun _ _ q => by simpa only [sub_eq_add_neg] using q
  joins u h := Walk.mono (h.idle (P := fun _ => True) fun s f => hp_wp (wp_coins_all fun _ _ _ _ _ => ⟨rfl, (Gains.refl f).to_at .., trivial⟩))
    fun _ _ k => k.2.shift fun _ _ _ m v => by simp [u _ _ _ m v]
  rows e _ lin h := Walk.mono (e.elim (· ▸ (borne_iff.1 h).lateRows) fun ⟨_, _, u, v⟩ => u ▸ v ▸ (v ▸ borne_iff.1 h).rows) fun _ _ k =>
    Walk.mono (Firm.claim (r := 0) (.head _) lin (by simpa using k)) fun _ _ => .imp fun _ q => ⟨q.1, q.2.1, q.2.2.1, nofun⟩
  get h := hp_get (h _)
  move _ := Borne.move }
theorem Vault.takes_honest (h : Supplied A a d) : @Vault.Takes _ A.judge A.walk (Vault.honest A a y) d := by
  intro n q m _ _ _ _ _ _ _ _ _ u v k
  exact (h n q m).takes _ _ _ _ _ _ 0 u v (Firm.shift k fun _ _ _ _ _ => by simp [add_assoc])
/-- **The closing.** -/
theorem hp_close {x : LateSum.V} {lasting meanwhile} (fine : x.Fine) (h : Afoot A a g d₁ d w) (wrote : ∀ z ∈ x.named, w.2.Wrote z)
    (meets : w.2.Meets x a.θ) (step : ∀ b w, a.Past b False → Afoot A b g d d w →
      A.Goes meanwhile d w fun _ d' w' => Afoot A b g d d' w' ∧ d'.shared = []) :
    A.Goes (LateSum.close.V x lasting meanwhile) d w fun z d' w' => d₁.Near d' ∧ d'.Fine ∧ d'.shared = [] ∧ (∃ ids, x.Left ids z) ∧
      Borne a (a.owing g) w' fun θ μ => d'.owed θ + (riding z.2.1 θ μ + x.pending z.2.2 θ) := by
  let _ := A.judge; let _ := A.walk; have tables := h.firm.tables
  refine .bind (.liftPure (.bind (.lift (Walk.mono (h.firm.pass (m := LateSum.room.V x c) (facts := fun p o s L =>
    w.1.2.o.After w.1.2.s w.2 o s L ∧ Roomed x p ∧ w.1.2.o.Light w.1.2.s w.2 o s L ∧ L.Carries x p w.2.tables) (fun u => hp_mono
    (serves_room fine (tables.1 ▸ tables.2) wrote (tables.1 ▸ meets) u) fun _ _ _ q => ⟨q.1, q.2.1, q.2.2.1, And.intro q.2.1 q.2.2.2.1, q.2.2.2.2⟩) nofun) ?_))))
  rintro p w₁ ⟨⟨after, room, -, carries⟩, firm⟩
  obtain ⟨ν, past, -, h₁, back⟩ := Afoot.anew { h with firm }
  refine (step _ _ past h₁).then fun _ d₂ w₂ ⟨h₂, alone⟩ => ?_
  have ⟨_, p₂, _⟩ := h₂.firm; have late := after_trans after p₂.after; replace h₂ := back _ _ h₂
  have start : Borne a (a.owing g) w₂ fun θ μ => d₂.owed θ + (0 : Load) θ μ :=
    (Firm.floor (A := A)).forget (h₂.firm.shift fun _ _ _ _ _ => by simp)
  refine .bind (.lift (Walk.mono (start.serves (serves_identity fine room (fun z m => (wrote z m).mono late.le fun _ _ _ u => (late.allows _ _ _ u).1)
    (Ledger.Carries.after (θ := a.θ) (by rwa [tables.1] at carries) p₂.after))) fun u w₃ ⟨⟨powers, _⟩, k⟩ => ?_))
  have fresh {w r} (k : Borne a (a.owing g) w r) : go (fromP V.fresh) w fun _ w' => True ∧ Borne a (a.owing g) w' r :=
    k.idle fun _ f => hp_wp (wp_fresh fun _ le => ⟨rfl, f.more (by omega), trivial⟩)
  refine .bind (.lift (Walk.mono (fresh k) fun i _ k => .bind (.lift (Walk.mono (fresh k.2) fun j _ k => ?_))))
  exact (turns_advise (Φ := .honest A a (a.owing g)) (d := d₂) fine powers (Vault.takes_honest h₂.supplied) (fun _ _ => trivial) True _
    (fun θ _ => d₂.owed θ) (by dsimp only [Vault.honest]; exact k.2)).mono
    (by rintro _ _ _ ⟨rfl, l, k⟩; dsimp only [Vault.honest] at k; exact ⟨h₂.near, h₂.fine, alone, ⟨_, l⟩, k⟩)
end Readable.Direct
