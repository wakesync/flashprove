-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages don't read late messages, nor the operands of riders. -/
import Direct.HonestRunStage
import Direct.StageBare
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
variable [Setting] {a : Spot'} {g : Aside} {own : Lates} {m : Mind} {y : Owing} {x : Stage.V}
namespace Spot'
abbrev retouch (a : Spot') (own : Lates) (m : Mind) : Spot' := ⟨a.w, { a.L with own, mind := m }, a.ν⟩
variable (same : ∀ name ≠ "beside", m.get name = a.L.mind.get name) (sure : a.o.Sure a.s (a.retouch own m).L)
include same
theorem retouch_θ : (a.retouch own m).θ = a.θ := by unfold θ Ledger.tables; rw [same _ (by decide)]
theorem retouch_allows {h D μ} (u : (a.retouch own m).L.Allows h D μ) : a.L.Allows h D μ := { u with
  secret := by simpa only [Mind.written, Mind.secret, same _ (by decide : "written" ≠ _), same _ (by decide : "secret" ≠ _)]
      using u.secret
  rows := by simpa only [Mind.rows, same _ (by decide : "rows" ≠ _)] using u.rows }
theorem Claim.retouch (h : a.Claim y) : (a.retouch own m).Claim y := fun z D μ u => h z D μ ⟨retouch_allows same u.1, u.2⟩
theorem Right.retouch {t} (h : a.Right t) : (a.retouch own m).Right t := by unfold Right; rwa [retouch_θ same]
theorem Begun.retouch (h : a.Begun g x) : (a.retouch own m).Begun g x := { h with
  tables t u := (h.tables t u).retouch same, Y := h.Y.imp_left (·.retouch same), print := retouch_θ same ▸ h.print
  lodged := h.lodged.imp_right fun u R v => by unfold Paged; rw [retouch_θ same]; exact u R v
  sums z D μ u := by
    have := h.sums z D μ (retouch_allows same u)
    unfold θ Ledger.tables Mind.committed Mind.syndromeSums Mind.tabs at *; rwa [same "table" (by decide)] }
omit same in
theorem le_retouch : a.L ≤ (a.retouch own m).L := ⟨fun _ _ u => { u with }, fun _ => id, fun _ _ => id, fun _ _ => id, fun _ =>
    id⟩
include sure
theorem Steady.retouch (h : a.Steady g) : a.L.Grown (a.retouch own m).L ∧ (a.retouch own m).Steady g := by
  have G := grown_of h.sure le_retouch sure.calm sure.some rfl (by simp [same])
  have B := sure_thought h.b.1 G fun _ => id; have θ : (a.retouch own m).L.tables = a.L.tables := retouch_θ same
  have S := same "stage" (by decide)
  refine ⟨G, { h with
    sure, tables := θ ▸ h.tables.mono G.le, rows := θ ▸ h.rows, b := ⟨B.1, fun z D μ u v => (B.2 z μ).2 (h.b.2 z D μ ⟨G.allows
        u.1, u.2⟩ v)⟩
    hashed := by simpa only [Mind.tableWord, same "table" (by decide)] using h.hashed
    i := h.i.imp_right fun u z D μ v => u z D μ (G.allows v), signs q u := (h.signs q u).imp_left fun v z D μ p => v z D μ
        (G.allows p)
    plain := h.plain.imp_right fun u => by rwa [retouch_θ same], weights := S ▸ h.weights.mono G.le, onU := ?_ }⟩
  have := h.onU; revert this; show _ → a.w.1.onU.elim _ _; cases a.w.1.onU; · exact id
  exact .imp fun _ => .imp fun _ u => { u with weights := S ▸ u.weights, worth z D μ v := u.worth z D μ (G.allows v) }
omit same sure
/-- A late claim. -/
theorem Stands.late {r n o s} {L : Ledger} (st : a.Stands g r) (w : Went a.o a.s { a.L with own := L.own } o s L 0 0) :
    let b : Spot' := ⟨(a.w.1, a.w.2.b, { a.w.2.d with terms := n }, a.w.2.i, o, s), L, a.ν⟩
    a.On g (b.retouch a.L.own L.mind) g ∧ b.θ = a.θ ∧ b.Stands g r ∧ ∀ x, a.Begun g x → b.Begun g x := by
  intro b; let b' := b.retouch a.L.own L.mind
  have up : L ≤ b'.L := le_retouch (a := b); have le : a.L ≤ b'.L := (le_retouch.trans w.after.le).trans up
  have allows {h D μ} (u : b'.L.Allows h D μ) : L.Allows h D μ := { u with }
  have sure := (grown_of w.sure up ⟨w.sure.calm.1, fun c m => (w.sure.calm.2 c m).mono up, fun i v m => (w.sure.calm.3 i v
      m).mono up fun _ => id,
    st.1.sure.calm.late.mono le⟩ w.sure.some rfl fun _ _ => rfl).still w.sure rfl rfl fun _ _ _ => .inl
  obtain ⟨k, u⟩ := st.below (d := { a.w.2.d with terms := n }) (r' := r) sure { w.after with
      le, own := rfl, allows h D μ p := (w.after.allows h D μ (allows p)).imp_left ({ · with }) } w.frame (fun _ _ _ => rfl)
    ⟨{ st.1.d.1 with }, fun q m => (st.1.d.2 q m).imp_right (w.after.fixed _)⟩ rfl (fun _ => ⟨_, rfl⟩) (fun _ => id)
    fun h D μ p _ v z e =>
        (by simpa using w.holds h D μ (allows p.1) v _ (by simpa using e) : o.Holds μ s (z + r h + a.w.2.d.owed μ))
  exact ⟨k, congrArg (fun t h i => t i h) (w.after.registers "table" (by decide)),
    ⟨(u.1.retouch (own := L.own) (fun _ _ => rfl) w.sure).2, u.2.retouch (own := L.own) fun _ _ => rfl⟩,
    fun x h => (h.on k rfl).retouch (own := L.own) fun _ _ => rfl⟩
end Spot'
end Readable.Direct
