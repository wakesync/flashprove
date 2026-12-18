-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets of a group may share commitments to either secret. -/
import Direct.KinAll
import Direct.KinFamily
import Proofs.Extra.DeployRows
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Statements KL.Klp.Rooms
/-- What sets on one safeguard share. -/
def Roster.guarded (S : Roster) := let r := S.room 0
  ((r.number true, r.file true), (r.setup.toLayout, r.inputs.lineup.framed.bytes), r.inputs.terms.toManner, S.further)
theorem Family.guarded (F F' : Family) (e : F.reads true = F'.reads true) : let f (S : Family) := let r := S.room 0; (r.number true, r.file true, r.inputs.lineup.framed.bytes, S.further)
    f F = f F' → F.guarded = F'.guarded := fun k => by
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 (F.inputs 0).1; obtain ⟨M', m', -⟩ := (Option.any_eq_true ..).1 (F'.inputs 0).1
  have o : M.once = M'.once := by have := congrArg (·.1) e; simp only [reads, cond, m, m'] at this; exact Option.some.inj this
  have s := M.once_eq.2.trans (o ▸ M'.once_eq.2.symm); obtain ⟨_, t⟩ := Inputs.texts_model m; obtain ⟨_, t'⟩ := Inputs.texts_model m'
  simp only [Prod.mk.injEq] at s k
  simp only [Roster.guarded, k, Room.setup, t, t', ← Inputs.terms_model m, ← Inputs.terms_model m', Except.toOption, Option.bind, Option.getD, s.2.2.1,
    show M.terms.toManner = M'.terms.toManner from congrArg (·.terms.toManner) o]
theorem Roster.Built.second {S S' : Roster} {files} (b : S.Built files) (b' : S'.Built files) (e : S.guarded = S'.guarded) (h : b.suite.first.Shares b'.suite.first true)
    (label : b.suite.first.labels.label true = b'.suite.first.labels.label true) : let f (v : Variant) := second v.files.schedules v.layout (v.further.map (·.1))
    f b.suite.first = f b'.suite.first := by
  simp only [Roster.guarded, Prod.mk.injEq] at e; obtain ⟨⟨p, q⟩, ⟨l, y⟩, m, z⟩ := e
  replace h := h.half (Prod.ext label (Room.once_eq (files := files) p q h.1.1 :))
  obtain ⟨_, -, ⟨-, -, t, -⟩, s⟩ := b.laid.1; obtain ⟨_, -, ⟨-, -, t', -⟩, s'⟩ := b'.laid.1
  let g (h : Half) (L : Layout) (x : List (List UInt8 × ℕ) × ℕ) (y m) (X : Option Says.Further) : Klp.Rooms.Ground := ⟨⟨h, h, L, { labels := x.1, spare := x.2 }, []⟩, [], y, m, X.map ({ · with fixes := {}, tells := false })⟩
  have k (X : Option Says.Further) (x : String) : (X.map (·, x)).map (·.1) = X := by cases X <;> rfl
  have i : (b.suite.sizes true).2.2.2 = (b'.suite.sizes true).2.2.2 := by rw [(s true).1, (s' true).1]
  rw [← t, ← t'] at m; rw [← k S.further (S.room 0).text, ← k S'.further (S'.room 0).text] at z
  exact (congr (congr (congr (congr (congrArg₂ g h l) i) y) m) z :)
namespace Roster.Built
variable {S S' : Roster} {files} (b : S.Built files) (b' : S'.Built files)
abbrev used := Proofs.Front.used b.closed.files b.closed.prover b.closed.V 0
theorem used_served : Key.Served (b.variant files 0).files.schedules b.used := ((b.served 0).2 _ (by unfold used Proofs.Front.used; split; exacts [.head _, .tail _ (.head _)])).1
abbrev stack := Klp.Rooms.stack (b.closed.V.contents 0).schedules (some b.used)
theorem only (g) : (b.stack g).only := decide_eq_true (b.used_served.2.2.1.2.2 _ (by cases g; exacts [.head _, .tail _ (.head _)])).2
/-- **The tails cover** the proofs of b' on a commitment of b. -/
theorem tails (g) (e : let p := S'.places g; max p.2.1 p.2.2 * ((boundOf S.most S.places).links + 1) ≤ (S.places g).1) : let s := b.stack g; let s' := b'.stack g
    max s'.once s'.link * (b.closed.bound.links + 1) + 2 ≤ s.form.1.1.reach s.form.1.2.2.1 := by
  dsimp only at e; rw [← (b'.numbered.asked g).2.1, ← b.bound] at e
  exact (Nat.add_le_add_right e 2).trans_eq ((b.numbered.asked g).1.symm.trans (by cases g <;> rfl))
theorem near (e : S.guarded = S'.guarded) (same : (S.room 0).inputs.Same (S'.room 0).inputs true) (rule : b.rule true = b'.rule true)
    (label : b.suite.first.labels.label true = b'.suite.first.labels.label true) :
    Proofs.Extra.Deploy.Near (b.closed.V.rooms.setup 0) (b'.closed.V.rooms.setup 0) b.used b'.used :=
  ⟨Final.Proof.shaped_eq (b.second b' e ((b.laid.1.shares b'.laid.1 same ⟨rfl, rfl⟩).2 rule) label), rfl, by rw [b.used_served.2.1.1, b'.used_served.2.1.1]; rfl⟩
end Roster.Built
theorem Catalog.label {ι : Type} {S : ι → Roster} {card number groups files} (h : Catalog S card number groups) (b : ∀ n, (S n).Built files) {n n' g} (e : number n g = number n' g) :
    (b n).suite.first.labels.label g = (b n').suite.first.labels.label g := have ⟨x, y, _⟩ := h.names n n' g e; ((h.named b x).2 y).1
end Readable
