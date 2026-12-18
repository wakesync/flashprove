-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsKeys.lean: statements 4 and 5 over rooms for a provider that draws its tables (such as secret signs) and hashes its draws from keys. -/
import KL.FinalRoomsServe
import KL.FinalKeys
import KL.IndexTwoAsks
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (provider : rooms.Provider)
namespace Provider
/-- Other tables that meet the rules, and at which the picked rooms fit. -/
def Tables : Type := {tables : _ × _ // ∃ meets, ∀ weights safeguard asked requests, provider.Admitted asked requests → let picked := provider.pick weights safeguard asked requests
  picked = asked ∨ Staff.Fits { provider.toStaff with tables := tables.1, fill := tables.2, meets } weights safeguard picked requests}
noncomputable def taking (tables : provider.Tables) : rooms.Provider :=
  { provider with tables := tables.1.1, fill := tables.1.2, meets := tables.2.1, picks w s i l h := ⟨(provider.picks w s i l h).1, tables.2.2 w s i l h⟩ }
variable (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights)
/-- The service without the rule that ends a search for work. -/
noncomputable def unruled : Service rooms.interface := routed (I := rooms.interfaceAsRun) (provider.route safeguard weights)
  ((Cards.Rooms.unruled provider.troupe provider.links provider.somePlaces provider.blank budget (weights, safeguard)).grading (Cards.Rooms.scores provider.troupe provider.firstClass weights))
end Provider
variable (budget) (renews : provider.Renews budget) (safeguard : rooms.Safeguard) (weights : rooms.Weights)
theorem service_eq : provider.service budget safeguard weights = (provider.unruled budget safeguard weights).underRule endRule := by
  have k {I : Interface} (s : Service I) (f g) : routed f ((s.underRule endRule).onRequests g) = (routed f (s.onRequests g)).underRule endRule := by
    simp only [routed, Service.onRequests, Service.underRule, underRule_bind]; rfl
  exact k ..
theorem Proof.routed_asks {I : Interface} {service : Service I} {route a b c a' b'} (h : service.AsksAtMost a b c) (u : a ≤ a') (v : b ≤ b') : (routed route service).AsksAtMost a' b' c := by
  have all {α β : Type} {f : α → β} {P : β → Prop} (u : RandomizedOracleAlgorithm α) (h : u.Always fun a => P (f a)) : (u.bind fun a => .done (f a)).Always P := by
    induction u with
    | done => exact h
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
  obtain ⟨R, x, y, z⟩ := h
  exact ⟨R, QueryBound.mono' _ u x, y, fun s r => ⟨fun _ _ => ((z s r).1 _ _).imp (fun k => QueryBound.mono' _ ((Nat.zero_add _).trans_le v) (QueryBound.bind' (n := 0) (fun _ => by exact trivial) _ k)) (all _), (z s r).2⟩⟩
include renews
omit renews
theorem Proof.someIndex {plans first} (planned : rooms.Planned plans first) (some : (rooms.setup 0).Unfixed 0 ∨ Nonempty rooms.Weights) :
    ∃ W, (rooms.setup 0).kernel.Meets ((plans 0).plans (rooms.files 0).schedules.pair) W ∧ (rooms.setup 0).kernel.AnyIndex ((plans 0).plans (rooms.files 0).schedules.pair) (plans 0).fills W := by
  obtain ⟨total, each⟩ := Proof.sizes planned
  have ok := (of_decide_eq_true (each 0).2).2; have yes := rooms.accepted 0; obtain ⟨-, ⟨V, -⟩, m, -⟩ := Proof.total (rooms.setup 0) some (Bool.eq_false_iff.2 total ▸ (each 0).2)
  have y : (rooms.setup 0).kernel.Secrets := (V.model.blank, V.blank); clear V some
  simp only [setup] at y m ⊢; generalize kinds _ = b, rooms.further 0 = x at *; obtain _ | _ := x; swap
  · replace ok := (congrArg (· = true) (if_neg total)).mp ok; cases b
    exacts [(Says.Further.anyIndex yes ok y).imp fun _ k => ⟨k.1, k.2.2.2⟩, (Says.Further.anyIndex_shared yes ok y m).imp fun _ k => ⟨k.1, k.2.2.2⟩]
  replace ok := (if_neg total).mp (of_decide_eq_true ok); cases b
  exacts [(Cards.Thin.signs _ _ _ _ _ _ yes ok).1.imp fun _ k => ⟨k.1, k.2.2.2⟩, (Cards.Thin.Packed.signs _ _ _ _ _ _ yes ok).1.imp fun _ k => ⟨k.1, k.2.2.2⟩]
/-- **Any entries at the leaves that klr prints for the room have tables.** That they give every choice of signs is a reading of the plans. Wherever a batch fits its room, the service proves it with tables that differ from the provider's at these leaves alone. -/
theorem anySigns (signs : List Bytes → rooms.Places → (rooms.setup 0).kernel.Secrets → Leaves (ZMod p128)) :
    ∃ tables : provider.Tables, tables.1.1 = provider.tables ∧ ∀ secrets (places : rooms.Places) requests, provider.troupe.Fits secrets places requests → ∀ string, let texts := System.texts requests
      (provider.taking tables).troupe.best.tables string places secrets texts =
        laySigns ((provider.plans places.1).signs (rooms.files places.1).schedules.pair) (signs string places secrets) (provider.troupe.best.tables string places secrets texts) :=
  ⟨⟨(provider.tables, fun string places secrets texts => laySigns ((provider.plans places.1).signs (rooms.files places.1).schedules.pair) (signs string places secrets) (provider.troupe.best.tables string places secrets texts)), provider.meets, fun w s i l h => (provider.picks w s i l h).2⟩, rfl,
    provider.troupe.signed (leaves := fun room => (provider.plans room).signs (rooms.files room).schedules.pair) (fun j _ m => (congrArg (·.toPair) (Proof.own provider.toStaff j)).symm ▸ Scrolls.signs_free m) signs⟩
end KL.Final.Rooms
