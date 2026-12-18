-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShared.lean: kits behind the programs' yeses, on masters of safeguards that they may share, and providers that try their first rooms. -/
import KL.FinalKitsCommon
import KL.FinalOwnTies
noncomputable section
namespace KL.Final
open KL.Klv KL.Hash KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped Classical
/-- Each total room's places have those of the first room on their terms to try, if there is one, and these stand for them. -/
theorem Rooms.Proof.toTry {kinds} {rooms : Rooms kinds} (first : rooms.Room → Bool) (whole : (∃ room, first room) → ∀ room : rooms.Room, kinds room → (rooms.files room).schedules.spans = 0)
    (rooms' : ∀ room, (∃ total, ¬first total ∧ (rooms.files total).schedules.terms = (rooms.files room).schedules.terms) ∧
      ∀ other, (rooms.files other).schedules.terms = (rooms.files room).schedules.terms → first other = first room → other = room) :
    ∃ standsFor tried : rooms.Places → rooms.Places, (∀ i, (rooms.files (standsFor i).1).schedules.terms = (rooms.files i.1).schedules.terms) ∧ (∀ i, ¬first i.1 → standsFor i = i ∧ standsFor (tried i) = i) ∧
      ∀ i j, first j.1 → (rooms.files j.1).schedules.terms = (rooms.files i.1).schedules.terms → tried i = j := by
  choose t a b using fun room => (rooms' room).1
  have room {i j : rooms.Places} (some : ∃ room, first room) (e : i.1 = j.1) : i = j := by
    obtain ⟨i, u⟩ := i; obtain ⟨_, v⟩ := j; cases e; exact congrArg _ (Final.Proof.onePlace (files := (rooms.setup i).toPublicFiles) (whole some i) u v)
  let P (i j : rooms.Places) := first j.1 ∧ (rooms.files j.1).schedules.terms = (rooms.files i.1).schedules.terms
  refine ⟨fun i => if first i.1 then ⟨t i.1, (Final.Proof.facts _).2.1.some⟩ else i, fun i => if h : ∃ j, P i j then h.choose else i, fun i => by dsimp only; split; exacts [b i.1, rfl], fun i n => ⟨if_neg n, ?_⟩, fun i j x y => ?_⟩
  · by_cases h : ∃ j, P i j; swap; · simp only [dif_neg h]; exact if_neg n
    have k := h.choose_spec; beta_reduce; rw [dif_pos h]
    exact (if_pos k.1).trans (room ⟨_, k.1⟩ ((rooms' _).2 _ ((b _).trans k.2) ((Bool.eq_false_iff.2 (a _)).trans (Bool.eq_false_iff.2 n).symm)))
  have h : ∃ j, P i j := ⟨j, x, y⟩
  exact (dif_pos h).trans (room ⟨_, x⟩ ((rooms' _).2 _ (h.choose_spec.2.trans y.symm) (h.choose_spec.1.trans x.symm)))
namespace Beside
/-- **The masters of the kits' safeguards.** Each kit has its own; or kits on one master have one frame for it, and klr beside has found that they read it alike, short of a collision. -/
structure Masters {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) (lines : Fin (last + 1) → Line) where
  count : ℕ
  of : Fin (last + 1) → Fin count
  keeper : Fin count → Fin (last + 1)
  keeps : ∀ j, of (keeper j) = j
  alike : of.Injective ∨ (∀ i j, of i = of j → ((sets i).files 0).schedules.guard.frame = ((sets j).files 0).schedules.guard.frame) ∧ common (List.ofFn lines) ∧
    let bytes kit := let files := (sets kit).setup 0; write (Klp.Rooms.second files.schedules files.layout (files.further.map (·.1))); ∀ i j, L (blake false (bytes i)) = L (blake false (bytes j)) → bytes i = bytes j
/-- At any weights and any safeguard for each master there is a team. With masters of their own, any routines fit if the picked rooms fit. -/
def HasTeams (J : Beside) : Prop := (∀ (weights : J.Weights) (safeguard : ∀ j, (J.sets (J.keeper j)).Safeguard), ∃ team : J.Team weights, ∀ kit, (team.safeguards kit).1 = (safeguard (J.guardOf kit)).1) ∧
  (J.guardOf.Injective → ∀ (weights : J.Weights) others safeguards (routines : Routines (secrets (J := J.runBy others) safeguards weights)), (∀ kit, ((J.runBy others).site kit).provider.PicksBy (routines kit)) → routines.Fit)
variable {J : Beside}
theorem HasTeams.some (teams : J.HasTeams) : Nonempty (∀ weights, J.Team weights) := ⟨fun w => (teams.1 w fun _ => (J.site _).provider.tables.blank).choose⟩
theorem Common.teams (common : J.Common) (asked : ∀ kit weights safeguard places requests, (J.site kit).provider.pick weights safeguard places requests = places) : J.HasTeams :=
  ⟨fun weights safeguard => let ⟨g, e, tables, tied⟩ := common.tied asked weights safeguard; let ⟨r, fit, _⟩ := (routines_areTables (J := J) _).2 tables tied
    ⟨⟨fun kit => ⟨(J.site kit).provider, rfl, rfl⟩, g, r, fit⟩, e⟩, fun own weights others => (someTeam (J := J.runBy others) weights).2 own⟩
theorem Common.standIn (common : J.Common) (asked : ∀ kit weights safeguard places requests, (J.site kit).provider.pick weights safeguard places requests = places) (one : Sets.OneFrame J.sets) : Nonempty J.StandIn :=
  let ⟨w, quiet⟩ := someQuiet one; let ⟨g, _, tables, tied⟩ := common.tied asked w fun _ => (J.site _).provider.tables.blank
  ⟨⟨tables, _, quiet g, tied⟩⟩
/-- The kits' providers prove each batch in the first room on its terms if these routines can, and else where it was asked. -/
def Routines.TryFirst {x : J.Secrets} (routines : Routines x) : Prop := ∀ kit, let rooms := J.sets kit; let provider := (J.site kit).provider
  ∀ (asked tried : rooms.Places) requests, provider.first tried.1 → (rooms.files tried.1).schedules.terms = (rooms.files asked.1).schedules.terms →
    provider.pick (x kit).1 (x kit).2 asked requests = if (routines kit).troupe.Fits (x kit) tried (requests.map fun member => withClass ((provider.score (x kit).1 tried.1 member).getD 0) member) then tried else asked
/-- **Providers that try their first rooms exist** for any routines that fit, with the same tables and end tokens, where first rooms come with whole slots or a classifier. -/
theorem someTryFirst (whole : ∀ kit, (∃ room, (J.site kit).provider.first room) → ∀ room : (J.sets kit).Room, (J.site kit).kinds room → ((J.sets kit).files room).schedules.spans = 0)
    (rooms : ∀ kit room, let first := (J.site kit).provider.first; let terms room := ((J.sets kit).files room).schedules.terms
      (∃ total, ¬first total ∧ terms total = terms room) ∧ ∀ other, terms other = terms room → first other = first room → other = room) {x : J.Secrets} (routines : Routines x) (fit : routines.Fit) :
    ∃ (others : J.Others) (same : Routines (J := J.runBy others) x), (∀ kit, ((same kit).tables, (same kit).fill, (others kit).1.endTokens) = ((routines kit).tables, (routines kit).fill, (J.site kit).provider.endTokens)) ∧ same.Fit ∧ same.TryFirst := by
  choose stands tried a b c using fun kit => Rooms.Proof.toTry _ (whole kit) (rooms kit)
  let staff kit := Rooms.Proof.adopting (routines kit)
  let P kit : (J.sets kit).Provider := ⟨staff kit, stands kit, a kit, fun w s i l => if (staff kit).Fits w s (tried kit i) l then tried kit i else i, fun w s i l h => by
    dsimp only; split; exacts [⟨(b kit i h.1).2, .inr ‹_›⟩, ⟨(b kit i h.1).1, .inl rfl⟩]⟩
  have e kit := Rooms.Proof.fits_adopting (routines kit) (x kit)
  replace e kit : (staff kit).troupe.Fits (x kit) = (routines kit).troupe.Fits (x kit) := (e kit).trans (if_pos rfl)
  refine ⟨fun kit => ⟨P kit, rfl, rfl⟩, fun kit => ⟨(routines kit).tables, (routines kit).meets, (routines kit).fill⟩, fun _ => rfl,
    fun kit => ⟨fun i l h => ((P kit).picks _ _ i l h).2.imp_right (congrFun₂ (e kit) ..).mp, (fit kit).2⟩, fun kit i j l u v => ?_⟩
  change (if (staff kit).Fits _ _ (tried kit i) l then tried kit i else i) = _
  rw [c kit i j u v]
  exact if_congr (congrFun₂ (e kit) ..).to_iff rfl rfl
/-- **Behind klv's keep of each room, klr's yeses on each kit and klr beside**, kits on these masters meet the premises of 1 to 6, at the soundness error of one kit. -/
theorem checkedOnMasters {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Line}
    (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
    (budget : Fin (last + 1) → LinkBudget) (batches : ∀ kit, (budget kit).batches ≤ min (lines kit 0).serves (2 ^ 15)) (yes : beside (List.ofFn fun kit => (lines kit 0, (budget kit).links)))
    (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (kept : Sets.Kept sets) (masters : Masters sets (lines · 0)) :
    ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, masters.count, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, masters.of, masters.keeper, masters.keeps, alike⟩
    (Sets.OneFrame sets ∧ J.HasRoom ∧ (∀ kit, ∃ seat, (staff kit).Seats seat) ∧ Nonempty J.StandIn ∧ Nonempty J.Weights) ∧
    J.HasTeams ∧
    (J.bindingError = fun committerQueries proverQueries => Rooms.soundnessError (committerQueries + proverQueries)) ∧
    ∀ kit room, let first := (staff kit).first; let terms room := ((sets kit).files room).schedules.terms
      (∃ total, ¬first total ∧ terms total = terms room) ∧ ∀ other, terms other = terms room → first other = first room → other = room := by
  have k kit := roomsChecker_givesStaff (sets kit) (lined kit) (fit kit)
  choose staff a b c using fun kit => (k kit).1 (.inl (free kit 0)) fun _ => []
  have frames i j (e : masters.of i = masters.of j) : ((sets i).files 0).schedules.guard.frame = ((sets j).files 0).schedules.guard.frame := masters.alike.elim (fun own => own e ▸ rfl) (·.1 i j e)
  obtain ⟨alike, room⟩ := checked (fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩) masters.of masters.keeper masters.keeps frames (first := (first · 0)) (fun kit => ⟨lined kit 0, (a kit).1 0⟩) batches yes
  have one := Sets.oneFrame_ofKept kept (fun kit => congrArg (·.2.2.2) (alike kit).1) free
  refine ⟨staff, alike, fun kit r => ⟨(a kit).1 r, congrFun (a kit).2.1 r⟩, ?_⟩
  intro J
  have same : J.Common := masters.alike.elim (common_ofOwn (J := J)) fun y => common_ofLines (J := J) frames (first := (first · 0)) (fun kit => ⟨lined kit 0, (a kit).1 0⟩) y.2.1 y.2.2
  exact ⟨⟨one, room, fun kit => Rooms.seatsOfTotals _ fun r => (a kit).2.1 ▸ ((k kit).2 r).1.1, same.standIn (fun _ _ _ _ _ => rfl) one, ⟨(Sets.spread one 0 (staff 0).tables.model.blank).choose⟩⟩,
    same.teams fun _ _ _ _ _ => rfl, funext₂ fun _ _ => by rw [bindingError, if_pos kept], fun kit r => (a kit).2.1 ▸ ((k kit).2 r).1⟩
end Beside
end KL.Final
