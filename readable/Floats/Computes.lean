-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the function of a batch in bf16 declares is what its rules say. -/
import Prover.Floats
import Floats.Body
import Dyadic.Scheduled
import Direct.ScheduleTold
import Floats.DoorLate
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat
variable [Setting] [M : Bfloat]
abbrev Said := Model.Output.V → Tabs F → (String → Values) → Prop
def Said.All (T : Said) (plans : List Plan.V) (Θ : Tabs F) (a : Arrays) : Prop := ∀ o ∈ outputs plans, T o Θ fun k l => .lift (a k l)
variable (b : Branch) (met kept : Spec.World → Prop) (promised : Rules) (G : Model.Output.V → Prop) (T : Said)
/-- With the weights of Θ, under the number first, the plans are met just if the rules hold. -/
structure Renders (first : ℕ) (s : Sites.V) (plans : List Plan.V) (w g : Tensors) (Θ : Tabs F) : Prop where
  grids : Grids first s.all Θ
  sound : (∀ y ∈ s.all, ∃ x ∈ plans, y ∈ x.sites) → (∀ x ∈ plans, x.Met Θ false) → ServesIf met b w g (T.All plans Θ)
  honest : ∀ S a, S a → ServesIf kept { b with rules := b.rules ++ promised } w g S → ∃ Θ', Tame Θ' ∧ (∀ i ∉ ids (closings plans), Θ' i = Θ i) ∧
    (∀ y ∈ closings plans, ∃ P, Θ' y.id = y.toGrid.fill P) ∧ (∀ x ∈ plans, x.Met Θ' true) ∧ (∀ a ∈ s.named, a.carried → a.Short Θ') ∧
    ∀ a, S a → T.All plans Θ' a
/-- Behind the declarations of all weights. -/
def Computes (m : XV (List Table.V × List Plan.V)) : Prop := ∀ filed named r n, Filed filed ⟨[], #[], [], [], []⟩ r n → named ⊆ r.weights →
  Gives (m ⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], named⟩ r) n fun y n' => Scheduled n y.1.1.2 y.1.2 y.2 n' ∧ n ≤ n' ∧
    (∃ more, y.1.2.named = more ++ named ∧ ∀ a ∈ more, a.carried ∧ ¬a.kind matches .weight ..) ∧
    (∀ t ∈ y.1.1.2.flatMap fun x => x.ahead ++ x.behind, t.paged = none) ∧ (∀ o ∈ outputs y.1.1.2, G o) ∧
    ∀ w g Θ, Tame Θ → Stocks filed Θ w g → b.Format (Bfloat.weightsIn w) → Renders b met kept promised T n y.1.2 y.1.1.2 (Bfloat.weightsIn w) (guardIn g) Θ
variable {b} [S : Suits] (fit : Bfloat.Fit ∧ guardFits) (data : Coherent b.data) (format : ∀ w, b.Format w → whole.Format w) {L : Spec.Starts} {K place}
abbrev Declared := Computes b (whole.exact.Met whole.late.longData) (Roll.Beyond whole.late whole.more) {} G T function.V
def behind : Branch := M.terms.prompted.elim whole.late.toBranch fun n => Behind.onto ends (Behind.floats whole n) whole.late.toBranch
attribute [local instance] books
local instance : Dy.Fit whole.ends := inferInstanceAs (Dy.Fit ends)
theorem Slight.short {a : Atom.V} {Θ} (h : ∀ η, InRange η → Slight ((a : Tensor.V).rat Θ η)) : a.Short Θ := fun η r => by
  obtain ⟨⟨n, e⟩, le⟩ := h η r; rw [e, abs_div, abs_of_pos (a := (2 : ℚ) ^ 133) (by positivity), div_le_iff₀ (by positivity), ← pow_add] at le
  exact ⟨n, by exact_mod_cast le, Dya.rat_inj (by rw [← val_atom, map_mul, ← Tensor.V.rat, e]; simp [map_ofNat])⟩
omit [Setting] in
theorem admits_flat (flat : M.packed = false) : batch.admits L := fun _ _ j a c => (if_pos (a.trans_le (S.longest.ge.trans c))).trans_le zero_le
variable (L) in
/-- The seating of the batch. -/
abbrev SeatedBy (Q : Seating.V) : Prop := if M.packed then ∃ Y, LaidOut L Y ∧ Q = Sharing.seating.V Y else Q = alone.V
include fit data format
theorem computes {G T} {told : Known} (admits : batch.admits L) (sub : whole.late.data ++ batch.layout L ⊆ b.data) (c : Classed ends)
    (prompted : ∀ n ∈ ends.prompted, Behind.data ends (floating ends n) ⊆ b.data) (listed : M.packed → SpansListed L ∧ DepthsListed)
    (short : Roll.Plainly Roll.short b.rules) (rules : ∀ [Mannered] x, b.rules.Hold x.W ↔ AllStated whole x ∧ ClientsHeard ends x ∧ told x)
    (out : ∀ [Mannered] Q (x : Both), SeatedBy L Q → Dated (ends.data ++ batch.layout L) x.W →
      (∀ j < ends.turns, ∀ o, Scored ends j Q.rows o x → G o ∧ (T o x.θ x.own ↔ ∀ z ∈ telling ends j, x.Zero z)) ∧
      ∀ number, Is x (rowDict ends) number (toldAt ends x.W) → let o : Model.Output.V :=
        ⟨"reveal", 0, Model.slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (Model.position.diff Q.apart) 0)]⟩
      G o ∧ (T o x.θ x.own ↔ told x)) : Declared (b := b) G T := fun filed named r n f m => by
  have z := S.frame
  refine (makes_seatings listed n).bind fun y _ le ⟨⟨P, A⟩, q⟩ => (gives_schedule admits sub prompted data P c A rules ?_ f
    (f.shaped fit (booked_named S.supported (by simp only [Bf16.Frame.ok] at z; simp; omega))) (by rw [f.plain]; exact ⟨rfl, rfl⟩) le (by simp [Cached])
    ⟨rfl, rfl, rfl, m⟩).mono
    fun _ _ le' h => let ⟨a, ⟨more, e, o⟩, u, v⟩ := h.scheduled; ⟨a, le.trans le', ⟨more, e, fun a i => (o a i).imp_right fun ⟨_, k⟩ => by simp [k]⟩, u, v,
      fun w g Θ t s F => have k := f.lodged fit s (format _ F); ⟨h.grids data k, (h.serves data k short · t), fun _ _ some ⟨W, p, q, v⟩ => ?_⟩⟩
  · rintro _ x _ d ⟨number, scored, s, rfl, i⟩; have := out _ x q (d.sub (ends_sub sub)); have each := s.iff (T := (T · x.θ x.own)) this.1
    simp only [forall_mem_cons, each.2, (this.2 _ i).2]; exact ⟨⟨(this.2 _ i).1, each.1⟩, and_comm⟩
  · obtain ⟨Θ', off, on, met, small, said⟩ := h.fulfils data k short ⟨W, p, q, fun a i => (v a i).imp_left (.imp_right (Rules.hold_append.1 · |>.1))⟩ some
    refine ⟨Θ', t.filled off fun y i => ⟨(a.tables y i).1, on y i, let ⟨x, j, l⟩ := mem_flatMap.1 i; (met x j).1 y l⟩, off, on, met,
      fun y i j => Slight.short (small y i fun l => ?_), said⟩
    obtain ⟨_, -, _, _, -, s⟩ := f.each y (m l); simp [s.plain] at j
omit fit data format in
theorem told_rules [Mannered] (c : Classed ends) (k : ShowsBits K place) (x : Both) : (K.on ends place behind).rules.Hold x.W ↔
    AllStated whole x ∧ ClientsHeard ends x ∧ x.Zero (Says.unveilBy ends (saidEx ends)) := let ⟨_, k, s⟩ := k; by
  refine .trans ?_ (told_parts (U := whole) (b := whole.late.toBranch) ⟨rfl, S.slots⟩ c differs_ends rfl k s)
  erw [Behind.laid, Behind.twofold, if_pos differs_ends]; rfl
theorem computes_alone (flat : M.packed = false) (all : M.unshown = [] ∧ M.terms.prompted = none)
    (same : b.rules = whole.late.rules ∧ whole.late.data ⊆ b.data) : Declared (b := b) (·.Good [Model.card]) (·.True [Model.card]) :=
  computes fit data format (L := fun _ _ _ => false) (admits_flat flat) (by simpa [Batch.layout, flat] using same.2) (by simp [Classed, all.2])
    (by simp [show ends.prompted = none from all.2]) (by simp [flat]) (same.1 ▸ Roll.Float.short_rules) (fun _ => 
    by rw [same.1]; exact plain_iff (U := whole) ⟨rfl, S.slots⟩ all.2)
    fun _ _ q _ => by
      rw [SeatedBy, if_neg (by simp [flat])] at q; subst q
      exact ⟨fun _ lt _ h => ⟨h.good lt, h.true_iff lt flat⟩, fun _ h => reveal_alone flat all ((plain_eq (E := ends) all.2).2.2 ▸ h)⟩
theorem computes_told_alone (flat : M.packed = false) (k : ShowsBits K place) (c : ∀ n ∈ M.terms.prompted, Behind.ok ends (Behind.floats whole n) whole.late.toBranch)
    (same : b.rules = (K.on ends place behind).rules ∧ behind.data ⊆ b.data) : Declared (b := b) (·.Good [Model.card]) (·.True [Model.card]) :=
  have c := classed_ends fun n m => ⟨_, c n m⟩
  computes fit data format (L := fun _ _ _ => false) (admits_flat flat) (by
      simpa [Batch.layout, flat] using show whole.late.data ⊆ _ from fun _ m => same.2 (by unfold behind; cases M.terms.prompted; exacts [m, mem_append_left _ m])) c
    (fun n e _ m => same.2 (by rw [behind, show M.terms.prompted = n from e]; exact mem_append_right _ m)) (by simp [flat])
    (same.1 ▸ Roll.Float.short_told k.choose_spec.1 (by
      unfold behind; cases M.terms.prompted; exacts [Roll.Float.short_rules, Roll.Float.short_behind Roll.Float.short_rules]))
    (fun _ => same.1 ▸ told_rules c k _) fun _ _ q _ => by
      rw [SeatedBy, if_neg (by simp [flat])] at q; subst q
      exact ⟨fun _ lt _ h => ⟨h.good lt, h.true_iff lt flat⟩, fun _ h => reveal_said flat h _ fun _ _ => toldAt_eq rfl⟩
variable (packed : M.packed) (admits : batch.admits L) (sub : whole.late.data ++ batch.layout L ⊆ b.data) (p : M.terms.prompted = none)
  (listed : SpansListed L ∧ DepthsListed)
include packed admits sub p listed
theorem computes_shared (all : M.unshown = []) (same : b.rules = whole.late.rules) : Declared (b := b) (·.Rowed) (·.Shared L) :=
  computes fit data format admits sub (by simp [Classed, p]) (by simp [show ends.prompted = none from p]) (fun _ => listed)
    (same ▸ Roll.Float.short_rules) (fun _ => by rw [same]; exact plain_iff (U := whole) ⟨rfl, S.slots⟩ p) fun _ _ q d => by
      obtain ⟨Y, -, rfl⟩ := (if_pos packed).mp q; have A := shared_ends packed admits d
      exact ⟨fun _ lt _ h => h.shared_iff A lt, fun _ h => unveil_shared A ⟨all, p⟩ ((plain_eq (E := ends) p).2.2 ▸ h)⟩
theorem computes_told_shared (k : ShowsBits K place) (same : b.rules = (K.on ends place whole.late.toBranch).rules) :
    Declared (b := b) (·.Rowed) (·.Shared L) :=
  have c : Classed ends := by simp [Classed, p]
  computes fit data format admits sub c (by simp [show ends.prompted = none from p]) (fun _ => listed)
    (same ▸ Roll.Float.short_told k.choose_spec.1 Roll.Float.short_rules) (fun _ => by rw [same, ← told_rules c k, behind, p]; rfl) fun _ _ q d => by
      obtain ⟨Y, -, rfl⟩ := (if_pos packed).mp q; have A := shared_ends packed admits d
      exact ⟨fun _ lt _ h => h.shared_iff A lt, fun _ h => reveal_shared A h _ fun e _ => by
        rw [← toldAt_eq (i := e ends.row) (Ix.val_one _), Function.update_eq_self]⟩
end Readable.Direct.Dy
