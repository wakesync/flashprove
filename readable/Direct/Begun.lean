-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What holds when a program starts: public arrays, committed words, the index. -/
import Direct.Argues
import KL.PicksLaid
import KL.HidesPad
noncomputable section
namespace Readable
open KL Function FlashProve FlashProve.Compiler Direct
variable {G : Ground prime} {σ : Leaves F} {ρ : Coins F} {now : ℕ}
section
variable {α ι : Type} (items : List α) (place : α → ℕ × List ℕ) (Fits : ι → Prop) (value : ι → α → Values)
/-- These leaves have the values of one case. -/
def oneOf : Props := (anyProps (items.map place) fun σ => ∃ a, Fits a ∧ ∀ q ∈ items, clip (place q).2 (σ (place q).1) = value a q).add ⟨[], items.map fun q => .shaped (place q).1 (place q).2⟩
variable {items place Fits value}
theorem oneOf_iff (cut : ∀ a q, clip (place q).2 (value a q) = value a q) : (oneOf items place Fits value).Holds G σ ρ now ↔ ∃ a, Fits a ∧ ∀ q ∈ items, σ (place q).1 = value a q := by
  rw [oneOf, Props.holds_add, anyProps_iff fun _ _ h => .imp fun _ => .imp_right fun k q m => (clip_congr (h _ (List.mem_map_of_mem m))).symm.trans (k q m)]
  exact ⟨fun ⟨⟨a, f, k⟩, _, s⟩ => ⟨a, f, fun q m => (s _ (List.mem_map_of_mem m)).symm.trans (k q m)⟩,
    fun ⟨a, f, k⟩ => ⟨⟨a, f, fun q m => by rw [k q m, cut]⟩, nofun, List.forall_mem_map.2 fun q m => by rw [Debt.Holds, k q m, cut]⟩⟩
theorem oneOf_ids : (oneOf items place Fits value).ids ⊆ items.map (place · |>.1) := fun i m =>
  (Props.ids_add.1 m).elim (fun m => by simpa using anyProps_ids.1 m) fun m => by simpa [Props.ids, Debt.ids, List.flatMap_map, eq_comm] using m
theorem oneOf_plain : .format ∉ (oneOf items place Fits value).debts := by simp [oneOf, anyProps, Props.add]
end
def valueOf (files : ℕ → ByteArray) (layout : Bool → Array ℕ) (q : ℕ × List ℕ × Main.Given) : Values := fun l => ((datumOf files layout q.2.2).val (tops q.2.1) l : ℤ)
theorem valueOf_cut (files layout q) : clip (tops q.2.1) (valueOf files layout q) = valueOf files layout q := funext fun l => by
  unfold clip valueOf Bridge.Datum.val; split_ifs with a b b <;> first | rfl | exact Int.cast_zero.symm | exact absurd b a
namespace Program
variable (P : Program) (files : ℕ → ByteArray) (Fits : (Bool → Array ℕ) → Prop) (kinds : Run.Kinds)
/-- **The listed arrays are those of the text**, at some layout. -/
def dataLaw : Law := ⟨{}, oneOf P.data (fun q => (q.1, tops q.2.1)) Fits (valueOf files)⟩
/-- **The drawn arrays come from one string.** -/
def drawnFact : Fact := .implies (P.drawn.map (·.1)) [] ⟨{}, oneOf P.drawn (fun q => (q.1, q.2.2.shape)) ⊤ fun raw : Raw => fun q => q.2.2.val (kinds.gen prime) (raw q.2.1)⟩
variable {P files Fits kinds}
theorem dataLaw_iff : (P.dataLaw files Fits).gives.Holds G σ ρ now ↔ ∃ layout, Fits layout ∧ ∀ q ∈ P.data, σ q.1 = valueOf files layout q := oneOf_iff (valueOf_cut files)
theorem drawnFact_iff : (P.drawnFact kinds).Says G σ ρ ↔ ∃ raw : Raw, ∀ q ∈ P.drawn, σ q.1 = q.2.2.val (kinds.gen prime) (raw q.2.1) :=
  ⟨fun h => ((oneOf_iff fun _ _ => clip_clip ..).1 (h σ 0 0 (fun _ _ => rfl) nofun ⟨nofun, nofun⟩)).imp fun _ => And.right,
    fun ⟨raw, h⟩ _ _ _ e _ _ => (oneOf_iff fun _ _ => clip_clip ..).2 ⟨raw, trivial, fun q m => (e _ (List.mem_map_of_mem m)).trans (h q m)⟩⟩
theorem drawnFact_true (apart : (P.drawn.map (·.1)).Nodup) (G : Ground prime) (gen : G.gen = kinds.gen prime) (raw data) : (P.drawnFact kinds).Says G (make G raw P.drawn data) 0 :=
  drawnFact_iff.2 ⟨raw, fun _ m => gen ▸ make_new apart m⟩
theorem lookup_kept {β γ : Type} {f : ℕ × β → Option (ℕ × γ)} (same : ∀ q, ∀ y ∈ f q, y.1 = q.1) : ∀ {l : List (ℕ × β)}, (l.map (·.1)).Nodup → ∀ q ∈ l, (l.filterMap f).lookup q.1 = (f q).map (·.2) := fun {l} n q m => by
  cases e : f q
  · exact List.lookup_eq_none_iff.2 fun y u => let ⟨x, a, b⟩ := List.mem_filterMap.1 u
      bne_iff_ne.2 fun k => by cases List.inj_on_of_nodup_map n m a (k.trans (same x y b)); cases e.symm.trans b
  · rw [← same q _ e]
    refine lookup_of_mem ?_ (List.mem_filterMap.2 ⟨q, m, e⟩)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at n ⊢
    exact n.filterMap _ fun a a' k b u b' v => by rwa [same _ _ u, same _ _ v]
/-- The law is true at the papers' data, with the lists of this layout and data under other numbers in front. -/
theorem data_true (apart : (P.data.map (·.1)).Nodup) {part : KL.Part} (shapes : ∀ q ∈ P.shapes, part.data.lookup q.1 = some q.2) (layout : Bool → Array ℕ) {more : Klv.Data}
    (lists : ∀ q ∈ P.data, more.lookup q.1 = (P.lists.lookup q.1).map fun x => .pick (layout x.1)) : ∀ q ∈ P.data, Klv.Data.leaves (more ++ P.listed files) part q.1 = valueOf files layout q := fun q m => by
  have : (Bridge.listed (more ++ P.listed files)).lookup q.1 = some (datumOf files layout q.2.2) := by
    have k (D : Klv.Data) : (Bridge.listed D).lookup q.1 = (D.lookup q.1).map Bridge.own := by
      induction D with
      | nil => rfl
      | cons x D ih => obtain ⟨a, b⟩ := x; simp only [Bridge.listed, List.map_cons, List.lookup_cons] at ih ⊢; split; exacts [rfl, ih]
    rw [k, List.lookup_append, lists q m, Program.lists, listed, lookup_kept (by rintro ⟨_, _, _ | _ | _ | _ | _⟩ _ ⟨⟩ <;> rfl) apart q m, lookup_kept (by rintro ⟨_, _, _ | _ | _ | _ | _⟩ _ ⟨⟩ <;> rfl) apart q m]
    rcases q with ⟨_, _, _ | _ | _ | _ | _⟩ <;> rfl
  rw [Bridge.pub_leaves _ _ _ _ (Maps.publicOf_at this), shapes _ (List.mem_map_of_mem m)]; rfl
end Program

variable (G σ) in
/-- **A committed word**: the points part its list, and the secret is what lies past the tails of its value. -/
structure Stacked (O : Word) (tail secret : ℕ) : Prop where
  outside : outsideF G.pt (σ O.f) (σ O.z) O.rows O.code
  secret : σ secret = clip [O.code.len - tail - 1, O.rows - 1] fun l => valueF G.pt (σ O.f) (σ O.ans) (σ O.z) O.rows O.code ((tail + l.headD 0) :: l.tail)
theorem past_iff {a b tail g w} : (equal (leaf w [⟨a, 0⟩, ⟨b, 1⟩]) [one (.leaf g, [shift tail ⟨a, 0⟩, var ⟨b, 1⟩])]).Holds σ ρ now ↔ ∀ c ≤ a, ∀ r ≤ b, σ w [c, r] = σ g [tail + c, r] := by
  refine Iff.trans (b := ∀ e, Ok e → σ w [e ⟨a, 0⟩, e ⟨b, 1⟩] = σ g [tail + e ⟨a, 0⟩, e ⟨b, 1⟩]) (by simp [holds_equal, RulesKit.all_ext]) ⟨fun h c u r v => ?_, fun h e k => h _ (k _) _ (k _)⟩
  simpa [envAt] using h (envAt [⟨a, 0⟩, ⟨b, 1⟩] [c, r]) (ok_envAt (In.pair u v))
theorem Stacked.of {O : Word} {tail w g} (a : (Fact.outside O.f O.z O.rows O.code).Says G σ ρ) (b : (Fact.isValue g O).Says G σ ρ) (c : clip [O.code.len - tail - 1, O.rows - 1] (σ w) = σ w)
    (d : (equal (leaf w [⟨O.code.len - tail - 1, 0⟩, ⟨O.rows - 1, 1⟩]) [one (.leaf g, [shift tail ⟨O.code.len - tail - 1, 0⟩, var ⟨O.rows - 1, 1⟩])]).Holds σ ρ now) : Stacked G σ O tail w :=
  ⟨a, c.symm.trans (clip_congr fun l m => by obtain ⟨x, u, y, v, rfl⟩ := In.two m; exact (past_iff.1 d x u y v).trans (congrFun b _))⟩
theorem Stacked.row {O tail s r w} (h : Stacked G σ O tail s) (exact : O.code.exact) (skip : O.code.skip ≤ tail) (hr : r < O.rows) (hw : rowF G.pt w (σ O.f) (σ O.ans) (σ O.z) r O.code)
    {c} (hc : tail + c < O.code.len) : σ s [c, r] = w (tail + c) := by
  rw [h.secret, clip_in _ (In.pair (by omega) (by omega))]; exact (h.outside r hr _ _ _ hw (value_row exact hr hw) _ hc (by omega)).symm
variable (G σ) in
/-- **The errors in the index's word** are as a key grants. -/
def Indexing (x : ℕ × KL.Code) : Prop := Public.Near G.pt (σ indexErrors) (σ indexZ) x.1 x.2
theorem indexing {x : ℕ × KL.Code} (_ : x.2.johnson ∧ x.2.skip = 0) (_ : σ dom = domLeaf G) (h : ∀ f ∈ (keyFacts x).take 3, f.Says G σ ρ) :
    Indexing G σ x := by
  have e : σ indexNought = valueF G.pt (σ indexErrors) (σ indexNought) (σ indexZ) x.1 x.2 := h _ (.tail _ (.head _))
  have nil : σ indexNought = 0 := funext fun l => by
    by_cases m : In l [x.2.len - 1, x.1 - 1]; swap; · exact (congrFun e l).trans (if_neg m)
    obtain ⟨a, u, b, v, rfl⟩ := In.two m
    simpa [envAt] using RulesKit.holds_zero.1 ((h _ (.tail _ (.tail _ (.head _))) σ 0 0 (fun _ _ => rfl) nofun ⟨nofun, nofun⟩).1 _ (.head _))
      (envAt [⟨x.2.len - 1, 0⟩, ⟨x.1 - 1, 1⟩] [a, b]) (ok_envAt (In.pair u v))
  exact ⟨h _ (.head _), by rw [nil] at e; exact e.symm⟩
end Readable
