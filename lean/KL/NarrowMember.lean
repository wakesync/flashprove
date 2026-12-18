-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowMember.lean: a member of a spec has words for all lines of its frame. -/
import KL.NarrowBack
namespace KL.Narrow
open Spec
open Dsl (Value Model)
open Eval (Admits AdmitsLayers)
/-- A stack of layers has this depth. -/
def Deep : Value → ℕ → Prop | .list l, n => l.length = n | .times _ low high _ _, n => low ≤ n ∧ n ≤ high | _, _ => False
theorem stacked {σ ts} : ∀ {s : Value}, AdmitsLayers σ s ts → ∃ a ∈ s.alternatives, Deep a ts.length ∧ ∀ i (h : i < ts.length), Admits σ (layerAt a i) ts[i]
  | .choice a b, h => h.elim (fun h => (stacked h).imp fun _ => .imp_left (List.mem_append_left _)) fun h => (stacked h).imp fun _ => .imp_left (List.mem_append_right _)
  | .list l, h => have h := items_admit h; have e : l.length = ts.length := by simpa using h.length_eq
    ⟨_, .head _, e, fun i k => by simpa [layerAt, e, k] using h.get (i := i) (by simpa [e]) k⟩
  | .times .., h => ⟨_, .head _, by obtain ⟨h, -⟩ := h; rw [Admits] at h; obtain ⟨n, e, r⟩ := h; obtain rfl := Int.natCast_inj.1 (int_of_isAll e); exact ⟨r.1, r.2.1⟩,
    fun i k => h.2 (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem k))⟩
section
variable (levers : Tools) (w : Tensors) (X : Scope) (σ : String → Value)
/-- The view shows a value that s admits. Variables other than sizes may differ from σ. -/
def Meets (s : Value) (v : View) : Prop := ∃ τ t, (∀ x step, X.roles.lookup x = some (.word step) → τ x = σ x) ∧ Admits τ s t ∧ Shows levers w X τ default v t
/-- **The words hold a model that this family admits.** -/
structure Host.Shows (H : Host) (m : Model) (depth : ℕ) : Prop where
  on : H.on.val w = 1
  live : ∀ i (h : i < H.places.length), if i < depth then H.places[i].1.val w = 1 else H.places[i].1.val w = 0 ∧ Dead w H.places[i].2
  layers : ∃ s ∈ m.layers.alternatives, Deep s depth ∧ ∀ i (h : i < H.places.length), i < depth → Meets levers w X σ (layerAt s i) H.places[i].2
  ends : ∀ q ∈ H.ends, Meets levers w X σ ((m.field q.1).inLayer depth) q.2
end
mutual
theorem inLayer_eq {i} : ∀ s : Value, (∀ p ∈ s.parts, ¬p matches .byLayer _) → s.inLayer i = s
  | .node _ l, h => congrArg _ (inFields_eq l fun p m => h p (.tail _ m)) | .list l, h => congrArg _ (inItems_eq l fun p m => h p (.tail _ m))
  | .choice a b, h => congrArg₂ _ (inLayer_eq a fun p m => h p (.tail _ (List.mem_append_left _ m))) (inLayer_eq b fun p m => h p (.tail _ (List.mem_append_right _ m)))
  | .times _ _ _ _ a, h | .once _ a, h => congrArg _ (inLayer_eq a fun p m => h p (.tail _ m)) | .byLayer _, h => absurd rfl (h _ (.head _))
  | .atom _, _ | .size .., _ | .upTo .., _ | .secret, _ | .automaton .., _ => rfl
theorem inItems_eq {i} : ∀ l, (∀ p ∈ Value.partsOfItems l, ¬p matches .byLayer _) → (Value.inLayer i (.list l)).items = l
  | [], _ => rfl | a :: l, h => congrArg₂ _ (inLayer_eq a fun p m => h p (List.mem_append_left _ m)) (inItems_eq l fun p m => h p (List.mem_append_right _ m))
theorem inFields_eq {i} : ∀ l, (∀ p ∈ Value.partsOfFields l, ¬p matches .byLayer _) → (match Value.inLayer i (.node "" l) with | .node _ l => l | _ => []) = l
  | [], _ => rfl | (k, a) :: l, h => congrArg₂ (fun x y => (k, x) :: y) (inLayer_eq a fun p m => h p (List.mem_append_left _ m)) (inFields_eq l fun p m => h p (List.mem_append_right _ m))
end
variable {levers : Tools} {w : Tensors} {V : String → ℕ} {X : Scope} {σ : String → Value} {g : Gate} {H : Host} {path : String} {m : Model} {n : ℕ}
local notation "Gi" => Gives levers w V
local notation "Se" => Serves levers w V
theorem of_lookup {α} {l : List (String × α)} {k v} (e : l.lookup k = some v) : (k, v) ∈ l := by obtain ⟨s, t, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp
theorem place_sub {P q} (h : Every P H.view) (k : q ∈ H.places) : Every P q.2 := (h.sub (.head _)).sub (List.mem_map_of_mem k)
theorem end_sub {q} (k : q ∈ H.ends) : q.2 ∈ H.view.subs := .tail _ (List.mem_map_of_mem k)
theorem pp (p : pathy path) {x z : String} : pathy (toString path ++ x ++ z) := pathy_append (pathy_append p)
theorem family_path {j : ℕ} : pathy s!"{top}/f{j}" := pathy_append (by decide +kernel)
attribute [local irreducible] pathy
section
variable (np : X.probe = false) (c : Calm levers H.view) (y : Every (·.plain) H.view)
include np c y
theorem stack_off {s} (p : pathy path) : Se False (Off · g H.view) (stack X H s g path) := by
  have ends {a b} : Gi (busy H a g ++ idle H b g) (Off · g H.view) := .plain fun u _ z => List.forall_mem_append.2 ⟨by
    unfold busy; split; exacts [nofun, List.forall_mem_map.2 fun _ _ => z.shut.append], List.forall_mem_map.2 fun q k => ((z.sub (.head _)).enter (y.sub (.head _)) (List.mem_of_getElem? (Option.mem_toList.1 k))).shut⟩
  unfold stack; split <;> (try split) <;> try exact .refuse
  · exact .parts ends fun q k => have k := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx k)).2; .whole ((run_off np (place_sub c k) (place_sub y k) (pp p)).mono fun _ _ z => (z.sub (.head _)).sub (List.mem_map_of_mem k))
  · exact .parts ends fun q k => have k := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx k); .whole ((run_off np (place_sub c k) (place_sub y k) (pp p)).mono fun _ _ z => (z.sub (.head _)).enter (y.sub (.head _)) k)
theorem field_off {key s} (p : pathy path) : Se False (Off · g H.view) (field X H key s g path) := by
  unfold field; split
  · split_ifs; swap; · exact stack_off np c y p
    exact pick_off (List.forall_mem_map.2 fun _ _ => by exact pp p) (fun _ _ => (stack_off np c y (pp p)).mono fun _ _ z => .inl (.own z)) (fun _ => Off.shut) (fun _ _ => stack_off np c y (pp p)) .refuse
  split; swap; · exact .refuse
  split; exacts [.refuse, have k := end_sub (of_lookup ‹_›); .whole ((run_off np (c.sub k) (y.sub k) p).mono fun _ _ z => z.sub k)]
theorem fields_off : Se False (Off · g H.view) (fields X H m g) := by
  unfold fields; dsimp only; split; exacts [.parts .nil fun q _ => field_off np c y (pp family_path), .refuse]
variable (vars : ∀ x step (n : ℕ), X.roles.lookup x = some (.word step) → σ x = .int n → V (X.named x) = n / step) (h : H.Shows levers w X σ m n)
include vars
omit c y in
theorem whole_on {s v} (c : Calm levers v) (y : Every (·.plain) v) (p : pathy path) (h : Meets levers w X σ s v) : Se True (On · g) (whole X s v g path) :=
  let ⟨_, _, e, a, h⟩ := h; .whole (run_on np (fun x k n r z => vars x k n r (e x k r ▸ z)) c y p h (by simp [default, Admits, Eval.ItemsAdmit]) a)
include h
theorem stack_on {s} (p : pathy path) (deep : Deep s n) (k : ∀ i (h : i < H.places.length), i < n → Meets levers w X σ (layerAt s i) H.places[i].2) : Se True (On · g) (stack X H s g path) := by
  have val {u i} (e : Cousins u w) (lt : i < H.places.length) : H.places[i].1.val u = H.places[i].1.val w := Word.cousin ((y.sub (.head _)).case (List.getElem_mem lt)).1 e
  have ends {a b} (r : a ≤ n ∧ n ≤ b) : Gi (busy H a g ++ idle H b g) (On · g) := .plain fun u e z => List.forall_mem_append.2 ⟨by
    unfold busy; split; · nofun
    refine List.forall_mem_map.2 fun _ k => .last ?_; obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (Option.mem_toList.1 k); have := h.live _ lt
    rw [if_pos (by omega)] at this; rw [val_not, val e lt, this, sub_self], List.forall_mem_map.2 fun q k => ⟨_, last_enter, by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (Option.mem_toList.1 k); have := h.live _ lt; rw [if_neg (by omega)] at this; rw [val e lt, this.1]⟩⟩
  unfold stack; split <;> (try split) <;> try exact .refuse
  · obtain rfl : _ = n := deep; refine .parts (ends ⟨le_rfl, le_rfl⟩) fun ⟨q, i⟩ z => ?_
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 z); have lt := lt; rw [List.length_zip, lt_min_iff] at lt
    have := k i lt.2 lt.1; simp only [layerAt, List.getD_eq_getElem _ _ lt.1] at this; rw [List.getElem_zip]
    exact whole_on np vars (place_sub c (List.getElem_mem _)) (place_sub y (List.getElem_mem _)) (pp p) this
  refine .parts (ends deep) fun ⟨q, i⟩ z => ?_
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 z); have lt := lt; rw [List.length_take, lt_min_iff] at lt
  rw [List.getElem_take]; have l := h.live i lt.2; have c := place_sub c (List.getElem_mem lt.2); have y := place_sub y (List.getElem_mem lt.2); split at l
  · exact (whole_on np vars c y (pp p) (k i lt.2 ‹_›)).mono fun _ e z => z.entered ((val e _).trans l)
  · exact .whole ((run_off np c y (pp p)).mono fun _ e _ => .inr ⟨⟨_, last_enter, (val e _).trans l.1⟩, l.2.cousin y e⟩)
theorem field_on {q : String × Value} (p : pathy path) (is : m.field q.1 = q.2) : Se True (On · g) (field X H q.1 q.2 g path) := by
  unfold field; split
  · rename_i e; obtain ⟨s, a, deep, l⟩ := h.layers; rw [Model.layers, ← e, is] at a; split_ifs; swap
    · obtain rfl : s = q.2 := by revert a; cases e : q.2 <;> simp_all [Value.alternatives]
      exact stack_on np c y vars h p deep l
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem a
    exact pick_on (List.forall_mem_map.2 fun _ _ => by exact pp p) (fun _ _ => (stack_off np c y (pp p)).mono fun _ _ z => .inl (.own z)) (List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt) : (_, j) ∈ _))
      fun _ => stack_on np c y vars h (pp p) deep l
  split; swap; · exact .refuse
  split; · exact .refuse
  rename_i e no; have k := of_lookup e; have := h.ends _ k
  rw [is, inLayer_eq _ fun x a b => no (List.any_eq_true.2 ⟨x, a, by cases x <;> first | rfl | contradiction⟩)] at this
  exact whole_on np vars (c.sub (end_sub k)) (y.sub (end_sub k)) p this
theorem fields_on : Se True (On · g) (fields X H m g) := by
  unfold fields; dsimp only; split; swap; · exact .refuse
  rename_i one; refine .parts .nil fun q k => field_on np c y vars h (pp family_path) ?_
  obtain ⟨x, z⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨q, k, by simp⟩ : (m.fields.lookup q.1).isSome)
  exact (congrArg (Option.getD · _) z).trans (congrArg (·.2) (List.inj_on_of_nodup_map one.1 (of_lookup z) k rfl) :)
end
theorem named_inj {x y} (h : X.named x = X.named y) : x = y := (String.append_right_inj _).1 h
/-- **A member has words, and its lines have advice.** The words lie in place of what w has under their names. -/
theorem member_fills {a b families lines j} (gated : ∀ L ∈ levers.all, L.Gated) (c : compile (a ++ H :: b) families = .ok lines) (t : tidy levers (a ++ H :: b) families) (calm : ∀ G ∈ a ++ H :: b, Calm levers G.view)
    (mem : (m, j) ∈ families.zipIdx 1) (scheme : m.scheme = H.scheme) (h : H.Shows levers w (scope H j m) σ m n) (off : ∀ G ∈ a ++ b, G.on.val w = 0 ∧ Dead w G.view) (small : ∀ i k x, 2 * |w i k x| < prime) :
    ∃ u, (Cousins u w ∧ (∀ i k x, 2 * |u i k x| < prime) ∧ ∀ i k x, u i k x ≠ w i k x → i = 0 ∧ k ∈ names lines ∧ x = [0]) ∧
      Fills (Keyed (more levers.all lines).keys) fun W => Spec.Based (more levers.all lines).data W → W.weights = u → (more levers.all lines).rules.Hold W := by
  classical
  obtain ⟨views, t⟩ := of_decide_eq_true t; obtain ⟨raw, e, t⟩ := (Option.any_eq_true ..).1 t; obtain ⟨wd, found, keys⟩ := of_decide_eq_true t
  replace e : rawLines (a ++ H :: b) families = .ok raw := by revert e; cases rawLines _ _ <;> simp [Except.toOption]
  replace views G k := of_decide_eq_true (List.all_eq_true.1 views G k)
  obtain ⟨rfl, ok, one⟩ : lines = raw.eraseDups ∧ raw.eraseDups.all (·.ok) ∧ (names raw.eraseDups).Nodup := by
    unfold compile at c; rw [e] at c; revert c; generalize List.forM (m := Except _) (families.zipIdx 1) _ = r; cases r; · nofun
    simp only [bind, Except.bind, need]; split_ifs with k; swap; · nofun
    rintro ⟨⟩; exact ⟨rfl, of_decide_eq_true k⟩
  let X := scope H j m
  let V (name : String) : ℕ := if k : ∃ x, X.named x = name then (σ k.choose).number / (match X.roles.lookup k.choose with | some (.word step) => step | _ => 1) else 0
  have vars x step (n : ℕ) (r : X.roles.lookup x = some (.word step)) (z : σ x = .int n) : V (X.named x) = n / step := by
    have k : ∃ y, X.named y = X.named x := ⟨x, rfl⟩; simp only [V, dif_pos k, named_inj k.choose_spec, r, z]; rfl
  have all : Serves levers w V False (fun _ => True) (rawLines (a ++ H :: b) families) := .parts .nil fun ⟨G, k⟩ z => by
    have z := List.fst_mem_of_mem_zipIdx z; have y := views G z; have val u (e : Cousins u w) := Word.cousin y.1 e
    have p : ∀ q ∈ ((families.zipIdx 1).filter (·.1.scheme = G.scheme)).map fun q => ((q.1, scope G q.2 q.1), s!"{top}/c{k}/p{q.2}"), pathy q.2 := List.forall_mem_map.2 fun _ _ => pathy_append (pathy_append (pathy_append (by decide +kernel)))
    have no g : ∀ q ∈ ((families.zipIdx 1).filter (·.1.scheme = G.scheme)).map fun q => ((q.1, scope G q.2 q.1), s!"{top}/c{k}/p{q.2}"), Serves levers w V False (Off · g G.view) (fields q.1.2 G q.1.1 g) :=
      List.forall_mem_map.2 fun _ _ => fields_off rfl (calm G z) (.of y.2)
    by_cases same : G = H
    · subst same
      have := (pick_on (g := [G.on]) (none := .ok [.off [G.on]]) (try' := fun q : Model × Scope => fields q.2 G q.1) p (fun q k => (no _ q k).mono fun _ _ z => .inl (.own z)) (List.mem_map_of_mem (List.mem_filter.2 ⟨mem, decide_eq_true scheme⟩))
        fun _ => fields_on rfl (calm G z) (.of y.2) vars h).mono (G' := fun _ => True) fun u e _ => List.forall_mem_singleton.2 ((val u e).trans h.on)
      unfold hosted; revert this; cases pick ..; exacts [nofun, id]
    have o := off G (by simpa [same] using z)
    exact (pick_off (g := [G.on]) (none := .ok [.off [G.on]]) (try' := fun q : Model × Scope => fields q.2 G q.1) p (fun q k => (no _ q k).mono fun _ _ z => .inl (.own z)) (fun _ => Off.shut) (no _) (Gives.plain fun _ _ z => List.forall_mem_singleton.2 (Off.shut z))).mono
      fun u e _ => .inr ⟨⟨_, .head _, (val u e).trans o.1⟩, o.2.cousin (.of y.2) e⟩
  rw [e] at all; obtain ⟨u, k, met, ranged⟩ := Gives.laid all wd one small
  exact ⟨u, ⟨k.1, k.2.1, fun i x l z => (k.2.2 i x l z).imp_right (.imp_left fun m => mem_names.2 ((mem_names.1 m).imp fun _ => .imp fun _ => List.mem_eraseDups.2))⟩,
    met_fills gated (fun x m => ⟨List.all_eq_true.1 ok x m, List.all_eq_true.1 found x (List.mem_eraseDups.1 m)⟩) keys (fun x m => met x (List.mem_eraseDups.1 m)) fun _ _ _ m => ranged _ _ _ (List.mem_eraseDups.1 m)⟩
end KL.Narrow
