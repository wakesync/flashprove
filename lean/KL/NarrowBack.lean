-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowBack.lean: what a spec admits meets the lines that are made from it. -/
import KL.NarrowGives
namespace KL.Narrow
open Spec
open Dsl (Value Model)
open Eval (Admits ItemsAdmit FieldsAdmit IsConstant)
inductive Every (P : View → Prop) : View → Prop | mk {v} : P v → (∀ x ∈ v.subs, Every P x) → Every P v
theorem Every.of {p} : ∀ {d v}, View.every p d v → Every (p ·) v
  | _ + 1, _, h => have h := of_decide_eq_true h; ⟨h.1, fun x m => of (List.all_eq_true.1 h.2 x m)⟩
theorem Every.here {P v} (h : Every P v) : P v := by cases h; assumption
theorem Every.sub {P v x} (h : Every P v) (m : x ∈ v.subs) : Every P x := by cases h; solve_by_elim
theorem Every.imp₂ {P Q R : View → Prop} {v} (k : ∀ v, P v → Q v → R v) (h : Every P v) (h' : Every Q v) : Every R v := by induction h with | mk a _ ih => exact ⟨k _ a h'.here, fun x m => ih x m (h'.sub m)⟩
theorem Word.cousin {x : Word} {u w} (h : x.hosted) (c : Cousins u w) : x.val u = x.val w := x.ex.val_congr _ fun n m => c _ _ (of_decide_eq_true h n m)
theorem Every.case {l q} (h : Every (·.plain) (.cases l)) (m : q ∈ l) : q.1.hosted ∧ (q.1.shown.startsWith "mask/" → q.1.switch) ∧ (q.1.leads → stays q.1) := of_decide_eq_true h.here q m
section
variable (levers : Tools) (w : Tensors)
/-- Lines of free places ask nothing behind a shut gate. -/
def Calm : View → Prop := Every fun | .free takes => ∀ up s g path l, takes up s g path = .ok l → ∀ u, Shut u g → ∀ x ∈ l, x.Met levers u | _ => True
/-- All switches in it are off. -/
def Dead : View → Prop := Every fun | .cases l => ∀ q ∈ l, q.1.switch → q.1.val w = 0 | _ => True
/-- Both, the second under a condition. -/
def Still (z : Prop) : View → Prop := Every fun | .free takes => ∀ up s g path l, takes up s g path = .ok l → ∀ u, Shut u g → ∀ x ∈ l, x.Met levers u | .cases l => z → ∀ q ∈ l, q.1.switch → q.1.val w = 0 | _ => True
theorem Still.calm {levers w z v} (h : Still levers w z v) : Calm levers v := Every.imp₂ (fun v a _ => by cases v <;> first | exact a | trivial) h h
theorem Still.dead {levers w v} (h : Still levers w True v) : Dead w v := Every.imp₂ (fun v a _ => by cases v <;> first | exact a trivial | trivial) h h
def Firm (g : Gate) : Prop := ∃ b ∈ g, stays b ∧ b.val w = 0
def Off (g : Gate) (v : View) : Prop := Firm w g ∨ Shut w g ∧ Dead w v
variable (X : Scope) (σ : String → Value)
/-- **The value t, in the constructor up, is what the words w hold under a view**, and they hold nothing else. -/
inductive Shows : (up : Value) → View → Value → Prop
  | atom {up t} : Shows up (.atom t) t
  | node {up name fields ts} : fields.map (·.1) = ts.map (·.1) → (∀ q ∈ fields.zip ts, Shows (.node name ts) q.1.2 q.2.2) → Shows up (.node name fields) (.node name ts)
  | list {up items ts} : items.length = ts.length → (∀ n, ¬IsConstant n (.list ts)) → (∀ q ∈ items.zip ts, Shows up q.1 q.2) → Shows up (.list items) (.list ts)
  | count {up} {c : Count} {n : ℕ} : c.Is w n → c.makes n → Shows up (.count c) (.int n)
  | cases {up a q b t} : q.1.val w = 1 → Shows up q.2 t → (∀ x ∈ a ++ b, x.1.val w = 0 ∧ (x.1.leads ∨ Dead w x.2)) → Shows up (.cases (a ++ q :: b)) t
  | free {up takes t} : (∀ o s g path, Admits σ o up → Admits σ s t → match takes o s g path with | .error e => e.1 = true | .ok l => ∀ u, Cousins u w → On u g → ∀ x ∈ l, x.Met levers u) → Shows up (.free takes) t
  | once {up home v t} : (∀ x h, X.roles.lookup x = some (.home h) → h ≠ home → h.toList.dropLast = home.toList.dropLast → σ x ≠ t) → Shows up v t → Shows up (.once home v) t
end
variable {levers : Tools} {w u : Tensors} {V : String → ℕ} {X : Scope} {σ : String → Value} {g : Gate} {h : Word} {v : View}
local notation "Gi" => Gives levers w V
local notation "Se" => Serves levers w V
theorem last_enter : h ∈ enter g h := by unfold enter; split <;> simp
theorem Firm.shut (a : Firm w g) : Shut w g := a.imp fun _ => .imp_right And.right
theorem Firm.enter (a : Firm w g) : Firm w (enter g h) := a.imp fun b ⟨m, k⟩ => ⟨by
  unfold Narrow.enter; split <;> refine List.mem_append_left _ ?_; exacts [List.mem_filter.2 ⟨m, k.1⟩, m], k⟩
theorem Off.shut (a : Off w g v) : Shut w g := a.elim Firm.shut And.left
theorem Off.sub {x} (a : Off w g v) (m : x ∈ v.subs) : Off w g x := a.imp_right (.imp_right (·.sub m))
theorem Shut.append (a : Shut w g) {l} : Shut w (g ++ l) := a.imp fun _ => .imp_left (List.mem_append_left _)
theorem Shut.last (z : h.val w = 0) : Shut w (g ++ [h]) := ⟨h, by simp, z⟩
theorem Off.enter {l q} (a : Off w g (.cases l)) (y : Every (·.plain) (.cases l)) (m : q ∈ l) : Off w (enter g q.1) q.2 := a.imp Firm.enter fun a => ⟨if c : q.1.shown.startsWith "mask/" then ⟨_, last_enter, a.2.here q m ((y.case m).2.1 c)⟩ else by
  rw [Narrow.enter, if_neg c]; exact a.1.append, a.2.sub (List.mem_map_of_mem m)⟩
theorem On.entered (a : On w g) (b : h.val w = 1) : On w (enter g h) := by
  unfold Narrow.enter; split <;> refine List.forall_mem_append.2 ⟨?_, List.forall_mem_singleton.2 b⟩; exacts [fun x m => a x (List.mem_filter.1 m).1, a]
theorem Firm.own {n : String} (a : n.startsWith top ∧ w 0 n [0] = 0) : Firm w [own n] := ⟨_, .head _, decide_eq_true (.inl a.1), a.2⟩
theorem Dead.cousin (p : Every (·.plain) v) (c : Cousins u w) (d : Dead w v) : Dead u v := Every.imp₂ (fun v p d => by
  cases v <;> try trivial
  exact fun q m k => (Word.cousin (of_decide_eq_true p q m).1 c).trans (d q m k)) p d
theorem val_not : h.not.val w = 1 - h.val w := Ex.val_sub ..

/-! ## Behind a shut gate -/
theorem counted_off (np : X.probe = false) {c s path} : Se False (Shut · g) (counted X c s g path) := by
  have b {l h s} : Gi (Count.bounded c l h s g) (Shut · g) := .plain fun u _ z x m => by
    unfold Count.bounded at m; split at m <;> simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at m
    exacts [by obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := m <;> exact z.append, m.2 ▸ .inl z]
  have k {l h s n} : Gi (Count.worded c l h s g n) (Shut · g) := .plain fun u _ z => List.forall_mem_cons.2 ⟨trivial, List.forall_mem_singleton.2 (.inl z)⟩
  unfold counted; simp only [np]; split <;> (try split_ifs) <;> first | exact .refuse | exact .apart id | exact b | exact k | contradiction | exact Gives.plain fun u _ z => List.forall_mem_singleton.2 (.inl z)
/-- The cases of a view, each under its gate. -/
theorem tried_serves {sure G} {l : List ((Word × View) × ℕ)} {f : (Word × View) × ℕ → Tried} {last : Tried} {p y} (some : sure → ∃ q ∈ l, Se True G (f q)) (h : ∀ q ∈ l, Se True G (f q) ∨ Se False G (f q) ∧ ∀ u, Cousins u w → G u → Shut u (enter g q.1.1)) :
    Se sure G (do let tried ← l.mapM fun q => (soft (f q)).map (q.1.1, ·); if tried.all (·.2.isNone) then last *> apart p y else pure (tried.flatMap fun q => q.2.getD [.off (enter g q.1)])) := by
  obtain ⟨e, z, a, -, y⟩ | ⟨r, z, y⟩ := mapM_cases (f := fun q => (soft (f q)).map (q.1.1, ·)) l <;> rw [z]; · exact fun _ => (soft_cases _).1 _ y
  show Se sure G (if _ then _ else _); split
  · have no (s : sure) : False := by
      obtain ⟨q, m, k⟩ := some s; obtain ⟨b, m, y⟩ := forall₂_left y q m
      obtain ⟨l, -, rfl⟩ | ⟨⟨e, x⟩, -⟩ := (soft_cases _).2 _ y; exacts [Bool.noConfusion (List.all_eq_true.1 ‹_› _ m), Bool.noConfusion ((x ▸ k :) trivial)]
    cases last <;> exact (absurd · no)
  refine Gives.flatMap fun b m => ?_; obtain ⟨q, n, y⟩ := forall₂_right y b m
  obtain ⟨l, x, rfl⟩ | ⟨⟨e, x⟩, rfl⟩ := (soft_cases _).2 _ y <;> obtain k | k := x ▸ h q n; exacts [k, k.1, Bool.noConfusion (k trivial), Gives.plain fun u c z => List.forall_mem_singleton.2 (k.2 u c z)]
theorem run_off (np : X.probe = false) {d} : ∀ {o s v g path}, Calm levers v → Every (·.plain) v → pathy path → Se False (Off · g v) (run X d o s v g path) := by
  induction d with | zero => exact fun _ _ _ => nofun | succ d ih => ?_
  intro o s v g path c y p
  have among : Se False (Off · g v) (pick (s.alternatives.zipIdx.map fun q => (q, s!"{path}/p{q.2}")) (fun q g => run X d o q.1 v g s!"{path}/a{q.2}") g (apart path s!"{s.gist} isn't offered")) :=
    pick_off (List.forall_mem_map.2 fun _ _ => pathy_append (pathy_append p)) (fun q _ => (ih c y (pathy_append (pathy_append p))).mono fun _ _ z => .inl (.own z)) (fun _ => Off.shut) (fun q _ => ih c y (pathy_append (pathy_append p))) nofun
  have free {takes} (e : v = .free takes) : Se False (Off · g v) (takes o s g path) := by
    subst e; cases e : takes o s g path; exacts [nofun, Gives.plain fun u _ z => c.here _ _ _ _ _ e u z.shut]
  have sub {o s x path} (m : x ∈ v.subs) (p : pathy path) : Se False (Off · g v) (run X d o s x g path) := (ih (c.sub m) (y.sub m) p).mono fun _ _ z => z.sub m
  rw [run.eq_def]; dsimp only; split
  · exact tried_serves nofun fun q m => have m := List.fst_mem_of_mem_zipIdx m
      .inr ⟨(ih (c.sub (List.mem_map_of_mem m)) (y.sub (List.mem_map_of_mem m)) (pathy_append (pathy_append p))).mono fun _ _ z => z.enter y m, fun _ _ z => (z.enter y m).shut⟩
  · have := free rfl; split; exacts [‹_ = Except.ok _› ▸ this, among]
  · exact among
  · split; exacts [sub (.head _) p, .either nofun]
  · split; exacts [sub (.head _) p, .refuse]
  · rw [np, if_neg nofun]; split; exacts [ih c y p, .refuse]
  · exact (counted_off np).mono fun _ _ => Off.shut
  · split; exacts [Gives.nil, .either nofun]
  · exact free rfl
  · split; exacts [.parts .nil fun q m => sub (List.mem_map_of_mem (List.of_mem_zip m).1) (pathy_append (pathy_append p)), nofun]
  · split; exacts [.parts .nil fun q m => sub (List.of_mem_zip (List.fst_mem_of_mem_zipIdx m)).1 (pathy_append (pathy_append p)), nofun]
  · exact .refuse
  · exact .either nofun

/-! ## What values admit -/
theorem alt_admits {t} : ∀ {s : Value}, Admits σ s t → ∃ a ∈ s.alternatives, Admits σ a t
  | .choice a b, h => by
    rw [Admits] at h; exact h.elim (fun h => (alt_admits h).imp fun _ => .imp_left (List.mem_append_left _)) fun h => (alt_admits h).imp fun _ => .imp_left (List.mem_append_right _)
  | .atom _, h | .node .., h | .list _, h | .byLayer _, h | .size .., h | .upTo .., h | .secret, h | .once .., h | .automaton .., h | .times .., h => ⟨_, .head _, h⟩
theorem items_admit : ∀ {l ts}, ItemsAdmit σ l ts → List.Forall₂ (Admits σ) l ts
  | [], _, h => by rw [ItemsAdmit] at h; subst h; exact .nil | _ :: _, _, h => by rw [ItemsAdmit] at h; obtain ⟨_, _, rfl, a, b⟩ := h; exact .cons a (items_admit b)
theorem fields_admit : ∀ {l ts}, FieldsAdmit σ l ts → List.Forall₂ (fun a b => a.1 = b.1 ∧ Admits σ a.2 b.2) l ts
  | [], _, h => by rw [FieldsAdmit] at h; subst h; exact .nil | (_, _) :: _, _, h => by rw [FieldsAdmit] at h; obtain ⟨_, _, rfl, a, b⟩ := h; exact .cons ⟨rfl, a⟩ (fields_admit b)
theorem zip₃ {α β γ} {R : β → γ → Prop} {b c} (h : List.Forall₂ R b c) : ∀ {a : List α}, ∀ q ∈ a.zip b, ∃ t, (q.1, t) ∈ a.zip c ∧ R q.2 t := by
  induction h with
  | nil => simp
  | cons p _ ih => rintro (_ | ⟨x, a⟩); exacts [nofun, List.forall_mem_cons.2 ⟨⟨_, .head _, p⟩, fun q m => (ih q m).imp fun _ => .imp_left (.tail _)⟩]
theorem self_part (t : Value) : t ∈ t.parts := by cases t <;> simp [Value.parts]
theorem int_of_isAll {m n : ℤ} (h : IsConstant m (.int n)) : n = m := by simpa using h _ (self_part _)
def Rigid (l : List Value) : Prop := ∀ p ∈ l, ∀ n, IsConstant n p → p = .int n
theorem rigid_ok {t} (h : rigid t) : Rigid t.parts ∧ t.parts.all (· matches .atom _ | .node .. | .list _) := by
  refine ⟨fun p m n a => (a p (self_part p)).resolve_right fun k => ?_, List.all_eq_true.2 fun p m => ?_⟩ <;> have := List.all_eq_true.1 h p m <;> cases p <;> try first | rfl | contradiction
  obtain ⟨x, b, c⟩ := List.any_eq_true.1 this; have int {x} (b : x ∈ leaves _) : x = Value.int n := (a x (List.mem_filter.1 b).1).resolve_right fun k => by have := (List.mem_filter.1 b).2; cases x <;> contradiction
  obtain rfl := int b; obtain ⟨y, b, c⟩ := List.any_eq_true.1 c; exact of_decide_eq_true c (int b).symm
def Public (l : List Value) : Prop := ∀ p ∈ l, p matches .atom _ | .node .. | .list _ | .byLayer _
mutual
theorem public_eq : ∀ (s : Value) {t}, Public s.parts → Rigid t.parts → Admits σ s t → s = t
  | .atom a, t, _, r, h => by cases a <;> simp only [Admits] at h <;> first | exact h.symm | exact (r _ (self_part _) _ h).symm
  | .node _ l, _, p, r, h => by rw [Admits] at h; obtain ⟨own, rfl, h⟩ := h; rw [fields_eq l (fun x m => p x (.tail _ m)) (fun x m => r x (.tail _ m)) h]
  | .list l, _, p, r, h => by rw [Admits] at h; obtain ⟨own, rfl, h⟩ := h; rw [items_eq l (fun x m => p x (.tail _ m)) (fun x m => r x (.tail _ m)) h]
  | .byLayer _, _, _, _, h => by simp [Admits] at h
  | .choice .., _, p, _, _ | .size .., _, p, _, _ | .upTo .., _, p, _, _ | .secret, _, p, _, _ | .once .., _, p, _, _ | .automaton .., _, p, _, _ | .times .., _, p, _, _ => nomatch p _ (self_part _)
theorem items_eq : ∀ (l : List Value) {ts}, Public (Value.partsOfItems l) → Rigid (Value.partsOfItems ts) → ItemsAdmit σ l ts → l = ts
  | [], _, _, _, h => by rw [ItemsAdmit] at h; exact h.symm
  | x :: l, _, p, r, h => by
    rw [ItemsAdmit] at h; obtain ⟨_, _, rfl, a, b⟩ := h; have p := List.forall_mem_append.1 p; have r := List.forall_mem_append.1 r
    rw [public_eq x p.1 r.1 a, items_eq l p.2 r.2 b]
theorem fields_eq : ∀ (l : List (String × Value)) {ts}, Public (Value.partsOfFields l) → Rigid (Value.partsOfFields ts) → FieldsAdmit σ l ts → l = ts
  | [], _, _, _, h => by rw [FieldsAdmit] at h; exact h.symm
  | (_, x) :: l, _, p, r, h => by
    rw [FieldsAdmit] at h; obtain ⟨_, _, rfl, a, b⟩ := h; have p := List.forall_mem_append.1 p; have r := List.forall_mem_append.1 r
    rw [public_eq x p.1 r.1 a, fields_eq l p.2 r.2 b]
end
theorem public_of {s : Value} (h : s.isPublic) : Public s.parts := fun p m => by have := List.all_eq_true.1 h p m; cases p <;> first | rfl | contradiction
theorem near_of {t} (r : Rigid t.parts) : ∀ {s : Value}, Admits σ s t → near t s
  | .atom a, h => decide_eq_true (public_eq _ (by simp [Public, Value.parts]) r h).symm
  | .node .., h | .list _, h => by rw [Admits] at h; obtain ⟨_, rfl, -⟩ := h; simp [near, Value.isNode]
  | .once _ b, h => by rw [Admits] at h; exact near_of (s := b) r h.2
  | .choice .., h => by rw [Admits] at h; exact decide_eq_true (h.imp (near_of r) (near_of r))
  | .byLayer _, _ | .size .., _ | .upTo .., _ | .secret, _ | .automaton .., _ | .times .., _ => rfl

/-! ## Behind an open gate -/
theorem named_var {x} : ¬pathy (X.named x) := by simp [pathy, Scope.named, top, toString, String.toList_append]
theorem Count.Is.cousin {c : Count} {n} (p : (View.count c).plain) (pos : 0 < c.size.unit) (k : Cousins u w) (h : c.Is w n) : c.Is u n := by
  obtain ⟨⟨-, a⟩, b⟩ := of_decide_eq_true p
  refine ⟨.trans (congrArg (_ * List.prod ·) (List.map_congr_left fun x m => Word.cousin (List.all_eq_true.1 a x m) k)) h.1, h.2.1, fun f m => (h.2.2 f m).imp_right fun z j x y => .trans (Word.cousin ?_ k) (z j x y)⟩
  rw [Option.mem_def.1 m] at b; exact List.all_eq_true.1 b j (List.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).2 (by rw [mul_comm]; omega))))
variable (np : X.probe = false) (vars : ∀ x step (n : ℕ), X.roles.lookup x = some (.word step) → σ x = .int n → V (X.named x) = n / step)
include np vars
theorem counted_on {c : Count} {n : ℕ} {s path} (p : (View.count c).plain) (is : c.Is w n) (makes : c.makes n) (a : Admits σ s (.int n)) (pa : pathy path) : Se True (On · g) (counted X c s g path) := by
  have b {l h s} (k : ¬¬c.serves l h s) (y : c.plain l s) (r : l ≤ n ∧ n ≤ h ∧ s ∣ n) : Gi (Count.bounded c l h s g) (On · g) := .plain fun u e z x m => by
    obtain ⟨⟨pos, -⟩, ⟨-, -, ⟨i, rfl⟩, ⟨j, rfl⟩⟩, k⟩ := of_decide_eq_true (not_not.1 k); obtain ⟨rfl, -⟩ := of_decide_eq_true y; have is := is.cousin p pos e
    unfold Count.bounded at m; split at m <;> simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Nat.mul_div_cancel_left _ pos] at m; swap
    · exact m.2 ▸ .inr ⟨z, by rw [is.1]; omega⟩
    obtain ⟨o, v⟩ := is.2.2 _ ‹_›; obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := m <;> refine .last ?_
    · rw [v j (Nat.pos_of_mul_pos_left (show 0 < c.size.unit * j by omega)) y, if_neg (by omega)]
    · obtain _ | _ | i := i; omega; omega
      rw [Nat.mul_succ] at *; rw [val_not, Nat.add_sub_cancel, v (i + 1) i.succ_pos (by omega), if_pos (by omega), sub_self]
  have k {l h s name} (k : ¬¬c.serves l h s) (r : l ≤ n ∧ n ≤ h ∧ s ∣ n) (y : pathy name ∨ ¬pathy name ∧ n / s = V name) : Gi (Count.worded c l h s g name) (On · g) :=
    ⟨[(name, n / s)], ⟨.refl _, List.forall_mem_singleton.2 ⟨⟨_, _, .head _, Nat.div_le_div_right r.1, Nat.div_le_div_right r.2.1⟩, y⟩⟩, fun u e v _ _ => List.forall_mem_cons.2 ⟨trivial, List.forall_mem_singleton.2 (.inr (by
      rw [(is.cousin p (of_decide_eq_true (not_not.1 k)).1.1 e).1]; show _ = (s : ℤ) * (u 0 name [0] * 1); rw [v _ (.head _), mul_one]; exact_mod_cast (Nat.mul_div_cancel' r.2.2).symm))⟩⟩
  unfold counted; simp only [np]; split
  · rw [Admits] at a; obtain rfl := int_of_isAll a; have o := (of_decide_eq_true p).1
    rw [if_pos ⟨by exact_mod_cast is.2.1.1, by exact_mod_cast is.2.1.2, o.1, Int.natCast_dvd_natCast.1 (is.1 ▸ Dvd.intro _ rfl), makes⟩]
    exact Gives.plain fun u e _ => List.forall_mem_singleton.2 (.inr ((congrArg (_ * List.prod ·) (List.map_congr_left fun x m => Word.cousin (List.all_eq_true.1 o.2 x m) e)).trans (is.1.trans (mul_one _).symm)))
  · rw [Admits] at a; obtain ⟨m, a, r⟩ := a; obtain rfl := Int.natCast_inj.1 (int_of_isAll a); split; · exact .refuse
    show Gi _ _; split; exacts [b ‹_› ‹_› r, k ‹_› r (.inl (pathy_append pa))]
  · rw [Admits] at a; obtain ⟨m, e, a, r⟩ := a; obtain rfl := Int.natCast_inj.1 (int_of_isAll a); split; · exact .refuse
    rw [if_neg nofun]; split; · exact b ‹_› (And.right ‹_›) r
    split; exacts [k ‹_› r (.inr ⟨named_var, (vars _ _ _ ‹_› e).symm⟩), .refuse]
  exact .refuse
theorem run_on {d} : ∀ {o s v g path up t}, Calm levers v → Every (·.plain) v → pathy path → Shows levers w X σ up v t → Admits σ o up → Admits σ s t → Se True (On · g) (run X d o s v g path) := by
  induction d with | zero => exact fun _ _ _ _ _ _ _ => rfl | succ d ih => ?_
  intro o s v g path up t c y p h b a
  have pp {x z : String} : pathy (toString path ++ x ++ z) := pathy_append (pathy_append p)
  have among : Se True (On · g) (pick (s.alternatives.zipIdx.map fun q => (q, s!"{path}/p{q.2}")) (fun q g => run X d o q.1 v g s!"{path}/a{q.2}") g (apart path s!"{s.gist} isn't offered")) := by
    obtain ⟨x, m, a⟩ := alt_admits a; obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
    exact pick_on (List.forall_mem_map.2 fun _ _ => pp) (fun q _ => (run_off np c y pp).mono fun _ _ z => .inl (.own z)) (List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt) : (_, j) ∈ _)) fun _ => ih c y pp h b a
  have free {takes} (e : v = .free takes) : Se True (On · g) (takes o s g path) := by
    subst e; cases h; rename_i h; have := h o s g path b a; revert this; cases takes o s g path; exacts [fun z _ => z, Gives.plain]
  rw [run.eq_def]; dsimp only; split
  · cases h; rename_i l q r on z h
    have yes {path} (p : pathy path) : Se True (On · g) (run X d o s q.2 (enter g q.1) path) := have m : q ∈ l ++ q :: r := by simp
      (ih (c.sub (List.mem_map_of_mem m)) (y.sub (List.mem_map_of_mem m)) p h b a).mono fun _ e k => k.entered ((Word.cousin (y.case m).1 e).trans on)
    refine tried_serves (fun _ => ⟨(q, l.length), List.mem_zipIdx_iff_getElem?.2 (by simp), yes pp⟩) fun x m => ?_
    have m := List.fst_mem_of_mem_zipIdx m; by_cases e : x.1 = q; · exact .inl (e ▸ yes pp)
    obtain ⟨z, k⟩ := z x.1 (by simpa [e] using m); have s := List.mem_map_of_mem (f := (·.2)) m
    have off u (e : Cousins u w) (_ : On u g) : Off u (enter g x.1.1) x.1.2 := have z := (Word.cousin (y.case m).1 e).trans z
      k.imp (⟨_, last_enter, (y.case m).2.2 ·, z⟩) fun k => ⟨⟨_, last_enter, z⟩, k.cousin (y.sub s) e⟩
    exact .inr ⟨(run_off np (c.sub s) (y.sub s) pp).mono off, fun u e k => (off u e k).shut⟩
  · have := free rfl; split; exacts [‹_ = Except.ok _› ▸ this, among]
  · exact among
  · cases h; rename_i k h; rw [Admits] at a; split; · exact ih (c.sub (.head _)) (y.sub (.head _)) p h b a.2
    refine .either fun _ z => ?_; obtain ⟨r, e, z⟩ := (Option.any_eq_true ..).1 z; cases r <;> try contradiction
    exact k _ _ e (by rintro rfl; contradiction) (of_decide_eq_true z) a.1.symm
  · cases h; split; exacts [ih (c.sub (.head _)) (y.sub (.head _)) p ‹_› b a, .refuse]
  · rw [Admits] at a; rw [np, if_neg nofun]; split; exacts [ih c y p h b a.2, .refuse]
  · cases h; exact counted_on np vars y.here ‹_› ‹_› a p
  · cases h; have r := rigid_ok y.here; split; · exact Gives.nil
    rename_i no; exact .either fun _ z => z.elim (fun z => no ⟨public_eq _ (public_of z) r.1 a, r.2⟩) (· (near_of r.1 a))
  · exact free rfl
  · cases h; rename_i e h; have a' := a; rw [Admits] at a'; obtain ⟨_, ⟨⟩, f⟩ := a'; have f := fields_admit f
    rw [if_pos ⟨rfl, e.trans (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (f.imp fun _ _ => And.left)) : _ = _).symm⟩]
    refine .parts .nil fun q m => ?_; obtain ⟨x, k, z⟩ := zip₃ f q m; have s := List.mem_map_of_mem (f := (·.2)) (List.of_mem_zip m).1
    exact ih (c.sub s) (y.sub s) pp (h (_, x) k) a z.2
  · cases h; rename_i _ e h; rw [Admits] at a; obtain ⟨_, ⟨⟩, f⟩ := a; have f := items_admit f
    rw [if_pos (e.trans f.length_eq.symm)]
    refine .parts .nil fun q m => ?_; have m := List.fst_mem_of_mem_zipIdx m; obtain ⟨x, k, z⟩ := zip₃ f _ m; have s := (List.of_mem_zip m).1
    exact ih (c.sub s) (y.sub s) pp (h (_, x) k) b z
  · exact .refuse
  refine .either fun _ z => ?_; have z := public_of z _ (self_part _)
  cases h <;> try solve_by_elim
  all_goals cases s <;> try contradiction
  all_goals first | solve_by_elim | (simp [Admits] at a; done) | (cases ‹Dsl.Atom› <;> simp only [Admits, reduceCtorEq] at a)
  exacts [by simpa using a _ (self_part _), ‹∀ n, ¬IsConstant n _› _ a]
end KL.Narrow
