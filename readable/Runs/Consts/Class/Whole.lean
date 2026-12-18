-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Families
/- The line-up's tests from their parts. -/
open KL KL.Bridge KL.Spec KL.Menu Lean Elab Meta
set_option linter.unusedSectionVars false
namespace Consts.Class
attribute [local instance] Depth.reach
def smallAt (q : Nm × List ℕ × (List ℕ → ℤ)) : Bool := q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126
theorem bits {n s} {p : List ℕ → Prop} (d : DecidablePred p) (k : decide (Nm.kind n = .data) = true) : smallAt (n, s, fun l => if p l then 1 else 0) = true :=
  decide_eq_true ⟨of_decide_eq_true k, allIn_of (fun l => by dsimp only; split <;> rfl) _⟩
theorem both_all {α : Type} {p : α → Bool} {a l} (x : p a = true) (y : List.all l p = true) : (a :: l).all p = true := by rw [List.all_cons, x, y]; rfl
/-- D.all smallAt: large data of bits by their form, others entry by entry. -/
elab "small_data" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let_expr List.all α l p := t.appFn!.appArg! | throwError "all"
  let whnf (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  let tt := reflBoolTrue
  let mut l := l; let mut found := #[]
  repeat
    let_expr List.cons _ q rest := ← whnf l | break
    let part (e : Expr) (i : Nat) := Expr.proj ``Prod i e
    let large := (← whnf (mkApp (mkConst ``KL.volume) (part (part q 1) 0))).rawNatLit?.any (9000 < ·)
    let pf ← if !large then yes (mkApp p q) else withLocalDeclD `x (toTypeExpr (List Nat)) fun x => do
      let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (mkApp (part (part q 1) 1) x))
      let_expr Decidable.rec c _ _ _ d := v | throwError "{v}"
      pure (mkApp5 (mkConst ``bits) (part q 0) (part (part q 1) 0) (← mkLambdaFVars #[x] c) (← mkLambdaFVars #[x] d) tt)
    found := found.push (q, rest, pf); l := rest
  let value := found.foldr (fun (q, rest, pf) y => mkApp6 (mkConst ``both_all) α p q rest pf y) tt
  let name ← mkAuxDeclName `_small; addDecl (.thmDecl { name, levelParams := [], type := t, value }); g.assign (mkConst name)
theorem small_of {D : Data} (h : D.all smallAt = true) : Small D := fun q m => of_decide_eq_true (List.all_eq_true.1 h q m)
theorem flat_all {α} {L : List (List α)} {p} (h : L.all (·.all p) = true) : L.flatten.all p = true := by rwa [List.all_flatten]
theorem names_as (g) : ∀ a : Ex, (a.as g).names = a.names.map g
  | .num _ | .tie .. | .leaf .. => rfl
  | .add a b | .mul a b => by simp only [Ex.as, Ex.names, names_as g a, names_as g b, List.map_append]
  | .sum _ a => names_as g a
theorem only_as {R : Rules} {g p} (h : R.only (p ∘ g)) : (R.as g).only p := by simpa only [Rules.only, Rules.as, List.all_map, Function.comp_def, names_as] using h
theorem leaves_append : ∀ (a : Ex) (l), leavesOf a l = leavesOf a [] ++ l
  | .num _, _ | .tie .., _ | .leaf .., _ => rfl
  | .add a b, l | .mul a b, l => by rw [leavesOf, leavesOf, leaves_append a, leaves_append b, leaves_append a (leavesOf b []), List.append_assoc]
  | .sum _ a, l => leaves_append a l
def found (K : Menu.Parts) (R : Rules) := spotted K { Super.Hybrid.family with rules _ _ := {}, once := R }
theorem mem_found {K F q} : q ∈ spotted K F ↔ ∃ c ∈ (F.rules ⟨8, 1, 32, false⟩ 1 ++ F.once).claims, q ∈ found K { zero := [c.1] } := by
  unfold found spotted; generalize Rules.claims (F.rules .. ++ _) = l; induction l with | nil => simp | cons a l ih => ?_
  rw [List.map_cons, List.foldr_cons, leaves_append, List.filterMap_append, List.mem_append, ih, List.exists_mem_cons_iff]; rfl
def agrees (K : Menu.Parts) (t : List (String × ℕ × ℕ)) (R : Rules) : Bool := R.claims.all fun c => (found K { zero := [c.1] }).all fun q => t.lookup q.1 == some q.2
theorem agrees_all {K t} {l : List Rules} (h : ∀ R ∈ l, agrees K t R) : agrees K t (.all l) := by
  simp only [agrees, Rules.claims, Rules.all, List.all_append, List.all_map, List.all_flatMap, Bool.and_eq_true] at h ⊢
  exact ⟨List.all_eq_true.2 fun R m => (h R m).1, List.all_eq_true.2 fun R m => (h R m).2.1, List.all_eq_true.2 fun R m => (h R m).2.2⟩
def covers (K : Menu.Parts) (F : Family) (t : List (String × ℕ × ℕ)) : Bool := let l := spotted K { F with once := { zero := F.once.zero.take 256 } }; t.all fun q => (l.lookup q.1).isSome
theorem placed {K F t} (a : agrees (F.placing K) t (F.rules ⟨8, 1, 32, false⟩ 1)) (b : agrees (F.placing K) t F.once) (c : covers (F.placing K) F t) : F.placing K = given (F.placing K) t := by
  have claims {R S : Rules} {x} : x ∈ (R ++ S).claims ↔ x ∈ R.claims ∨ x ∈ S.claims := by
    show x ∈ Rules.claims ⟨_, _, _⟩ ↔ _; simp only [Rules.claims, List.map_append, List.flatMap_append, List.mem_append]; tauto
  refine congrArg (fun f => { K with cells := f }) (funext fun k => (ofList_get (spotted (F.placing K) F) k).trans ?_)
  cases e : List.lookup k _ with
  | some v => obtain ⟨x, m, u⟩ := mem_found.1 (List.mem_reverse.1 (looked e)); exact (eq_of_beq (List.all_eq_true.1 ((claims.1 m).elim (List.all_eq_true.1 a x) (List.all_eq_true.1 b x)) _ u)).symm
  | none =>
    cases u : t.lookup k; · rfl
    obtain ⟨v, y⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 c _ (looked u)); obtain ⟨x, m, y⟩ := mem_found.1 (looked y)
    have := mem_found.2 ⟨x, claims.2 ((claims.1 m).imp_right fun m => List.mem_append_left _ (List.map_subset _ (List.take_subset 256 F.once.zero) (by simpa [Rules.claims] using m))), y⟩
    simpa using List.lookup_eq_none_iff.1 e _ (List.mem_reverse.2 this)
section
variable (a b c : List (String × List ℕ))
def framed : Axes := (0, a) :: (List.range 48).flatMap fun i => [(i + 1, b), (i + 257, c)]
noncomputable def onFrame (n : Nm) (l : List ℕ) : Bool := Nm.rec (fun k i s => let f (x : List (String × List ℕ)) := (x.lookup s).any (List.Forall₂ (· ≤ ·) l ·)
  k != .weight || if i = 0 then f a else if i ≤ 48 then f b else if 257 ≤ i ∧ i ≤ 304 then f c else false) n
noncomputable def inFrame : Ex → Bool := Rec.fold (fun | .leaf n l => onFrame a b c n (l.map Ix.top) | _ => true) (fun _ => and) (fun _ => and) fun _ _ x => x
variable {a b c}
set_option maxRecDepth 9999 in
theorem on_frame {n l} (h : onFrame a b c n l) : (n.kind != .weight || (framed a b c).holds n.layer n.key l) = true := by
  obtain ⟨k, i, s⟩ := n; refine Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_right fun g => ?_); clear h
  split_ifs at g with x y z; exacts [x ▸ g, by interval_cases i; exact absurd rfl x; all_goals exact g, by obtain ⟨_, _⟩ := z; interval_cases i <;> exact g]
theorem in_frame : ∀ {x}, inFrame a b c x → (framed a b c).inside x
  | .num _, _ | .tie .., _ => rfl | .leaf .., h => on_frame h | .sum _ x, h => in_frame (x := x) h
  | .add .., h | .mul .., h => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp in_frame in_frame)
theorem reach_of {z : List (List Ex)} {w : List (List _)} {z' w'} (x : (z ++ [z']).all (·.all (inFrame a b c)) = true) (y : (w ++ [w']).all (·.all fun q => onFrame a b c q.1 (q.2.1.map Ix.top)) = true) :
    (framed a b c).Reach ⟨z.flatten ++ z', [], w.flatten ++ w'⟩ [] := by
  rw [← List.all_flatten, List.flatten_concat] at x y
  exact ⟨List.all_eq_true.2 fun _ m => in_frame (List.all_eq_true.1 x _ m), rfl, List.all_eq_true.2 fun _ m => on_frame (List.all_eq_true.1 y _ m), rfl⟩
noncomputable def hostedAt (n : Nm) : Bool := Nm.rec (fun _ _ s => Spec.hosted s) n
noncomputable def allHosted : Ex → Bool := Rec.fold (fun | .leaf n _ => hostedAt n | _ => true) (fun _ => and) (fun _ => and) fun _ _ x => x
theorem only_of {z : List (List Ex)} {w : List (List _)} (x : z.all (·.all allHosted) = true) (y : w.all (·.all (hostedAt ·.1)) = true) : Rules.only ⟨z.flatten, [], w.flatten⟩ (Spec.hosted ·.key) := by
  have : (fun a : Ex => a.names.all (Spec.hosted ·.key)) = allHosted := Rec.folds ⟨fun _ => rfl, fun _ _ => Bool.and_true _, fun _ _ => rfl⟩ (fun _ _ => List.all_append) (fun _ _ => List.all_append) fun _ _ => rfl
  rw [Rules.only, this, flat_all x]; exact flat_all y
end
variable [Depth] {P : Menu.Parts} {F : Family} {B : Batch} {D : Llama.Dial}
structure Later (P : Menu.Parts) (F : Family) (f : ℕ → Rules) : Prop where
  (e : ∀ j, f (j + 2) = (f 2).as (later j)) (c : level P F = true) (a : P.takes (has P F) (f 1) = true) (b : P.takes (has P F) (f 2) = true)
theorem Later.succ {f} (h : Later P F f) : ∀ i < layers, P.takes (has P F) (f (i + 1))
  | 0, _ => h.a | j + 1, m => h.e j ▸ takes_as (has_moved h.c m) h.b
theorem Later.all {f} (h : Later P F f) (z : P.takes (has P F) (f 0)) : ∀ i < layers + 1, P.takes (has P F) (f i) | 0, _ => z | j + 1, m => h.succ j (by omega)
def mixedAt (i : ℕ) : Rules := open Super.Hybrid in .all (counts i :: (@onces rooms ⟨2⟩ i).map fun q => (Super.Hybrid.under i q.1).rules q.2)
def farAt (i : ℕ) : Rules := open Super.Hybrid in .all (Far.counts i :: (@onces Far.rooms ⟨2⟩ i).map fun q => (Far.under i q.1).rules q.2)
theorem lean_takes {K : Menu.Parts} {R} {f : ℕ → Rules} (a : P.takes (has P F) (K.rules R)) (h : Later P F (K.rules <| f ·)) : P.takes (has P F) (K.rules (.all (R :: (List.range layers).map fun i => f (i + 1)))) := by
  rw [rules_all, List.map_cons, List.map_map]; exact takes_all (layered a h.succ)
theorem lean_agrees {K : Menu.Parts} {R t} {f : ℕ → Rules} (a : agrees P t (K.rules R)) (h : ∀ i, agrees P t (K.rules (f (i + 1)))) : agrees P t (K.rules (.all (R :: (List.range layers).map fun i => f (i + 1)))) := by
  rw [rules_all, List.map_cons, List.map_map]; exact agrees_all (layered a fun i _ => h i)
theorem headed {p : Rules → Bool} {R l} (a : p R) (b : List.all l p = true) : ∀ x ∈ R :: l, p x := List.forall_mem_cons.2 ⟨a, List.all_eq_true.1 b⟩
def layerOf (fs : List Family) (B : Batch) (i : ℕ) : Rules := .all (streamRules fs B i :: fs.map (·.rules B i))
theorem layer_only {fs p i} (h : (streamRules fs B i :: fs.map (·.rules B i)).all (·.only p) = true) : (layerOf fs B i).only p := only_all (List.all_eq_true.1 h)
theorem only_body {p} (k : Depth.kinds = []) (h : ((body (families D)).narrowed (more D)).once.only p) : (laced D).once.only p := by
  have t : (more D).cutting = {} := by unfold Narrow.More.cutting; rw [show (more D).cut = {} from if_pos k, ite_self]
  change ((more D).cutting.once _ ((laced D).once ++ (more D).rules)).only p at h; rw [t, Cut.once, if_neg (by simp [Cut.takes])] at h
  change ((List.all (_ ++ _) _ && List.all (_ ++ _) _) && List.all (_ ++ _) _) = true at h
  simp only [Rules.only, List.all_append, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1.1, h.1.2.1⟩, h.2.1⟩
def aside (D : Llama.Dial) : Bool := let M := laced D; let fs := families D
  ((M.onceData.map (·.1)).Nodup ∧ (M.outName.kind ≠ .weight ∧ embedded.key ∉ (lineHonest D).keys ∧ M.most ≤ 2 ^ 126) ∧ (∀ i < M.probes, (M.probedName i).kind ≠ .weight ∧ (M.cappedEx farthest i).names.all (Spec.hosted ·.key)) ∧ ((single D).map (·.1)).Nodup) ∧
    (∀ m ∈ masks fs, m.name.gate ∧ m.name.key ∉ ["unused", "tidy"]) ∧ ∀ i ≤ layers, ∀ k ∈ switches fs i, Nm.gate ⟨.weight, i, k⟩ ∧ k ∉ ["unused", "tidy"]
theorem aloof_of (a : ((laced D).rules farthest).only (Spec.hosted ·.key)) (b : (laced D).once.only (Spec.hosted ·.key)) (c : Small (laced D).onceData) (d : Small ((laced D).data farthest)) (e : aside D) : aloof D :=
  have ⟨⟨x, y, z, u⟩, e⟩ := of_decide_eq_true e; decide_eq_true ⟨⟨decide_eq_true ⟨⟨a, b, x, c⟩, y, z, fun q m => (d q m).imp_right fun h _ => h⟩, u⟩, e⟩
theorem rules_eq {R : Rules} {z w} (a : R.zero = z) (b : R.bits.isEmpty = true) (c : R.within = w) : R = ⟨z, [], w⟩ := by cases R; cases a; cases c; cases List.isEmpty_iff.1 b; rfl
theorem more_parts {l} (e : narrowing D = some l) (k : Depth.kinds = []) (n : (families D).length = 3) : (more D).rules = .all [partOf D l 4, partOf D l 5] ∧ (more D).keys = (Narrow.more (levers D) l).keys ++ (budgeting Depth.budgets D).keys ∧ (more D).data = (Narrow.more (levers D) l).data := by
  have r : (more D).rules = { zero := (more D).cut.zeros } ++ ((Narrow.more (levers D) ((narrowing D).getD [])).rules ++ (budgeting Depth.budgets D).rules) := rfl
  refine ⟨?_, by unfold more; rw [e]; rfl, by unfold more; rw [e]; rfl⟩
  rw [r, show (more D).cut = {} from if_pos k, e]; unfold partOf partsOf; obtain ⟨x, y, z, f⟩ := List.length_eq_three.1 n; rw [f]
  show Rules.mk _ _ _ = Rules.mk _ _ _; simp [Cut.zeros]; exact ⟨rfl, rfl, rfl⟩
theorem parted_by {K K' : Menu.Parts} (e : K = K') (h : parted K' F B) : parted K F B := e ▸ h
theorem as_of {fs near} (a : seats B ∧ near = true ∧ ¬Depth.plus) (b : ok fs) (c : D.cells.all Llama.suits) (d : Sized.fits B) (e : Sized.cut B) (f : Super.Hybrid.checked B) (g : parted (intsParts D) Sized.family B) (h : parted superParts Super.Hybrid.family B)
    (i : parted pickParts leaner B) (j : Depth.broad → parted broadParts Broad.family B ∧ Broad.fits B ∧ Broad.tame ∧ Broad.cut B) : checkedAs D B fs near := decide_eq_true ⟨a.1, b, ⟨c, a.2.1⟩, d, e, f, a.2.2, fun _ => ⟨g, h, i⟩, j⟩
theorem checked_of (h : checkedAs D B (families D) (!Depth.far)) : checked D B := h
theorem suited_of (h : checkedAs D B (nearby D) true) : suited D B := h
theorem cells_suit {c} (e : D.cells = some c) (h : ∀ b, @Llama.suits ⟨b⟩ c) : D.cells.all Llama.suits := e ▸ h _
theorem reached_of {N : Reach.Deal} {c} (z : D.cells = some c) (n : Reach.dealOf B = N) (a : (Depth.far ∧ Reach.whole B) ∧ (Reach.Deal.ok ∧ Depth.reach.long) ∧ ∀ q ∈ (body (Reach.families c)).data Reach.room, q.1.kind = .data) (b : ok (Reach.families c))
    (d : Reach.Int.fair c) (e : Reach.Int.fits c) (f : Reach.Int.cut c) (g : Super.Hybrid.Far.checked) (h : parted (Reach.intsParts c) (Reach.Int.family c) Reach.room) (i : parted Reach.superParts Super.Hybrid.Far.family Reach.room)
    (j : parted Reach.pickParts Reach.leaner Reach.room) (k : apart (Reach.families c)) : reached D B := decide_eq_true ⟨a.1.1, a.1.2, by rw [z, n]; exact decide_eq_true ⟨⟨a.2.1.1, a.2.1.2, b⟩, ⟨d, e, f, g⟩, ⟨h, i, j⟩, k, a.2.2⟩⟩
theorem any_deal (N : Reach.Deal) {c} : (P.takes (has P (@Reach.Int.family c _ ⟨2⟩)) (@Reach.Int.family c _ ⟨2⟩).once → P.takes (has P (Reach.Int.family c)) (Reach.Int.family c).once) ∧
    (P.takes (has P (@Super.Hybrid.Far.family _ ⟨2⟩)) (@Super.Hybrid.Far.family _ ⟨2⟩).once → P.takes (has P Super.Hybrid.Far.family) Super.Hybrid.Far.family.once) ∧
    (P.takes (has P (@Reach.leaner _ ⟨2⟩)) (@Reach.leaner _ ⟨2⟩).once → P.takes (has P Reach.leaner) Reach.leaner.once) := ⟨id, id, id⟩
theorem near_fulfilled (z : ¬Depth.far) (a : checked D lone) (b : apart (families D)) (c : Sized.tame) : fulfilled D := (if_neg z).trans (decide_eq_true ⟨a, b, c⟩)
theorem far_fulfilled (z : Depth.far) (a : reached D ⟨1, 1, 4096, false⟩) (b : Reach.absent.once.reads Reach.absent.onceKeys []) (c : ∀ k ∈ ["embedded", "dealt/embedded", "head/spread", "view/x"], k ∉ (honest (families D)).keys) (d : bridged D) : fulfilled D :=
  (if_pos z).trans (decide_eq_true ⟨by rwa [farthest, if_pos z], decide_eq_true ⟨⟨b, c⟩, trivial, d⟩⟩)
theorem bridged_of (a : among wideOff (common (nearby D)) (common (families D))) (b : among (fun _ _ => false) super.once (@Reach.super _ ⟨2⟩).once)
    (c : among (fun n _ => n.kind = .weight ∧ Menu.wideKey n.key) (common (families D)) (common (nearby D)) (if Depth.ints then splitRules else [])) (d : among (fun _ _ => false) (@Reach.super _ ⟨2⟩).once super.once eightRules)
    (e : among (fun n _ => n.kind = .weight → Menu.wideKey n.key) Reach.absent.once {}) (x : suited D lone) (y : apart (nearby D)) : bridged D := decide_eq_true ⟨⟨x, y⟩, ⟨a, b⟩, c, d, e⟩
theorem served_of (a : fulfilled D) (b : (more D).apart (lineHonest D)) : (Ends.Lineup.menu ‹_› D).served := decide_eq_true ⟨a, b, trivial⟩
omit [Depth] in
theorem suits_of {P : Depth} {l} (a : if P.far then reached D B else checked D B) (b : Ends.Lineup.plainly P) (c : narrowing D = some l) : (Ends.Lineup.menu P D).suits B := by
  obtain ⟨_ | _ | _ | _⟩ := P <;> exact Bool.and_eq_true_iff.2 ⟨a, decide_eq_true ⟨b, by rw [c]; rfl⟩⟩
theorem branch_once {B' q} : ((lined D B).at B' q).branch.once = ((body (families D)).narrowed (more D)).once ++ ((lined D B).at B' q).once := rfl
theorem branch_data {B' q} : ((lined D B).at B' q).branch.onceData = (laced D).onceData ++ (more D).data ++ ((lined D B).at B' q).onceData := rfl
set_option maxHeartbeats 0 in
#raise allHosted inFrame agrees Consts.Class.covers mixedAt farAt layerOf Consts.Class.aside readLine Depth.spec Narrow.Line.ok Lots.Laws.more
end Consts.Class
