-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGByKeyCore.lean: general facts on KL/KeyedGByKey. After KL/KeyedCore. -/
import KL.KeyedGByKey
import KL.KeyedGCountCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown Group : Type}
variable {R : Relation Key Model Safeguards Request Shown} {A : Argument lam Key Model Safeguards Request} {group : Key → Group}
namespace Proof.ByKey
variable {α : Type}
section
variable (group) (L : LinkingByKey A Group)
theorem withKeys_eq (rest : (L.argument group).Keys → OracleAlgorithm lam α) : (L.argument group).withKeys rest = A.withKeys fun keys => rest (keys.withGroups group) :=
  (bind_assoc A.index _ _).trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl))
theorem withKeysAndTrace_eq (rest : (L.argument group).Keys → Trace lam → OracleAlgorithm lam α) : (L.argument group).withKeysAndTrace rest = A.withKeysAndTrace fun keys => rest (keys.withGroups group) := by
  have e : (L.argument group).index.withTrace = _ := withTrace_map A.index _
  unfold Argument.withKeysAndTrace; rw [e]
  exact (bind_assoc A.index.withTrace _ _).trans (congrArg A.index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl))
def downKeys (keys : (L.argument group).Keys) : A.Keys := (keys.1, fun key => ((keys.2 key).1.2, (keys.2 key).2.2))
theorem cheats_iff {E : Extractor A} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} :
    CheatsAtMost (L.argument group) (L.extractor group E) judge Wrong ε ↔ CheatsAtMost A E (fun keys => judge (keys.withGroups group)) Wrong ε := by
  refine ⟨fun h tC tP St committer prover hC hP => ?_, fun h tC tP St committer prover hC hP => ?_⟩
  · have := h tC tP St (fun keys => committer (downKeys group L keys)) prover (fun _ => hC _) hP
    rw [withKeysAndTrace_eq] at this
    exact this
  · rw [withKeysAndTrace_eq]; exact h tC tP St (fun keys => committer (keys.withGroups group)) prover (fun _ => hC _) hP
theorem binding_iff {E : Extractor A} {β} : Binding (L.argument group) (L.extractor group E) β ↔ Binding A E β :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨((cheats_iff group L).1 a :), ((cheats_iff group L).1 b :), ((cheats_iff group L).1 c :), ((cheats_iff group L).1 d :)⟩,
    fun ⟨a, b, c, d⟩ => ⟨(cheats_iff group L).2 a, (cheats_iff group L).2 b, (cheats_iff group L).2 c, (cheats_iff group L).2 d⟩⟩
theorem givesKeys (keys : A.GivesKeys) : (L.argument group).GivesKeys := fun f =>
  (PrCoins_map f A.index _ _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (keys f))
def upSession (s : (Key × Request) × A.Proof) : (Key × Option Request) × (L.argument group).Proof := (upRequest s.1, .inr (none, s.2))
def upView (v : A.View) : (L.argument group).View := ⟨(v.ivk.1.withGroups group, v.ivk.2), v.sessions.map (upSession group L), v.trace, v.coins⟩
def upWatcher : AdvVerifier lam (Key × Request) A.Proof → AdvVerifier lam (Key × Option Request) (L.argument group).Proof
  | .halt => .halt
  | .query q k => .query q fun r => upWatcher (k r)
  | .sample m k => .sample m fun r => upWatcher (k r)
  | .request k => .request fun
    | (key, some request), .inr (_, π) => upWatcher (k (key, request) π)
    | _, _ => .halt
def upStart (V : A.Watcher) : (L.argument group).Watcher := fun start => upWatcher group L (V (downKeys group L start.1, start.2))
def upEnvironment (Z : A.Environment) : (L.argument group).Environment := Function.extend (upView group L) (fun v => (Z v).map upRequest) fun _ => none
theorem upView_injective : (upView group L).Injective := by
  have one : (upSession group L).Injective := by
    rintro ⟨⟨k, r⟩, π⟩ ⟨⟨k', r'⟩, π'⟩ h
    simp only [upSession, upRequest, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    cases Sum.inr.inj h; rfl
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  injection h with h1 h2 h3 h4
  have h1 : a = a' := congrArg (fun s : (L.argument group).Keys × (L.argument group).Published => ((downKeys group L s.1, s.2) : A.Keys × A.Published)) h1
  cases h1; cases h3; cases h4; cases List.map_injective_iff.2 one h2; rfl
theorem upEnvironment_upView (Z : A.Environment) (v : A.View) : upEnvironment group L Z (upView group L v) = (Z v).map upRequest := (upView_injective group L).extend_apply _ _ _
theorem upWatcher_queryBound (V : AdvVerifier lam (Key × Request) A.Proof) : ∀ t, V.QueryBound t → (upWatcher group L V).QueryBound t := by
  induction V with
  | halt => exact fun _ _ => trivial
  | query q k ih => exact fun | 0, h => h | t + 1, h => fun r => ih r t (h r)
  | sample n k ih => intro t h; cases t <;> exact fun r => ih r _ (h r)
  | request k ih =>
    intro t h
    have h : ∀ x π, (k x π).QueryBound t := by cases t <;> exact h
    rw [upWatcher, AdvVerifier.QueryBound]
    rintro ⟨key, _ | r⟩ (l | ⟨l, π⟩) <;> first | exact ih _ _ _ (h _ _) | (cases t <;> exact trivial)
theorem fair_up {N links : Group → ℕ} {turns : ℕ} {model safeguards} {Z : A.Environment} (fair : Fair R A (byGroup group turns fun g => upTo (N g)) model safeguards Z) :
    Fair R.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) model safeguards (upEnvironment group L Z) := by
  intro view x hx
  by_cases h : ∃ v, upView group L v = view
  · obtain ⟨v, rfl⟩ := h
    rw [upEnvironment_upView, Option.map_eq_some_iff] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨right, taken, short, served⟩ := fair v x hx
    have e : (upView group L v).sessions.map (·.1) = (v.sessions.map (·.1)).map upRequest := by simp only [upView, List.map_map]; rfl
    rw [e]
    have long : ((v.sessions.map (·.1)).map upRequest).length < turns := by rwa [List.length_map]
    refine ⟨fun r hr => by cases hr; exact right, fun r hr => by cases hr; exact taken, long, (List.length_filter_le ..).trans_lt long, lt_of_le_of_lt ?_ served⟩
    refine (List.takeWhile_sublist _).length_le.trans_eq (List.length_reverse.trans ?_)
    rw [List.filter_map, List.length_map]; rfl
  · rw [upEnvironment, Function.extend_apply' _ _ _ h] at hx; cases hx
theorem upView_session (v : A.View) (x π) : upView group L { v with sessions := v.sessions ++ [(x, π)] } = { upView group L v with sessions := (upView group L v).sessions ++ [(upRequest x, .inr (none, π))] } := by
  simp only [upView, List.map_append, List.map_cons, List.map_nil, upSession]
theorem realLoop_up (Z : A.Environment) (V : AdvVerifier lam (Key × Request) A.Proof) : ∀ v st,
    realLoop (L.argument group) (upEnvironment group L Z) (upWatcher group L V) (upView group L v) (fun _ => [], st) = (realLoop A Z V v st).bind fun v => .pure (upView group L v) := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => exact fun v st => congrArg (OracleAlgorithm.query q) (funext fun r => ih r { v with trace := v.trace ++ [(q, r)] } st)
  | sample n k ih => exact fun v st => congrArg (OracleAlgorithm.sample n) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)
  | request k ih =>
    intro v st
    rw [upWatcher, realLoop, realLoop, upEnvironment_upView]
    cases Z v with
    | none => rfl
    | some x =>
      refine (bind_assoc (A.prove (v.ivk.1.2 x.1).1 st x.2) _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
      congr 1; funext out
      rw [← ih, upView_session]; rfl
theorem realExp_up (model safeguards) (V : A.Watcher) (Z : A.Environment) :
    realExp (L.argument group) model safeguards (upStart group L V) (upEnvironment group L Z) = (realExp A model safeguards V Z).bind fun o => .pure (o.map (upView group L)) := by
  unfold realExp
  rw [← withKeys_map, withKeys_eq]
  refine congrArg A.withKeys (funext fun keys => ?_)
  simp only [bind_eq, bind_assoc]
  refine congrArg (A.commitModel keys.1.1 model).bind (funext fun a => ?_)
  refine (bind_assoc (A.commitSafeguards keys.1.2 a.2.2 safeguards) _ _).trans (congrArg _ (funext fun b => ?_))
  exact realLoop_up group L Z _ ⟨(keys, (a.1, a.2.1), (b.1, b.2.1)), [], [], []⟩ b.2.2
theorem openExp_up (model safeguards) : openExp (L.argument group) model safeguards = openExp A model safeguards := by
  unfold openExp
  rw [withKeys_eq]
  refine congrArg A.withKeys (funext fun keys => ?_)
  refine congrArg (A.commitModel keys.1.1 model).bind (funext fun a => ?_)
  exact bind_assoc (A.commitSafeguards keys.1.2 a.2.2 safeguards) _ _
variable {L} (S : L.Simulator Shown)
theorem idealLoop_up (shown : Key × Request → Shown) (shown') (same : ∀ x, shown' (upRequest x) = some (shown x)) (Z : A.Environment) (V : AdvVerifier lam (Key × Request) A.Proof) : ∀ v st,
    idealLoop (L.argument group) (S.linked group) shown' (upEnvironment group L Z) (upWatcher group L V) (upView group L v) (fun _ => [], st) = (idealLoop A S.toSimulator shown Z V v st).map (upView group L) := by
  induction V with
  | halt => exact fun _ _ => (PMF.pure_map _ _).symm
  | query q k ih =>
    intro v st
    refine (PMF.bind_map (S.answer st q) _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
    exact congrArg _ (funext fun out => ih out.1 { v with trace := v.trace ++ [(q, out.1)] } out.2)
  | sample n k ih =>
    intro v st
    exact Eq.trans (congrArg (PMF.bind _) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)) (PMF.map_bind _ _ _).symm
  | request k ih =>
    intro v st
    rw [upWatcher, idealLoop, idealLoop, upEnvironment_upView]
    cases Z v with
    | none => exact (PMF.pure_map _ _).symm
    | some x =>
      simp only [Option.map_some, same]
      refine (PMF.bind_map (S.prove st x (shown x)) _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
      congr 1; funext out
      rw [← ih, upView_session]; rfl
theorem idealExp_up (model safeguards) (V : A.Watcher) (Z : A.Environment) :
    idealExp R.withLinks (L.argument group) (S.linked group) model safeguards (upStart group L V) (upEnvironment group L Z) = (idealExp R A S.toSimulator model safeguards V Z).map (Option.map (upView group L)) := by
  refine (PMF.bind_map S.start _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
  congr 1; funext o
  rcases o with _ | ⟨start, st⟩
  · exact (PMF.pure_map (Option.map (upView group L)) none).symm
  · refine (congrArg (PMF.map some) (idealLoop_up group S (fun x => R.shown x.1 model safeguards x.2) _ (fun _ => rfl) Z (V start) ⟨start, [], [], []⟩ st)).trans ?_
    simp only [PMF.map_comp]; rfl
end

/-! ## One group -/

variable (L : Linking A)
abbrev one := L.byKey.argument fun _ : Key => ()
/-- The keys without the name of the group. -/
def plain : (one L).Keys × (one L).Published ≃ L.argument.Keys × L.argument.Published where
  toFun s := ((s.1.1, fun key => let k := s.1.2 key; ((k.1.1.1, k.1.2), k.2.1.1, k.2.2)), s.2)
  invFun s := ((s.1.1, fun key => let k := s.1.2 key; (((k.1.1, ()), k.1.2), (k.2.1, ()), k.2.2)), s.2)
  left_inv _ := rfl
  right_inv _ := rfl
def back : (one L).View ≃ L.argument.View where
  toFun v := ⟨plain L v.ivk, v.sessions, v.trace, v.coins⟩
  invFun v := ⟨(plain L).symm v.ivk, v.sessions, v.trace, v.coins⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem realLoop_back (Z : L.argument.Environment) (V : AdvVerifier lam (Key × Option Request) L.argument.Proof) : ∀ (v : (one L).View) (st : (one L).State),
    realLoop L.argument Z V (back L v) ((st.1 ()).head?, st.2) = (realLoop (one L) (Z ∘ back L) V v st).bind fun v => .pure (back L v) := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => exact fun v st => congrArg (OracleAlgorithm.query q) (funext fun r => ih r { v with trace := v.trace ++ [(q, r)] } st)
  | sample n k ih => exact fun v st => congrArg (OracleAlgorithm.sample n) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)
  | request k ih =>
    intro v st
    erw [realLoop, realLoop, Function.comp_apply]
    rcases Z (back L v) with _ | ⟨key, _ | r⟩
    · rfl
    all_goals refine (bind_assoc _ _ _).trans (Eq.trans ?_ ((bind_assoc _ _ _).trans (bind_assoc _ _ _)).symm); congr 1; funext out
    · refine Eq.trans ?_ (ih _ _ { v with sessions := v.sessions ++ [((key, none), .inl (out.1, out.2.1))] } (@Function.update _ _ (fun a b => Classical.propDecidable (a = b)) st.1 () ((out.1, out.2.1) :: st.1 ()), out.2.2))
      simp only [Function.update_self]; rfl
    · exact ih _ _ { v with sessions := v.sessions ++ [((key, some r), .inr ((st.1 ()).head?, out.1))] } (st.1, out.2)
theorem realExp_back (model safeguards) (V : L.argument.Watcher) (Z : L.argument.Environment) :
    realExp L.argument model safeguards V Z = (realExp (one L) model safeguards (V ∘ plain L) (Z ∘ back L)).bind fun o => .pure (o.map (back L)) := by
  unfold realExp
  rw [← withKeys_map, withKeys_eq, withKeys_linked]
  refine congrArg A.withKeys (funext fun keys => ?_)
  simp only [bind_eq, bind_assoc]
  refine congrArg (A.commitModel keys.1.1 model).bind (funext fun a => ?_)
  refine (bind_assoc (A.commitSafeguards keys.1.2 a.2.2 safeguards) _ _).trans (Eq.trans (congrArg _ (funext fun b => ?_)) (bind_assoc (A.commitSafeguards keys.1.2 a.2.2 safeguards) _ _).symm)
  exact realLoop_back L Z _ ⟨(keys.withGroups fun _ => (), (a.1, a.2.1), (b.1, b.2.1)), [], [], []⟩ (fun _ => [], b.2.2)
variable {L} (S : L.Simulator Shown)
theorem idealLoop_back (shown) (Z : L.argument.Environment) (V : AdvVerifier lam (Key × Option Request) L.argument.Proof) : ∀ (v : (one L).View) (st : (S.byKey.linked fun _ : Key => ()).State),
    idealLoop L.argument S.linked shown Z V (back L v) ((st.1 ()).head?, st.2) = (idealLoop (one L) (S.byKey.linked _) shown (Z ∘ back L) V v st).map (back L) := by
  induction V with
  | halt => exact fun _ _ => (PMF.pure_map _ _).symm
  | query q k ih =>
    intro v st
    refine (PMF.bind_map (S.answer st.2 q) _ _).trans (Eq.trans ?_ ((PMF.map_bind _ _ _).trans (PMF.bind_map (S.answer st.2 q) _ _)).symm)
    exact congrArg _ (funext fun out => ih out.1 { v with trace := v.trace ++ [(q, out.1)] } (st.1, out.2))
  | sample n k ih =>
    intro v st
    exact Eq.trans (congrArg (PMF.bind _) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)) (PMF.map_bind _ _ _).symm
  | request k ih =>
    intro v st
    erw [idealLoop, idealLoop, Function.comp_apply]
    rcases Z (back L v) with _ | ⟨key, r⟩
    · exact (PMF.pure_map _ _).symm
    dsimp only
    generalize shown (key, r) = told
    rcases r with _ | r <;> rcases told with _ | told
    all_goals refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ ((PMF.map_bind _ _ _).trans (PMF.bind_map _ _ _)).symm); congr 1; funext out
    iterate 3
      refine Eq.trans ?_ (ih _ _ { v with sessions := v.sessions ++ [(_, .inl out.1)] } (@Function.update _ _ (fun a b => Classical.propDecidable (a = b)) st.1 () (out.1 :: st.1 ()), out.2))
      simp only [Function.update_self]; rfl
    exact ih _ _ { v with sessions := v.sessions ++ [((key, some r), .inr ((st.1 ()).head?, out.1))] } (st.1, out.2)
theorem idealExp_back {R : Relation Key Model Safeguards (Option Request) (Option Shown)} (model safeguards) (V : L.argument.Watcher) (Z : L.argument.Environment) :
    idealExp R L.argument S.linked model safeguards V Z = (idealExp R (one L) (S.byKey.linked _) model safeguards (V ∘ plain L) (Z ∘ back L)).map (Option.map (back L)) := by
  refine (PMF.bind_map S.start _ _).trans (Eq.trans ?_ ((PMF.map_bind _ _ _).trans (PMF.bind_map S.start _ _)).symm)
  congr 1; funext o
  rcases o with _ | ⟨start, st⟩
  · exact (PMF.pure_map (Option.map (back L)) none).symm
  · refine (congrArg (PMF.map some) (idealLoop_back S _ Z _ ⟨(start.1.withGroups fun _ => (), start.2), [], [], []⟩ (fun _ => [], st))).trans ?_
    exact (PMF.map_comp ..).trans (PMF.map_comp some _ (Option.map (back L))).symm
omit S
theorem verify_eq (vk : (one L).VerifierKey) (cm cm') : ∀ r π, (one L).verify vk cm cm' r π = L.argument.verify (vk.1.1, vk.2) cm cm' r π
  | none, .inl _ | none, .inr _ | some _, .inl _ | some _, .inr (none, _) | some _, .inr (some _, _) => rfl
theorem served_back {f} (v : (one L).View) : Served L.argument f (back L v) ↔ Served (one L) f v :=
  and_congr .rfl (forall₂_congr fun _ _ => iff_of_eq (congrArg (Passes f) (verify_eq ..).symm))
theorem cheats_linked {E : Extractor A} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} :
    CheatsAtMost L.argument (L.extractor E) judge Wrong ε ↔ CheatsAtMost A E (fun keys => judge keys.withCommitKeys) Wrong ε :=
  ⟨cheats_of_linked L, fun h tC tP St committer prover hC hP => by rw [withKeysAndTrace_linked]; exact h tC tP St (fun keys => committer keys.withCommitKeys) prover (fun _ => hC _) hP⟩
/-- Both forms of the linked argument have the same games. -/
theorem linked_iff {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget E} {S : L.Simulator Shown} {α β ε ζ} :
    IsArgument R (one L) budget (L.byKey.extractor _ E) (S.byKey.linked _) α β ε ζ ↔ IsArgument R L.argument budget (L.extractor E) S.linked α β ε ζ := by
  have all {P : (one L).Watcher → (one L).Environment → Prop} : (∀ V Z, P V Z) ↔ ∀ (V : L.argument.Watcher) (Z : L.argument.Environment), P (V ∘ plain L) (Z ∘ back L) :=
    ⟨fun k _ _ => k _ _, fun k V Z => k (V ∘ (plain L).symm) (Z ∘ (back L).symm)⟩
  have fair {m s} {Z : L.argument.Environment} : Fair R (one L) budget m s (Z ∘ back L) ↔ Fair R L.argument budget m s Z := ⟨fun k v => k ((back L).symm v), fun k v => k (back L v)⟩
  have pre (P : (one L).View → Prop) (Q : L.argument.View → Prop) (same : ∀ v, Q (back L v) ↔ P v) : Option.map (back L) ⁻¹' {out | ∃ v ∈ out, Q v} = {out | ∃ v ∈ out, P v} :=
    Set.ext fun | none => by simp | some v => by simpa using same v
  have complete : Completeness R (one L) budget α ↔ Completeness R L.argument budget α := by
    have opens m s : openExp (one L) m s = openExp L.argument m s := (openExp_up ..).trans (Proof.openExp_up L m s).symm
    have serves m s : (∀ V Z, Fair R (one L) budget m s Z → ∀ f, PrCoins f (realExp (one L) m s V Z) {out | ∃ v ∈ out, ¬Served (one L) f v} ≤ α) ↔
        ∀ V Z, Fair R L.argument budget m s Z → ∀ f, PrCoins f (realExp L.argument m s V Z) {out | ∃ v ∈ out, ¬Served L.argument f v} ≤ α :=
      all.trans (forall₂_congr fun V Z => imp_congr fair (forall_congr' fun f => by rw [realExp_back, PrCoins_map, pre _ _ fun v => (served_back v).not]))
    exact ⟨fun k => ⟨fun m s => opens m s ▸ k.1 m s, fun m s => (serves m s).1 (k.2 m s)⟩, fun k => ⟨fun m s => opens m s ▸ k.1 m s, fun m s => (serves m s).2 (k.2 m s)⟩⟩
  have bound : Binding (one L) (L.byKey.extractor _ E) β ↔ Binding L.argument (L.extractor E) β := (binding_iff ..).trans
    ⟨fun ⟨a, b, c, d⟩ => ⟨cheats_linked.2 a, cheats_linked.2 b, cheats_linked.2 c, cheats_linked.2 d⟩, fun ⟨a, b, c, d⟩ => ⟨(cheats_linked.1 a :), (cheats_linked.1 b :), (cheats_linked.1 c :), (cheats_linked.1 d :)⟩⟩
  have sound : Soundness R (one L) (L.byKey.extractor _ E) ε ↔ Soundness R L.argument (L.extractor E) ε := by
    refine (cheats_iff ..).trans (.trans (iff_of_eq (congrArg (CheatsAtMost A E · _ ε) ?_)) cheats_linked.symm)
    funext keys cm cm' x; simp only [Argument.acceptsAll, verify_eq]; rfl
  have hidden : ZeroKnowledge R (one L) budget (S.byKey.linked _) ζ ↔ ZeroKnowledge R L.argument budget S.linked ζ := by
    refine forall₃_congr fun m s t => all.trans (forall₂_congr fun V Z => imp_congr fair (imp_congr ⟨fun k start => k ((plain L).symm start), fun k start => k (plain L start)⟩ ?_))
    rw [realExp_back, idealExp_back, prob_map, pre (¬·.trace.Consistent) _ fun _ => .rfl]
    refine and_congr_left' (iff_of_eq (congrArg (· ≤ ζ t) (le_antisymm (SD_le (Option.map_injective (back L).injective) (fun T => Pr_map _ _ _) fun T => prob_map _ _ _) (iSup_le fun T => le_iSup_of_le (Option.map (back L) ⁻¹' T) (le_of_eq ?_)))))
    simp only [Pr_map, prob_map]
  exact ⟨fun k => ⟨complete.1 k.1, bound.1 k.2, sound.1 k.3, hidden.1 k.4⟩, fun k => ⟨complete.2 k.1, bound.2 k.2, sound.2 k.3, hidden.2 k.4⟩⟩
theorem oneGroup {Rq : Type} {turns} {budget : Budget Key Rq} (few : ∀ served x, budget served x → served.length < turns) : byGroup (fun _ => ()) turns (fun _ => budget) = budget := by
  funext served x
  simp only [byGroup, decide_true, List.filter_true]
  exact propext (and_iff_right_of_imp (few _ _))
end Proof.ByKey
open Proof Proof.ByKey
/-- Links change neither commitments nor the extractor. -/
theorem Binding.byKey {E : Extractor A} {β} (bound : Binding A E β) (L : LinkingByKey A Group) (group : Key → Group) : Binding (L.argument group) (L.extractor group E) β := (binding_iff group L).2 bound
/-- The seven steps are the linked ones on runs that never ask for a link. -/
theorem IsArgumentWithLinksByKey.of_linked {L : LinkingByKey A Group} {N links turns E} {S : L.Simulator Shown} {α β ε ζ}
    (linked : IsArgument R.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (L.extractor group E) (S.linked group) α β ε ζ) :
    IsArgumentWithLinksByKey R A group L N links turns E S α β ε ζ := by
  refine ⟨⟨⟨fun model safeguards => ?_, fun model safeguards V Z fair f => ?_⟩, (binding_iff group L).1 linked.binding, ?_, fun model safeguards t V Z fair bound => ?_⟩, linked⟩
  · exact ByKey.openExp_up group L model safeguards ▸ linked.completeness.opens model safeguards
  · refine le_trans ?_ (linked.completeness.serves model safeguards (ByKey.upStart group L V) _ (ByKey.fair_up group L fair) f)
    rw [ByKey.realExp_up, PrCoins_map]
    refine prob_mono _ fun out => ?_
    rintro ⟨v, rfl, bad⟩
    exact ⟨_, rfl, fun h => bad ⟨h.1, fun session hs => h.2 (ByKey.upSession group L session) (List.mem_map_of_mem hs)⟩⟩
  · refine cheats_map (A := A) (E := E) (judge' := fun keys => (L.argument group).acceptsAll (keys.withGroups group)) (fun x => (x.1, x.2.1, some x.2.2.1, .inr (none, x.2.2.2))) (fun _ _ _ _ => rfl) ?_
      ((cheats_iff group L).1 linked.soundness :)
    rintro model safeguards x bad ⟨m, hm, s, hs, right⟩
    exact bad ⟨m, hm, s, hs, right _ rfl⟩
  · obtain ⟨near, oneWay⟩ := linked.zeroKnowledge model safeguards t (ByKey.upStart group L V) _ (ByKey.fair_up group L fair) fun start => ByKey.upWatcher_queryBound group L _ t (bound _)
    rw [ByKey.idealExp_up] at near oneWay
    rw [ByKey.realExp_up] at near
    refine ⟨le_trans (SD_le (Option.map_injective (ByKey.upView_injective group L)) (fun T => Pr_map _ _ _) fun T => prob_map _ _ _) near, ?_⟩
    rw [prob_map] at oneWay
    refine le_antisymm (le_trans (prob_mono _ ?_) oneWay.le) zero_le
    rintro out ⟨v, rfl, bad⟩
    exact ⟨_, rfl, bad⟩
/-- **With one group it is the notion's form.** -/
theorem byKey_iff {L : Linking A} {N links turns E} {S : L.Simulator Shown} {α β ε ζ} (few : N ≤ turns) :
    IsArgumentWithLinksByKey R A (fun _ => ()) L.byKey (fun _ => N) (fun _ => links) turns E S.byKey α β ε ζ ↔ IsArgumentWithLinks R A L N links turns E S α β ε ζ := by
  have a : byGroup (fun _ : Key => ()) turns (fun _ => upTo (Request := Request) N) = upTo N := oneGroup fun _ _ k => lt_of_lt_of_le k few
  have b : byGroup (fun _ : Key => ()) turns (fun _ => renewing (Request := Request) links N turns) = renewing links N turns := oneGroup fun _ _ k => k.1
  exact ⟨fun k => ⟨a ▸ k.core, linked_iff.1 (b ▸ k.linked)⟩, fun k => ⟨a.symm ▸ k.core, b.symm ▸ linked_iff.2 k.linked⟩⟩
theorem Scheme.WithLinksByKey.IsSecure.counting {C : Claims} {X : Scheme.WithLinksByKey lam C} {Admits E S α β ε ζ} (secure : X.IsSecure Admits E S α β ε ζ) : X.IsSecureCounting Admits E S α β ε ζ := fun spec par =>
  let k := secure spec par; ⟨⟨k.1.core.counting, k.1.linked.counting⟩, fun a => ⟨⟨(k.2 a).1.counting, (givesKeys _ _ (k.2 a).1).counting⟩, (k.2 a).2⟩⟩
theorem NamedByKey.ifPasses_secure {Passes keyed N links turns α β ε ζ} (k : ∀ passes : Passes, (keyed passes : NamedByKey lam Key Model Safeguards Request Shown Group).Secure R group N links turns α β ε ζ) :
    (ifPasses Passes keyed).Secure R group N links turns α β ε ζ := by
  unfold ifPasses; split; exacts [k _, ⟨without_keys rfl rfl, without_keys rfl (PMF.pure_map _ _)⟩]
theorem NamedByKey.ifPasses_givesKeys {Passes} {keyed : Passes → NamedByKey lam Key Model Safeguards Request Shown Group} (k : ∀ passes, (keyed passes).argument.GivesKeys) :
    (ifPasses Passes keyed).argument.GivesKeys ↔ Passes := by
  unfold ifPasses; split
  · exact iff_of_true (k _) ‹_›
  · refine iff_of_false (fun h => ?_) ‹_›
    have one : prob (PMF.pure none) {none} = 0 := h fun _ _ => false
    simp [prob_pure] at one
end CommitAndProve.Preprocessing
