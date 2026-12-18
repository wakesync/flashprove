-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Run.Copies
/-! Cuts a run into parts. It runs each to learn the values in between, and leaves a check for the kernel. -/
namespace Readable.Kernel
section
variable {α β γ : Type}
/-- The same as Checked, where a part of the argument is handed on and needn't be read. -/
def Framed (g : α → α → Option β) (kept : α → α → γ) (w : γ → β) (t : α) : Prop :=
  let X := @Classical.epsilon _ ⟨t⟩ fun x => g t x ≠ some (w (kept t x)); g t X = some (w (kept t X))
def keeps [Control α] [Control γ] (path : α → γ) (t x : α) : γ := strip (path (fill t x))
theorem Framed.use [Control α] [Control β] [Control γ] [Control.Right α] {f : α → Option β} {g t x} {path : α → γ} {kept w} (same : leads f = g) (same' : keeps path = kept)
    (c : strip (path x) = path (strip x)) (h : Framed g kept w t) (e : strip x = t) {Q : β → Prop} (k : ∀ y, strip y = w (path t) → Q y) : ∃ y, f x = some y ∧ Q y := by
  subst same same' e
  have : leads f (strip x) x = some (w (keeps path (strip x) x)) := by_contra fun n => Classical.epsilon_spec (p := fun y => leads f (strip x) y ≠ some (w (keeps path (strip x) y))) ⟨x, n⟩ h
  rw [leads, keeps, Control.Right.ok, c] at this; obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 this; exact ⟨y, a, k y b⟩
end
end Readable.Kernel
namespace Readable.Kernel.Walk
open Lean Meta
structure Known where
  (var type value proof ctl right : Expr) (held : NonScalar)
/-- Where to cut, what to unfold, equations, types that hold steps, types whose values get names, functions to
evaluate once and those that hold such, steps ahead of which the claim's Boolean is split, tests that may fail, and terms for values that are no plain data. -/
structure Plan where
  (cut opens : List Name) (facts steering shared once shown splitAt : List Name := []) (tests : List String := [])
  quoted : Expr → NonScalar → MetaM (Option Expr) := fun _ _ => pure none
  /-- Cuts for parts that are too long. -/
  (smaller smallest : List Name := []) (ways : Name := .anonymous) (fixed : Bool := false)
  /-- These cuts wait for prove, which finds quoted by this name. -/
  (waits : Bool := false) (quoting : Name := .anonymous)
structure Walker extends Plan where
  (top name : Name) (inputs : List (Expr × NonScalar)) (second pure : Bool := false)
  (finer back : List (List Name × List Name) := []) (fine : Bool := false)
  (known : Array Known := #[]) (checks : Array Name := #[]) (values : Nat := 0)
  parts : Std.HashMap Expr (Name × (NonScalar → Option NonScalar)) := {}
  shapes : Std.HashMap Expr (Nat × Option Expr × (NonScalar → Nat × List NonScalar)) := {}
  seen : Std.HashMap (USize × Nat) (NonScalar × Expr) := {}
  named : Std.HashMap Expr Expr := {}
  (rats : Std.HashMap Rat Expr := {}) (memo : Std.HashMap (Nat × Expr) Expr := {})
abbrev W := StateRefT Walker MetaM
def define (n : Name) (value : Expr) (type : Option Expr := none) : MetaM Expr := do
  addDecl (.defnDecl { name := n, levelParams := [], type := ← type.getDM (inferType value), value, hints := .abbrev, safety := .safe }); pure (mkConst n)
def noBody (_ : @& Arr) : List KL.Var × List KL.Term := ([], [])
def untested (_ : @& List FormPairs) : Bool := true
def noPush (_ : @& ℕ) : Readable.W Unit := fun s => ((), s)
def noTerms (_ : @& (KL.Term → Bool)) : Readable.W (List KL.Term) := fun s => ([], s)
open IR in
/-- A copy of compiled code that writes no expressions. -/
partial def dry (n : Name) : CoreM Name := do
  if let some m := [(``Arr.body, ``noBody), (``rising, ``untested), (``pushFrom, ``noPush), (``takeTermsOf, ``noTerms)].lookup n then return m
  unless n.components.contains `Readable do return n
  let env ← getEnv
  if (← IO.getEnv "DRY").isSome ∧ (env.getModuleIdxFor? n).any (env.header.moduleNames[·.toNat]!.getRoot ∈ [`Protocol, `Gauge]) then return n
  if (findEnvDecl (← getEnv) (`dry ++ n)).isSome then return `dry ++ n
  let some (.fdecl _ xs type body info) := findEnvDecl (← getEnv) n | return n
  let put (b : FnBody) := modifyEnv (declMapExt.addEntry · (.fdecl (`dry ++ n) xs type b info))
  let rec go : FnBody → CoreM FnBody
    | .vdecl x t e b => return .vdecl x t (← match e with | .fap c ys => (.fap · ys) <$> dry c | .pap c ys => (.pap · ys) <$> dry c | e => pure e) (← go b)
    | .jdecl j xs v b => return .jdecl j xs (← go v) (← go b)
    | .case t x y cs => .case t x y <$> cs.mapM (·.modifyBodyM go)
    | b => if b.isTerminal then pure b else b.setBody <$> go b.body
  put body; put (← go body); discard (dry (n ++ `_boxed)); pure (`dry ++ n)
unsafe def evalDry (e : Expr) : MetaM NonScalar := withoutModifyingEnv do
  discard (define `Readable.now e); compileDecls #[`Readable.now]; evalConst _ (← dry `Readable.now) false
/-- With their twins in the gauges. -/
def twinned (l : List Name) : List Name := l ++ [`Readable.Gauge, `Readable.Advised].flatMap fun g => l.map (·.replacePrefix `Readable g ++ `V)
theorem rising_of (all) (h : rising.quick all = true) : rising all = true := rising.quick_eq ▸ h
def unreadFields : List (Name × Name) := [(``Leaf, `id), (``LeafE, `id), (``Coin, `name), (``CoinE, `name), (``Vouched, `read), (``Chain.Tiling, `tiles)] ++
  [`steps, `tosses, `checks, `data, `names, `drawn, `kinds, `index, `told, `circuit, `covers, `notes].map (``Program, ·)
def noWays (f : List Readable.Term → P (List Readable.Term)) : Bool := f [⟨1, [({ (default : Atom) with parts := [⟨1, [default, default]⟩] }, [])]⟩] { (default : Parameters) with choices := {} } matches .ok ..
def controlOf (type : Expr) : MetaM (Expr × Expr) := do
  let c ← synthInstance (mkApp (mkConst ``Control) type); pure (c, ← synthInstance (mkApp2 (mkConst ``Control.Right) type c))
def name (e : Expr) (type : Option Expr := none) : W Expr := do
  (← get).named[e]?.getDM do
    let c ← define ((← get).name ++ .mkSimple s!"value{(← get).named.size}") e type
    modifyGet fun s => (c, { s with named := s.named.insert e c })
def memo (k : Nat) (e : Expr) (x : MetaM Expr) : W Expr := do
  (← get).memo[(k, e)]?.getDM do let y ← x; modifyGet fun s => (y, { s with memo := s.memo.insert (k, e) y })
def share (e : Expr) : W Expr := memo 5 e (pure e)
/-- The term of strip x. -/
unsafe def quote (type : Expr) (x : NonScalar) (whole named := false) : W Expr := do
  if type.isConstOf ``Nat then return ← share (mkRawNatLit (unsafeCast x))
  if type.isConstOf ``String then
    let s : String := unsafeCast x
    return ← share <| if s.utf8ByteSize = s.length then mkApp2 (mkConst ``lettered) (mkRawNatLit s.length) (mkRawNatLit (s.foldr (·.toNat + 128 * ·) 0 <<< 28 + (hash s).toNat % 2 ^ 28)) else mkStrLit s
  if type.isConstOf ``Rat then if let some e := (← get).rats[(unsafeCast x : Rat)]? then return e
  let (number, hole, parts) ← (← get).shapes[type]?.getDM do
    let stripped ← withLocalDeclD `x type fun v => do
      let some c ← synthInstance? (mkApp (mkConst ``Control) type) | pure none
      let e ← whnfCore (← withTransparency .instances (whnf (mkApp3 (mkConst ``strip) type c v)))
      pure (if e.hasFVar then none else some e)
    let T ← whnf type
    let parts ← if stripped.isSome ∨ T.isForall ∨ T.isAppOf ``Array ∨ T.isConstOf ``Nat then pure default else do
      let I ← getConstInfoInduct T.getAppFn.constName!; let ls := T.getAppFn.constLevels!; let any := mkConst ``NonScalar
      let result ← mkAppM ``Prod #[mkConst ``Nat, ← mkAppM ``List #[any]]
      let minors ← I.ctors.toArray.mapIdxM fun i c => do forallTelescope (← inferType (mkAppN (mkConst c ls) T.getAppArgs)) fun xs _ => do
        let held ← (← xs.filterM (notM <| isProof ·)).mapM (fun (v : Expr) => mkAppOptM ``unsafeCast #[none, any, v])
        mkLambdaFVars xs (← mkAppM ``Prod.mk #[toExpr i, ← mkListLit any held.toList])
      evalExpr _ (← mkArrow T result) (.lam `x T (mkAppN (mkConst (mkCasesOnName I.name) (1 :: ls)) (T.getAppArgs ++ #[.lam `x T result .default, .bvar 0] ++ minors)) .default) .unsafe
    modifyGet fun s => let y := (s.shapes.size, stripped, parts); (y, { s with shapes := s.shapes.insert type y })
  if let some e := hole then return e
  if let some e ← (← get).quoted type x then return e
  let number := 2 * number + whole.toNat
  if let some y := (← get).seen[(ptrAddrUnsafe x, number)]? then return y.2
  let T ← memo 0 type (whnf type); let ls := T.getAppFn.constLevels!
  let e ← if T.isConstOf ``Nat then pure (mkRawNatLit (unsafeCast x))
    else if T.isAppOf ``Array then mkApp2 (mkConst ``Array.mk ls) T.appArg! <$> (do
      let cons ← share (mkApp (mkConst ``List.cons ls) T.appArg!)
      (← (unsafeCast x : Array NonScalar).mapM (quote T.appArg! ·)).foldrM (fun a l => (if l.approxDepth > 39 then (name ·) else share) (mkApp2 cons a l)) (← share (mkApp (mkConst ``List.nil ls) T.appArg!))) else do
    let (i, held) := parts x; let I := T.getAppFn.constName!; let lines := T == toTypeExpr (List (List Nat))
    let mut e ← share (mkAppN (mkConst (← getConstInfoInduct I).ctors[i]! ls) T.getAppArgs); let mut t ← memo 1 e (inferType e); let mut held := held
    while t.isForall do
      let d := t.bindingDomain!.cleanupAnnotations.headBeta
      let a ← if (← memo 2 d (toExpr <$> isProp d)).isConstOf ``true then (if d.isEq ∧ d.appArg!.isConstOf ``true then mkApp2 (mkConst ``rising_of) (d.getArg! 1).appArg! <$> mkEqRefl d.appArg! else mkDecideProof d) else do
        let y := held.head!; held := held.tail
        if (I, t.bindingName!) == (``Parameters, `direct) ∧ !(← get).pure ∧ ((← getEnv).find? ((← get).top ++ `quick.direct)).any (·.value!.appArg!.bindingBody!.hasLooseBVars) then pure (mkConst ((← get).top ++ `quick.direct)) else
        if t.bindingName! == `ways then (do
          let s ← get; let l := s.inputs.map (·.1)
          if ← (if s.fixed then pure s.ways.isAnonymous <||> (·.isSome) <$> s.quoted d y else pure (noWays (unsafeCast y))) then mkAppOptM ``pure #[d.bindingBody!.appFn!, none, d.bindingDomain!]
          else return mkAppN (mkConst (s.ways ++ `quick)) (if s.fixed then #[l[2]!, l[0]!] else #[l[0]!])) else
        if !whole ∧ (I, t.bindingName!) ∈ unreadFields then memo 3 d (mkAppOptM ``default #[d, none]) else
          quote d y (I ∈ [``TiedLeaf, ``Sealed, ``Tie] ∨ t.bindingName! == `q ∧ d.isConstOf ``Leaf ∨ whole ∧ I == ``List ∨ (I, t.bindingName!) == (``Vouched, `said)) (I ∈ [``Record, ``Parameters, ``Assoc] ∨ (named ∨ lines) ∧ t.bindingName! == `tail)
      e := mkApp e a; t := t.bindingBody!.instantiate1 a
    if named ∧ e.hash % 64 = 0 ∨ I == ``Prod ∧ (T.getArg! 0).isConstOf ``String ∧ T.appArg!.isAppOf ``List ∨ lines ∧ !named ∧ i = 1 ∨ !named ∧ e.approxDepth > 40 ∧ I ∉ ``Prod :: ``MProd :: ``ForInStep :: twinned [``Bfloat.Sites] ∨ I ∈ [``TermOf, ``QueryTerm, ``SheetState, ``Atom, ``Grid, ``Table, ``Ruled, ``Model.Planned, ``Subtype, ``Queries, ``Rat, ``Program, ``Bfloat.Site, ``Bfloat.Plan, ``Chain.Region, ``Chain.Trees, ``BinaryRoot, ``Tensor, ``KL.Bf16.Entry, ``Parameters] ++ (← get).shared then name e T else share e
  if type.isConstOf ``Rat then modify fun s => { s with rats := s.rats.insert (unsafeCast x) e }
  modifyGet fun s => (e, { s with seen := s.seen.insert (ptrAddrUnsafe x, number) (x, e) })
/-- Proves ∀ y, strip y = value → what k proves. -/
def intro (type value c right : Expr) (held : NonScalar) (k : Expr → Expr → W Expr) : W Expr :=
  withLocalDeclD `y type fun y => do withLocalDeclD `h (← mkEq (mkApp3 (mkConst ``strip) type c y) value) fun h => do
    modify fun s => { s with known := s.known.push ⟨y, type, value, h, c, right, held⟩ }
    mkLambdaFVars #[y, h] (← k y h)
/-- Drops most of what was written. -/
unsafe def lighter (type : Expr) (x : NonScalar) : NonScalar :=
  if type.isAppOf ``Prod then let (a, b) : NonScalar × NonScalar := unsafeCast x; unsafeCast (a, lighter type.appArg! b)
  else if type.isConstOf ``Transcript then let s : Transcript := unsafeCast x
    if s.advice ∨ s.share != 0 then x else unsafeCast { s with steps := #[], tosses := s.tosses.back?.toArray, names := #[], data := #[], known := #[], checks := #[], covers := #[], notes := #[], fed := #[] }
  else x
def owed (n : Name) : Expr := mkApp (mkConst `owed) (mkConst n)
/-- The proof becomes the theorem n, from the claims n.Owed. -/
def aside (n : Name) (goal proof : Expr) : W Expr := do
  let both ← instantiateMVars (mkApp goal proof); let more ← IO.mkRef []
  both.forEach' fun e => do if e.isAppOfArity `owed 1 then more.modify (·.insert e); pure false else pure true
  let used := (collectFVars {} both).fvarSet; let more ← more.get
  let xs := ((← get).known.filter fun y => [y.var, y.proof].any (used.contains ·.fvarId!)).flatMap fun y => #[y.var, y.proof]
  withLocalDeclD `h (← define (n ++ `Owed) (mkAndN (more.map (·.appArg!) ++ [mkConst ``True]))) fun h => do
    let proof := both.appArg!.replace fun e => if e.isAppOfArity `owed 1 then some (.proj ``And 0 ((more.idxOf e).repeat (.proj ``And 1) h)) else none
    addDecl (.thmDecl { name := n, levelParams := [], type := ← mkForallFVars (#[h] ++ xs) both.appFn!, value := ← mkLambdaFVars (#[h] ++ xs) proof })
    Quick.note s!"{n} proved {← IO.monoMsNow}"; pure (mkAppN (mkConst n) (#[owed (n ++ `Owed)] ++ xs))
/-- The lists of sites in a value, with the way to them. -/
partial def sitesIn (way value : Expr) : MetaM (List (Expr × Expr)) := do
  if let some (.defnInfo d) := value.constName?.bind (← getEnv).find? then return ← sitesIn way d.value
  if let some c := (twinned [``Bfloat.Sites]).find? (value.isAppOf <| · ++ `mk) then return [(.proj c 1 way, value.getArg! 1)]
  if value.isAppOf ``Prod.mk then [0, 1].flatMapM fun i => sitesIn (.proj ``Prod i way) (value.getArg! (i + 2)) else pure []
/-- Proves ∃ y, e = some y ∧ Q y. -/
unsafe def part (e β Q : Expr) (items : Option Expr) (k : Expr → W Expr) (split : Option (W Expr) := none) (wrap : Expr → Expr := id) (whole : Expr := e) : W Expr := do
  let read := (← get).known.filter fun x => e.containsFVar x.var.fvarId!
  let unit := mkConst ``Unit; let (c, r) ← controlOf unit; let nil := mkConst ``Unit.unit
  let pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
  let x : Known := read.foldr (init := ⟨nil, unit, nil, ← mkEqRefl nil, c, r, unsafeCast ()⟩) fun a b => let two := #[a.type, b.type, a.ctl, b.ctl]
    ⟨pair a.type b.type a.var b.var, mkApp2 (mkConst ``Prod [0, 0]) a.type b.type, pair a.type b.type a.value b.value,
      mkAppN (mkConst ``strip_pair) (two ++ #[a.var, a.value, b.var, b.value, a.proof, b.proof]), mkAppN (mkConst ``instControlProd) two,
      mkAppN (mkConst ``instRightProd) (two ++ #[a.right, b.right]), unsafeCast (a.held, b.held)⟩
  let result := mkApp (mkConst ``Option [0]) β
  let (f, _) := read.foldr (init := (Expr.lam `x unit e .default, unit)) fun a (f, rest) => let two := mkApp2 (mkConst ``Prod [0, 0]) a.type rest
    (.lam `x two (mkApp5 (mkConst ``Prod.casesOn [1, 0, 0]) a.type rest (.lam `x two result .default) (.bvar 0) (.lam `x a.type (f.abstract #[a.var]) .default)) .default, two)
  let (c, r) ← match items with
    | none => controlOf β
    | some α => do let (c, r) ← controlOf α; pure (mkApp2 (mkConst ``Control.instList) α c, mkApp3 (mkConst ``Control.instRightList) α c r)
  let (g, run) ← (← get).parts[f]?.getDM do
    let g := (← get).name ++ .mkSimple s!"part{(← get).parts.size}"
    let inputs := (← get).inputs
    let closed (e : Expr) := inputs.foldrM (fun c f => do withLocalDeclD `c (← inferType c.1) fun v => mkLambdaFVars #[v] (f.replace fun e => if e == c.1 then v else none)) e
    copies [(← define g (mkAppN (← define (g ++ `at) (← closed (mkApp5 (mkConst ``leads) x.type β x.ctl c f))) (inputs.map (·.1)).toArray)).constName!] (← get).name
    let once ← IO.mkRef #[]
    f.forEach' fun e => do
      unless e.isApp ∧ !e.isAppOf ``List.map ∧ !e.hasLooseBVars ∧ inputs.any (·.1.occurs e) do return true
      if (← whnf (← inferType e)).getAppFn.constName?.any (· ∈ [``List, ``Nat, ``Model, ``Outline, ``KL.Ten.Longer]) then once.modify (·.push e); pure false else pure true
    let eval (e : Expr) (more : Array NonScalar) : W NonScalar :=
      return (inputs.map (·.2) ++ more.toList).foldl (fun g c => (unsafeCast g : NonScalar → NonScalar) c) (← evalDry (← closed e))
    let once ← once.get
    let f' ← withLocalDeclsDND (← once.mapM fun e => return (`c, ← inferType e)) fun vs => mkLambdaFVars vs (f.replace fun a => (once.idxOf? a).map (vs[·]!))
    let run := unsafeCast (← try eval f' (← once.mapM (eval · #[])) catch _ => eval f #[])
    modifyGet fun s => ((g, run), { s with parts := s.parts.insert f (g, run) })
  let s0 ← get; let start ← IO.getNumHeartbeats
  let some held ← IO.lazyPure fun _ => run x.held | throwError "the run fails in{indentExpr e}"
  let beats := ((← IO.getNumHeartbeats) - start) / 1000
  let waits := split.isSome ∧ (beats > 3200 ∨ (e.find? (·.constName?.any (·.components.contains `closeLarge))).isSome)
  if let some other := split then if waits ∧ !s0.waits then return ← other
  let held := lighter β held
  let u ← match items with
    | none => quote β held >>= (name · β)
    | some α => do mkListLit α (← (unsafeCast held : List NonScalar).mapM (quote α · >>= (name · α)))
  let n := (← get).name ++ .mkSimple s!"Check{(← get).checks.size}"; let g := (← get).name ++ g; let quick := mkConst (g ++ `quick)
  Quick.note s!"{n} {g} {← IO.monoMsNow} {beats} {(e.getUsedConstants.filter fun c => c ∈ (s0.cut ++ s0.finer.flatMap (·.1))).toList}"
  let ends := Expr.lam `y β (mkApp3 (mkConst ``Eq [1]) β (mkApp3 (mkConst ``strip) β c (.bvar 0)) u) .default; let xs := read.flatMap fun y => #[y.var, y.proof]
  let given := (← unfoldDefinition? u).getD u
  let (check, use) ← match (← sitesIn (.bvar 0) x.value).getLast?.filter fun q => !waits ∧ !q.2.isAppOf ``List.nil ∧ q.2.occurs given with
    | none => pure (mkApp5 (mkConst ``Checked) x.type β quick x.value u,
        mkAppN (mkConst ``Checked.use) #[x.type, β, x.ctl, c, x.right, f, quick, x.value, u, x.var, mkConst (g ++ `quick_eq)])
    | some (way, sites) => do
      let γ ← inferType sites; let d := (← controlOf γ).1; let path := .lam `x x.type way .default; let w := .lam `x γ (given.replace fun e => if e == sites then some (.bvar 0) else none) .default
      let name := s0.name ++ .mkSimple s!"kept{path.hash}"; let kept := mkConst (s0.name ++ name ++ `quick)
      unless (← getEnv).contains name do discard (define name (mkApp5 (mkConst ``keeps) x.type γ x.ctl d path)); copies [name] s0.name
      pure (mkApp7 (mkConst ``Framed) x.type β γ quick kept w x.value, mkAppN (mkConst ``Framed.use) #[x.type, β, γ, x.ctl, c, d, x.right, f, quick, x.value, x.var, path, kept, w,
        mkConst (g ++ `quick_eq), mkConst (s0.name ++ name ++ `quick_eq), ← mkEqRefl (mkApp3 (mkConst ``strip) γ d (mkApp path x.var))])
  let claim ← if waits then mkForallFVars xs (mkApp whole ends) else pure check
  let old ← memo 4 claim (pure (mkConst n)); discard <| define n (if old.isConstOf n then claim else mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Option [0]) unit) (toExpr (some ())) (toExpr (some ())))
  modify fun s => { s with checks := s.checks.push n, pure := false }; modifyCache fun _ => {}
  let rest ← aside (n ++ `then) (.forallE `y β (.forallE `h ends.bindingBody! (mkApp Q (.bvar 1)) .default) .default) (← intro β u c r held fun y _ => k y)
  if waits then return mkAppN (mkConst ``Runs.mono) (whole.getAppArgs ++ #[ends, Q, mkAppN (owed old.constName!) xs, rest])
  pure <| wrap <| mkAppN use #[owed old.constName!, x.proof, Q, rest]
def names (e : Expr) (l : List Name) : Bool := (e.find? fun e => e.constName?.any (· ∈ l)).isSome
def isTest (tests : List String) (e : Expr) : Bool := e.isAppOfArity ``require 2 && tests.any (e.appArg! == mkStrLit ·)
def long (e : Expr) : W Bool := do let s ← get; pure (names e (``modelWords :: s.cut ++ s.opens ++ s.splitAt) || s.tests ≠ [] && (e.find? (isTest s.tests)).isSome)
/-- It reads the state for a test, or on which branch the run is. -/
def looks (e : Expr) : W Bool := do
  let s ← get; let on (c : Name) := e.isAppOfArity ``bind 6 && (e.getArg! 4 :: (e.getArg! 4).getAppArgs.toList.getLast?.toList).any (·.isAppOf c)
  pure (s.tests ≠ [] && (on ``parameters && names e [``Parameters.direct] || on ``get && (e.find? (isTest s.tests)).isSome))
/-- Values of this type hold steps. -/
def steers (more : List Name) (type : Expr) : Bool := names type ([``Seating, ``Model.Marked, ``P, ``R, ``F, ``O, ``Bfloat.Layering, ``Chain.Seen] ++ more) || (type.find? fun e => e.isForall && names e.getForallBody (twinned [``Atom, ``Tensor])).isSome
/-- Unfolds up to the next bind, loop, lift or part. -/
partial def head (e : Expr) : W Expr := do
  let e ← whnfCore e
  let .const c _ := e.getAppFn | pure e
  let env ← getEnv; let s ← get
  if s.splitAt.contains c ∧ names e [s.top ++ `quick.direct] ∨ c ∈ [``require, ``modelWords] then return e
  if e.isAppOfArity ``Option.mapM 6 ∧ e.appArg!.isAppOf ``Option.filter then return ← head (mkApp e.appFn! (← whnfD e.appArg!))
  if s.opens.contains c ∨ c ∈ [``liftM, ``id, ``Bind.bindLeft, ``Runs.after, ``Option.mapM, ``Option.elim, ``List.head?] ∨ isMatcherCore env c ∨ isSparseCasesOn env c then head ((← instantiateValueLevelParams (← getConstInfo c) e.getAppFn.constLevels!).beta e.getAppArgs)
  else if c ∈ [``monadLift, ``MonadLift.monadLift] then head (← withTransparency .instances (unfoldProjInst? e)).get!
  else if c = ``ite ∧ !(e.getArg! 1).hasFVar then head (e.getArg! (if (← whnfD (e.getArg! 2)).isAppOf ``isTrue then 3 else 4))
  else if c ∈ (twinned [``Text]).map (· ++ `run) then head (← projectCore? (← head e.appArg!) 1).get!
  else if c = ``Prod.fst ∧ (e.getArgD 2 e).isAppOf ``Prod.mk then head (((e.getArg! 2).getArg! 2).beta (e.getAppArgs.extract 3))
  else if c = ``Prod.casesOn ∨ c = ``MProd.casesOn then let x := e.getArg! 3; head ((e.getArg! 4).beta (#[.proj c.getPrefix 0 x, .proj c.getPrefix 1 x] ++ e.getAppArgs.extract 5))
  else if c.getRoot == `Readable ∧ c.getPrefix != ``Runs ∧ !(← get).cut.contains c ∧ (env.find? c matches some (.defnInfo _)) ∧ (← long e) then head (← unfoldDefinition e)
  else pure e
unsafe def walk (goal : Expr) : W Expr := do
  let env ← getEnv; let plain := ``Prod :: (← get).steering; let shown := (← get).shown
  let applied (l : List Name) (e : Expr) := !e.hasLooseBVars && l.any fun n => e.isAppOfArity n (env.find? n).get!.type.getNumHeadForalls
  let goal ← Meta.transform (← Core.betaReduce goal) (post := fun e => do
    let some (i, x) := (match e, e.getAppFn.constName?.bind env.getProjectionFnInfo? with
      | .proj _ i x, _ => some (i, x) | _, some p => if p.ctorName.getPrefix ∈ plain ∧ e.getAppNumArgs = p.numParams + 1 then some (p.i, e.appArg!) else none
      | _, _ => none) | return .done e
    return .done ((← projectCore? x i).getD e))
  if goal.isTrue then return mkConst ``True.intro
  if let some (a, b) := goal.app2? ``Or then return ← if (← get).second then mkApp3 (mkConst ``Or.inr) a b <$> walk b else mkApp3 (mkConst ``Or.inl) a b <$> walk a
  if let some (a, b) := goal.and? then let x ← walk a; modify ({ · with second := true }); return mkApp4 (mkConst ``And.intro) a b x (← walk b)
  if let some (type, a, u) := goal.eq? then
    let Q := Expr.lam `y type (mkApp3 goal.getAppFn type (mkApp a.appFn! (.bvar 0)) u) .default
    return mkApp4 (mkConst ``known) type a.appArg! Q (← part (← mkAppM ``some #[a.appArg!]) type Q none fun _ => do (·.proof) <$> (← get).known.back?.getDM failure)
  if goal.isAppOf ``Ends then
    let type ← inferType goal.appArg!
    return mkApp4 (mkConst ``known) type goal.appArg! goal.appFn! (← part (← mkAppM ``some #[goal.appArg!]) type goal.appFn! none fun _ => do
      let some y := (← get).known.back? | failure
      mkAppM ``Ends.of #[y.proof])
  let turn : W Unit := modify fun s => { s with cut := s.finer.head!.1, opens := s.finer.head!.2, finer := s.finer.tail, back := (s.cut, s.opens) :: s.back, fine := true }
  if goal.isAppOf ``Runs.Resumed then
    modify fun s => { s with cut := s.back.head!.1, opens := s.back.head!.2, back := s.back.tail, finer := (s.cut, s.opens) :: s.finer, fine := s.back.length > 1 }
    return ← walk goal.appArg!
  let #[m, monad, σ, α, stacked, x, z, Q] := goal.getAppArgs | throwError "no run{indentExpr goal}"
  let steers := steers (← get).steering; let look := (← get).values = 1
  let opened := steers α || α.isAppOf ``ForInStep; let x ← if look || opened || (← long x) then head x else pure x
  let runs (x : Expr) := mkAppN goal.getAppFn #[m, monad, σ, α, stacked, x, z, Q]
  let by' (rule : Name) (x := x) (given : List (Name × Expr) := []) (k : Expr → W Expr := walk) : W Expr := do
    Quick.note s!"rule {rule} {← IO.monoMsNow}"
    let (xs, kinds, result) ← forallMetaTelescope (← inferType (mkConst rule))
    for v in xs do for y in given.lookup (← v.mvarId!.getDecl).userName.eraseMacroScopes do discard (isDefEq v y)
    unless ← withTransparency .instances (isDefEq result (runs x)) do throwError "{rule} doesn't fit{indentExpr x}"
    if rule == ``Runs.test then xs[xs.size - 2]!.mvarId!.assign (← mkEqRefl (mkConst ``true))
    for v in xs, i in kinds do if i.isInstImplicit ∧ !(← v.mvarId!.isAssigned) then v.mvarId!.assign (← synthInstance (← inferType v))
    pure (mkApp (← instantiateMVars (mkAppN (mkConst rule) xs.pop)) (← k (← instantiateMVars (← inferType xs.back!))))
  if let some e := (mkApp x z).find? (applied shown) then
    let u ← if e.isAppOf ``Text.parameters then (·.get!) <$> projectCore? (← head e.appArg!) 0 else unfoldDefinition e
    return ← walk ((runs x).replace fun a => if a == e then u else none)
  let once := (← get).once; let fits := applied once
  if let some e := (mkApp x z).find? fun e => fits e ∧ !e.getAppArgs.any (·.find? fits |>.isSome) then
    modify ({ · with pure := true })
    let type ← inferType e; let at' := Expr.lam `v type (((runs x).replace fun a => if a == e then mkFVar ⟨`v⟩ else none).abstract #[mkFVar ⟨`v⟩]) .default
    return mkApp4 (mkConst ``known) type e at' (← part (← mkAppM ``some #[e]) type at' none fun v => walk (mkApp at' v))
  let d := mkConst ((← get).top ++ `quick.direct)
  if (← get).splitAt.any x.isAppOf ∧ d.occurs x then
    let at' := Expr.lam `d (mkConst ``Bool) (← kabstract (runs x) d) .default; let no ← walk (mkApp at' (mkConst ``false)); modify ({ · with second := true })
    return mkApp4 (mkConst ``Bool.rec [0]) at' no (← walk (mkApp at' (mkConst ``true))) d
  let told (other : W Expr) : W Expr := do
    for n in (← get).facts do
      let (xs, _, claim) ← forallMetaTelescope (← getConstInfoDefn n).value
      let some (type, a, b) := claim.eq? | throwError "no equation"
      let motive ← withTransparency .instances (kabstract (runs x) a)
      if motive.hasLooseBVars then
        for v in xs do if let some (_, _, y) := (← inferType v).eq? then v.mvarId!.assign (← mkEqRefl y)
        let a ← instantiateMVars a; let back := mkApp4 (mkConst ``Eq.symm [1]) type a b (← instantiateMVars (mkAppN (owed n) xs))
        return mkApp6 (mkConst ``Eq.ndrec [0, 1]) type b (.lam `y type motive .default) (← walk (motive.instantiate1 b)) a back
    other
  let pair := mkApp2 (mkConst ``Prod [0, 0]) α σ
  let split : W Expr := do turn; by' ``Runs.resume
  let leaf := told do part (mkApp7 (mkConst ``attempt) m monad σ α stacked x z) pair Q none (fun y => walk (mkApp Q y)) (if (← get).finer.any (fun l => names x (l.1 ++ l.2)) then some split else none) (mkApp (mkApp8 (mkConst ``Runs.of) m monad σ α stacked x z Q)) (runs x).appFn!
  if look then
    if x.isAppOf ``StateT.lift then return ← by' ``Runs.lift
    modify ({ · with values := 0 }); return ← if x.isConstOf ``parameters then by' ``Runs.either else by' ``Runs.get (← whnfR (← withTransparency .instances (whnf x)))
  if ← looks x then modify ({ · with values := 1 }); return ← by' ``Runs.bind
  if isTest (← get).tests x then return ← by' ``Runs.test
  if x.isAppOf ``Runs.onward then if (← whnfCore x.appArg!).isAppOf ``ForInStep.yield then return ← walk (runs (← whnfCore (← unfoldDefinition x)))
  if x.isAppOfArity ``pure 4 then return ← by' ``Runs.pure
  unless ← long x do
    unless opened do return ← leaf
    if x.isAppOfArity ``bind 6 ∨ [``ite, ``List.rec, ``Option.rec].any x.isAppOf then pure () else if x.isAppOfArity ``Functor.map 6 then return ← by' ``Runs.map else
      return ← by' ``Runs.kept x [] fun k => lambdaTelescope k.appArg! fun ts b => do
        let Q ← mkLambdaFVars ts b.appArg!; part b.appFn!.appArg!.appFn!.appArg! σ Q none fun y => walk (mkApp Q y)
  if x.isApp ∧ !x.isAppOf ``StateT.run then if (← whnfR (← inferType x.appFn!)).isAppOf ``StateT then return ← by' ``Runs.run (← mkAppM ``StateT.run #[x.appFn!, x.appArg!])
  if x.isAppOfArity ``bind 6 then
    if x.appArg!.isAppOf ``Runs.onward ∧ !names x (← get).opens ∧ !((← get).fine ∧ names x (← get).cut) then return ← leaf
    if steers (x.getArg! 2) || (← long (x.getArg! 4)) then return ← by' ``Runs.bind
    let f ← withLocalDeclD `a (x.getArg! 2) fun a => do mkLambdaFVars #[a] (← head (mkApp x.appArg! a))
    if f.bindingBody!.isAppOfArity ``bind 6 ∧ !(← long (f.bindingBody!.getArgD 4 x)) ∧ !(← looks f.bindingBody!) ∧ !steers (f.bindingBody!.getArgD 2 x) then
      let inner (i : Nat) := f.updateLambdaE! f.bindingDomain! (f.bindingBody!.getArg! i)
      by' ``Runs.merge (mkApp x.appFn! f) [(`f, inner 4), (`g, inner 5)]
    else by' ``Runs.bind
  else if x.isLambda then by' ``Runs.enter
  else if x.isAppOf ``Functor.map then by' ``Runs.map
  else if x.isAppOf ``List.foldlM then by' (if (← get).fine ∧ !steers (x.getArg! 3) ∨ (twinned [``Chain.playRound]).any (x.getArg! 4).isAppOf then ``Runs.inPieces else ``Runs.foldlM) x [(`n, toExpr (if names x (twinned [``Chain.playRound]) then 1056 else if names x [``followLine] ∧ names x [``Menu.Hybrid.scanWays] then 192 else if names x (twinned [``followLine]) then 96 else 2))]
  else if x.isAppOf ``ite then by' ``Runs.branch x [] fun k => lambdaTelescope k.appArg! fun ts e => do
    let Q ← mkLambdaFVars ts e.appArg!; let bool := mkConst ``Bool
    part e.appFn!.appArg!.appFn!.appArg! bool Q none fun y => do
      let some v := (← get).known.back? | failure
      let b : Bool := unsafeCast v.held
      return mkApp6 (mkConst ``Eq.ndrec [0, 1]) bool (toExpr b) Q (← walk (runs (x.getArg! (if b then 3 else 4)))) y (mkApp4 (mkConst ``Eq.symm [1]) bool y (toExpr b) v.proof)
  else if x.isAppOf ``List.forM then by' ``Runs.forM
  else if x.isAppOf ``List.mapM then by' ``Runs.mapM
  else if x.isAppOf ``SeqLeft.seqLeft then by' ``Runs.left
  else if x.isAppOf ``drawPrime ∨ x.isAppOf ``modelWords then by' ``Runs.tied
  else if x.isAppOf ``List.rec ∨ x.isAppOf ``Option.rec then
    let item := x.getArg! 0; let l := x.getArg! 4; let (c, r) ← controlOf item; let list := mkApp (mkConst ``List [0]) item
    let on (v : Expr) := runs (x.replace fun e => if e == l then v else none); let option := x.isAppOf ``Option.rec
    if item.isConstOf ``Nat then
      let type ← inferType l; let at' ← withLocalDeclD `v type fun v => mkLambdaFVars #[v] (on v)
      return mkApp4 (mkConst ``known) type l at' (← part (← mkAppM ``some #[l]) type at' none fun v => do
        let some y := (← get).known.back? | failure
        let u ← whnfD y.value
        pure (mkApp6 (mkConst ``Eq.ndrec [0, 1]) type u at' (← walk (on u)) v (mkApp4 (mkConst ``Eq.symm [1]) type v u y.proof)))
    let at' ← withLocalDeclD `l list fun v => mkLambdaFVars #[v] (on (if option then mkApp2 (mkConst ``List.head? [0]) item v else v))
    let l' := if option then mkApp2 (mkConst ``Option.toList [0]) item l else l
    let proof := mkApp4 (mkConst ``known) list l' at' <| ← part (← mkAppM ``some #[l']) list at' item fun v => do
      let some y := (← get).known.back? | failure
      let a :: rest := (unsafeCast y.held : List NonScalar) |
        return mkApp6 (mkConst ``Runs.isNil) item c v at' y.proof (← walk (on (mkApp (mkConst (if option then ``none else ``List.nil) [0]) item)))
      let (t, ts) := (y.value.getArg! 1, y.value.getArg! 2)
      mkApp8 (mkConst ``Runs.isCons) item c v at' t ts y.proof <$> intro item t c r a fun a _ => intro list ts y.ctl y.right (unsafeCast rest) fun l _ =>
        walk (on (if option then mkApp2 (mkConst ``some [0]) item a else mkApp3 (mkConst ``List.cons [0]) item a l))
    if option then return mkApp4 (mkConst ``Runs.listed) item (← withLocalDeclD `o (← inferType l) fun v => mkLambdaFVars #[v] (on v)) l proof else pure proof
  else if x.isAppOf ``List.flatMapM then by' ``Runs.flatMapM
  else if x.isAppOf ``StateT.lift then by' ``Runs.lift
  else if x.isAppOf ``StateT.run then by' ``Runs.run
  else if x.isAppOf ``StateT.run' then by' ``Runs.run'
  else if x.isAppOfArity ``forIn 8 then
    let l := x.getArg! 5; let item := x.getArg! 2
    if (x.getArg! 1).isAppOf ``Array then return ← by' ``Runs.array
    if (← get).fine ∧ (!l.hasFVar ∨ steers item) then let l ← whnfD l; return ← by' (if l.isAppOf ``List.nil then ``Runs.done else ``Runs.unroll) (mkAppN x.getAppFn (x.getAppArgs.set! 5 l))
    let (c, r) ← controlOf item
    if let some y := (← get).known.find? (fun y => y.var == l ∧ !y.value.isConst) then
      if let a :: rest := (unsafeCast y.held : List NonScalar) then
        let tail (k a h : Expr) := intro y.type (y.value.getArg! 2) y.ctl y.right (unsafeCast rest) fun l h' => do walk (← instantiateForall k #[a, h, l, h'])
        by' ``Runs.cons x [(`h, y.proof)] fun k => intro item (y.value.getArg! 1) c r a (tail k)
      else by' ``Runs.nil x [(`h, y.proof)]
    else
      let at' ← withLocalDeclD `l (x.getArg! 1) fun v => mkLambdaFVars #[v] (runs (mkAppN x.getAppFn (x.getAppArgs.set! 5 v)))
      return mkApp4 (mkConst ``known) (x.getArg! 1) l at' (← part (← mkAppM ``some #[l]) (x.getArg! 1) at' item fun v => walk (mkApp at' v))
  else Quick.note s!"leaf {x.getAppFn}"; leaf
/-- What calls the cuts, or is opened. -/
def above (env : Environment) : List Name → List Name → List Name :=
  let all : List (Name × NameSet) := env.constants.fold (fun l n i => if n.getRoot == `Readable ∧ !n.components.contains `quick ∧ i.isDefinition then (n, i.value!.getUsedConstantsAsSet) :: l else l) []
  fun cut opens => Nat.repeat (n := 16) (fun opens : List Name => opens ++ (all.filter fun q : Name × NameSet => !(cut ++ opens).contains q.1 && (cut ++ opens).any q.2.contains).map (·.1)) opens
/-- Adds the theorem NAME.runs: if the checks hold, so does the claim, which unfolds to a run for each Boolean. The inputs get names,
and so do the programs that it leaves open. -/
unsafe def cutClaim (name : Name) (claim : Expr) (inputs : List (Name × Expr)) (plan : Plan) : MetaM Unit := do
  let named ← inputs.mapM fun (n, value) => do
    let c ← define (name ++ n) value; compileDecls #[name ++ n]; setReducibleAttribute (name ++ n); pure (c, (← evalConst NonScalar (name ++ n)))
  let settings ← claim.getUsedConstants.toList.filterM fun n => return (← getConstInfo n).type.isConstOf ``KL.Ten.Settings
  let named := named ++ (← settings.mapM fun n => return (mkConst n, ← evalConst _ n))
  let claim := claim.replace fun e => ((inputs.zip named).find? (·.1.2 == e)).map (·.2.1)
  let above := above (← getEnv)
  discard <| define (name ++ `plan) (toExpr ([plan.facts, plan.steering, plan.shared, plan.once, plan.shown, plan.smaller, plan.smallest, [plan.ways, plan.quoting], inputs.map (name ++ ·.1)], plan.fixed))
  let direct := name ++ `quick.direct; let known := claim.getAppArgs.filter (!·.isMVar)
  StateRefT'.run' (s := { plan with top := name, name, opens := above plan.cut plan.opens, inputs := named ++ [(mkConst direct, unsafeCast false)], finer := [plan.smaller, plan.smallest].map fun l => (l, above l []) }) do
    for p in claim.getAppArgs.filter (·.isMVar), (n, d) in [(`program, false), (`direct, true)] do
      let some result ← (unsafeCast <$> evalDry (mkApp3 (mkConst ``outcome) known.pop.back! known.back! (toExpr d)) : MetaM (Option NonScalar)) | throwError "the text doesn't expand"
      p.mvarId!.assign (← define (name ++ n) (← quote (mkConst ``Program) result))
    let claim ← instantiateMVars claim; let A := Expr.lam `d (mkConst ``Bool) (← unfoldDefinition claim).bindingBody! .default
    let some proof ← tryCatchRuntimeEx (do some <$> walk (mkApp A (← define direct (mkApp (mkConst ``doubtful) A)))) (fun e => do logWarning e.toMessageData; pure none) | return
    discard (aside (name ++ `runs) claim (mkApp2 (mkConst ``forBoth) A proof))
def someProgram : MetaM Expr := mkFreshExprSyntheticOpaqueMVar (mkConst ``Program)
/-- The text gives NAME.program. -/
unsafe def cutUp (name : Name) (text choices : Expr) (cut smaller opens facts : List Name) (ways := Name.anonymous) : MetaM Unit := do
  let some model := [``Mixed.mk, ``Far.mk, ``Bfloat.mk, ``Model.mk].findSome? (fun c => text.find? (·.isAppOf c)) | throwError "no model"
  cutClaim name (mkApp3 (mkConst ``Gives) text choices (← someProgram)) [(`model, model), (`choices, choices)] { cut, smaller, opens, facts, ways }
/-- NAME.gives, from all checks and these proofs of the facts. -/
partial def conclude (name : Name) (facts : List Name) : MetaM Unit := do
  let facts ← facts.mapM fun n => return ((← getConstInfo n).type, mkConst n)
  let rec all : Expr → MetaM Expr
    | .app (.app _ p) q => return mkApp4 (mkConst ``And.intro) p q (← all p) (← all q)
    | .const ``True _ => pure (mkConst ``True.intro)
    | c@(.const n@(.str pre s) _) => do
      if s = "Owed" then
        addDecl (.thmDecl { name := n ++ `holds, levelParams := [], type := c, value := ← all (← getConstInfoDefn n).value }); return mkConst (n ++ `holds)
      if pre == name then return mkConst (.str pre s.decapitalize)
      let some y ← facts.findM? (isDefEq c ·.1) | throwError "no proof of {c}"
      pure y.2
    | _ => failure
  let value := mkApp (mkConst (name ++ `runs)) (← all (mkConst (name ++ `runs.Owed)))
  addDecl (.thmDecl { name := name ++ `gives, levelParams := [], type := ← inferType value, value })
/-- The value of a quoted term. -/
unsafe def unquote (e : Expr) : StateRefT (Std.HashMap Expr NonScalar) W NonScalar := do
  if let .lit (.natVal n) := e then return unsafeCast n
  (← get)[e]?.getDM do
    let top := (← getThe Walker).top; let c := e.getAppFn.constName?.getD .anonymous
    let y ← if c == ``lettered then do
        let n : Nat := unsafeCast (← unquote e.appArg!); pure (unsafeCast (String.ofList ((List.range (unsafeCast (← unquote e.appFn!.appArg!))).map fun i => .ofNat (n >>> (7 * i + 28) % 128))))
      else if c == top ++ `quick.direct then pure (unsafeCast false)
      else if c.getPrefix == top ∧ c.getString!.startsWith "value" then do
        let v := (← getConstInfoDefn c).value; modifyThe Walker fun s => { s with named := s.named.insert v e }; unquote v
      else if let (some (.ctorInfo k), true) := ((← getEnv).find? c, e.isApp) then do
        let head := mkAppN e.getAppFn (e.getAppArgs.extract 0 k.numParams)
        let make ← (← get)[mkApp head head]?.getDM do let y ← evalDry (← etaExpand head); modifyGet fun s => (y, s.insert (mkApp head head) y)
        let mut t ← memo 1 head (inferType head); let mut y := make
        for a in e.getAppArgs.extract k.numParams do
          let proof := (← memo 2 t.bindingDomain! (toExpr <$> isProp t.bindingDomain!)).isConstOf ``true
          y := (unsafeCast y : NonScalar → NonScalar) (← if proof then pure (unsafeCast ()) else unquote a); t := t.bindingBody!.instantiate1 a
        pure y
      else evalDry (e.replace fun | .const (.str n "quick") l => mkConst n l | _ => none)
    discard (share e); modifyGet fun s => (y, s.insert e y)
/-- Has the kernel prove the checks with these numbers. Those that wait are cut up first. -/
unsafe def prove (name : Name) (mine : Nat → Bool) (facts : List Name := []) : MetaM Unit := do
  for i in [0:100000] do
    let some (.defnInfo d) := (← getEnv).find? (name ++ .mkSimple s!"Check{i}") | break
    if mine i ∧ !d.value.isEq then
      let t ← IO.monoMsNow
      let plain := d.value.isAppOf ``Checked ∨ d.value.isAppOf ``Framed
      unless plain do
        let plan ← getConstInfoDefn (name ++ `plan); let above := above (← getEnv)
        let ([told, steering, shared, once, shown, cut, smallest, [ways, quoting], inputs], fixed) ← evalExpr (List (List Name) × Bool) plan.type plan.value | failure
        let inputs := (← inputs.mapM fun n => return (mkConst n, ← evalConst NonScalar n)) ++ [(mkConst (name ++ `quick.direct), unsafeCast false)]
        let quoted ← if quoting.isAnonymous then pure fun _ _ => pure none else evalConst _ quoting
        let start : Walker := { top := name, name := d.name, facts := told, steering, shared, once, shown, cut, opens := above cut [], ways, fixed, inputs, quoted, fine := true
                                finer := [(smallest, above smallest [])], back := [([], [])] }
        forallTelescope d.value fun xs goal => StateRefT'.run' (s := start) do
          StateRefT'.run' (s := {}) do
            discard (unquote goal.appArg!.bindingBody!.appArg!)
            for h in xs do if let some (type, .app (.app _ c) y, value) := (← inferType h).eq? then
              let y : Known := ⟨y, type, value, h, c, ← synthInstance (mkApp2 (mkConst ``Control.Right) type c), ← unquote value⟩
              modifyThe Walker fun s => { s with known := s.known.push y }
          discard (aside (d.name ++ `runs) (mkConst d.name) (← mkLambdaFVars xs (← walk goal)))
        prove d.name fun _ => true
        conclude d.name facts
      let value ← if plain then whnfCore (← unfoldDefinition d.value) >>= (mkEqRefl ·.appArg!) else pure (mkConst (d.name ++ `gives))
      addDecl (.thmDecl { name := name ++ .mkSimple s!"check{i}", levelParams := [], type := mkConst d.name, value })
      Quick.note s!"{name} check{i} {(← IO.monoMsNow) - t} ms"
end Readable.Kernel.Walk
