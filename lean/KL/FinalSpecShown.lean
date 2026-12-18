-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpecShown.lean: what a verifier learns, in the words of spec and parameters. After KL/FinalBitsLists. -/
import KL.FinalBitsLists
import KL.DslTie
noncomputable section
open scoped ENNReal Classical
namespace KL.Dsl
open StatementLanguage (Learned Statement)
/-- **A client learns** its requests, scores, places and bits, and what the parameters list as shown. -/
def Inputs.clientLearns (x : Inputs) : List Learned := [.ownRequests, .ownScores, .orderInBatch] ++ Dsl.shown x.parameters ++ [.ownBits]
/-- Opened slots show the revealed bits besides. -/
def Inputs.slotsShow (x : Inputs) : List Learned := x.guards.inner.learned ++ Dsl.shown x.parameters
theorem lookup_set (fields : List (String × Value)) (key other new) : (fields.map fun x => if x.1 = key then (key, new) else x).lookup other = if other = key then (fields.lookup key).map fun _ => new else fields.lookup other := by
  induction fields with
  | nil => simp
  | cons x l ih => obtain ⟨a, b⟩ := x; by_cases c : a = key <;> by_cases d : other = key <;> by_cases e : other = a <;> simp_all [List.lookup_cons, beq_false_of_ne, Ne.symm]
theorem shown_atKey (parameters key) : Dsl.shown (.node "protocol" (atKey parameters key).fields) = Dsl.shown parameters := by
  have k : ((Value.node "protocol" (atKey parameters key).fields).field "shown").items = (parameters.field "shown").items.filter (· ≠ .word "roots") := by
    cases parameters <;> try rfl
    rename_i fields; simp only [atKey, List.foldl, Value.set, Value.fields, Value.field, lookup_set, String.reduceEq, if_false, if_true]; cases fields.lookup "shown" <;> rfl
  simp only [Dsl.shown, k, List.mem_filter, List.filterMap_filter]
  refine ite_congr (by simp) (fun _ => List.filterMap_congr fun x _ => ?_) fun _ => rfl
  split; · rfl
  rename_i no; obtain rfl : x = .word "roots" := by simpa using no
  decide
theorem Inputs.lists {x : Inputs} {text} (whole : x.whole text) : Entry.tellsOwnBits (some text) ∧ ∀ S : Statement, text = Says.printed S → Says.Legible S → S.clientLearns = x.clientLearns ∧ S.bitsShown = x.slotsShow := by
  have k := meant_key (readKey_keyText (ok_of whole.1))
  refine ⟨by simp [Entry.tellsOwnBits, k, Spec.statement], fun S e l => ?_⟩
  have l := Option.some.inj (Eq.trans (Eq.symm l) (e ▸ k))
  rw [clientLearns, slotsShow, ← shown_atKey _ x.key]; exact ⟨congrArg (·.clientLearns) l, congrArg (·.bitsShown) l⟩
end KL.Dsl
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
open StatementLanguage (Learned)
variable [Lifetime] {setup : Setup} {kinds : ℕ → Bool} {rooms : Rooms kinds}
/-- **Nothing is learned beyond the lists**, between providers on the same plans: the first without asks, both with asks for any slots. Renewals show besides that they happen. -/
theorem Once.nothingBeyondShown (formed : setup.FormedOnce) (provider : Provider setup) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens)
    (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    ∀ other : Provider setup, other.plans = provider.plans → ∀ safeguard' weights' (routine' : Routine setup other.plans safeguard' weights'),
    (let error := keyedHidingError setup + 1 / 2 ^ 151
      let Alike (words : List Learned) limits := AlikeWhere (provider.onceService routine).handsBits (other.onceService routine').handsBits
        (fun batch => words.map (provider.toldWithBits safeguard weights batch)) (fun batch => words.map (other.toldWithBits safeguard' weights' batch)) limits (error + error)
      Alike inputs.clientLearns { provider.limits with parts := 0 } ∧ Alike (inputs.clientLearns ++ inputs.slotsShow) provider.limits) ∧
    let told (words : List Learned) (provider : Provider setup) safeguard weights (batch : VerifiableInference.Batch (Option setup.Places)) :=
      (batch.corrupted, batch.mode.map fun places => words.map (provider.toldWithBits safeguard weights ⟨places, batch.members⟩))
    ∀ budget, provider.Renews budget → let error := keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166
      let Alike words limits := AlikeWhere (provider.onceServiceWithLinks routine budget).handsBitsInTurns (other.onceServiceWithLinks routine' budget).handsBitsInTurns
        (told words provider safeguard weights) (told words other safeguard' weights') limits (error + error)
      Alike inputs.clientLearns { provider.limitsWithLinks with parts := 0 } ∧ Alike (inputs.clientLearns ++ inputs.slotsShow) provider.limitsWithLinks := by
  obtain ⟨tells, same⟩ := Dsl.Inputs.lists tie.whole; obtain ⟨S, a, b, k⟩ := listsAreCompleteWithBits formed provider routine read tells
  rw [← (same S a b).1, ← (same S a b).2]; exact k
/-- **For a set**, by the inputs of one of its long keys, if the mode is shown or each batch goes in the room asked. -/
theorem Rooms.Once.nothingBeyondShown (formed : rooms.FormedOnce) (provider other : rooms.Provider) (same : other.plans = provider.plans ∧ other.first = provider.first)
    (room) (long : (rooms.files room).layout.lineup.lengthy) {pin texts text tokens} (read : (rooms.setup room).Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties (rooms.files room).schedules (rooms.files room).layout text) :
    ((.mode ∈ inputs.clientLearns ∨ ∀ one ∈ [provider, other], ∀ weights safeguard asked requests, one.pick weights safeguard asked requests = asked) → ∀ budget, provider.Renews budget → ∀ safeguard safeguard' weights weights'
      (routine : Routine provider.toStaff safeguard weights) (routine' : Routine other.toStaff safeguard' weights'), provider.PicksBy routine ∧ other.PicksBy routine' → let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166
    let told (words : List Learned) (one : rooms.Provider) safeguard weights (batch : VerifiableInference.Batch (Option rooms.Places)) := (batch.corrupted, batch.mode.map fun asked => words.map (one.toldWithBits safeguard weights batch asked))
    let Alike words limits := AlikeWhere (Service.handsBitsInTurns (provider.onceService routine budget)) (Service.handsBitsInTurns (other.onceService routine' budget))
      (told words provider safeguard weights) (told words other safeguard' weights') limits (error + error)
    Alike inputs.clientLearns { provider.limits with parts := 0 } ∧ Alike (inputs.clientLearns ++ inputs.slotsShow) provider.limits) := by
  obtain ⟨tells, lists⟩ := Dsl.Inputs.lists tie.whole; obtain ⟨S, a, b, k⟩ := listsAreCompleteWithBits formed provider other same room long read tells
  rw [← (lists S a b).1, ← (lists S a b).2]; exact k
end KL.Final
