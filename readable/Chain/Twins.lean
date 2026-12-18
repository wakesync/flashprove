-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the stages of long requests. -/
import Prover.ChainBatch
import Chain.PrimeStage
import Chain.RunTwins
import Floats.BatchTwins
noncomputable section
namespace Readable.Direct
open Readable.Chain
@[reducible] def telling : Behind := ⟨Chain.Told, _, inferInstance⟩
@[den] theorem den_tellStage [Setting] {ω} : den ω (@exactStageWith Chain.Told) (@exactAny.V _ telling) := @exactAny.den _ telling _
twin tellWithin chain joinOn finishing wideStart
namespace Dy
open Bfloat List Chain
inherit_typeD Readable.Chain.Told End OnPairs
inheritD finishing wideStart Readable.Chain.Told.all Sheet.letGo
twin_structureD Readable.Chain.Course
variable [Setting] [M : Far] {ω : World}
theorem den_regionP {a : Readable.Chain.Region} {b} (h : den ω a b) : Direct.den ω a b.toP := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
  den_tensorP h.2.2.2.2.1, den_tensorP h.2.2.2.2.2.1, den_tensorP h.2.2.2.2.2.2.1,
  forall₂_map_right_iff.2 (h.2.2.2.2.2.2.2.1.imp fun _ _ => den_tensorP), den_tensorP h.2.2.2.2.2.2.2.2.1, trivial⟩
@[denD] theorem den_chain {a a' b b' c c'} (g : den ω a a') (h : den ω b b') (k : den ω c c') :
    den ω (chain a b c) (chain.V a' (b'.map (·.toP)) c') :=
  chain.den _ le_rfl _ _ g _ le_rfl _ _ (forall₂_map_right_iff.2 (h.imp fun _ _ => den_regionP)) _ le_rfl _ _ k
@[denD] theorem den_joinOn {a a' b b' c c'} (g : den ω a a') (h : den ω b b') (k : den ω c c') :
    den ω (joinOn a b c) (joinOn.V a' b' (c'.map (.map (·.toP) id))) :=
  joinOn.den _ le_rfl _ _ g _ le_rfl _ _ h _ le_rfl _ _ (forall₂_map_right_iff.2 (k.imp fun _ _ => .imp_left den_regionP))
omit M
attribute [local instance high] seatingOverPrime
@[denD] theorem den_tellWithin [Far] {q q' a a' b b' c c' d d' e e' f f'} : den ω q q' → den ω a a' → den ω b b' → den ω c c' → den ω d d' →
    den ω e e' → den ω f f' → den ω (@tellWithin _ q a b c d e f) (tellWithin.V q' a' b' c' d' e' (f'.map (·.toP))) := fun q a b c d e f =>
  tellWithin.den _ le_rfl _ _ q _ le_rfl _ _ a _ le_rfl _ _ b _ le_rfl _ _ c _ le_rfl _ _ d _ le_rfl _ _ e _ le_rfl _ _
    (forall₂_map_right_iff.2 (f.imp fun _ _ => den_outputP))
instance : Defaults (Kept × List Model.Shape) := ⟨fun _ => ⟨⟨rfl, rfl⟩, .nil⟩⟩
@[denD] theorem den_untold : den ω ({} : Readable.Chain.Told) ⟨[], [], []⟩ := ⟨.nil, .nil, .nil, trivial⟩
attribute [denD] den_farFunction
twinD Course.keys Course.all foldKeys Course.fold Chain.Step.run Course.ready Readable.Chain.joined Chain.stages
end Readable.Direct.Dy
