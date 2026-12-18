-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Rooms
import Sets.Bf1616K128K.Rooms
import Sets.Bf1616K128KTotals.Rooms
import Sets.Bf164KClassifier.Rooms
import Sets.Bf168K.Rooms
import Sets.Bf168KAlone.Rooms
import Sets.Bf168KPacked.Rooms
import Sets.Bf16Alone.Rooms
import Sets.Bf16Classifier.Rooms
import Sets.Bf16Packed.Rooms
import Sets.Fastest.Rooms
import Sets.Fastest256K.Rooms
import Sets.Fastest8K.Rooms
import Sets.Fastest8KClassifier.Rooms
import Sets.Fastest8KPacked.Rooms
import Sets.FastestClassifier.Rooms
import Sets.FastestPacked.Rooms
import Sets.FastestQuiet.Rooms
import Sets.Hidden.Rooms
import Sets.Hidden128K.Rooms
import Sets.Hidden8K.Rooms
import Sets.HiddenBf16.Rooms
import Sets.HiddenBf168K.Rooms
import Top.Published
import Proofs.Earlier.Published

/-! The rooms of each published protocol, and their files. -/
namespace Statements
open Readable Sets

/-- The room whose batches read the most places comes first. -/
def Published.rooms : Published → Σ last, Fin (last + 1) → Room
  | fastest => ⟨0, fun i => (Fastest.rooms.get i).2⟩
  | fastestPacked => ⟨0, fun i => (FastestPacked.rooms.get i).2⟩
  | fastestQuiet => ⟨0, fun i => (FastestQuiet.rooms.get i).2⟩
  | fastestClassifier => ⟨0, fun i => (FastestClassifier.rooms.get i).2⟩
  | fastest8K => ⟨3, fun i => (Fastest8K.rooms.get i).2⟩
  | fastest8KPacked => ⟨3, fun i => (Fastest8KPacked.rooms.get i).2⟩
  | fastest8KClassifier => ⟨3, fun i => (Fastest8KClassifier.rooms.get i).2⟩
  | fastest256K => ⟨4, fun i => (Fastest256K.rooms.get i.rev).2⟩
  | bf16 => ⟨0, fun i => (Bf16.rooms.get i).2⟩
  | bf16Packed => ⟨0, fun i => (Bf16Packed.rooms.get i).2⟩
  | bf16Classifier => ⟨0, fun i => (Bf16Classifier.rooms.get i).2⟩
  | bf168K => ⟨3, fun i => (Bf168K.rooms.get i).2⟩
  | bf168KPacked => ⟨3, fun i => (Bf168KPacked.rooms.get i).2⟩
  | bf164KClassifier => ⟨2, fun i => (Bf164KClassifier.rooms.get i).2⟩
  | bf1616K128KTotals => ⟨3, fun i => (Bf1616K128K.rooms.get (i.castAdd 4)).2⟩
  | bf1616K128K => ⟨7, fun i => (Bf1616K128K.rooms.get i).2⟩
  | bf16Alone => ⟨0, fun i => (Bf16Alone.rooms.get i).2⟩
  | bf168KAlone => ⟨3, fun i => (Bf168KAlone.rooms.get i).2⟩
  | hiddenBf16 => ⟨0, fun i => (HiddenBf16.rooms.get i).2⟩
  | hiddenBf168K => ⟨3, fun i => (HiddenBf168K.rooms.get i).2⟩
  | hidden => ⟨0, fun i => (Hidden.rooms.get i).2⟩
  | hidden8K => ⟨2, fun i => (Hidden8K.rooms.get i).2⟩
  | hidden128K => ⟨3, fun i => (Hidden128K.rooms.get i).2⟩
def Published.all : List Published :=
  fastest ::
  fastestPacked ::
  fastestQuiet ::
  fastestClassifier ::
  fastest8K ::
  fastest8KPacked ::
  fastest8KClassifier ::
  fastest256K ::
  bf16 ::
  bf16Packed ::
  bf16Classifier ::
  bf168K ::
  bf168KPacked ::
  bf164KClassifier ::
  bf1616K128KTotals ::
  bf1616K128K ::
  bf16Alone ::
  bf168KAlone ::
  hiddenBf16 ::
  hiddenBf168K ::
  hidden ::
  hidden8K ::
  hidden128K ::
  []
def AuxiliaryFiles.circuits (files : AuxiliaryFiles) := filesOn files
end Statements
