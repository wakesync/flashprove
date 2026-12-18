-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the text to what the Rust verifier runs. -/
import Emit.Room
import FV.Lower.Note
import FV.Lower.Twin
import KL.BondMain
namespace Readable
open KL.Entry KL.Hash
/-- **The programs of the Rust verifier**, by emit, seal and lower, for a key or its twin. -/
def Room.bytecode (r : Room) (given : String → Option ByteArray) (twin : Bool) (keys : ByteArray) : Option FV.Programs :=
  (r.written given FV.Note.mark FV.Note.twinMark).toOption.bind fun x =>
    if twin then (x.2.bind fun a => KL.Bond.sealing (blake false a) a keys).bind (FV.lowerTwin · |>.toOption)
    else (sealingAll FV.Note.mark (blake false x.1) x.1 keys).bind (FV.lower · |>.toOption)
end Readable
