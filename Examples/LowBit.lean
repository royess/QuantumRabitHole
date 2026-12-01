import QuantumRabitHole

namespace WordRAMExamples
open Crypto

/-- Select the payload word following the header as the result buffer. -/
def lowBit : Prog Empty Empty := .cons (.atom (.acopy 0 1)) .nil

/-- Text costs one, the parameter `1` weighs one word, and copying it costs one.
Reading a one-bit result at the new output pointer selects the low bit. -/
theorem lowBit_correct (header payload : Word) :
    ((lowBit.run .empty nofun nofun [1] 3 [header, payload] 1).map
      fun r => (r.halted, r.cost, r.out)) = [(true, 3, BitVec.ofNat 1 payload.toNat)] := by
  rfl'

end WordRAMExamples
