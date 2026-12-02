import Mathlib.RingTheory.LittleWedderburn

namespace TopicsUA.Tame

/-- Wedderburn's little theorem for the given multiplication of a finite division ring (TC08). -/
theorem finiteDivisionRingMulComm (D : Type*) [DivisionRing D] [Finite D] (x y : D) :
    x * y = y * x :=
  (littleWedderburn D).mul_comm x y

end TopicsUA.Tame
