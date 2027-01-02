import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.AdditionReader
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.MultiplicationReader

namespace PC2D1.FND05.C04_11

theorem obstructions : Spec.obstructions := by
  intro s hPA hns
  obtain ⟨m, _, hm, _, _, hlarge, encode⟩ := NonstandardSeparator.separator
  obtain ⟨u, hsep⟩ := encode hPA hns
  have pos : ∀ n, 0 < m n := fun n => Nat.lt_trans Nat.zero_lt_one (hlarge n)
  have undec := C02_06.inseparable _ hsep
  constructor
  · intro hadd
    exact undec (AdditionReader.reader hPA hadd u m hm pos).2
  · intro hmul
    obtain ⟨c, _, readCode⟩ := MultiplicationReader.reader hPA hmul u
    exact undec (readCode m hm pos).2.2

end PC2D1.FND05.C04_11
