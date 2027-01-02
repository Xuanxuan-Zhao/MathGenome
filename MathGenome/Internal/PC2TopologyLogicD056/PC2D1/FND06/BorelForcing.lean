import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelForcing
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomAvoidance
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomChain
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomComplete
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomReading
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomDefinability

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomAvoidance
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomChain
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomComplete
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomReading
namespace PC2D1.FND06.BorelForcing

/-- Assemble the two Borel forcings, using the same null quotient for both
directions of the correspondence and for the interpretation of ground joins. -/
theorem borelForcing_conditional.{u}
    (avoidance : Expected.randomAvoidance.{u})
    (chain : Expected.randomChain.{u})
    (complete : Expected.randomComplete.{u})
    (reading : Expected.randomReading.{u}) : Expected.borelForcing.{u} := by
  intro W h o a ho ha I
  cases I with
  | meager => exact meagerForcing W h o a ho ha
  | null =>
    let : Nonempty W := ⟨o⟩
    obtain ⟨B, pres⟩ := Quotient.build h ho ha .null
    obtain ⟨ccc, cyl⟩ := chain h ho ha pres
    have comp := complete h ho ha pres
    have joins : HasJoins (ForceAtomic.rel W) B := comp.2.1
    refine ⟨B, pres, presentationForcing h pres, ccc, comp, cyl, ?_⟩
    exact correspondenceOfReadings h ho ha pres ccc joins cyl
      (avoidance h ho ha pres) (reading h ho ha pres) (randomDefinability h ho ha pres)

end PC2D1.FND06.BorelForcing

universe v8_closure_d22a4b8ffc3ac9b9_u0
theorem _root_.«PC2D1».«FND06».«BorelForcing».«borelForcing» : _root_.«PC2D1».«FND06».«BorelForcing».«Expected».«borelForcing».{v8_closure_d22a4b8ffc3ac9b9_u0} :=
  @_root_.«PC2D1».«FND06».«BorelForcing».«borelForcing_conditional».{v8_closure_d22a4b8ffc3ac9b9_u0} (@_root_.«PC2D1».«FND06».«BorelForcing».«randomAvoidance».{v8_closure_d22a4b8ffc3ac9b9_u0}) (@_root_.«PC2D1».«FND06».«BorelForcing».«randomChain».{v8_closure_d22a4b8ffc3ac9b9_u0}) (@_root_.«PC2D1».«FND06».«BorelForcing».«randomComplete».{v8_closure_d22a4b8ffc3ac9b9_u0}) (@_root_.«PC2D1».«FND06».«BorelForcing».«randomReading».{v8_closure_d22a4b8ffc3ac9b9_u0})
