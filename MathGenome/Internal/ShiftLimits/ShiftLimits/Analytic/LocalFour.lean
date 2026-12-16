import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.LocalFour
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalFour

open LocalUniformity.EquivalentCriteriaSpec

namespace ShiftLimits.Analytic.LocalFour

theorem fixedTests.{u,v} : LocalFourSpec.fixedTestsStatement.{u,v} := by
  intro j hj f X H hbounded hmul hX hH hw primitiveOnly hcomplete htwist
  have had : Admissible f X H :=
    ⟨hbounded, fun m => (OrdinaryV89.multiplicative_dichotomy (f m)).mpr (hmul m),
      hX, hH, hw⟩
  apply OrdinaryV89.LocalFour.fixedTests.{u,v} j hj f X H had primitiveOnly _ htwist
  intro hprimitive m
  rcases hcomplete hprimitive m with hm | hzero
  · exact hm.2
  · intro a b ha hb
    rw [hzero (a * b) (Nat.mul_pos ha hb), hzero a ha, zero_mul]

theorem equivalentCriteria.{u,v} : LocalFourSpec.equivalentCriteriaStatement.{u,v} := by
  intro j hj f X H hbounded hmul hX hH hw
  obtain ⟨hnil, hpoly, htwists, hprimitive⟩ :=
    OrdinaryV89.LocalFour.equivalentCriteria j hj f X H hbounded hmul hX hH hw
  refine ⟨⟨?_, fun h => hnil.mpr h.1⟩, hpoly, htwists, hprimitive⟩
  intro hgowers
  exact ⟨hnil.mp hgowers,
    fixedTests.{u,v} j hj f X H hbounded hmul hX hH hw false (by simp)
      (htwists.mp hgowers)⟩

end ShiftLimits.Analytic.LocalFour
