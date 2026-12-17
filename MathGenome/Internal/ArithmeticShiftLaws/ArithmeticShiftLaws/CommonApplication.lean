import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CommonApplication
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.A2Inverse
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.A3Independence

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CommonF
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.IntegerNoise
namespace ArithmeticShiftLaws.CommonApplication

/-- Use the arithmetic estimates to choose frequencies and obtain the common
noise representation while preserving the prescribed integer shift limit. -/
theorem integer_conditional.{u} (joint : IntegerNoiseSpec.integerNoiseStatement.{u}) :
    CommonApplicationSpec.integerStatement.{u} := by
  intro A _ _ _ V Q W D G hV hQ hW hG hreduce r m b N L hN htight default ν₀ hlim
  obtain ⟨φ, t, C, Γ, a, d, P, hφ, hfreq, _, hC, ha, hd, hlimP, hmap, hdecode, hnoise⟩ :=
    joint V Q W D G hV hQ hW hG hreduce r m b N L hN htight default ν₀ hlim none
      A2Inverse.phaseInverse
  exact ⟨φ, t, C, Γ, a, d, P, hφ, hfreq, hC, ha, hd, hlimP, hmap, hdecode,
    hnoise (Or.inl ArithmeticShiftLaws.residualFactorization)⟩

/-- Apply the original-cutoff inverse bound and same-cutoff residual factorization
to the rational sampling theorem. -/
theorem rational_conditional.{u} (joint : CommonFSpec.rationalStatement.{u}) :
    CommonApplicationSpec.rationalStatement.{u} := by
  intro A _ _ _ V Q W D G hV hQ hW hG hreduce m r b N L hN htight
  exact joint V Q W D G hV hQ hW hG hreduce b N L hN htight
    A2Inverse.phaseInverse ArithmeticShiftLaws.residualFactorization

/-- Combine the unconditional parts of Theorem F with its rational
sampling rule after applying the arithmetic estimates. -/
theorem common_conditional.{u}
    (retained : CommonFSpec.retainedDataStatement.{u})
    (dimension : CommonFSpec.vectorDimensionStatement.{u})
    (site : CommonFSpec.oneSiteStatement.{u})
    (joint : CommonFSpec.rationalStatement.{u})
    (affine : CommonFSpec.affineReadingStatement.{u})
    (zero : CommonFSpec.zeroStatement.{u}) :
    CommonApplicationSpec.commonStatement.{u} :=
  ⟨retained, dimension, site, rational_conditional joint, affine, zero⟩

end ArithmeticShiftLaws.CommonApplication

universe v8_closure_eb8c8aef850352da_u0
theorem _root_.«ArithmeticShiftLaws».«CommonApplication».«common» : _root_.«ArithmeticShiftLaws».«CommonApplicationSpec».«commonStatement».{v8_closure_eb8c8aef850352da_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonApplication».«common_conditional».{v8_closure_eb8c8aef850352da_u0} (@_root_.«ArithmeticShiftLaws».«CommonF».«retainedData».{v8_closure_eb8c8aef850352da_u0}) (@_root_.«ArithmeticShiftLaws».«CommonF».«vectorDimension».{v8_closure_eb8c8aef850352da_u0}) (@_root_.«ArithmeticShiftLaws».«CommonF».«oneSite».{v8_closure_eb8c8aef850352da_u0}) (@_root_.«ArithmeticShiftLaws».«CommonF».«rational».{v8_closure_eb8c8aef850352da_u0}) (@_root_.«ArithmeticShiftLaws».«CommonF».«affineReading».{v8_closure_eb8c8aef850352da_u0}) (@_root_.«ArithmeticShiftLaws».«CommonF».«zero».{v8_closure_eb8c8aef850352da_u0})
theorem _root_.«ArithmeticShiftLaws».«CommonApplication».«integer» : _root_.«ArithmeticShiftLaws».«CommonApplicationSpec».«integerStatement».{v8_closure_eb8c8aef850352da_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonApplication».«integer_conditional».{v8_closure_eb8c8aef850352da_u0} (@_root_.«ArithmeticShiftLaws».«IntegerNoise».«integerNoise».{v8_closure_eb8c8aef850352da_u0})
theorem _root_.«ArithmeticShiftLaws».«CommonApplication».«rational» : _root_.«ArithmeticShiftLaws».«CommonApplicationSpec».«rationalStatement».{v8_closure_eb8c8aef850352da_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonApplication».«rational_conditional».{v8_closure_eb8c8aef850352da_u0} (@_root_.«ArithmeticShiftLaws».«CommonF».«rational».{v8_closure_eb8c8aef850352da_u0})
