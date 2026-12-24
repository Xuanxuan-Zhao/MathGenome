import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

namespace YeChenExp

abbrev IsWeakTest := @Specs.YeChenExp.WeakData.IsWeakTest
abbrev LocallyL2On := @Specs.YeChenExp.WeakData.LocallyL2On
abbrev HasWeakPartialOn := @Specs.YeChenExp.WeakData.HasWeakPartialOn
abbrev HasWeakGradientOn := @Specs.YeChenExp.WeakData.HasWeakGradientOn
abbrev SobolevOn := @Specs.YeChenExp.WeakData.SobolevOn
abbrev wirtinger := Specs.YeChenExp.WeakData.wirtinger
abbrev wirtingerBar := Specs.YeChenExp.WeakData.wirtingerBar
abbrev HasWeakDzOn := Specs.YeChenExp.WeakData.HasWeakDzOn
abbrev HasWeakDbarOn := Specs.YeChenExp.WeakData.HasWeakDbarOn
abbrev SphereBeltramiCoefficient := Specs.YeChenExp.WeakData.SphereBeltramiCoefficient
abbrev IsMeasurableBeltrami := Specs.YeChenExp.WeakData.IsMeasurableBeltrami
abbrev BeltramiBound := Specs.YeChenExp.WeakData.BeltramiBound
abbrev SphereChart := Specs.YeChenExp.WeakData.SphereChart
abbrev sphereChart := Specs.YeChenExp.WeakData.sphereChart
abbrev beltramiInChart := Specs.YeChenExp.WeakData.beltramiInChart
abbrev reciprocalDerivative := Specs.YeChenExp.WeakData.reciprocalDerivative
abbrev SphereVectorField := Specs.YeChenExp.WeakData.SphereVectorField
abbrev vectorInChart := Specs.YeChenExp.WeakData.vectorInChart
abbrev ContinuousSphereVectorField := Specs.YeChenExp.WeakData.ContinuousSphereVectorField
abbrev SobolevSphereVectorField := Specs.YeChenExp.WeakData.SobolevSphereVectorField
abbrev VectorDbarEquation := Specs.YeChenExp.WeakData.VectorDbarEquation
abbrev normalizationMark := Specs.YeChenExp.WeakData.normalizationMark
abbrev NormalizedVectorField := Specs.YeChenExp.WeakData.NormalizedVectorField
abbrev chartMapDomain := Specs.YeChenExp.WeakData.chartMapDomain
abbrev chartMap := Specs.YeChenExp.WeakData.chartMap
abbrev HasPositiveUnitWinding := Specs.YeChenExp.WeakData.HasPositiveUnitWinding
abbrev OrientationPreserving := Specs.YeChenExp.WeakData.OrientationPreserving
abbrev SolvesBeltramiOn := Specs.YeChenExp.WeakData.SolvesBeltramiOn
abbrev SolvesSphereBeltrami := Specs.YeChenExp.WeakData.SolvesSphereBeltrami
abbrev IsNormalizedBeltramiSolution := Specs.YeChenExp.WeakData.IsNormalizedBeltramiSolution
abbrev sphericalScale := Specs.YeChenExp.WeakData.sphericalScale
abbrev sphericalHilbertSchmidtSq := Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq
abbrev sphericalDirichletEnergy := Specs.YeChenExp.WeakData.sphericalDirichletEnergy
abbrev HasSphereDirichletEnergy := Specs.YeChenExp.WeakData.HasSphereDirichletEnergy
abbrev smoothSphericalDirichletEnergy := Specs.YeChenExp.WeakData.smoothSphericalDirichletEnergy

theorem reciprocal_beltrami : Specs.YeChenExp.WeakData.reciprocal_beltrami_type := by
  intro β u hu
  simp [Specs.YeChenExp.WeakData.beltramiInChart, Specs.YeChenExp.Field.pullback,
    Specs.YeChenExp.WeakData.reciprocalDerivative, (hasDerivAt_inv hu).deriv]

private theorem norm_reciprocalDerivative (z : ℂ) :
    ‖Specs.YeChenExp.WeakData.reciprocalDerivative z‖ = (‖z‖ ^ 2)⁻¹ := by
  simp [Specs.YeChenExp.WeakData.reciprocalDerivative, norm_inv, norm_pow]

private theorem sphericalScale_ne_zero (z : ℂ) : Specs.YeChenExp.WeakData.sphericalScale z ≠ 0 :=
  one_div_ne_zero (by positivity)

private theorem sphericalScale_inv {z : ℂ} (hz : z ≠ 0) :
    Specs.YeChenExp.WeakData.sphericalScale z⁻¹ = ‖z‖ ^ 2 * Specs.YeChenExp.WeakData.sphericalScale z := by
  have hn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  unfold Specs.YeChenExp.WeakData.sphericalScale
  rw [norm_inv]
  field_simp
  ring

/-- Express the spherical Hilbert–Schmidt norm using the two real columns of
the differential in the orthonormal coordinate directions `1, I`. -/
theorem sphericalHilbertSchmidtSq_columns (z w x y : ℂ) :
    sphericalHilbertSchmidtSq z w (wirtinger x y) (wirtingerBar x y) =
      (sphericalScale w / sphericalScale z) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  unfold sphericalHilbertSchmidtSq Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq
  congr 1
  unfold wirtinger wirtingerBar Specs.YeChenExp.WeakData.wirtinger
    Specs.YeChenExp.WeakData.wirtingerBar
  simp only [Complex.sq_norm]
  rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofNat]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- Changing only the source coordinate by inversion leaves the spherical
squared Hilbert–Schmidt norm unchanged. -/
theorem sphericalHilbertSchmidtSq_source_inv :
    Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq_source_inv_type := by
  intro z w p q hz
  have hn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs := sphericalScale_ne_zero z
  have hd : ‖Specs.YeChenExp.WeakData.reciprocalDerivative z⁻¹‖ = ‖z‖ ^ 2 := by
    rw [norm_reciprocalDerivative, norm_inv, inv_pow, inv_inv]
  unfold Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq
  rw [sphericalScale_inv hz]
  simp only [norm_mul, Complex.norm_conj, hd]
  field_simp

/-- Changing only the target coordinate by inversion leaves the spherical
squared Hilbert–Schmidt norm unchanged. -/
theorem sphericalHilbertSchmidtSq_target_inv :
    Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq_target_inv_type := by
  intro z w p q hw
  have hn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hw
  have hs := sphericalScale_ne_zero z
  unfold Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq
  rw [sphericalScale_inv hw]
  simp only [norm_mul, norm_reciprocalDerivative]
  field_simp

end YeChenExp
