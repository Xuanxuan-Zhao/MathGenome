import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberSobolev

noncomputable section
open MeasureTheory
namespace JointExpansions.AN16.FiberSobolev

abbrev lineBundle : Expected.lineBundleType := @JointExpansions.AN16.lineBundle

abbrev offsetDensity : Expected.offsetDensityType := @JointExpansions.AN16.offsetDensity

abbrev planeBundleMeasure : Expected.planeBundleMeasureType := @JointExpansions.AN16.planeBundleMeasure

abbrev lineBundleMeasure : Expected.lineBundleMeasureType := @JointExpansions.AN16.lineBundleMeasure

abbrev planeSobolevMeasure : Expected.planeSobolevMeasureType := @JointExpansions.AN16.planeSobolevMeasure

abbrev lineSobolevMeasure : Expected.lineSobolevMeasureType := @JointExpansions.AN16.lineSobolevMeasure

abbrev radonSobolevMeasure : Expected.radonSobolevMeasureType := @JointExpansions.AN16.radonSobolevMeasure

abbrev PlaneSobolev : Expected.PlaneSobolevType := @JointExpansions.AN16.PlaneSobolev

abbrev LineSobolev : Expected.LineSobolevType := @JointExpansions.AN16.LineSobolev

abbrev RadonSobolev : Expected.RadonSobolevType := @JointExpansions.AN16.RadonSobolev

abbrev antipodal : Expected.antipodalType := @JointExpansions.AN16.antipodal

abbrev signedReflection : Expected.signedReflectionType := @JointExpansions.AN16.signedReflection

abbrev radonReflection : Expected.radonReflectionType := @JointExpansions.AN16.radonReflection

abbrev evenRadon : Expected.evenRadonType := @JointExpansions.AN16.evenRadon

abbrev ObjectSobolev : Expected.ObjectSobolevType := @JointExpansions.AN16.ObjectSobolev

abbrev objectSobolevNorm : Expected.objectSobolevNormType := @JointExpansions.AN16.objectSobolevNorm

end JointExpansions.AN16.FiberSobolev

namespace JointExpansions.AN16
variable {n : ℕ} [NeZero n] {q : ℝ}

theorem radonReflection_ae (g : RadonSobolev n q) :
    ⇑(radonReflection n q g) =ᵐ[radonSobolevMeasure n q] g ∘ signedReflection :=
  Lp.coeFn_compMeasurePreserving g (signedReflection_preserving n q)

theorem mem_evenRadon_iff (g : RadonSobolev n q) :
    g ∈ evenRadon n q ↔
      ∀ᵐ p ∂radonSobolevMeasure n q, g (antipodal p.1, -p.2) = g p := by
  change radonReflection n q g - g = 0 ↔
    g ∘ signedReflection =ᵐ[radonSobolevMeasure n q] ⇑g
  rw [sub_eq_zero]
  exact ⟨fun h => (radonReflection_ae g).symm.trans (by rw [h]),
    fun h => Lp.ext ((radonReflection_ae g).trans h)⟩

end JointExpansions.AN16
