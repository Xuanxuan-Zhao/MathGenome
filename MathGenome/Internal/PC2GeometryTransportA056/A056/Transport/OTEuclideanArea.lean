import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEuclideanArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.JacobianData

open MeasureTheory Set
open scoped ENNReal

namespace A056.OTEuclideanArea

variable {n : ℕ} {U A : Set (E n)} {G : E n → E n}

private theorem multiplicity (hAU : A ⊆ U) (hi : InjOn G A) (w : E n → ℝ≥0∞) :
    weightedMultiplicity U G (A.indicator (w ∘ G)) = (G '' A).indicator w := by
  funext y
  rw [Area.weighted_tsum]
  by_cases hy : y ∈ G '' A
  · rw [indicator_of_mem hy]
    obtain ⟨x, hx, rfl⟩ := hy
    let p : fiber U G (G x) := ⟨x, hAU hx, rfl⟩
    rw [tsum_eq_single p]
    · exact indicator_of_mem hx _
    · intro q hq
      exact indicator_of_notMem (show q.val ∉ A from fun h =>
        hq (Subtype.ext (hi h hx q.property.2))) _
  · rw [indicator_of_notMem hy]
    exact ENNReal.tsum_eq_zero.mpr fun q => indicator_of_notMem
      (show q.val ∉ A from fun h => hy ⟨_, h, q.property.2⟩) _

private theorem jacobian (hn : 1 ≤ n) (x : E n) :
    columnJacobianAtENNReal G x = ENNReal.ofReal |LinearMap.det (fderiv ℝ G x).toLinearMap| := by
  unfold columnJacobianAtENNReal columnJacobianAt
  split
  · rw [(GramVolumes.square _).1]
  · rename_i h
    rw [fderiv_zero_of_not_differentiableAt h]
    change ENNReal.ofReal 0 = ENNReal.ofReal |LinearMap.det (0 : E n →ₗ[ℝ] E n)|
    rw [LinearMap.det_zero, finrank_euclideanSpace_fin, zero_pow (Nat.ne_of_gt hn), abs_zero]

theorem changeOfVariables : OTEuclideanAreaSpec.changeOfVariables := by
  intro n U A G hU hG hAU hA hi
  have hm := nullMeasurableSet_image_of_locallyLipschitzOn hG hAU
    (hA.nullMeasurableSet (μ := euclideanVolume n))
  rw [H_eq_euclideanVolume] at hm
  refine ⟨hm, ?_⟩
  intro w hw
  by_cases hn : n = 0
  · subst n
    have he : G = id := funext fun _ => Subsingleton.elim _ _
    rw [he, image_id]
    simp only [id_eq, LinearMap.det_eq_one_of_subsingleton, abs_one, ENNReal.ofReal_one, mul_one]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hg : AEMeasurable (A.indicator (w ∘ G)) ((euclideanVolume n).restrict U) :=
    (hw.comp_aemeasurable (hG.continuousOn.aemeasurable hU.measurableSet)).indicator hA
  have he := (Area.area hn' le_rfl hU hG hg).2
  rw [multiplicity hAU hi w, H_eq_euclideanVolume, lintegral_indicator₀ hm] at he
  simp_rw [← indicator_mul_left, jacobian hn'] at he
  rw [lintegral_indicator hA, Measure.restrict_restrict hA, inter_eq_self_of_subset_left hAU] at he
  exact he.symm

end A056.OTEuclideanArea
