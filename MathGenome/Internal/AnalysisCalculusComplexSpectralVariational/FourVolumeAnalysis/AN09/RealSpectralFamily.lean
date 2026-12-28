import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.RealSpectralFamily
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SpectralMeasure.SpectralFamilies
import Mathlib.Analysis.InnerProductSpace.StarOrder

open ExpandedFA.SpectralMeasure
namespace FourVolumeAnalysis.AN09
universe u

theorem realSpectralFamily : PVMSpec.realSpectralFamily.{u} := by
  refine ⟨SpectralFamilies.eigenprojection, SpectralFamilies.spectral_family_properties, ?_⟩
  intro H _ _ _ _ N hN E hE
  have full : PVMSpec.pvmSupportValue E = Set.univ := by
    let c : spectrum ℂ N → ℂ := fun z => (z : ℂ)
    have hc : Spec.IsBoundedMeasurable c :=
      NormalPVM.continuous_bounded ((ContinuousMap.id ℂ).restrict (spectrum ℂ N))
    have hcoord : E.spectralIntegral c = N := NormalPVM.continuousIntegral_coordinate E hE
    have hr := BorelNormSpectrum.spectrum_eq_essentialRange E hc
    apply Set.eq_univ_of_forall
    intro z U hU hz hzero
    obtain ⟨r, hrpos, hsub⟩ := Metric.isOpen_iff.mp hU z hz
    have hm : c z ∈ BorelNormSpectrum.Spec.essentialRange E c := by
      rw [← hr, hcoord]
      exact z.property
    apply hm r hrpos
    have hb : {s | ‖c s - c z‖ < r} = Metric.ball z r := by
      ext s
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, c]
    rw [hb, ← Set.inter_eq_self_of_subset_left hsub,
      ← E.inter _ _ Metric.isOpen_ball.measurableSet hU.measurableSet, hzero, mul_zero]
  refine ⟨full, fun hA => ?_⟩
  have realSpec := (SpectralFamilies.selfAdjoint_iff_real_spectrum H N hN).mp hA
  refine ⟨fun z _ => realSpec z z.property, ?_⟩
  rw [← ContinuousLinearMap.nonneg_iff_isPositive,
    StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) N hA]
  constructor
  · intro h z _
    apply h
    rw [← spectrum.algebraMap_mem_iff ℂ]
    change ((z : ℂ).re : ℂ) ∈ spectrum ℂ N
    rw [← SpectralFamilies.spectral_point_real hA z]
    exact z.property
  · intro h x hx
    have hx' : (x : ℂ) ∈ spectrum ℂ N := (spectrum.algebraMap_mem_iff ℂ).mpr hx
    exact h ⟨x, hx'⟩ (by rw [full]; trivial)

end FourVolumeAnalysis.AN09
