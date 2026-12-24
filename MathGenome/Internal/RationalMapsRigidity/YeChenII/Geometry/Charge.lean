import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Charge
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian)

namespace YeChenII
local instance : planeArea.IsAddHaarMeasure :=
  inferInstanceAs (volume : Measure ℂ).IsAddHaarMeasure

open private chartRegion_univ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest
open private coordinate_inverse_continuous from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private integrable_mul_laplacian integrable_sphereChartTest from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeRegular

abbrev greenCutoffCharge : ChargeSpec.greenCutoffCharge_type := ChargeSpec.greenCutoffCharge

/-- Changing the representative at finitely many sphere points changes it
only on a plane-area null set in either chart. -/
private theorem chart_ae_avoid_finite (c : SphereCoordinate) {P : Set S} (hP : P.Finite) :
    ∀ᵐ z ∂planeArea, (sphereCoordinate c).symm z ∉ P := by
  have target : (sphereCoordinate c).target = univ := by cases c <;> rfl
  have injective : Function.Injective (sphereCoordinate c).symm := by
    intro z w h
    have hz := (sphereCoordinate c).right_inv (target.symm ▸ mem_univ z)
    have hw := (sphereCoordinate c).right_inv (target.symm ▸ mem_univ w)
    exact hz.symm.trans ((congrArg (sphereCoordinate c) h).trans hw)
  rw [ae_iff]
  simpa only [not_not, Set.preimage] using (hP.preimage injective.injOn).measure_zero planeArea

theorem greenCutoffSum_charge : ChargeSpec.greenCutoffSum_charge_type := by
  classical
  intro ι _ U x M a u hU hM hu heq
  have hc i := (greenHarmonicMeasure_limit (U i) (x i) (M i) (hU i) (hM i)).1
  refine ⟨isOpen_univ, fun c => ⟨?_, ?_⟩⟩
  · exact (hu.comp (coordinate_inverse_continuous c)).locallyIntegrable.locallyIntegrableOn _
  intro φ hφ hk hs
  let g (i : ι) := greenAboveHeight (U i) (x i) (M i) ∘ (sphereCoordinate c).symm
  let L := coordinateLaplacian φ
  let test := sphereChartTest c φ
  let ν (i : ι) := greenCutoffCharge (U i) (x i) (M i)
  have hg (i : ι) : Integrable (fun z => g i z * L z) planeArea := by
    have hlocal := ((hc i).2.2.2 c).1
    rw [chartRegion_univ, locallyIntegrableOn_univ] at hlocal
    exact integrable_mul_laplacian hlocal hφ hk
  have htest (i : ι) :
      -(∫ z, g i z * L z ∂planeArea) / (2 * Real.pi) = ∫ᵛ p, test p ∂<•ν i := by
    have h := ((hc i).2.2.2 c).2 φ hφ hk hs
    rw [chartRegion_univ, setIntegral_univ] at h
    exact h
  have hν (i : ι) : (ν i).Integrable test := by
    let : IsProbabilityMeasure (greenHarmonicMeasure (U i) (x i) (M i)) := (hc i).1
    have hint (μ : Measure S) [IsFiniteMeasure μ] : μ.toSignedMeasure.Integrable test := by
      change Integrable _ μ.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact integrable_sphereChartTest c μ hφ.continuous hk
    change (((Measure.dirac (x i)).toSignedMeasure -
      (greenHarmonicMeasure (U i) (x i) (M i)).toSignedMeasure)).Integrable test
    exact (hint _).sub_vectorMeasure (hint _)
  change -(∫ z in GreenSpec.sphereChartRegion c univ, u ((sphereCoordinate c).symm z) * L z
      ∂DiskSpec.planeArea) / (2 * Real.pi) = ∫ᵛ p, test p ∂<•(∑ i, a i • ν i)
  rw [chartRegion_univ, setIntegral_univ]
  have hrepl : (fun z => u ((sphereCoordinate c).symm z) * L z) =ᵐ[planeArea]
      fun z => ∑ i, a i * (g i z * L z) := by
    filter_upwards [chart_ae_avoid_finite c (finite_range x)] with z hz
    rw [heq hz, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [integral_congr_ae hrepl, integral_finsetSum _ (fun i _ => (hg i).const_mul (a i)),
    VectorMeasure.integral_finsetSum_vectorMeasure
      (fun i _ => (hν i).smul_vectorMeasure (a i))]
  simp only [integral_const_mul, VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← htest i]
  ring

theorem greenCutoffSum_energy : ChargeSpec.greenCutoffSum_energy_type := by
  intro ι _ U x M a u hU hM hu heq
  have hcharge := greenCutoffSum_charge U x M a u hU hM hu heq
  exact ⟨finiteEnergy_of_charge hu hcharge, fun _ hv => dirichletPairing_charge hu hcharge hv⟩

end YeChenII
