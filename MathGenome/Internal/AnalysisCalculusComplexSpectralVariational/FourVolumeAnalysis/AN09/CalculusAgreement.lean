import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CalculusAgreement
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C01_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_01

namespace FourVolumeAnalysis.AN09
open ExpandedFA.BanachAlgebra.ContourCalculus (cycleIntegral cycleIntegral_congr
  contour_integrand_continuous selected_cycle_admissible Cycle)
open ExpandedFA.BanachAlgebra.HolomorphicHomomorphism (map_cycleIntegral scalar_cauchy_formula)

set_option maxHeartbeats 800000 in
theorem calculusAgreement : Specs.FourVolumeAnalysis.AN09.calculusAgreement := by
  intro H _ _ _ _ N _ Φ hIso hCoord
  let X := (ContinuousMap.id ℂ).restrict (spectrum ℂ N)
  have hX : Φ X = N := hCoord
  have hs : spectrum ℂ X = spectrum ℂ N := by
    rw [ContinuousMap.spectrum_eq_range]
    exact Subtype.range_coe
  have hr (z : ℂ) (hz : z ∈ resolventSet ℂ N) : z ∈ resolventSet ℂ X := by
    apply not_not.mp
    change z ∉ spectrum ℂ X
    rw [hs]
    exact fun h => h hz
  have hmul (z : ℂ) (hz : z ∈ resolventSet ℂ N) :
      (algebraMap ℂ C(spectrum ℂ N, ℂ) z - X) * resolvent X z = 1 := by
    rw [spectrum.resolvent_eq (hr z hz)]
    exact (hr z hz).unit.val_inv
  have heval (z : ℂ) (hz : z ∈ resolventSet ℂ N) (w : spectrum ℂ N) :
      resolvent X z w = (z - w.val)⁻¹ := by
    have hn : z - w.val ≠ 0 := sub_ne_zero.mpr (fun e => w.property (e ▸ hz))
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn]
    exact DFunLike.congr_fun (hmul z hz) w
  have hmap (z : ℂ) (hz : z ∈ resolventSet ℂ N) :
      Φ (resolvent X z) = resolvent N z := by
    rw [spectrum.resolvent_eq hz]
    symm
    apply Units.inv_eq_of_mul_eq_one_right
    change (algebraMap ℂ (H →L[ℂ] H) z - N) * Φ (resolvent X z) = 1
    have hm := congrArg Φ (hmul z hz)
    have hzmap : Φ (algebraMap ℂ C(spectrum ℂ N, ℂ) z) = algebraMap ℂ (H →L[ℂ] H) z := Φ.commutes z
    rw [map_mul, map_sub, hzmap, hX, map_one] at hm
    exact hm
  refine ⟨fun z hz => ⟨resolvent X z, heval z hz, hmap z hz⟩, ?_⟩
  intro U hU hK f hf
  let Γ := ExpandedFA.BanachAlgebra.ContourCalculus.Spec.SelectedCycleValue (spectrum ℂ N) U
  have ha : Γ.Admissible (spectrum ℂ N) U :=
    selected_cycle_admissible (H →L[ℂ] H) ⟨inferInstance, inferInstance, inferInstance⟩ N U hU hK
  have ht : Γ.trace ⊆ U := fun _ hz => (ha.1 hz).1
  have hρ : Γ.trace ⊆ resolventSet ℂ N := fun _ hz => not_not.mp (ha.1 hz).2
  have hc : ContinuousOn (fun z => f z • resolvent X z) Γ.trace :=
    contour_integrand_continuous Γ X (fun z hz => hr z (hρ hz)) (hf.continuousOn.mono ht)
  let c := (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hfun : (⟨fun w => f w.val, (hf.continuousOn.mono hK).domRestrict⟩ :
      C(spectrum ℂ N, ℂ)) = c • cycleIntegral Γ (fun z => f z • resolvent X z) := by
    ext w
    let E : C(spectrum ℂ N, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ w
    change f w.val = E (c • cycleIntegral Γ (fun z => f z • resolvent X z))
    rw [map_smul, map_cycleIntegral Γ E hc]
    refine (scalar_cauchy_formula Γ hU ht ha.2.2.2 hf (hK w.property)
      (fun h => w.property (hρ h)) (ha.winding_eq_one w.property)).symm.trans ?_
    apply congrArg (fun x : ℂ => c * x)
    apply cycleIntegral_congr
    intro z hz
    change f z * (z - w.val)⁻¹ = f z * resolvent X z w
    rw [heval z (hρ hz)]
  rw [hfun]
  let L : C(spectrum ℂ N, ℂ) →L[ℂ] (H →L[ℂ] H) :=
    ⟨Φ.toAlgHom.toLinearMap, hIso.continuous⟩
  change L (c • cycleIntegral Γ (fun z => f z • resolvent X z)) =
    c • cycleIntegral Γ (fun z => f z • resolvent N z)
  rw [map_smul, map_cycleIntegral Γ L hc]
  apply congrArg (fun x : H →L[ℂ] H => c • x)
  apply cycleIntegral_congr
  intro z hz
  exact (map_smul L (f z) (resolvent X z)).trans
    (congrArg (fun x : H →L[ℂ] H => f z • x) (hmap z (hρ hz)))

end FourVolumeAnalysis.AN09
