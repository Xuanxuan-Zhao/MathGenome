import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Resolvent

namespace FourVolumeAnalysis.AN09

noncomputable def realSpectralRadius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (T : A) : ℝ := sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ T)

theorem resolventLaws {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (T : A) (z : ℂ) (hz : z ∈ resolventSet ℂ T) :
    (algebraMap ℂ A z - T) * resolvent T z = 1 ∧
    resolvent T z * (algebraMap ℂ A z - T) = 1 := by
  rw [spectrum.resolvent_eq hz]
  exact ⟨hz.unit.val_inv, hz.unit.inv_val⟩

theorem memResolventSetIffBoundedInverse {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (T : X →L[ℂ] X) (z : ℂ) :
    z ∈ resolventSet ℂ T ↔
      ∃ S : X →L[ℂ] X, (∀ x, z • S x - T (S x) = x) ∧ (∀ x, S (z • x - T x) = x) := by
  constructor
  · intro hz
    obtain ⟨hr, hl⟩ := resolventLaws T z hz
    exact ⟨resolvent T z, fun x => DFunLike.congr_fun hr x, fun x => DFunLike.congr_fun hl x⟩
  · rintro ⟨S, hr, hl⟩
    exact spectrum.mem_resolventSet_of_left_right_inverse (b := S) (c := S)
      (ContinuousLinearMap.ext hr) (ContinuousLinearMap.ext hl)

theorem spectrumZeroSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Subsingleton X] (T : X →L[ℂ] X) : spectrum ℂ T = ∅ :=
  spectrum.of_subsingleton T

open scoped NNReal ENNReal

theorem spectralRadiusToReal {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (T : A) (h : (spectrum ℂ T).Nonempty) :
    (spectralRadius ℂ T).toReal = realSpectralRadius T := by
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty h
  rw [← he, ENNReal.coe_toReal, coe_nnnorm]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hwz : (‖w‖₊ : ℝ≥0∞) ≤ ‖z‖₊ := by
    rw [he, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) => (‖k‖₊ : ℝ≥0∞)) w hw
  exact ENNReal.coe_le_coe.mp hwz

end FourVolumeAnalysis.AN09
