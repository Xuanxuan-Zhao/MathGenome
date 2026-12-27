import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_06
import MathGenome.Internal.RealAnalysis.D11.Ch03.VolumeUniqueness
import MathGenome.Internal.RealAnalysis.D11.Ch03.EuclideanRegularity
import MathGenome.Internal.RealAnalysis.D11.Ch03.LebesgueCompletion

open Set MeasureTheory D11.Ch03
open D11.Ch03.LebesgueMeasures

namespace JointAnalysis.AN03.C01_06

theorem boxes : Specs.JointAnalysis.AN03.C01_06.boxes := by
  intro d hd
  refine ⟨borel_structure d, ?_⟩
  intro μ
  constructor
  · rintro rfl a b
    exact borel_box d a b (fun _ => true) (fun _ => false)
  · exact VolumeUniqueness.box_uniqueness d μ

theorem covering : Specs.JointAnalysis.AN03.C01_06.covering :=
  OuterVolume.covering_formula

theorem completion : Specs.JointAnalysis.AN03.C01_06.completion := by
  intro d hd
  exact ⟨LebesgueCompletion.completion_space d, native_outer_agreement d⟩

theorem regularity : Specs.JointAnalysis.AN03.C01_06.regularity := by
  intro d hd E hE
  have h : MeasurableSet[lebesgueSpace d] E := by
    rw [show lebesgueSpace d = D11.Ch02.Completion.completedSpace (borelMeasure d)
      from LebesgueCompletion.completion_space d]
    exact hE
  have ho := EuclideanRegularity.outer_regularity d E h
  have hi := EuclideanRegularity.inner_regularity d E h
  change lebesgue d E = ⨅ (U : Set (Point d)) (_ : E ⊆ U) (_ : IsOpen U), lebesgue d U at ho
  change lebesgue d E = ⨆ (K : Set (Point d)) (_ : K ⊆ E) (_ : IsCompact K), lebesgue d K at hi
  simp only [EuclideanRegularity.lebesgue_eq_volume] at ho hi
  exact ⟨ho, hi⟩

theorem realLine : Specs.JointAnalysis.AN03.C01_06.realLine := by
  intro E
  let e : Point 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  change (NullMeasurableSet (e ⁻¹' E) volume ↔ NullMeasurableSet E volume) ∧
    volume (e ⁻¹' E) = volume E
  refine ⟨⟨?_, fun h => h.preimage he.quasiMeasurePreserving⟩, he.measure_preimage_equiv E⟩
  intro h
  have h' := h.preimage (he.symm e).quasiMeasurePreserving
  rwa [show e.symm ⁻¹' (e ⁻¹' E) = E by ext x; simp] at h'

end JointAnalysis.AN03.C01_06
