import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedData

open Set MeasureTheory

namespace FourVolumes.AN01

theorem stieltjesMeasure_Iic (H : ℝ → ℝ) (hH : NBV H) (t : ℝ) :
    stieltjesMeasure H (Iic t) = H t :=
  congrFun (D11.Ch12.ScalarStieltjesCorrespondence.cumulative_measure H hH) t

theorem stieltjesMeasure_unique (H : ℝ → ℝ) (hH : NBV H) (μ : SignedMeasure ℝ)
    (hμ : ∀ t : ℝ, μ (Iic t) = H t) : μ = stieltjesMeasure H :=
  D11.Ch12.ScalarStieltjesCorrespondence.vectorMeasure_ext_of_Iic μ (stieltjesMeasure H)
    fun t => (hμ t).trans (stieltjesMeasure_Iic H hH t).symm

theorem stieltjesMeasure_Ioc (H : ℝ → ℝ) (hH : NBV H) (u v : ℝ) (huv : u < v) :
    stieltjesMeasure H (Ioc u v) = H v - H u :=
  D11.Ch12.ScalarStieltjesCorrespondence.measure_interval H hH u v huv

theorem stieltjesMeasure_singleton (H : ℝ → ℝ) (hH : NBV H) (v : ℝ) :
    stieltjesMeasure H {v} = jump H v :=
  D11.Ch12.NormalizedStieltjes.atom_formula H hH v

theorem stieltjesMeasure_totalVariation_Ioc (H : ℝ → ℝ) (hH : NBV H)
    (u v : ℝ) (huv : u ≤ v) :
    (stieltjesMeasure H).totalVariation (Ioc u v) = variation H u v := by
  rw [totalVariation_eq_variation]
  exact D11.Ch12.NormalizedStieltjes.variation_interval H hH u v huv

theorem cumulative_stieltjes_inverse (μ : SignedMeasure ℝ) :
    NBV (fun t => μ (Iic t)) ∧ stieltjesMeasure (fun t => μ (Iic t)) = μ := by
  have hfin : IsFiniteMeasure μ.variation := by
    rw [← totalVariation_eq_variation]
    exact totalVariation_finite μ
  have h := D11.Ch12.ScalarStieltjesCorrespondence.cumulative_properties μ hfin
  exact ⟨h, (stieltjesMeasure_unique _ h μ (fun _ => rfl)).symm⟩

end FourVolumes.AN01
