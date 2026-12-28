import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_03
import MathGenome.Internal.MultivariableAnalysis.D04.C05.LagrangeMultipliers

namespace FourVolumeAnalysis.AN02

theorem regular_level_multiplier : Specs.FourVolumeAnalysis.AN02.regular_level_multiplier := by
  intro n q U f G c a hU hf hG ha hm hs
  obtain ⟨ℓ, he, _⟩ :=
    D04.LagrangeMultipliers.lagrange_multipliers U f G c a hU hf hG ha hm hs
  have hℓ : fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) := he.1
  refine ⟨ℓ, hℓ, ?_⟩
  intro μ hμ
  ext y
  obtain ⟨v, rfl⟩ := hs y
  exact DFunLike.congr_fun (hμ.symm.trans hℓ) v

theorem multiplier_coordinates : Specs.FourVolumeAnalysis.AN02.multiplier_coordinates :=
  D04.LagrangeMultipliers.covector_coordinates

theorem multiplier_gradient : Specs.FourVolumeAnalysis.AN02.multiplier_gradient := by
  intro n q f G a ℓ hG he
  exact D04.LagrangeMultipliers.gradient_of_factor f G a ℓ hG he

theorem multiplier_iff_stationary : Specs.FourVolumeAnalysis.AN02.multiplier_iff_stationary := by
  intro n q f G a ℓ hf hG
  have hd : HasFDerivAt (fun x => f x - ℓ (G x))
      (fderiv ℝ f a - ℓ.comp (fderiv ℝ G a)) a :=
    hf.hasFDerivAt.sub (ℓ.hasFDerivAt.comp a hG.hasFDerivAt)
  constructor
  · intro he
    rwa [sub_eq_zero.mpr he] at hd
  · intro hz
    exact sub_eq_zero.mp (hd.unique hz)

end FourVolumeAnalysis.AN02
