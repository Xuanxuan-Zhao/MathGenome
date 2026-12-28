import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_04
import MathGenome.Internal.MultivariableAnalysis.D04.C02.ContinuousPartials
import MathGenome.Internal.MultivariableAnalysis.D04.C02.ChainRule

open Filter Set Topology D04

namespace FourVolumeAnalysis.AN02

theorem differentiableAt_of_continuous_partials
    {n m : ℕ} {U : Set (E n)} {f : E n → E m} {x : E n}
    (hU : IsOpen U) (hx : x ∈ U)
    (hd : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, ∃ d, HasPartialDerivative f y j d)
    (hc : ∀ j : Fin n, ContinuousWithinAt (fun y => partialDerivative f y j) U x) :
    DifferentiableAt ℝ f x ∧
      ∀ h : E n, fderiv ℝ f x h = ∑ j : Fin n, h j • partialDerivative f x j := by
  have hf := (hasTotalDerivative_iff_hasFDerivAt U f _ x hU hx).mp
    (continuous_partials_hasTotalDerivative U f x hU hx hd hc)
  refine ⟨hf.differentiableAt, fun h => ?_⟩
  rw [hf.fderiv, partialDerivativeMap_apply]

theorem continuousOn_fderiv_of_continuous_partials
    {n m : ℕ} {U : Set (E n)} {f : E n → E m}
    (hU : IsOpen U)
    (hd : ∀ x ∈ U, ∀ j : Fin n, ∃ d, HasPartialDerivative f x j d)
    (hc : ∀ j : Fin n, ContinuousOn (fun y => partialDerivative f y j) U) :
    ContinuousOn (fderiv ℝ f) U :=
  (continuous_partials_continuous_totalDerivative U f hU hd hc).2

theorem jacobian_entry {n m : ℕ} {f : E n → E m} {x : E n}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) (j : Fin n) :
    matrixOfLinearMap (fderiv ℝ f x).toLinearMap i j =
      scalarPartialDerivative (fun y => f y i) x j :=
  jacobian_apply univ f x
    ((totalDifferentiableAt_iff_differentiableAt univ f x isOpen_univ (mem_univ x)).mpr hf) i j

theorem jacobian_chain_rule {n m p : ℕ} {f : E n → E m} {g : E m → E p} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    DifferentiableAt ℝ (g ∘ f) x ∧
      jacobian (g ∘ f) x = jacobian g (f x) * jacobian f x :=
  ⟨hg.comp x hf, jacobian_comp univ univ f g x
    ((totalDifferentiableAt_iff_differentiableAt univ f x isOpen_univ (mem_univ x)).mpr hf)
    ((totalDifferentiableAt_iff_differentiableAt univ g (f x) isOpen_univ (mem_univ _)).mpr hg)⟩

end FourVolumeAnalysis.AN02
