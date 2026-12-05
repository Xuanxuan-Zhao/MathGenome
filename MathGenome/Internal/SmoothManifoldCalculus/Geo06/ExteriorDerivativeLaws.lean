import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivativeLaws
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative

/-! The laws and uniqueness of exterior differentiation on ordinary smooth manifolds. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.ExteriorDerivativeLaws

open SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeResults
open Specs.Geo06.ExteriorDerivativeLaws
open Geo06.ExteriorDerivative (exteriorDerivative chart_formula)

universe u

theorem square : squareType.{u} := by
  intro n a M _ S C k B ω hω
  have hω₁ := smooth_regular C k B ω 1 hω
  have hω₂ := smooth_regular C k B ω 2 hω
  have hderiv := chart_formula C k ω hω₁
  have hderiv₁ := derivative_regular C k 1 2 (by norm_num) ω
    (exteriorDerivative C k ω) hω₂ hderiv
  exact Euclidean.intrinsic_derivative_square C k ω _ _ hω₂ hderiv
    (chart_formula C (k+1) _ hderiv₁)

theorem leibniz : leibnizType.{u} := by
  intro n a M _ S C k l B E α β hα hβ p
  obtain ⟨F, _⟩ := Geo06.DifferentialForms.exists_formBundle C (k+l)
  have hα₁ := smooth_regular C k B α 1 hα
  have hβ₁ := smooth_regular C l E β 1 hβ
  have hWedge := Geo06.DifferentialForms.wedge_smooth C k l B E F α β hα hβ
  exact CoefficientCalculus.intrinsic_derivative_leibniz C k l α β _ _ _ hα₁ hβ₁
    (chart_formula C k α hα₁) (chart_formula C l β hβ₁)
    (chart_formula C (k+l) _ (smooth_regular C (k+l) F _ 1 hWedge)) p

theorem characterization : characterizationType.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a M _ S C B
    exact (Geo06.ExteriorDerivative.smooth_characterization C B).1
  · intro n a M _ S C B s hs R hi _ A E k ω hω
    exact (Geo06.ExteriorDerivative.smooth_naturality A C Subtype.val hi k ω (E k) (B k) hω).2
  · intro D _ hD n a M _ S C B k ω hω
    exact (Geo06.ExteriorDerivative.smooth_characterization C B).2 (D C B) (hD C B) k ω hω

end Geo06.ExteriorDerivativeLaws
