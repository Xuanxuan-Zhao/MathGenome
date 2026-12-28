import MathGenome.Internal.MultivariableAnalysis.D04.C02.DerivativeBridge

open Filter Set Topology D04

namespace Specs.FourVolumeAnalysis.AN02

def differentiableAt_of_continuous_partials : Prop :=
  ∀ {n m : ℕ} {U : Set (E n)} {f : E n → E m} {x : E n},
    IsOpen U → x ∈ U →
    (∀ᶠ y in 𝓝 x, ∀ j : Fin n, ∃ d, HasPartialDerivative f y j d) →
    (∀ j : Fin n, ContinuousWithinAt (fun y => partialDerivative f y j) U x) →
    DifferentiableAt ℝ f x ∧
      ∀ h : E n, fderiv ℝ f x h = ∑ j : Fin n, h j • partialDerivative f x j

def continuousOn_fderiv_of_continuous_partials : Prop :=
  ∀ {n m : ℕ} {U : Set (E n)} {f : E n → E m},
    IsOpen U →
    (∀ x ∈ U, ∀ j : Fin n, ∃ d, HasPartialDerivative f x j d) →
    (∀ j : Fin n, ContinuousOn (fun y => partialDerivative f y j) U) →
    ContinuousOn (fderiv ℝ f) U

def jacobian_entry : Prop :=
  ∀ {n m : ℕ} {f : E n → E m} {x : E n}, DifferentiableAt ℝ f x →
    ∀ (i : Fin m) (j : Fin n),
      matrixOfLinearMap (fderiv ℝ f x).toLinearMap i j =
        scalarPartialDerivative (fun y => f y i) x j

def jacobian_chain_rule : Prop :=
  ∀ {n m p : ℕ} {f : E n → E m} {g : E m → E p} {x : E n},
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g (f x) →
    DifferentiableAt ℝ (g ∘ f) x ∧
      jacobian (g ∘ f) x = jacobian g (f x) * jacobian f x

end Specs.FourVolumeAnalysis.AN02
