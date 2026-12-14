import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernel

open Filter

namespace LocalUniformity.SpKernelEstimatesSpec

open SpInvariantSpec SpInterpolateSpec SpCommutatorSpec SpKernelSpec

universe w u v

/-- Quantitative bounds for the correction, the discrepancy and its bracket,
and the reference flow direction, uniform in all retained record labels. -/
def estimatesStatement : Prop :=
  ∀ d k m : ℕ, ∃ (c : ℕ → ℕ) (cW : ℕ),
    Monotone c ∧ (∀ j, 0 < c j) ∧ 0 < cW ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
        (D H : ℕ) (U : ι → ℝ) (b : ℕ → ℕ),
      R.dimension = d → R.filtrationDegree = k →
      IsDescentState l R A → IsSelected l A D U → StateBounds l R A b m H → 1 ≤ b 0 →
      let a := fun j => c j * (1 + b 0 + SpScaleSpec.K0 D)
      ControlledWith l R a (L₁ A U) ∧
      ∀ᶠ i in l,
        (∀ e₀ : ↥(A.retained i),
          ‖(R.basis i).basis.equivFun (W A U i e₀)‖ ≤ R.scale i ^ (cW * (1 + H))) ∧
        ∀ e₀ e : ↥(A.retained i),
          let g := discrepancy A U i e₀ e
          ‖ChartSpec.logCoords (R.basis i).basis g‖ +
            ‖(R.basis i).basis.equivFun ⁅W A U i e₀, (R.group i).log g⁆‖ ≤
            logScale R i ^ a 0

end LocalUniformity.SpKernelEstimatesSpec
