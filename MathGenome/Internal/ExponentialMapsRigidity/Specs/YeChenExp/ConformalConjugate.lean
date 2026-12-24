import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Beltrami

noncomputable section

open Set MeasureTheory

namespace Specs.YeChenExp.ConformalConjugate

open Base WeakData

/-- A locally conformal map preserving the coefficient becomes holomorphic
in the finite coordinates of the normalized solution. -/
def conformal_conjugate_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (k : ℝ) (H : Sphere ≃ₜ Sphere)
    (U : Set ℂ) (f : ℂ → ℂ),
    IsMeasurableBeltrami β → BeltramiBound β k → k < 1 →
    IsNormalizedBeltramiSolution β H → D12Complex.ConformalOn U f →
    Field.pullback f β =ᵐ[planeArea.restrict U] β →
    D12Complex.HolomorphicOn (chartMap H .finite .finite '' U)
      ((chartMap H .finite .finite ∘ f) ∘ chartMap H.symm .finite .finite)

end Specs.YeChenExp.ConformalConjugate
