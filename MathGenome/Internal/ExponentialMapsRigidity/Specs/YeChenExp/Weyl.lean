import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData

namespace Specs.YeChenExp.Weyl

open WeakData

/-- The distributional Cauchy–Riemann equation for a continuous function. -/
def holomorphic_of_continuous_type : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℂ}, ContinuousOn u U → HasWeakDbarOn U u 0 →
    D12Complex.HolomorphicOn U u

/-- The finite coefficient of a holomorphic sphere vector field is quadratic
at most. Its quadratic coefficient is the negative of the reciprocal value
at infinity. -/
def sphere_vector_field_polynomial_type : Prop :=
  ∀ V : SphereVectorField,
    (∀ c, D12Complex.HolomorphicOn Set.univ (vectorInChart c V)) →
    ∃ b : ℂ, ∀ z : ℂ, V.finite z = V.finite 0 + b * z - V.atInfinity * z ^ 2

/-- A holomorphic sphere vector field vanishing at three distinct points,
expressed in the charts at (0), (a) and infinity, is zero. -/
def sphere_vector_field_eq_zero_type : Prop :=
  ∀ (V : SphereVectorField) (a : ℂ), a ≠ 0 →
    (∀ c, D12Complex.HolomorphicOn Set.univ (vectorInChart c V)) →
    V.finite 0 = 0 → V.finite a = 0 → V.atInfinity = 0 →
    V = ⟨0, 0⟩

/-- The homogeneous distributional equation has trivial kernel under the
source's three-point normalization. -/
def normalized_weak_vector_field_eq_zero_type : Prop :=
  ∀ V : SphereVectorField, ContinuousSphereVectorField V →
    (∀ c, HasWeakDbarOn Set.univ (vectorInChart c V) 0) →
    NormalizedVectorField V → V = ⟨0, 0⟩

end Specs.YeChenExp.Weyl
