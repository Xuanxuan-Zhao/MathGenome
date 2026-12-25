import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Cones

namespace JointGeometry.GroebnerCones.SeparateSpec

open MvPolynomial

/-- Exactification preserves the space and cannot lower the largest base degree. -/
def exactStandard : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    (s : ℕ) (cones : ι → Cone K n) (W : Submodule K (MvPolynomial (Fin n) K)),
    IsConeDecomposition cones W → IsStandard s cones →
    ∃ m : ℕ, ∃ exactCones : Fin m → Cone K n,
      IsConeDecomposition exactCones W ∧ IsStandard s exactCones ∧ IsExact exactCones ∧
        (∀ j, ∃ k, (cones j).baseDegree ≤ (exactCones k).baseDegree) ∧
        (IsEmpty ι → m = 0)

/-- The endpoints are nonincreasing with the positive dimension threshold. -/
def endpointAntitone : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    (s : ℕ) (cones : ι → Cone K n) (i j : ℕ),
    IsStandard s cones → 0 < i → i ≤ j →
    endpoint s cones j ≤ endpoint s cones i

/-- In an exact standard family, the degrees of dimension `i` fill its endpoint interval. -/
def dimensionDegrees : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    (s : ℕ) (cones : ι → Cone K n) (i d : ℕ),
    IsStandard s cones → IsExact cones → 0 < i →
    ((∃ j, (cones j).dimension = i ∧ (cones j).baseDegree = d) ↔
      endpoint s cones (i + 1) ≤ d ∧ d < endpoint s cones i)

end JointGeometry.GroebnerCones.SeparateSpec
