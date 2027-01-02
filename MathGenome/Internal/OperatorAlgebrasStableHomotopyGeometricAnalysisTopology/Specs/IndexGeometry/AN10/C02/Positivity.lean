import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.C02.Positivity.Spec
open IndexGeometry.AN10.Star.Spec
open scoped InnerProductSpace
universe u

def unitalCriterion : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (b : A),
    Positive A b ↔ IsSelfAdjoint b ∧ unitalSpectrum A b ⊆ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}

def selfAdjointSquare : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (b : A),
    Positive A b ↔ ∃ c : A, IsSelfAdjoint c ∧ b = c * c

def starSquare : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (b : A),
    Positive A b ↔ ∃ x : A, b = star x * x

def positiveCone : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    Positive A 0 ∧
    (∀ b c : A, Positive A b → Positive A c → Positive A (b + c)) ∧
    (∀ (r : ℝ) (b : A), 0 ≤ r → Positive A b → Positive A (r • b)) ∧
    Convex ℝ {b : A | Positive A b} ∧
    IsClosed {b : A | Positive A b} ∧
    (∀ b : A, Positive A b → Positive A (-b) → b = 0)

def uniqueRoot : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (b : A),
    Positive A b → ∃! c : A, Positive A c ∧ c * c = b

def conjugation : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (b c x : A),
    orderRelation A b c → orderRelation A (star x * b * x) (star x * c * x)

def normMonotone : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (b c : A),
    orderRelation A 0 b → orderRelation A b c → ‖b‖ ≤ ‖c‖

def quadraticCriterion : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
    Positive (H →L[ℂ] H) T ↔ ∀ x : H, (⟪x, T x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, T x⟫_ℂ).re

end IndexGeometry.AN10.C02.Positivity.Spec
