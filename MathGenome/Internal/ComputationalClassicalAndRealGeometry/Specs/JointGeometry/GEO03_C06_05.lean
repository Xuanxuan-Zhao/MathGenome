import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Mobius

namespace JointGeometry.MobiusSpec

open Specs.GEO03 (IsGeneralizedCircle)

/-- Fractional linear transformations act bijectively on the extended complex plane,
preserve its generalized circles, and preserve the ordered cross-ratio. -/
def FractionalLinearInvariants : Prop :=
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 →
    Function.Bijective (fractionalLinear a b c d) ∧
    (∀ C : Set Plane, IsGeneralizedCircle C →
      IsGeneralizedCircle (fractionalLinear a b c d '' C)) ∧
    ∀ q : Fin 4 → Plane, Function.Injective q →
      complexCrossRatio (fractionalLinear a b c d ∘ q) = complexCrossRatio q

/-- Composing an invertible fractional linear map with complex conjugation on
either side preserves generalized circles and conjugates the ordered cross-ratio. -/
def ConjugatedFractionalLinearInvariants : Prop :=
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 →
    ∀ f : Plane → Plane,
      (f = extendedConjugation ∘ fractionalLinear a b c d ∨
        f = fractionalLinear a b c d ∘ extendedConjugation) →
      Function.Bijective f ∧
      (∀ C : Set Plane, IsGeneralizedCircle C → IsGeneralizedCircle (f '' C)) ∧
      ∀ q : Fin 4 → Plane, Function.Injective q →
        complexCrossRatio (f ∘ q) = extendedConjugation (complexCrossRatio q)

/-- For four distinct points, the cross-ratio belongs to the real subfield
exactly when all four lie on a common generalized circle. -/
def CommonGeneralizedCircleIffRealCrossRatio : Prop :=
  ∀ q : Fin 4 → Plane, Function.Injective q →
    ((∃ C : Set Plane, IsGeneralizedCircle C ∧ ∀ i, q i ∈ C) ↔
      ∃ r : ℝ, complexCrossRatio q = some (r : ℂ))

end JointGeometry.MobiusSpec
