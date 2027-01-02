import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections

namespace IndexGeometry.AN10.C06.Spec
open Star.Spec Projections.Spec
universe u

def splitting (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (z : Operator H × Operator H × Operator H) : Prop :=
  let (a,b,c) := z
  typeIUnder H M a ∧ typeIIUnder H M b ∧ typeIIIUnder H M c ∧
  a ∈ commutant H M ∧ b ∈ commutant H M ∧ c ∈ commutant H M ∧
  a * b = 0 ∧ a * c = 0 ∧ b * c = 0 ∧ a + b + c = 1

def typeSplitting : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    ∃! z, splitting H M z

def factorTypes : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isFactor H M →
    (isTypeI H M ↔ ∃ p, isMinimal H M p) ∧
    (isTypeII H M → (isTypeII₁Factor H M ↔ isFinite H M 1) ∧
      (isTypeIIInfFactor H M ↔ ¬ isFinite H M 1) ∧
      (isTypeII₁Factor H M ∨ isTypeIIInfFactor H M))

end IndexGeometry.AN10.C06.Spec
