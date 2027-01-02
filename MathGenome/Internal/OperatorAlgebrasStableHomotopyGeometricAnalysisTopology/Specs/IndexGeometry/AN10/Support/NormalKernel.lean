import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.Projection

namespace IndexGeometry.AN10.NormalKernel.Spec
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec Filter
universe u v

def normalKernel : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ π : M →⋆ₐ[ℂ] Operator K,
    @Continuous M (Operator K) (.induced Subtype.val (ultraweak H)) (ultraweak K) π →
    let J : Set (Operator H) := {a | ∃ ha : a ∈ M, π ⟨a, ha⟩ = 0}
    let P := {a ∈ J | IsStarProjection a}
    (∀ a ∈ J, 0 ≤ a → ∃ p ∈ P, p * a = a ∧
      ∀ q : Operator H, IsStarProjection q → q * a = a → p ≤ q) ∧
    (∀ S : Set (Operator H), S ⊆ P → ∃ p ∈ P, S ⊆ Set.Iic p ∧
      ∀ q : Operator H, IsStarProjection q → S ⊆ Set.Iic q → p ≤ q) ∧
    ∃ z ∈ P, IsLUB P z ∧
      Tendsto (fun p : P => p.val) atTop (@nhds _ (sot H) z) ∧
      (∀ a ∈ M, a * z = z * a) ∧
      (∀ a ∈ M, a ∈ unitary (Operator H) → a * z * star a = z) ∧
      J = (fun a => a * z) '' (M : Set (Operator H))

end IndexGeometry.AN10.NormalKernel.Spec
