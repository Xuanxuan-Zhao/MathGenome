import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormalMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Separating
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Gns

namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec
open scoped ComplexOrder InnerProductSpace
universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : StarSubalgebra ℂ (Operator H)}

def repSuprema (π : M →⋆ₙₐ[ℂ] Operator K) : Prop :=
  ∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (A : ι → M),
    (∀ i, 0 ≤ (A i).val) → Monotone (fun i => (A i).val) →
    (∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) →
    ∀ a : M, IsLUB (Set.range fun i => (A i).val) a.val →
      IsLUB (Set.range fun i => π (A i)) (π a)

def normalRepresentation : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ π : M →⋆ₙₐ[ℂ] Operator K,
      (@Continuous M (Operator K) (.induced Subtype.val (ultraweak H)) (ultraweak K) π ↔
        repSuprema.{u,v,u} π ∧ repSuprema.{u,v,w} π)

def normalGns : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ a : M, 0 ≤ φ (star a * a)) → ‖φ‖ = 1 →
    isNormalFunctional H M φ.toLinearMap →
    ∀ (π : M →⋆ₙₐ[ℂ] Operator K) (ξ : K), DenseRange (fun a => π a ξ) →
    (∀ a, φ a = ⟪ξ, π a ξ⟫_ℂ) →
    @Continuous M (Operator K) (.induced Subtype.val (ultraweak H)) (ultraweak K) π ∧
    ((∀ a : M, φ (star a * a) = 0 → a = 0) →
      Function.Injective π ∧ Separating K (Set.range π) ξ)
end IndexGeometry.AN10.C05.Spec
