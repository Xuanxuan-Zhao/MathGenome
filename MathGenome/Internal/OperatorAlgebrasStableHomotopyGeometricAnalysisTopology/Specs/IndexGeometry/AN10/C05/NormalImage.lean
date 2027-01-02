import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormalKernel

namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec
universe u v

def normalImage : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ π : M →⋆ₐ[ℂ] Operator K,
    @Continuous M (Operator K) (.induced Subtype.val (ultraweak H)) (ultraweak K) π →
    isVonNeumann K π.range ∧
    ∃ z ∈ M, IsStarProjection z ∧ (∀ a ∈ M, a * z = z * a) ∧
      {a | ∃ ha : a ∈ M, π ⟨a, ha⟩ = 0} = (fun a => a * z) '' (M : Set (Operator H))

def normalIso : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (Operator H)) (N : StarSubalgebra ℂ (Operator K)),
    isVonNeumann H M → isVonNeumann K N → ∀ e : M ≃⋆ₐ[ℂ] N,
    isNormal H K M N e.toAlgEquiv.toLinearEquiv.toLinearMap ∧
    isNormal K H N M e.symm.toAlgEquiv.toLinearEquiv.toLinearMap

end IndexGeometry.AN10.C05.Spec
