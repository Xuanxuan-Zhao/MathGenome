import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Normality

namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec
universe u v w

def mapPreservesSuprema {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {M : StarSubalgebra ℂ (Operator H)}
    {N : StarSubalgebra ℂ (Operator K)} (f : M →L[ℂ] N) : Prop :=
  ∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (A : ι → M),
    (∀ i, 0 ≤ (A i).val) → Monotone (fun i => (A i).val) →
    (∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) →
    ∀ a : M, IsLUB (Set.range fun i => (A i).val) a.val →
      IsLUB (Set.range fun i => (f (A i)).val) (f a).val

/-- Corollary 5.9, map criterion. As in scalar normality, test the domain
universe as well as an arbitrary index universe. -/
def normalMap : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (Operator H)) (N : StarSubalgebra ℂ (Operator K)),
    isVonNeumann H M → isVonNeumann K N →
    ∀ f : M →L[ℂ] N, (∀ x : M, 0 ≤ x.val → 0 ≤ (f x).val) →
      (isNormal H K M N f.toLinearMap ↔
        mapPreservesSuprema.{u,v,u} f ∧ mapPreservesSuprema.{u,v,w} f)
end IndexGeometry.AN10.C05.Spec
