import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Banach

namespace Specs.IndexGeometry.AN10.C01
universe u

/-- AN-10, Lemma 1.3. The subalgebra inherits the ambient identity. -/
def permanenceAtBoundary : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], Banach.IsUnitalBanach A →
    ∀ (B : Subalgebra ℂ A), IsClosed (B : Set A) → ∀ b : B,
      frontier (Banach.spectrum B b) ⊆ Banach.spectrum A (b : A) ∧
      Banach.spectrum A (b : A) ⊆ Banach.spectrum B b

end Specs.IndexGeometry.AN10.C01
