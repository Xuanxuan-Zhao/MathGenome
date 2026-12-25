import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LabeledUnion

namespace Specs.GEO13_D01_04

open JointGeometry.Nash
open Specs.JointGeometry.RealAffine Specs.JointGeometry.LabeledUnion

/-- A single nonsingular algebraic model with distinct ambient coordinates for the
original embedding and all the prescribed Nash functions. -/
def SimultaneousArtinMazur : Prop :=
  ∀ {n r : ℕ} {M : Set (Euclidean n)} (f : Fin r → M → ℝ),
    IsAffineNashManifold M → (∀ i, IsNashFunction (f i)) →
    ∃ (k : ℕ) (V : Set (Point k)) (U : Set (Euclidean k)),
      isAlgebraic V ∧ isNonsingular V ∧ U ⊆ euclidean V ∧
      IsClopen (Subtype.val ⁻¹' U : Set (euclidean V)) ∧ IsSemialgebraic U ∧
      ∃ (e : M ≃ U) (j : Fin (n + r) ↪ Fin k),
        IsNashDiffeomorphism e ∧
        (∀ x i, coordinates k (e x).val (j (Fin.castAdd r i)) = coordinates n x.val i) ∧
        (∀ x i, coordinates k (e x).val (j (Fin.natAdd n i)) = f i x)

end Specs.GEO13_D01_04
