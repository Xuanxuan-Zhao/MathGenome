import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Complexes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology

namespace Specs.JointGeometry.GEO13_SimplicialEuler

open CategoryTheory
open scoped BigOperators

universe u

/-- The unreduced singular Euler number of a finite real simplicial complex
is the alternating sum of its nonempty faces, with one term per face. -/
def statement : Prop :=
  ∀ (F : Type u) [Field F] {n : ℕ}
    (K : GEO13_Complexes.FiniteSimplicialComplex ℝ n),
    ∃ h : JointGeometry.Homology.Specs.FiniteType F
        (fun j : ℕ => JointGeometry.Homology.Specs.H F (TopCat.of K.realization) (j : ℤ)),
      JointGeometry.Homology.Specs.ordinaryEuler F (TopCat.of K.realization) h =
        ∑ s ∈ K.finite_faces.toFinset, (-1 : ℤ) ^ (s.card - 1)

end Specs.JointGeometry.GEO13_SimplicialEuler
