import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactPreorder
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_07

namespace JointGeometry.GEO13

open MvPolynomial
open scoped BigOperators

/-- Compactness gives a ball certificate and a preordering certificate for
each polynomial strictly positive on the basic closed set. -/
theorem schmudgen : Specs.JointGeometry.GEO13.schmudgen := by
  classical
  intro n k g hcompact
  have hball := GEO13_CompactPreorder.compactBallCertificate g hcompact
  refine ⟨hball, ?_⟩
  intro f hpos
  let S := {s : Finset (Fin k) // s.Nonempty}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let products := fun j => ∏ i ∈ (e j).val, g i
  have hmodule : Specs.JointGeometry.GEO13.generatedPreordering g =
      Specs.JointGeometry.GEO13.generatedQuadraticModule products :=
    generatedPreordering_eq_quadraticModule_products g e
  have hlocus : Specs.JointGeometry.GEO13.basicClosedSet products =
      Specs.JointGeometry.GEO13.basicClosedSet g :=
    basicClosedSet_products g e
  rw [hmodule]
  apply putinar products f
  · rw [← hmodule]
    exact hball
  · rw [hlocus]
    exact hpos

end JointGeometry.GEO13
