import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BlockBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.RingTheory.Finiteness.Defs

namespace JointGeometry.Specs.Elimination

open VariableBlocks
open _root_.Specs.JointGeometry.Groebner (isGroebnerBasisValue)
open scoped MonomialOrder

universe u v w

/-- GEO02-C03-01. Select exactly the members of the ambient Gröbner basis
that lie in the retained polynomial ring. Their preimages form a Gröbner
basis of the contraction for the restricted order. -/
def groebnerBasisContractionType : Prop :=
  ∀ {m r : ℕ} {K : Type u} [Field K]
    (small : MonomialOrder.{0, v} (Fin m))
    (large : MonomialOrder.{0, w} (Fin (m + r))),
    BlockBridge.IsRestriction small large →
    (∀ (a : Fin m →₀ ℕ) (b : Fin (m + r) →₀ ℕ),
      (∃ j : Fin r, 0 < b (addedIndexValue m r j)) → extendExponentValue r a ≺[large] b) →
    ∀ (I : Ideal (MvPolynomial (Fin (m + r)) K)) (G : List (MvPolynomial (Fin (m + r)) K)),
      I.FG → isGroebnerBasisValue large I G →
      ∃ H : List (MvPolynomial (Fin m) K),
        (∀ f, f ∈ H ↔ inclusionValue K m r f ∈ G) ∧
        isGroebnerBasisValue small (contractionValue I) H

end JointGeometry.Specs.Elimination
