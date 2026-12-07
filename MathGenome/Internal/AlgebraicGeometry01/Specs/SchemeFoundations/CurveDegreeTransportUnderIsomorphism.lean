import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorIntersection

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.SurfaceDivisorIntersection (IsCurveDegree)

namespace Specs.SchemeFoundations.CurveDegreeTransportUnderIsomorphism

universe u

/-- Pulling a line module back along an isomorphism over the field preserves its degree. -/
def curveDegreeTransportType : Prop :=
  ∀ {k : Type u} [Field k] {C B : Scheme.{u}}
    [IsIntegral C] [IsIntegral B] [IsNoetherian C] [IsNoetherian B]
    (p : C ⟶ Spec (.of k)) (q : B ⟶ Spec (.of k))
    (e : C ≅ B), e.hom ≫ q = p →
    ∀ (L : B.Modules) (M : C.Modules),
      Nonempty (M ≅ (Scheme.Modules.pullback e.hom).obj L) →
      ∀ n : ℤ, IsCurveDegree q L n → IsCurveDegree p M n

end Specs.SchemeFoundations.CurveDegreeTransportUnderIsomorphism
