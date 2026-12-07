import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractingLinearSystem
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupOfIdeal

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Specs.SchemeFoundations.CastelnuovoContraction

open BlowupOfIdeal (blowup)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open ContractingLinearSystem (HasSelfIntersection)
open RelativeProjectiveSpace (projectiveSpace)

/-- Castelnuovo contraction over an algebraically closed field, with the
given closed curve identified with the full exceptional divisor. -/
def contractionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i],
    Nonempty (Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1) →
    HasSelfIntersection p hn i (-1) →
    ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of k)),
      IsIntegral Y ∧ Smooth q ∧ ClassicallyProjective q ∧ topologicalKrullDim Y = 2 ∧
      ∃ (y : Spec (.of k) ⟶ Y), y ≫ q = 𝟙 _ ∧ IsClosed ({y (closedPoint k)} : Set Y) ∧
        ∃ e : X ≅ (blowup Y y.ker).left,
          e.hom ≫ (blowup Y y.ker).hom ≫ q = p ∧
          (y.ker.comap (blowup Y y.ker).hom).comap e.hom = i.ker

end Specs.SchemeFoundations.CastelnuovoContraction
