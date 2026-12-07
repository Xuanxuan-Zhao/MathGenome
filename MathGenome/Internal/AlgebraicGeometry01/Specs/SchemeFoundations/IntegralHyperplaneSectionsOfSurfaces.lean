import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces

/-! The integral hyperplane sections in GEO-01 SUR-A01. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
attribute [local instance] MvPolynomial.gradedAlgebra

open SmoothHyperplaneSectionsOfSurfaces
open RelativeProjectiveSpace (PolynomialPieces grading)
open ProjTwistingLine (TwistingData twisting)
open _root_.SchemeFoundations.DivisorSpecs (CartierDiv IsEffectiveCartier associatedModule)

/-- A nonempty open of the dual projective space gives smooth integral
curves as degree-one Cartier sections of a smooth integral projective surface. -/
def IntegralHyperplaneSections : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ),
    ∃ (h : Nonempty (PolynomialPieces (Base k) n)),
      let P := Classical.choice h
      ∃ (G : RelativeProj.Gluing P.algebra (projectiveOver P)),
        ProjTwistingLine.gluingModel P.algebra = some G ∧
        Nonempty (TwistingData G (twisting (Base k) P.algebra)) ∧
        (⨆ j, ambientChart G j) = ⊤ ∧
        ∀ (Y : Scheme.{u}) [IsIntegral Y] (i : Y ⟶ (projectiveOver P).left)
          [IsClosedImmersion i] [Smooth (i ≫ (projectiveOver P).hom)],
          topologicalKrullDim Y = (2 : WithBot ℕ∞) →
          ∃ O : (Proj (grading k n)).Opens, Nonempty O ∧
            ∀ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O →
              ∃ (I : Y.IdealSheafData) (D : CartierDiv Y),
                IsHyperplaneSection G i a I D ∧ IsEffectiveCartier I ∧
                IsIntegral I.subscheme ∧
                Smooth (I.subschemeι ≫ i ≫ (projectiveOver P).hom) ∧
                topologicalKrullDim I.subscheme = (1 : WithBot ℕ∞) ∧
                Nonempty (associatedModule D ≅
                  (Scheme.Modules.pullback i).obj (twisting (Base k) P.algebra))

end Specs.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
