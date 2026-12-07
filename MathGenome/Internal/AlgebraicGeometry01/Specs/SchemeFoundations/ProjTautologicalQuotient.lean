import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReesImageIdealTwisting

/-! The canonical quotient onto the twisting line on relative Proj. -/

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing relativeProj)
open Specs.SchemeFoundations.ProjTwistingLine (GeneratedInDegreeOne TwistingData twisting)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)

namespace Specs.SchemeFoundations.ProjTautologicalQuotient

universe u

/-- The quotient sends each pulled-back degree-one section to its twisting section.
Every point of an open has a smaller neighborhood on which the quotient is
surjective on sections. -/
def TautologicalDegreeOneQuotientStatement : Prop :=
  ∀ {S : Scheme.{u}} {A : QCGradedAlgebra S}, GeneratedInDegreeOne A →
    ∀ (G : Gluing A (relativeProj S A)) (T : TwistingData G (twisting S A)),
      let t := (relativeProj S A).hom
      ∃ q : (Scheme.Modules.pullback t).obj (A.degree 1) ⟶ twisting S A,
        (∀ (U : S.affineOpens) (m : Γ(A.degree 1, U.1)),
          q.app (t ⁻¹ᵁ U.1) (pullSection t (A.degree 1) U.1 m) =
            T.sections U (A.degreeSections U.1 1 m)) ∧
        ∀ (W : (relativeProj S A).left.Opens) (y : (relativeProj S A).left), y ∈ W →
          ∃ (V : (relativeProj S A).left.Opens), V ≤ W ∧ y ∈ V ∧
            Function.Surjective (q.app V)

end Specs.SchemeFoundations.ProjTautologicalQuotient
