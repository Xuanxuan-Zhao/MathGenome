import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeFoundations.SmoothSurfaceComponents (pointBlowup exceptional)
open SchemeFoundations.DivisorSpecs (EffectiveCartier IsEffectiveCartier)

universe u

namespace Specs.SchemeFoundations.PointBlowupStrictTransformIdeal

/-- Maximal-ideal order of the effective Cartier ideal at the center. -/
def HasPointMultiplicity {X : Scheme.{u}} (p : X) (I : X.IdealSheafData) (m : ℕ) : Prop :=
  let J := ClosedSubschemes.idealStalk I p
  let M := IsLocalRing.maximalIdeal (X.presheaf.stalk p)
  J ≤ M ^ m ∧ ¬ J ≤ M ^ (m + 1)

/-- The scheme-theoretic closure of the pulled-back divisor off the exceptional locus. -/
noncomputable def strictTransformIdeal {X : Scheme.{u}} (p : X) (I : X.IdealSheafData) :
    (pointBlowup p).left.IdealSheafData :=
  let W : (pointBlowup p).left.Opens := (exceptional p).support.compl
  ((I.comap (pointBlowup p).hom).comap W.ι).map W.ι

def totalTransformType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (_ : ∀ C : irreducibleComponents X, topologicalKrullDim ↥C.1 = 2)
    (p : X) (_ : IsClosed ({p} : Set X)) (I : EffectiveCartier X),
    ∃ m : ℕ, HasPointMultiplicity p I.val m ∧
      IsEffectiveCartier (strictTransformIdeal p I.val) ∧
      ∀ U : (pointBlowup p).left.affineOpens,
        (I.val.comap (pointBlowup p).hom).ideal U =
          (strictTransformIdeal p I.val).ideal U * (exceptional p).ideal U ^ m

end Specs.SchemeFoundations.PointBlowupStrictTransformIdeal
