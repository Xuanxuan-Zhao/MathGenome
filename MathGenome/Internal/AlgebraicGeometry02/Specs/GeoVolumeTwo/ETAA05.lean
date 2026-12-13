import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory
universe u

namespace Specs.GeoVolumeTwo.ETAA05

/-- A finite disjoint open cover whose restrictions are inclusions of base opens. -/
def decomposition : Prop :=
  ∀ (A K : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] [IsAlgClosed K]
    (X : _root_.GeoVolumeTwo.SchemeOverRing A) [IsAffine X.left] [Etale X.hom],
    ∃ (I : Type u) (_ : Finite I) (U : I → X.left.Opens),
      (⨆ i, U i) = ⊤ ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ i, IsOpenImmersion ((U i).ι ≫ X.hom)

end Specs.GeoVolumeTwo.ETAA05
