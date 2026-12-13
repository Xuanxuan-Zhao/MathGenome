import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgCotensor
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler

open CategoryTheory DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open scoped TensorProduct
universe u v
namespace Specs.GeoVolumeTwo.DgPolynomialChart
noncomputable section

variable (k : Type u) [Field k] [CharZero k] (A P : Type v) [CommRing A] [CommRing P]
  [Algebra k A] [Algebra k P] [Algebra A P] [IsScalarTower k A P]

abbrev Poly (A : Type v) [CommRing A] (n : ℕ) := MvPolynomial (Fin n) A

def Chart (n : ℕ) : Prop :=
  ∃ (_ : Algebra (Poly A n) P), IsScalarTower A (Poly A n) P ∧
    ∃ S : Submonoid (Poly A n), IsLocalization S P

def localization : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A P : Type v) [CommRing A] [CommRing P]
    [Algebra k A] [Algebra k P] [Algebra A P] [IsScalarTower k A P] (n : ℕ), Chart A P n →
    ∀ R : SemifreeResolution (stalkMap k A P),
      ∃ E : OrdinaryStalkComparison.Comparison.{u,v,0} k P,
        Nonempty (represented (cotangent R) ≅ represented (E.strict.functor.obj
          ((HomologicalComplex.single _ (.up ℤ) 0).obj (ModuleCat.of P (KaehlerDifferential A P)))))

end
end Specs.GeoVolumeTwo.DgPolynomialChart
