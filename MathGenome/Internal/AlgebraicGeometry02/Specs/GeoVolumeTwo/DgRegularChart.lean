import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgPolynomialChart
import Mathlib.Algebra.Homology.Double
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Regular.RegularSequence

open Specs.GeoVolumeTwo.DgPolynomialChart
open CategoryTheory DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open scoped TensorProduct
universe u v
namespace Specs.GeoVolumeTwo.DgRegularChart
noncomputable section

variable (k : Type u) [Field k] [CharZero k] (A P : Type v) [CommRing A] [CommRing P]
  [Algebra k A] [Algebra k P] [Algebra A P] [IsScalarTower k A P]
variable {P}
def Regular (I : Ideal P) : Prop :=
  ∃ x : List P, RingTheory.Sequence.IsRegular P x ∧ I = Ideal.ofList x

abbrev Diff (I : Ideal P) := (P ⧸ I) ⊗[P] KaehlerDifferential A P
abbrev Arrow (I : Ideal P) := I.Cotangent →ₗ[P ⧸ I] Diff A I

def Formula (I : Ideal P) (d : Arrow A I) : Prop :=
  ∀ f : I, d (I.toCotangent f) = 1 ⊗ₜ[P] KaehlerDifferential.D A P f.val

abbrev twoTerm (I : Ideal P) (d : Arrow A I) : CochainComplex (ModuleCat.{v} (P ⧸ I)) ℤ :=
  HomologicalComplex.double (ModuleCat.ofHom d) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)

def RegularChart : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A P : Type v) [CommRing A] [CommRing P]
    [Algebra k A] [Algebra k P] [Algebra A P] [IsScalarTower k A P] (n : ℕ), Chart A P n →
    ∀ (I : Ideal P), Regular I →
    ∀ (R : SemifreeResolution (stalkMap k A (P ⧸ I))),
      ∃ (d : Arrow A I) (E : OrdinaryStalkComparison.Comparison.{u,v,0} k (P ⧸ I)),
        Formula A I d ∧ Nonempty (represented (cotangent R) ≅
          represented (E.strict.functor.obj (twoTerm A I d)))

end
end Specs.GeoVolumeTwo.DgRegularChart
