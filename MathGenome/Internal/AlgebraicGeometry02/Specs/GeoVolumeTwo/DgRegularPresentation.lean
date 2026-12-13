import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgRegularChart
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.PerfectComplex

open CategoryTheory DerivedFormalization.Affine
open scoped TensorProduct
open Specs.DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor

universe u v
namespace Specs.GeoVolumeTwo.DgRegularPresentation
noncomputable section

export DgPolynomialChart (Poly Chart)
export DgRegularChart (Regular Diff Arrow Formula twoTerm)

variable (k : Type u) [Field k] [CharZero k] {P : Type v} [CommRing P]

abbrev J (I : Ideal P) (s : P) := I.map (algebraMap P (Localization.Away s))

/-- Principal neighbourhoods of all points of the closed subscheme. -/
def LocallyRegular (I : Ideal P) : Prop :=
  ∀ p : PrimeSpectrum P, I ≤ p.asIdeal → ∃ s : P, s ∉ p.asIdeal ∧ Regular (J I s)

abbrev restriction [Algebra k P] (I : Ideal P) (s : P) :
    (P ⧸ I) →ₐ[k] (Localization.Away s ⧸ J I s) :=
  Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom k P (Localization.Away s))
    (Ideal.le_comap_map)

def FiniteFree (R M : Type v) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧ Module.Free R M

def terms : Prop :=
  ∀ (A P : Type v) [CommRing A] [CommRing P] [Algebra A P] (n : ℕ), Chart A P n →
    ∀ (I : Ideal P) (s : P), Regular (J I s) →
      let L := J I s
      FiniteFree (Localization.Away s ⧸ L) L.Cotangent ∧
      FiniteFree (Localization.Away s ⧸ L) (Diff A L) ∧
      ∃ d : Arrow A L, Formula A L d

def localization : Prop := DgPolynomialChart.localization.{u,v}

/-- Scalar extension to the localized quotient identifies both terms and the
differential, with the usual maps on classes of equations and on differentials. -/
def Localizes (A : Type v) [CommRing A] [Algebra A P] (I : Ideal P)
    (Q : Type v) [CommRing Q] [Algebra P Q] [Algebra A Q] (d : Arrow A I)
    (d' : Arrow A (I.map (algebraMap P Q))) : Prop :=
  let B := P ⧸ I
  let L := I.map (algebraMap P Q)
  let C := Q ⧸ L
  ∃ (l : C ⊗[B] I.Cotangent ≃ₗ[C] L.Cotangent)
    (r : C ⊗[B] Diff A I ≃ₗ[C] Diff A L),
    (∀ f : I, l (1 ⊗ₜ[B] I.toCotangent f) = L.toCotangent (Algebra.idealMap Q I f)) ∧
    (∀ f : P, r (1 ⊗ₜ[B] (1 ⊗ₜ[P] KaehlerDifferential.D A P f)) =
      1 ⊗ₜ[Q] KaehlerDifferential.D A Q (algebraMap P Q f)) ∧
    d'.comp l.toLinearMap = r.toLinearMap.comp (d.baseChange C)

/-- Test the derived tensor with every ordinary module placed in degree zero. -/
def TorBound {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C] [Algebra k C]
    (E : OrdinaryStalkComparison.Comparison.{u,v,0} k C)
    (L : DerivedModules (OrdinaryDGTensorComparison.transported.{u,v,0} k C)) : Prop :=
  ∀ N : ModuleCat.{v} C,
    let M := E.strict.functor.obj ((HomologicalComplex.single _ (.up ℤ) 0).obj N)
    ∃ Z : (OrdinaryStalkComparison.transported.{u,v,0} k C).Module,
      Nonempty ((DerivedTensor.derivedTensor _).obj (L, represented M) ≅ represented Z) ∧
      ∀ i : ℤ, i < -1 ∨ 0 < i → Limits.IsZero ((Z.complex ()).homology i)

/-- On each chart the restriction of the original cotangent complex has the
indicated strictly perfect model and Tor amplitude contained in [-1,0]. -/
def presentation : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A P : Type v) [CommRing A] [CommRing P]
    [Algebra k A] [Algebra k P] [Algebra A P] [IsScalarTower k A P] (n : ℕ), Chart A P n →
    ∀ I : Ideal P, LocallyRegular I →
    ∀ R : SemifreeResolution (stalkMap k A (P ⧸ I)),
    ∃ d₀ : Arrow A I, Formula A I d₀ ∧
      ∀ p : PrimeSpectrum P, I ≤ p.asIdeal →
      ∃ s : P, s ∉ p.asIdeal ∧ Regular (J I s) ∧
        let L := J I s
        let C := Localization.Away s ⧸ L
        let X := (DerivedTensor.derivedExtension (OrdinaryDGTensorComparison.transportedMap.{u,v,0}
          (restriction k I s))).obj (represented (cotangent R))
        FiniteFree C L.Cotangent ∧ FiniteFree C (Diff A L) ∧
        ∃ (d : Arrow A L) (E : OrdinaryStalkComparison.Comparison.{u,v,0} k C),
          Formula A L d ∧ Localizes A I (Localization.Away s) d₀ d ∧
          Nonempty (X ≅ represented (E.strict.functor.obj (twoTerm A L d))) ∧
          Specs.DerivedFormalization.PerfectComplex.isBoundedFiniteProjectiveValue
            (twoTerm A L d) ∧ TorBound E X

end
end Specs.GeoVolumeTwo.DgRegularPresentation
