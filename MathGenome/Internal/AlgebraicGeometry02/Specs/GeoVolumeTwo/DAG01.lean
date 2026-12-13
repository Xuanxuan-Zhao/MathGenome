import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgTor
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.DerivedAffineBaseChange

open CategoryTheory
open DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open Specs.DerivedFormalization.Affine.DerivedAffineBaseChange
open Specs.GeoVolumeTwo.DgModels
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor

universe u v
namespace Specs.GeoVolumeTwo.DAG01
noncomputable section

def baseChange : Prop :=
  DgResolution.resolutionExists.{u,v} ∧ DgResolution.computes.{u,v} ∧
  DgResolution.comparisons.{u,v} ∧ DgResolution.projections.{u,v} ∧
  DgResolution.projectionNaturality.{u,v} ∧
  ∀ (k : Type u) [Field k] [CharZero k],
    H0Comparisons (coproduct.{u,v} k) ∧ H0Naturality (coproduct.{u,v} k)

abbrev stalkMap (k : Type u) [Field k] [CharZero k] (A B : Type v)
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] :
    OrdinaryStalkComparison.transported.{u,v,0} k A ⟶ OrdinaryStalkComparison.transported.{u,v,0} k B :=
  OrdinaryDGTensorComparison.scalarMap.{u,v,0} k A B

/-- Compute all degrees simultaneously on an A-complex representing the
underlying module of the very same one-sided algebra model in D(A). -/
def ordinary : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A B C : Type v)
    [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    [Algebra A B] [Algebra A C] [IsScalarTower k A B] [IsScalarTower k A C],
    ∃ E : OrdinaryStalkComparison.Comparison.{u,v,0} k A,
    ∀ P : Resolution (stalkMap k A B),
      ∃ X : CochainComplex (ModuleCat.{v} A) ℤ,
        Nonempty (represented (underlying ((coproduct k).base P.base (stalkMap k A C))) ≅
          represented (E.strict.functor.obj X)) ∧
        ∀ i : ℕ, Nonempty (X.homology (-(i : ℤ)) ≅ DgTor.tor A B C i)

end
end Specs.GeoVolumeTwo.DAG01
