import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgResolution
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.OrdinaryDGTensorComparison
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.OrdinaryStalkComparison
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.OrdinaryDGTensorComparison

open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor

universe u v
namespace Specs.GeoVolumeTwo.DgTor
noncomputable section

abbrev left (A B : Type v) [CommRing A] [CommRing B] [Algebra A B] :=
  (MonoidalCategory.tensoringLeft (ModuleCat.{v} A)).obj (ModuleCat.of A B)

abbrev tor (A B C : Type v) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (i : ℕ) :=
  ((CategoryTheory.Tor (ModuleCat.{v} A) i).obj (ModuleCat.of A B)).obj (ModuleCat.of A C)

abbrev co {A : Type v} [CommRing A] (X : ChainComplex (ModuleCat.{v} A) ℕ) :=
  X.extend ComplexShape.embeddingDownNat

def calculation : Prop :=
  ∀ (A B C : Type v) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (P : ProjectiveResolution (ModuleCat.of A C)),
    let F := (left A B).mapHomologicalComplex (.up ℤ)
    (∀ i : ℕ, Nonempty ((F.obj (co P.complex)).homology (-(i : ℤ)) ≅ tor A B C i)) ∧
    ((∀ i : ℕ, IsZero (tor A B C (i+1))) →
      QuasiIso (F.map (extendMap P.π ComplexShape.embeddingDownNat)))

def comparison : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A B C : Type v)
    [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    [Algebra A B] [Algebra A C] [IsScalarTower k A B] [IsScalarTower k A C],
    ∃ E : OrdinaryStalkComparison.Comparison.{u,v,0} k A,
    ∀ (P : ProjectiveResolution (ModuleCat.of A C)),
      let f := scalarMap.{u,v,0} k A B
      let M := E.strict.functor.obj (co ((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A C)))
      let N := Tensor.restrict f (Tensor.regular (transported.{u,v,0} k B))
      let Z := E.strict.functor.obj (((left A B).mapHomologicalComplex (.up ℤ)).obj (co P.complex))
      Nonempty ((DerivedTensor.derivedTensor (transported.{u,v,0} k A)).obj
        (represented N, represented M) ≅ represented Z)
end
end Specs.GeoVolumeTwo.DgTor
