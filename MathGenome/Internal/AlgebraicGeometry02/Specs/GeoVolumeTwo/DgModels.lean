import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.TensorResolutionComparison
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedHom
import Batteries.Tactic.OpenPrivate

open CategoryTheory
open DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open Specs.DerivedFormalization.Affine.Tensor (ModuleTensor)

universe u v

namespace Specs.GeoVolumeTwo.DgModels

noncomputable section

set_option linter.checkUnivs false

-- Use exactly the model and the maps witnessing tensorModels.
open private coproductModel tensorMap from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.TensorResolutionComparison

abbrev CDGAType := ∀ (k : Type u) [Field k] [CharZero k], Type (max u (v+1))

abbrev CDGA : CDGAType.{u,v} :=
  NonpositiveCDGA.{u,v}

abbrev MapType := ∀ {k : Type u} [Field k] [CharZero k], NonpositiveCDGA.{u,v} k → NonpositiveCDGA.{u,v} k → Type v

abbrev Map : MapType.{u,v} :=
  @NonpositiveCDGA.Hom

abbrev QuasiIsoType := ∀ {k : Type u} [Field k] [CharZero k] {A B : NonpositiveCDGA.{u,v} k}, (A ⟶ B) → Prop

abbrev QuasiIso : QuasiIsoType.{u,v} :=
  @NonpositiveCDGA.IsQuasiIso

abbrev H0Type := ∀ {k : Type u} [Field k] [CharZero k], NonpositiveCDGA.{u,v} k → Type v

abbrev H0 : H0Type.{u,v} :=
  @NonpositiveCDGA.H0

abbrev h0FunctorType := ∀ (k : Type u) [Field k] [CharZero k], NonpositiveCDGA.{u,v} k ⥤ CommAlgCat.{v} k

abbrev h0Functor : h0FunctorType.{u,v} :=
  NonpositiveCDGA.h0Functor

abbrev AffineType := ∀ (k : Type u) [Field k] [CharZero k], Type (max u (v+1))

abbrev Affine : AffineType.{u,v} :=
  DerivedAffine.{u,v}

abbrev specType := ∀ (k : Type u) [Field k] [CharZero k], (NonpositiveCDGA.{u,v} k)ᵒᵖ ⥤ DerivedAffine.{u,v} k

abbrev spec : specType.{u,v} :=
  derivedSpec

abbrev SemifreeExtensionType := ∀ {k : Type u} [Field k] [CharZero k] {A B : NonpositiveCDGA.{u,v} k}, (A ⟶ B) → Prop

abbrev SemifreeExtension : SemifreeExtensionType.{u,v} :=
  fun {_} _ _ {A _} f => Semifree.IsSemifree A f

abbrev SemifreeResolutionType := ∀ {k : Type u} [Field k] [CharZero k] {A B : NonpositiveCDGA.{u,v} k}, (A ⟶ B) → Type (max u (v+1))

abbrev SemifreeResolution : SemifreeResolutionType.{u,v} :=
  @Resolution

abbrev RightModuleType := ∀ {k : Type u} [Field k] [CharZero k], CommDGAlgebra.{u,v} k → Type (max u (v+1))

abbrev RightModule : RightModuleType.{u,v} :=
  @CommDGAlgebra.Module

abbrev tensorType := ∀ {k : Type u} [Field k] [CharZero k] {A : CommDGAlgebra.{u,v} k}, A.Module → A.Module → A.Module

abbrev tensor : tensorType.{u,v} :=
  @Tensor.over

abbrev internalHomType := ∀ {k : Type u} [Field k] [CharZero k] {A : CommDGAlgebra.{u,v} k}, A.Module → A.Module → A.Module

abbrev internalHom : internalHomType.{u,v} :=
  @DerivedHom.internalHom

abbrev DerivedModulesType := ∀ {k : Type u} [Field k] [CharZero k], CommDGAlgebra.{u,v} k → Type (max u (v+1))

abbrev DerivedModules : DerivedModulesType.{u,v} :=
  @DerivedHom.nativeD

abbrev signedTensorType := ∀ (k : Type u) [Field k] [CharZero k], ModuleTensor.{u,v} k

abbrev signedTensor : signedTensorType.{u,v} :=
  Tensor.moduleTensorModel

abbrev coproductType := ∀ (k : Type u) [Field k] [CharZero k], CoproductModel (signedTensor.{u,v} k)

abbrev coproduct : coproductType.{u,v} :=
  fun k _ _ => coproductModel (k := k)

abbrev algebraTensorType := ∀ {k : Type u} [Field k] [CharZero k] {A B C : NonpositiveCDGA.{u,v} k}, (A ⟶ B) → (A ⟶ C) → NonpositiveCDGA.{u,v} k

abbrev algebraTensor : algebraTensorType.{u,v} :=
  fun {k} _ _ {_ _ _} f g => (coproduct k).tensor f g

abbrev comparisonMapType := ∀ {k : Type u} [Field k] [CharZero k] {A B C B' C' : NonpositiveCDGA.{u,v} k}
    {f : A ⟶ B} {g : A ⟶ C} {f' : A ⟶ B'} {g' : A ⟶ C'}
    (b : B ⟶ B') (c : C ⟶ C'), f ≫ b = f' → g ≫ c = g' →
    (algebraTensor f g ⟶ algebraTensor f' g')

abbrev comparisonMap : comparisonMapType.{u,v} :=
  @tensorMap

end

end Specs.GeoVolumeTwo.DgModels
