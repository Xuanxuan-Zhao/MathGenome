import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Coinduce
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedCoinduction
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Batteries.Tactic.OpenPrivate

namespace GeoVolumeTwo

open CategoryTheory
open Specs.DerivedFormalization.Cochains
open Specs.DerivedFormalization.DerivedRestriction
open Specs.DerivedFormalization.CoinductionComplex
open private exists_kInjectiveModel from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedCoinduction

attribute [local instance] HasDerivedCategory.standard
universe v u w

theorem coinduction : Specs.GeoVolumeTwo.coinductionType.{v,u,w} := by
  intro A B _ _ f
  obtain ⟨G⟩ := DerivedFormalization.derivedCoinductionExists.{v,u,w} f
  refine ⟨G, fun I n z => ⟨rfl, fun b b' => rfl⟩,
    fun Y => exists_kInjectiveModel.{max v w,u} Y,
    fun _ I i h => G.modelCounit f I i h, ?_, ?_⟩
  · intro X n hX
    obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE X n
    let i := (derivedRestrictScalarsValue f).mapIso e ≪≫
      (derivedRestrictScalarsFactorsValue f).app K
    have hbound : ((qValue A).obj ((restrictScalarsComplexValue f).obj K)).IsGE n := by
      infer_instance
    exact DerivedCategory.TStructure.t.isGE_of_iso (X := (qValue A).obj ((restrictScalarsComplexValue f).obj K)) i.symm n
  · intro Y n hY
    obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE Y n
    obtain ⟨I, p, hp, hJ, hI⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
    have hi := CochainComplex.isKInjective_of_injective I n
    let i := e ≪≫ asIso ((qValue A).map p)
    have hb : ((coinduceValue.{max u v} f).obj I).IsStrictlyGE n := by
      let := (ModuleCat.restrictCoextendScalarsAdj.{max u v,u,w} f).right_adjoint_additive
      unfold coinduceValue
      infer_instance
    refine ⟨?_, I, hI, hJ, hi, ⟨i⟩, hb⟩
    exact DerivedCategory.TStructure.t.isGE_of_iso (G.modelIso f I i hi).symm n

end GeoVolumeTwo
