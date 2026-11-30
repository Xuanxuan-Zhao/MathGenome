import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RegularFinitaryMonadAlgebraStructure
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraLimitsAndFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraRegularImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraCoequalizers

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- Auxiliary Result S04 for a regular finitary monad on a locally finitely presentable base. -/
theorem regularFinitaryMonadAlgebraStructure
    {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor]
    (hT : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f)) :
    Specs.UniversalAlgebra.RegularFinitaryMonadAlgebraStructure.{w, v, u} T where
  createsLimits := forget_createsLimitsOfSize.{w, v, u} T
  hasLimits := hasLimitsOfSize_monadAlgebra.{w, v, u} T
  createsFilteredColimits J := forget_createsFilteredColimitsOfShape.{w, v, u} T J
  hasFilteredColimits := hasFilteredColimitsOfSize_monadAlgebra.{w, v, u} T
  preservesFilteredColimits := forget_preservesFilteredColimitsOfSize.{w, v, u} T
  isFinitelyPresentableFree P := isFinitelyPresentable_freeObj.{w, v, u} T P
  liftFactorization := by
    intro A B f I e m
    exact lift_regularEpi_mono_factorization.{w, v, u} T hT f e m
  hasFactorization := hasFactorization_monadAlgebra.{w, v, u} T hT
  mapIsKernelPair f r s := forget_map_isKernelPair.{w, v, u} T f r s
  isColimitKernelPair q r s k :=
    isColimit_kernelPair_of_underlyingRegularEpi.{w, v, u} T hT q r s k
  preservesMonomorphisms := forget_preservesMonomorphisms.{w, v, u} T hT
  reflectsMonomorphisms := forget_reflectsMonomorphisms.{v, u} T
  existsCoequalizer f g := exists_coequalizer_with_underlyingRegularEpi.{w, v, u} T hT f g

end UniversalAlgebra
