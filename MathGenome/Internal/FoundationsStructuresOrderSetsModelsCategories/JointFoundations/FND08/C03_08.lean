import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_08

open CategoryTheory CategoryTheory.Limits
universe u w v

namespace JointFoundations.FND08
open Specs.JointFoundations.FND08

variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{v} B]

private theorem quotientLift (U : B ⥤ A) :
    PreservesSplitQuotients U ↔ LiftsSplitQuotients U := by
  constructor
  · intro H X Y f g Q q s
    obtain ⟨he, hp⟩ := H f g ⟨⟨Q, q, ⟨s⟩⟩⟩
    exact ⟨_, coequalizer.π g f, coequalizer.condition g f, ⟨coequalizerIsCoequalizer g f⟩,
      ⟨IsColimit.uniqueUpToIso (isColimitOfHasCoequalizerOfPreservesColimit U g f)
        s.isCoequalizer⟩⟩
  · intro H X Y f g hs
    obtain ⟨Q, q, ⟨s⟩⟩ := hs.splittable
    obtain ⟨P, p, h, ⟨l⟩, ⟨i⟩⟩ := H f g q s
    exact ⟨HasColimit.mk ⟨_, l⟩, preservesColimit_of_preserves_colimit_cocone l
      ((isColimitMapCoconeCoforkEquiv U h).symm (s.isCoequalizer.ofIsoColimit i.symm))⟩

theorem splitMonadicity : Specs.JointFoundations.FND08.splitMonadicity.{u,w,v} := by
  intro A _ B _ F U a
  rw [← quotientLift]
  apply and_self_iff.mpr
  constructor
  · intro e
    let : MonadicRightAdjoint U := ⟨F, a, e⟩
    refine ⟨reflectsIsomorphisms_of_iso (Monad.comparisonForget a), ?_⟩
    intro X Y f g hs
    let := Monad.createsGSplitCoequalizersOfMonadic U g f
    have : HasColimit (parallelPair g f ⋙ U) :=
      hasColimit_of_iso (F := parallelPair (U.map g) (U.map f)) (diagramIsoParallelPair (parallelPair g f ⋙ U))
    have := hasColimit_of_created (parallelPair g f) U
    exact ⟨this, inferInstance⟩
  · rintro ⟨hr, H⟩
    have : Monad.HasCoequalizerOfIsSplitPair U := ⟨fun g f h => (H f g h).1⟩
    have : Monad.PreservesColimitOfIsSplitPair U := ⟨fun g f h => (H f g h).2⟩
    exact (Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms a).eqv

private theorem subobjectLift (U : B ⥤ A) :
    PreservesSplitSubobjects U ↔ LiftsSplitSubobjects U := by
  constructor
  · intro H X Y f g Q q s
    obtain ⟨he, hp⟩ := H f g ⟨⟨Q, q, ⟨s⟩⟩⟩
    exact ⟨_, equalizer.ι g f, equalizer.condition g f, ⟨equalizerIsEqualizer g f⟩,
      ⟨IsLimit.uniqueUpToIso (isLimitOfHasEqualizerOfPreservesLimit U g f)
        s.isEqualizer⟩⟩
  · intro H X Y f g hs
    obtain ⟨Q, q, ⟨s⟩⟩ := hs.splittable
    obtain ⟨P, p, h, ⟨l⟩, ⟨i⟩⟩ := H f g q s
    exact ⟨HasLimit.mk ⟨_, l⟩, preservesLimit_of_preserves_limit_cone l
      ((isLimitMapConeForkEquiv U h).symm (s.isEqualizer.ofIsoLimit i.symm))⟩

theorem splitComonadicity : Specs.JointFoundations.FND08.splitComonadicity.{u,w,v} := by
  intro A _ B _ F U a
  rw [← subobjectLift]
  apply and_self_iff.mpr
  constructor
  · intro e
    let : ComonadicLeftAdjoint U := ⟨F, a, e⟩
    refine ⟨reflectsIsomorphisms_of_iso (Comonad.comparisonForget a), ?_⟩
    intro X Y f g hs
    let := Comonad.createsFSplitEqualizersOfComonadic (F := U) g f
    have : HasLimit (parallelPair g f ⋙ U) :=
      hasLimit_of_iso (F := parallelPair (U.map g) (U.map f)) (diagramIsoParallelPair (parallelPair g f ⋙ U)).symm
    have := hasLimit_of_created (parallelPair g f) U
    exact ⟨this, inferInstance⟩
  · rintro ⟨hr, H⟩
    have : Comonad.HasEqualizerOfIsCosplitPair U := ⟨fun g f h => (H f g h).1⟩
    have : Comonad.PreservesLimitOfIsCosplitPair U := ⟨fun g f h => (H f g h).2⟩
    exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms a).eqv

end JointFoundations.FND08
