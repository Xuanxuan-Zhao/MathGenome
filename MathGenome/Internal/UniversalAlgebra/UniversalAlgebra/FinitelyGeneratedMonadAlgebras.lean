import Mathlib.CategoryTheory.Limits.Types.Filtered
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitelyGeneratedMonadAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredMonadSubalgebraColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraAsFilteredUnionOfFiniteImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraLimitsAndFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraRegularImages

/-! Auxiliary Result S05 on finitely generated monad algebras. -/

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

/-- The hom functor of a finitely generated object preserves small filtered
colimits of diagrams of monomorphisms. -/
def IsFinitelyGenerated {C : Type u} [Category.{v} C] (X : C) : Prop :=
  Specs.UniversalAlgebra.IsFinitelyGeneratedValue.{w} X

section

variable {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
  [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
    (MorphismProperty.monomorphisms C)]
  (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor]
  (hT : ∀ ⦃A B : C⦄ (f : A ⟶ B), IsRegularEpi f → IsRegularEpi (T.map f))

include hT
private theorem isFinitelyGenerated_of_regularEpi_from_freeObj
    {X : T.Algebra} (P : C) [IsFinitelyPresentable.{w} P]
    (q : T.free.obj P ⟶ X) (hq : IsRegularEpi (T.forget.map q)) :
    IsFinitelyGenerated.{w} X := by
  let : HasLimitsOfSize.{w, w} T.Algebra := hasLimitsOfSize_monadAlgebra.{w, v, u} T
  let : IsFinitelyPresentable.{w} (T.free.obj P) := isFinitelyPresentable_freeObj.{w, v, u} T P
  let : IsRegularEpi q.f := hq
  let : Epi q := Monad.algebra_epi_of_epi T q
  have pair := IsKernelPair.of_hasPullback q
  obtain ⟨quotient⟩ := isColimit_kernelPair_of_underlyingRegularEpi.{w, v, u}
    T hT q _ _ pair hq
  intro J _ _ D hD
  constructor
  intro c hc
  have leg_mono := mono_ι_of_isColimit_filtered_monadAlgebra.{w, v, u} T hT hc hD
  refine ⟨Types.FilteredColimit.isColimitOf' _ ((coyoneda.obj (op X)).mapCocone c) ?_ ?_⟩
  · intro f
    change X ⟶ c.pt at f
    obtain ⟨i, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (q ≫ f)
    let : Mono (c.ι.app i) := leg_mono i
    -- Cancel the colimit injection to descend the lift through the quotient at this stage.
    have condition : pullback.fst q q ≫ g = pullback.snd q q ≫ g := by
      apply (cancel_mono (c.ι.app i)).1
      simpa only [Category.assoc, hg] using congrArg (fun a => a ≫ f) pair.w
    let s := Cofork.IsColimit.desc quotient g condition
    have hs : q ≫ s = g := Cofork.IsColimit.π_desc' quotient g condition
    refine ⟨i, s, ?_⟩
    change f = s ≫ c.ι.app i
    apply (cancel_epi q).1
    rw [← Category.assoc, hs, hg]
  · intro i f g heq
    change f ≫ c.ι.app i = g ≫ c.ι.app i at heq
    let : Mono (c.ι.app i) := leg_mono i
    -- Representatives at the same stage agree there by monicity.
    have hfg := (cancel_mono (c.ι.app i)).1 heq
    exact ⟨i, 𝟙 i, congrArg (fun x => x ≫ D.map (𝟙 i)) hfg⟩

private theorem exists_regularEpi_from_freeObj_of_isFinitelyGenerated
    {X : T.Algebra} (hX : IsFinitelyGenerated.{w} X) :
    ∃ (P : C) (_ : IsFinitelyPresentable.{w} P) (q : T.free.obj P ⟶ X),
      IsRegularEpi (T.forget.map q) := by
  obtain ⟨J, _, _, P, p, hP, _, hImage⟩ :=
    exists_filtered_freeImagePresentation.{w, v, u} T hT X
  obtain ⟨I, e, m, he, _, hm, hI, _, ⟨hc⟩⟩ := hImage
  let : PreservesColimit I (coyoneda.obj (op X)) := hX I hI
  obtain ⟨i, s, hs⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op X)) hc) (𝟙 X)
  change s ≫ m.app i = 𝟙 X at hs
  let : Mono (m.app i) := hm i
  let : IsSplitEpi (m.app i) := IsSplitEpi.mk' ⟨s, hs⟩
  let : IsIso (m.app i) := isIso_of_mono_of_isSplitEpi _
  refine ⟨P.obj i, hP i, e.app i ≫ m.app i, ?_⟩
  rw [T.forget.map_comp]
  exact MorphismProperty.RespectsIso.postcomp (MorphismProperty.regularEpi C)
    (T.forget.map (m.app i)) (T.forget.map (e.app i)) (he i)

end

/-- A monad algebra is finitely generated exactly when it is an underlying
regular quotient of a free algebra on a finitely presentable base object. -/
theorem isFinitelyGenerated_iff_exists_regularEpi_from_freeObj :
    Specs.UniversalAlgebra.isFinitelyGenerated_iff_exists_regularEpi_from_freeObj.{w, v, u} := by
  intro C _ _ _ T _ hT X
  exact ⟨exists_regularEpi_from_freeObj_of_isFinitelyGenerated T hT,
    fun ⟨P, hP, q, hq⟩ => isFinitelyGenerated_of_regularEpi_from_freeObj T hT P q hq⟩

end UniversalAlgebra
