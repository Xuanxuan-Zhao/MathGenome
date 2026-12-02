import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryArityNerveImage
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryArityNerve

open CategoryTheory CategoryTheory.Limits

universe w v u vJ uJ

namespace TopicsUA.AritySkeleton

/-- The small arities and their nerve for an ordinary locally presentable category. -/
theorem smallArityNerve (E : Type u) [Category.{v} E]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ] :
    NerveProperties.{w, v, u, vJ, uJ} E κ where
  isSkeleton := isSkeleton E κ
  inclusionFull := inclusionFull E κ
  inclusionFaithful := inclusionFaithful E κ
  presentableIffExistsUnique := presentable_iff_existsUnique E κ
  hasColimitsOfShape := hasColimitsOfShape E κ
  inclusionPreservesColimitsOfShape := preservesColimitsOfShape E κ
  smallIndexArrows := smallIndexArrows E κ
  indexIsCardinalFiltered := indexIsCardinalFiltered E κ
  evaluationIsColimit := evaluationIsColimit E κ
  nerveFull := nerveFull E κ
  nerveFaithful := nerveFaithful E κ
  nervePreservesFilteredColimitsOfShape := nervePreservesFilteredColimitsOfShape E κ
  preservesLimitsOfShape := preservesSmallLimitsOfShape E κ
  nerveEssImageIff := nerveEssImageIff E κ
  nerveEquivalence := nerveEquivalence E κ

/-- The category of sets is locally `κ`-presentable for every infinite regular `κ`. -/
theorem typesLocallyPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable (Type w) κ :=
  inferInstance

/-- In sets, `κ`-presentability is exactly cardinality strictly below `κ`. -/
theorem typesIsCardinalPresentableIff (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : Type w) :
    IsCardinalPresentable X κ ↔ Cardinal.mk X < κ :=
  (Types.isCardinalPresentable_iff κ).trans (hasCardinalLT_iff_cardinal_mk_lt X κ)

/-- The chosen arities of sets label exactly the isomorphism classes of sets of size below `κ`. -/
theorem typesArityIff (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : Type w) :
    Cardinal.mk X < κ ↔ ∃! a : AritySkeleton (Type w) κ,
      Nonempty ((inclusion (Type w) κ).obj a ≅ X) :=
  (typesIsCardinalPresentableIff κ X).symm.trans (presentable_iff_existsUnique (Type w) κ X)

end TopicsUA.AritySkeleton
