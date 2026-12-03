import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlagFibers
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.ComplexCylinderComparison

/-! The map between the two relative projections used in bounded localization. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u u' v'

namespace KTheoryFoundations.Specs.LocalizationRelativeInclusion

open BoundedComplexes KTheoryFoundations.Specs.RelativeFlags
open KTheoryFoundations.Specs.RelativeFlagFibers
open KTheoryFoundations.Specs.ComplexCylinder (acyclicObjects)
open TopologyModelSpec (IsWeakEquivalence)
open Waldhausen.SConstructionSpec (Ar normalizeZeros)

variable {E : Type u} [Category.{u} E] [Preadditive E]
  {A : Type u'} [Category.{v'} A] [Abelian A]

/-- The full inclusion, viewed as the inclusion of one object property in another. -/
abbrev inclusionOfAcyclic (i : E ⥤ A) [i.Additive] : BoundedAcyclic i ⥤ Bounded i :=
  ObjectProperty.ιOfLE (show objects i none true ≤ objects i none false from
    fun _ h => ⟨h.1, by simp⟩)

/-- Both diagram maps are postcomposition with the same normalized inclusion.
The quotient comparison is a weak equivalence in every horizontal degree. -/
def Statement : Prop :=
  ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    (D : ExactStructureData E) (i : E ⥤ A) (h : Embedding D i),
    letI := h.additive
    letI := h.full
    letI := h.faithful
    letI := BoundedComplexes.hasFiniteBiproducts (window := none) (acyclic := true) h
    letI := BoundedComplexes.hasFiniteBiproducts (window := none) (acyclic := false) h
    let B₀ := exactStructure (window := none) (acyclic := true) h
    let B₁ := exactStructure (window := none) (acyclic := false) h
    let U₀ := acyclicObjects i true
    let U₁ := acyclicObjects i false
    ∃ (ext₀ : ExtensionClosed B₀ U₀) (ext₁ : ExtensionClosed B₁ U₁)
      (z₀ : U₀ (0 : BoundedAcyclic i)) (z₁ : U₁ (0 : Bounded i)),
      let R₀ := KTheoryFoundations.RelativeFlagFibers.relativeModels B₀ U₀ ext₀ z₀
      let R₁ := KTheoryFoundations.RelativeFlagFibers.relativeModels B₁ U₁ ext₁ z₁
      let L := KTheoryFoundations.RelativeFlagFibers.verticalConstruction
      ∃ (a : WaldhausenCat.of R₀.ambient ⟶ WaldhausenCat.of R₁.ambient)
        (b : R₀.relative ⟶ R₁.relative) (β : R₀.quotients ⟶ R₁.quotients),
        a.val = inclusionOfAcyclic i ⋙ normalizeZeros R₁.ambient ∧
        (∀ n, (b.app n).val ⋙ (show ObjectProperty (Ar (n.unop.len + 1) ⥤ Bounded i)
            from IsRelativeDiagram B₁ U₁).ι =
          (show ObjectProperty (Ar (n.unop.len + 1) ⥤ BoundedAcyclic i)
            from IsRelativeDiagram B₀ U₀).ι ⋙
            (Functor.whiskeringRight _ _ _).obj a.val) ∧
        (∀ n, (β.app n).val ⋙ (show ObjectProperty (Ar n.unop.len ⥤ Bounded i)
            from IsQuotientDiagram B₁ U₁).ι =
          (show ObjectProperty (Ar n.unop.len ⥤ BoundedAcyclic i)
            from IsQuotientDiagram B₀ U₀).ι ⋙
            (Functor.whiskeringRight _ _ _).obj a.val) ∧
        b ≫ R₁.projection = R₀.projection ≫ β ∧
        (∀ n, R₀.constants.app n ≫ b.app n = a ≫ R₁.constants.app n) ∧
        (∀ n, IsWeakEquivalence ((L.space 1).map (β.app n)).hom) ∧
        VerticalFibers R₀ L 1 ∧ VerticalFibers R₁ L 1

end KTheoryFoundations.Specs.LocalizationRelativeInclusion
