import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.EquationalSetAlgebra

universe s u v w

namespace UniversalAlgebra.FilteredEquationalColimitSpec

open CategoryTheory CategoryTheory.Limits

local instance (S : Signature.{s}) (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)) :
    Category.{u} (EquationalSetAlgebraSpec.objectValue.{s, u} S E) :=
  EquationalSetAlgebraSpec.categoryValue S E

/-- The operations on any colimiting carrier cocone are uniquely forced by its legs,
and satisfy the equations of the presentation. -/
def UniqueAlgebraOnCarrier : Prop :=
  ∀ {S : Signature.{s}} {E : Set (IdentitySemanticsSpec.contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J]
    (D : J ⥤ EquationalSetAlgebraSpec.objectValue.{s, u} S E)
    (c : Cocone (D ⋙ EquationalSetAlgebraSpec.forgetValue S E)), IsColimit c →
    ∃ M : Algebra S c.pt,
      (∀ j σ (a : Fin (S.arity σ) → (D.obj j).val.Carrier),
        c.ι.app j ((D.obj j).val.algebra.op σ a) =
          M.op σ (fun i => c.ι.app j (a i))) ∧
      IdentitySemanticsSpec.satisfiesIdentitiesValue M E ∧
      ∀ N : Algebra S c.pt,
        (∀ j σ (a : Fin (S.arity σ) → (D.obj j).val.Carrier),
          c.ι.app j ((D.obj j).val.algebra.op σ a) =
            N.op σ (fun i => c.ι.app j (a i))) → N = M

/-- The forgetful functor creates filtered colimits. -/
def CreatesFilteredColimits : Prop :=
  ∀ {S : Signature.{s}} {E : Set (IdentitySemanticsSpec.contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J],
    Nonempty (CreatesColimitsOfShape J (EquationalSetAlgebraSpec.forgetValue.{s, u} S E))

/-- A filtered diagram small in the carrier universe has a colimit. -/
def HasFilteredColimits : Prop :=
  ∀ {S : Signature.{s}} {E : Set (IdentitySemanticsSpec.contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{u} J],
    HasColimitsOfShape J (EquationalSetAlgebraSpec.objectValue.{s, u} S E)

/-- Forgetting the operations preserves the colimits of small filtered diagrams. -/
def PreservesFilteredColimits : Prop :=
  ∀ {S : Signature.{s}} {E : Set (IdentitySemanticsSpec.contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{u} J],
    PreservesColimitsOfShape J (EquationalSetAlgebraSpec.forgetValue.{s, u} S E)

/-- Colimits of small filtered diagrams of sets preserve all finite limits. -/
def FilteredColimitsCommuteFiniteLimits : Prop :=
  ∀ {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{u} J],
    PreservesFiniteLimits (colim : (J ⥤ Type u) ⥤ Type u)

end UniversalAlgebra.FilteredEquationalColimitSpec
