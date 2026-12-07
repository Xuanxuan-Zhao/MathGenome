import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Algebra.Category.ModuleCat.Stalk

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace Specs.SchemeFoundations.RankOneDevissage

open CoherentModules (IsCoherent)

/-- Coherent modules on a scheme, with their underlying sheaves of modules. -/
abbrev CoherentModule (X : Scheme.{u}) := { M : X.Modules // IsCoherent M }

/-- The stalk at the generic point is one-dimensional over the function field. -/
def HasGenericRankOne {Z : Scheme.{u}} [IsIntegral Z] (G : Z.Modules) : Prop :=
  letI : Module Z.functionField (G.presheaf.stalk (genericPoint Z)) := by
    let M : PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat) := G.val
    exact (inferInstance : Module (Z.presheaf.stalk (genericPoint Z))
      ↑(TopCat.Presheaf.stalk (X := Z) M.presheaf (genericPoint Z)))
  Nonempty ((G.presheaf.stalk (genericPoint Z)) ≃ₗ[Z.functionField] Z.functionField)

/-- For any short exact sequence of coherent modules, the property of any
two terms implies the property of the third. -/
def TwoOutOfThree {X : Scheme.{u}} (P : CoherentModule X → Prop) : Prop :=
  ∀ (S : ShortComplex X.Modules), S.ShortExact →
    ∀ (h₁ : IsCoherent S.X₁) (h₂ : IsCoherent S.X₂) (h₃ : IsCoherent S.X₃),
      (P ⟨S.X₁, h₁⟩ ∧ P ⟨S.X₂, h₂⟩ → P ⟨S.X₃, h₃⟩) ∧
      (P ⟨S.X₁, h₁⟩ ∧ P ⟨S.X₃, h₃⟩ → P ⟨S.X₂, h₂⟩) ∧
      (P ⟨S.X₂, h₂⟩ ∧ P ⟨S.X₃, h₃⟩ → P ⟨S.X₁, h₁⟩)

/-- Dévissage for coherent modules on a Noetherian scheme using an arbitrary
coherent generic-rank-one test on each integral closed subscheme. -/
def rank_one_devissage : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (P : CoherentModule X → Prop),
    (∀ h₀ : IsCoherent (0 : X.Modules), P ⟨0, h₀⟩) →
    TwoOutOfThree P →
    (∀ (Z : Scheme.{u}) [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i],
      ∃ G : CoherentModule Z, HasGenericRankOne G.val ∧
        ∃ h : IsCoherent ((Scheme.Modules.pushforward i).obj G.val),
          P ⟨(Scheme.Modules.pushforward i).obj G.val, h⟩) →
    ∀ M : CoherentModule X, P M

end Specs.SchemeFoundations.RankOneDevissage
