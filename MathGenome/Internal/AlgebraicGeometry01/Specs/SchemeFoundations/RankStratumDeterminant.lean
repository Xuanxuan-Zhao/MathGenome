import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalDifferentialSequence
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! The pulled-back wedge on the canonical smooth rank strata in SUR04. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.SmoothDimensionStrata (dimensionRank dimensionStratum)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)

namespace Specs.SchemeFoundations.RankStratumDeterminant

universe u

/-- The determinant on the rank strata, evaluated on a section whose projection
is a wedge of differentials of local functions. -/
def RankStratumDeterminantType : Prop :=
  ∀ {X Y S : Scheme.{u}} (s : X ⟶ S) (f : Y ⟶ X) [Smooth s] [Smooth (f ≫ s)],
    (∀ y : Y, dimensionRank (f ≫ s) y = dimensionRank s (f y)) →
    ∀ (M : X.Modules)
      (a : ∀ d : ℕ, M ⟶ (Scheme.Modules.pushforward (dimensionStratum s d).ι).obj
        (relativeDifferentialForms ((dimensionStratum s d).ι ≫ s) d)),
    let P := fun d : ℕ ↦
      (Scheme.Modules.pushforward (dimensionStratum (f ≫ s) d).ι).obj
        (relativeDifferentialForms ((dimensionStratum (f ≫ s) d).ι ≫ f ≫ s) d)
    ∃ δ : (Scheme.Modules.pullback f).obj M ⟶ ∏ᶜ P,
      ∀ (d : ℕ) (U : X.Opens) (_ : U ≤ dimensionStratum s d)
        (x : Fin d → Γ(X, U)) (m : Γ(M, U)),
        let l := (dimensionStratum s d).ι
        let j := (dimensionStratum (f ≫ s) d).ι
        (a d).app U m =
          exteriorProduct (relativeDifferentials (l ≫ s)) d (l ⁻¹ᵁ U)
            (fun i ↦ (relativeDifferential (l ≫ s)).d (l.app U (x i))) →
        (δ ≫ Pi.π P d).app (f ⁻¹ᵁ U) (pullSection f M U m) =
          exteriorProduct (relativeDifferentials (j ≫ f ≫ s)) d (j ⁻¹ᵁ (f ⁻¹ᵁ U))
            (fun i ↦ (relativeDifferential (j ≫ f ≫ s)).d (j.app _ (f.app U (x i))))

end Specs.SchemeFoundations.RankStratumDeterminant
