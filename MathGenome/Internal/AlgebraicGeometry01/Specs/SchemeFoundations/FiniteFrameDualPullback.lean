import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (dual)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (IsLocallyFreeOfRank)

universe u

namespace Specs.SchemeFoundations.FiniteFrameDualPullback

/-- Pullback commutes with the structure-sheaf dual of a module with local
frames of finite rank. The rank can be zero and the morphism is arbitrary. -/
def PullbackDualOfFrame : Prop :=
  ∀ {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (n : ℕ),
    IsLocallyFreeOfRank M n →
      Nonempty (dual ((Scheme.Modules.pullback f).obj M) ≅
        (Scheme.Modules.pullback f).obj (dual M))

end Specs.SchemeFoundations.FiniteFrameDualPullback
