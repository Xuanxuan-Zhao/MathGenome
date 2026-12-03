import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

namespace KTheoryFoundations.Specs

open CategoryTheory

universe uR uS vR vS

/-- An equivalence of right module categories restricts, in both directions, to an
additive equivalence of the full subcategories of finite projectives. The module
universes are large enough to contain the regular modules of the respective rings. -/
def MoritaRestrictsToFiniteProjectives : Prop :=
  ∀ {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    (e : RightModuleCat.{uR, max uR vR} R ≌ RightModuleCat.{uS, max uS vS} S),
    ∃ e' : FiniteProjective.{uR, max uR vR} R ≌ FiniteProjective.{uS, max uS vS} S,
      e'.functor.Additive ∧ e'.inverse.Additive ∧
        e'.functor ⋙ inclusion S = inclusion R ⋙ e.functor ∧
        e'.inverse ⋙ inclusion R = inclusion S ⋙ e.inverse

end KTheoryFoundations.Specs
