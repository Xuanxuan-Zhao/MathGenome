import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

open CategoryTheory
open JointGeometry.Spectra.Specs

universe u

namespace JointGeometry.StableExact.Additivity.Specs.Expected

/-- A single preadditive structure on the stable category makes its
autoequivalences additive, in particular the forward stable shift. -/
def stablePreadditive : Prop :=
  ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive

end JointGeometry.StableExact.Additivity.Specs.Expected
