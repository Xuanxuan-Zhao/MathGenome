import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import Mathlib.CategoryTheory.Preadditive.Basic

open CategoryTheory
open JointGeometry.Spectra.Specs

universe u

namespace JointGeometry.EM.CharacteristicTwo.Specs.Expected

/-- The identity of the specified Eilenberg–Mac Lane spectrum has additive order
dividing two in the preadditive stable category. -/
def twoId : Prop :=
  ∀ [Preadditive stableCategory.{u}] (D : JointGeometry.EM.Specs.Family.{u}),
    (2 : ℕ) • 𝟙 (stableLocalization.obj (JointGeometry.EM.Specs.spectrum D)) = 0

end JointGeometry.EM.CharacteristicTwo.Specs.Expected
