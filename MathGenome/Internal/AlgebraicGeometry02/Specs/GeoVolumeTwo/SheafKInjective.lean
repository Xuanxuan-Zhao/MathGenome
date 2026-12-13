import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.QuasiIso

open AlgebraicGeometry CategoryTheory
universe u

namespace Specs.GeoVolumeTwo.SheafKInjective

def existsReplacement : Prop :=
  ∀ (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ),
    ∃ (I : CochainComplex X.Modules ℤ) (f : K ⟶ I), QuasiIso f ∧ I.IsKInjective

end Specs.GeoVolumeTwo.SheafKInjective
