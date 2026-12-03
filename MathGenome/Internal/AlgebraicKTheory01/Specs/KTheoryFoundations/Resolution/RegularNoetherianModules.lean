import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.FiniteModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.AdmissibleResolutions
import Mathlib.RingTheory.RegularLocalRing.Defs

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.D05

/-- Every finite right module over a regular Noetherian ring has a finite admissible
resolution by finite projectives. The ambient exact structure is the usual one,
specified by short exactness of the underlying sequences of right modules. -/
def FiniteProjectiveResolution : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularRing R]
    [HasFiniteBiproducts (C02Modules.finiteModuleCategoryValue.{u,u} R)]
    (A : ExactStructureData (C02Modules.finiteModuleCategoryValue.{u,u} R)),
    (∀ S : ShortComplex (C02Modules.finiteModuleCategoryValue.{u,u} R),
      A.IsConflation S ↔ (S.map (C02Modules.inclusionValue R)).ShortExact) →
    ∀ M : C02Modules.finiteModuleCategoryValue.{u,u} R,
      D02Def.hasFiniteAdmissibleResolutionValue A
        (fun X => IsFiniteProjective R X.obj) M

/-- An arbitrary localization of a regular Noetherian ring is regular Noetherian. -/
def RegularLocalization : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularRing R] (S : Submonoid R)
    (T : Type v) [CommRing T] [Algebra R T] [IsLocalization S T], IsRegularRing T

end KTheoryFoundations.Specs.D05
