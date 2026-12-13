import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA06
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA09
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularModelHOne

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.TraceBound

/-- The annihilator is chosen on the formal plane before the modification.
Both the action and length use the A-module structure induced by f. -/
def uniformBound : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    let R := MvPowerSeries (Fin 2) k
    ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
      [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)]
      [Algebra R A] [Module.Finite R A], Function.Injective (algebraMap R A) →
      ringDimension A = 2 →
    ∀ (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
      [Algebra A L] [IsFractionRing A L] [Algebra R L] [Algebra K L]
      [IsScalarTower R A L] [IsScalarTower R K L] [Algebra.IsSeparable K L],
      ∃ d : R, d ≠ 0 ∧ ∃ N : ℕ, ∀ {Y : Scheme.{u}} (f : Y ⟶ Spec A),
        IsNormalModification f →
        let M := (baseCohomology f ⊤ 1).obj (SheafOfModules.unit.{u} Y.ringCatSheaf)
        (∀ x : M, algebraMap R A d • x = 0) ∧ Module.length A M ≤ N

end Specs.GeoVolumeTwo.TraceBound
