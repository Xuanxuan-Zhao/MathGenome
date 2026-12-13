import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TraceBound
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModelVanishing

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
universe u
namespace Specs.GeoVolumeTwo.MaximalModel

def Maximum {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) : Prop :=
  ∀ {Y : Scheme.{u}} (q : Y ⟶ Spec A), IsNormalModification q →
    Module.length A ((baseCohomology q ⊤ 1).obj (SheafOfModules.unit.{u} Y.ringCatSheaf)) ≤
    Module.length A ((baseCohomology p ⊤ 1).obj (SheafOfModules.unit.{u} X.ringCatSheaf))

def RationalModel (X : Scheme.{u}) : Prop :=
  RationalLocal.Vanishing X ∧
  ∀ z : X, IsClosed ({z} : Set X) → ringDimension (X.presheaf.stalk z) = 2 →
    HasRationalSurfaceSingularity (X.presheaf.stalk z)

def existence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    let R := MvPowerSeries (Fin 2) k
    ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
      [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)]
      [Algebra R A] [Module.Finite R A], Function.Injective (algebraMap R A) →
      ringDimension A = 2 →
    ∀ (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
      [Algebra A L] [IsFractionRing A L] [Algebra R L] [Algebra K L]
      [IsScalarTower R A L] [IsScalarTower R K L] [Algebra.IsSeparable K L],
      ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec A), IsNormalModification f ∧ Maximum f ∧
      ∃ (Z : Scheme.{u}) (p : Z ⟶ Spec A) (n : ℕ),
        PointSequence (Spec A) {closedPoint A} true Z p n ∧ Dominates p f ∧
        IsNormalModification p ∧ ClassicallyProjective p ∧ Maximum p ∧ RationalModel Z ∧
        ∀ [IsIntegral Z] {S : Set Z} {W : Scheme.{u}} {g : W ⟶ Z} {m : ℕ},
          PointSequence Z S true W g m → RationalModel W

end Specs.GeoVolumeTwo.MaximalModel
