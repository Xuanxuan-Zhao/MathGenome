import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
namespace Specs.GeoVolumeTwo.SURA05
universe u v w x

/-- Includes localizations of finite type charts, with the dimension bound on
the resulting ring. -/
def charts (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type v) [CommRing A] [IsDomain A] [Algebra R A] [Algebra.EssFiniteType R A],
    ringKrullDim A ≤ 2 →
    ∀ (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K]
      (L : Type x) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
      [Module.Finite K L], Module.Finite A (integralClosure A L)

def schemes (R : Type u) [CommRing R] : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType s] [QuasiCompact s], schemeDimension X ≤ 2 →
    ∀ (L : Type u) [Field L] [Algebra X.functionField L] [Module.Finite X.functionField L],
      IsFinite (extensionPoint X L).fromNormalization

def fieldBase : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    FiniteLocal.normalization.{u,v,w,x} k ∧ charts.{u,v,w,x} k ∧ schemes k

def seriesBase : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    let R := MvPowerSeries (Fin 2) k
    FiniteLocal.normalization.{u,v,w,x} R ∧ charts.{u,v,w,x} R ∧ schemes R

end Specs.GeoVolumeTwo.SURA05
