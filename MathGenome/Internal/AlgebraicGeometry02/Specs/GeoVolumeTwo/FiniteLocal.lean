import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Frobenius

namespace Specs.GeoVolumeTwo.FiniteLocal
open IsLocalRing
universe u v w x

def residueBound (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsDomain A]
    [Algebra R A] [Algebra.EssFiniteType R A]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p],
    (frobenius (ResidueField A) p).Finite

def normalization (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsDomain A]
    [Algebra R A] [Algebra.EssFiniteType R A]
    (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K]
    (L : Type x) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [Module.Finite K L], Module.Finite A (integralClosure A L)

def fieldBase : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    residueBound.{u,v} k ∧ normalization.{u,v,w,x} k

def seriesBase : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    residueBound.{u,v} (MvPowerSeries (Fin 2) k) ∧
    normalization.{u,v,w,x} (MvPowerSeries (Fin 2) k)

end Specs.GeoVolumeTwo.FiniteLocal
