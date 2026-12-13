import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Gordan
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Laurent
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.Basic

namespace GeoVolumeTwo.TOR01Spec
open Toric
universe u v t

def monoid : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
    (∃ s : Set (Character N), s.Finite ∧ AddSubmonoid.closure s = chartMonoid σ) ∧
    (∀ m : Character N, ∀ n : ℕ, 0 < n → n • m ∈ chartMonoid σ → m ∈ chartMonoid σ) ∧
    ∀ m : Character N, ∃ a ∈ chartMonoid σ, ∃ b ∈ chartMonoid σ, m = a - b

def normal : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ → ∀ (k : Type v) [Field k],
    IsDomain (MonoidRing k (chartMonoid σ)) ∧ IsIntegrallyClosed (MonoidRing k (chartMonoid σ))

def fractions : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ → ∀ (k : Type v) [Field k]
    (K : Type t) [Field K] [Algebra (Laurent k (Character N)) K]
    [IsFractionRing (Laurent k (Character N)) K],
    letI := ((algebraMap (Laurent k (Character N)) K).comp
      (inclusion k (chartMonoid σ)).toRingHom).toAlgebra
    IsFractionRing (MonoidRing k (chartMonoid σ)) K

def face : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ τ : Set (RealSpace N)}, IsCone σ → FaceOf τ σ →
    ∃ h : chartMonoid σ ≤ chartMonoid τ, ∃ e : chartMonoid σ,
    ∀ (k : Type v) [Field k],
      letI := (AddMonoidAlgebra.mapDomainAlgHom k k
        (AddSubmonoid.inclusion h)).toRingHom.toAlgebra
      IsLocalization.Away (AddMonoidAlgebra.single e (1 : k)) (MonoidRing k (chartMonoid τ))

end GeoVolumeTwo.TOR01Spec
