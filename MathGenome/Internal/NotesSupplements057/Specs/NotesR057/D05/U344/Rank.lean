import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! R057-D05-344. The finite-rank formula, degree zero and coordinate projection. -/
namespace Specs.NotesR057.D05.U344
universe u v w

def powerRank : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) [FiniteDimensional K (LinearMap.range f)]
    (p : ℕ), FiniteDimensional K (LinearMap.range (exteriorPower.map p f)) ∧
      Module.finrank K (LinearMap.range (exteriorPower.map p f)) =
        (Module.finrank K (LinearMap.range f)).choose p

def powerAboveRank : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) [FiniteDimensional K (LinearMap.range f)]
    (p : ℕ), Module.finrank K (LinearMap.range f) < p → exteriorPower.map p f = 0

def powerZero : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W),
    (exteriorPower.zeroEquiv K W).comp (exteriorPower.map 0 f) = exteriorPower.zeroEquiv K V ∧
    ExteriorAlgebra.map f 1 = 1 ∧
    FiniteDimensional K (LinearMap.range (exteriorPower.map 0 f)) ∧
    Module.finrank K (LinearMap.range (exteriorPower.map 0 f)) = 1

def coordinateExample : Prop :=
  ∀ (K : Type u) [Field K],
    let f : (ℕ →₀ K) →ₗ[K] K := Finsupp.lapply 0
    ¬ FiniteDimensional K (ℕ →₀ K) ∧ Function.Surjective f ∧ f ≠ 0 ∧
    FiniteDimensional K (LinearMap.range f) ∧ Module.finrank K (LinearMap.range f) = 1 ∧
    ∀ p : ℕ, FiniteDimensional K (LinearMap.range (exteriorPower.map p f)) ∧
      Module.finrank K (LinearMap.range (exteriorPower.map p f)) = Nat.choose 1 p

end Specs.NotesR057.D05.U344
