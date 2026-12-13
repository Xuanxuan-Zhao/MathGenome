import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ConeDual

namespace GeoVolumeTwo.GordanSpec
open Toric
universe u

def finiteGeneration : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, RationalPolyhedral σ →
  ∃ r : ℕ, ∃ w : Fin r → Character N,
    dualCone σ = {m | ∃ a : Fin r → ℝ, (∀ i, 0 ≤ a i) ∧
      m = ∑ i, a i • extendCharacter N (w i)} ∧
    let box := {m : Character N | ∃ a : Fin r → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
      extendCharacter N m = ∑ i, a i • extendCharacter N (w i)}
    box.Finite ∧ AddSubmonoid.closure (Set.range w ∪ box) = chartMonoid σ

def saturated : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {σ : Set (RealSpace N)}
    (m : Character N) (n : ℕ), 0 < n → n • m ∈ chartMonoid σ → m ∈ chartMonoid σ

def differences : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
  ∀ m : Character N, ∃ a ∈ chartMonoid σ, ∃ b ∈ chartMonoid σ, m = a - b

def faceLocalization : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ τ : Set (RealSpace N)}, RationalPolyhedral σ → FaceOf τ σ →
  ∃ m₀ ∈ chartMonoid σ, (∀ x ∈ τ, extendCharacter N m₀ x = 0) ∧
    (∀ x ∈ σ \ τ, 0 < extendCharacter N m₀ x) ∧
    ∀ m : Character N, m ∈ chartMonoid τ ↔
      ∃ a ∈ chartMonoid σ, ∃ n : ℕ, m = a + n • (-m₀)

def zeroCone : Prop :=
  ∀ {N : Type u} [AddCommGroup N], chartMonoid ({0} : Set (RealSpace N)) = ⊤

end GeoVolumeTwo.GordanSpec
