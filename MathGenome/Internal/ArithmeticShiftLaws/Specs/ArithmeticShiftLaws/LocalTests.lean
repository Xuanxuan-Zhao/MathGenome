import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalLabels
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import Mathlib.Topology.Compactification.OnePoint.Basic

open scoped BigOperators

namespace ArithmeticShiftLaws.LocalTestsSpec

open CoreSpec PhaseClassSpec

/-- A compactified test of a fixed local multiplicative map has uniform phase
approximations over all linear forms on the local algebra. -/
def uniformLocalTestsStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ), 0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ (G : ℕ → A), IsMultiplicative G →
    ∀ (φ : C(OnePoint ℂ, ℂ)) (ε : ℝ), 0 < ε →
      ∃ M N₀ : ℕ, 0 < N₀ ∧
        ∀ N ≥ N₀, ∀ L : A →ₗ[ℂ] ℂ,
          ∃ (c : Fin M → ℂ) (v : Fin M → Phase),
            (∀ i, ‖c i‖ ≤ (M : ℝ)) ∧ (∀ i, IsMultiplicative (v i)) ∧
            prefixAverage N (fun n =>
              ‖φ (L (G n) : OnePoint ℂ) - ∑ i, c i * (v i n : ℂ)‖) < ε

/-- Tightness of the actual scalar observations allows every bounded continuous
test along the given cutoffs. -/
def tightLocalTestsStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ), 0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ (G : ℕ → A), IsMultiplicative G →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] ℂ),
      IsTight N hN (fun j n => L j (G n)) →
      PhaseApproximationTests N (fun j n => L j (G n))

end ArithmeticShiftLaws.LocalTestsSpec
