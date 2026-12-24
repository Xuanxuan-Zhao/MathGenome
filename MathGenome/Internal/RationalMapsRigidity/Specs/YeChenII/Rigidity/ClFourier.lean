import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHaar
import Mathlib.Analysis.Fourier.AddCircleMulti

noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace YeChenII.ClFourierSpec

open ClFlatSpec ClTorsionSpec

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle (T := 1)⟩

/-- In real lattice coordinates, only multiples of `m ^ n` in each coordinate
can occur in the Fourier support of a coefficient composed with the nth affine iterate. -/
abbrev flatAffine_iterate_fourier_support_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier)
    (m : ℕ), 2 ≤ m → ∀ (β : FlatTorus Λ) (h : FlatCoefficient Λ) (n : ℕ) (k : Fin 2 → ℤ),
    (∃ j, ¬ ((m ^ n : ℕ) : ℤ) ∣ k j) →
      UnitAddTorus.mFourierCoeff
        (h ∘ (flatAffine Λ m β)^[n] ∘ (flatBasisEquiv Λ b hb).symm) k = 0

/-- An essentially bounded complex coefficient invariant almost everywhere under
the expanding affine map of a flexible Lattès presentation is constant almost everywhere. -/
abbrev flatAffine_ae_constant_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier)
    (m : ℕ), 2 ≤ m → ∀ β : FlatTorus Λ, (2 : ℕ) • β = 0 →
    ∀ h : FlatCoefficient Λ, MemLp h ∞ (flatArea Λ b hb) →
      h =ᵐ[flatArea Λ b hb] h ∘ flatAffine Λ m β →
        ∃ c : ℂ, h =ᵐ[flatArea Λ b hb] Function.const _ c

end YeChenII.ClFourierSpec
