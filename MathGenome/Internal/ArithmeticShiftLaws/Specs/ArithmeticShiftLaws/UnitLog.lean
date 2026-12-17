import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Operations

open scoped BigOperators

namespace ArithmeticShiftLaws.UnitLog

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The exponential polynomial with powers of degree strictly below the cutoff. -/
noncomputable def exp (b : ℕ) (x : A) : A :=
  ∑ j ∈ Finset.range b, (1 / (j.factorial : ℂ)) • x ^ j

/-- The logarithm of (1+x), expressed as a polynomial in the increment (x). -/
noncomputable def logOneAdd (b : ℕ) (x : A) : A :=
  ∑ j ∈ Finset.Ico 1 b, ((-1 : ℂ) ^ (j + 1) / (j : ℂ)) • x ^ j

namespace Specs

def inverseLaws : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (I : Ideal A) (b : ℕ),
    0 < b → I ^ b = ⊥ → ∀ x ∈ I,
    exp b x - 1 ∈ I ∧ logOneAdd b x ∈ I ∧
      logOneAdd b (exp b x - 1) = x ∧ exp b (logOneAdd b x) = 1 + x

def expAdd : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (I : Ideal A) (b : ℕ),
    0 < b → I ^ b = ⊥ → ∀ x ∈ I, ∀ y ∈ I, exp b (x + y) = exp b x * exp b y

def unitIff : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ) (b : ℕ),
    0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ g : A, IsUnit g ↔ χ g ≠ 0

def coordinates : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ) (b : ℕ),
    0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ g : A, χ g ≠ 0 →
      let v := logOneAdd b ((χ g)⁻¹ • g - 1)
      v ∈ RingHom.ker χ.toRingHom ∧ χ g • exp b v = g ∧
      ∀ (z : ℂ) (w : A), w ∈ RingHom.ker χ.toRingHom →
        z • exp b w = g → z = χ g ∧ w = v

def continuousCoordinates : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [TopologicalSpace A] [IsModuleTopology ℂ A] (χ : A →ₐ[ℂ] ℂ) (b : ℕ),
    0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
      ContinuousOn (fun g : A => (χ g, logOneAdd b ((χ g)⁻¹ • g - 1)))
        {g | χ g ≠ 0} ∧
      Continuous (fun p : ℂ × (RingHom.ker χ.toRingHom) => p.1 • exp b (p.2 : A))

end Specs
end ArithmeticShiftLaws.UnitLog
