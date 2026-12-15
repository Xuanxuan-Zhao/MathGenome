import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineStrata
import Mathlib.Data.Nat.Prime.Nth

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OrdinaryV89.AffineOrbitSpec

open AffineRecords AffineModelSpec AffineFieldsSpec AffineStrataSpec

noncomputable section

variable {k : ℕ} {v : Factors k}

/-- The first (r) primes in increasing order, including the empty set at (r=0). -/
def firstPrimes (r : ℕ) : Finset Nat.Primes :=
  (Finset.range r).image fun n =>
    ⟨Nat.nth Nat.Prime n, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩

/-- The weighted orbit average, evaluated using the point's smooth-part inverse. -/
def orbitAverage (A : Model v) (J : Finset Nat.Primes)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PositiveRecord k → E) (y : PositiveRecord k) : E :=
  let x := orbitBase A J y
  ((∑' a : smoothScales J, weight A a.val x).toReal)⁻¹ •
    (∑' a : smoothScales J, (weight A a.val x).toReal • F (A.prefixModel.D a.val x))

def orbitFormulaStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    AEMeasurable F (reference A) →
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    condExp (primeDilationInvariant A J) (completedReference A) F
      =ᵐ[completedReference A] orbitAverage A J F

def orbitConvergenceStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v)
    {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜),
    AEMeasurable F (reference A) →
    (∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C) →
    Tendsto
      (fun r => eLpNorm
        (condExp (primeDilationInvariant A (firstPrimes r)) (completedReference A) F -
          project A F) 2 (completedReference A))
      atTop (𝓝 0)

end

end OrdinaryV89.AffineOrbitSpec
