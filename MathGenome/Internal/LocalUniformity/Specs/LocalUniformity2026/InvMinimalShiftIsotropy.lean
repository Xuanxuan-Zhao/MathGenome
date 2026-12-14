import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvHits
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RatN

namespace LocalUniformity.InvMinimalShiftIsotropySpec

universe u

open InvPairSpec InvPolySpec InvSizeSpec InvHitsSpec InvVerticalSpec
open scoped BigOperators Matrix

noncomputable section

def unitIndex {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) : MultiIndex r k :=
  ⟨Pi.single i 1, by classical simpa [totalDegree, Pi.single_apply, Finset.sum_ite_eq'] using hk⟩

def linearMonomialCoefficient {k r : ℕ} (hk : 1 ≤ k)
    (u : Fin r → ℝ) (β : MultiIndex r k) : ℝ := by
  classical
  exact ∑ i, if unitIndex hk i = β then u i else 0

def unitIndexType := type_of% @unitIndex
def linearMonomialCoefficientType := type_of% @linearMonomialCoefficient

def unitIndexDegreeStatement : Prop :=
  ∀ {r k : ℕ} (hk : 1 ≤ k) (i : Fin r), totalDegree (unitIndex hk i).val = 1

def unitIndexInjectiveStatement : Prop :=
  ∀ {r k : ℕ} (hk : 1 ≤ k), Function.Injective (unitIndex (r := r) hk)

def degreeOneStatement : Prop :=
  ∀ {r k : ℕ} (hk : 1 ≤ k) (β : MultiIndex r k),
    totalDegree β.val = 1 → ∃ i, β = unitIndex hk i

def unitMonomialStatement : Prop :=
  ∀ {r k : ℕ} (hk : 1 ≤ k) (x : Fin r → ℝ) (i : Fin r),
    monomial (unitIndex hk i).val x = x i

def sumLinearIndicesStatement : Prop :=
  ∀ {r k : ℕ} {E : Type u} [AddCommMonoid E]
    (hk : 1 ≤ k) (f : MultiIndex r k → E),
    (∑ β, if totalDegree β.val = 1 then f β else 0) = ∑ i, f (unitIndex hk i)

/-- The approximation of a vector by the kernel of controlled rational rows. -/
def controlledKernelApproximationStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ,
    ∀ (A : ℝ) (N j d : ℕ) (ι : Type) [Fintype ι],
      2 ≤ A → ControlledCount A C d → ControlledCount A C (Fintype.card ι) →
      ∀ (T : Matrix ι (Fin d) ℚ), (∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C) →
      ControlledSubspace A D (LinearMap.ker (RatNSpec.realMap T)) ∧
      ∀ z, RatNSpec.Small true A C N j (RatNSpec.realMap T z) →
        ∃ w ∈ LinearMap.ker (RatNSpec.realMap T), Rj A D N j (z - w)

/-- The arithmetic descent for the scalar equations of the relative square. -/
def shiftIsotropyStatement : Prop :=
  ∀ (k r C : ℕ) (hk : 1 ≤ k), ∃ D L : ℕ,
    ∀ (A : ℝ) (N d l : ℕ), 2 ≤ A → LongEnough A L N →
      ControlledCount A C d → ControlledCount A C l →
      ∀ (v : Fin r → Fin d → ℝ)
        (B : Fin l → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ)
        (a Y : Fin l → MultiIndex r k → ℝ) (H : Finset (Point r)),
        (∀ i j, |v i j| ≤ Q A C) →
        (∀ b j t, RationalEntryHeightAtMost (B b (Pi.single j 1) (Pi.single t 1)) (Q A C)) →
        (∀ h ∈ H, InBox N h) → (N : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
        (∀ b β, 0 < totalDegree β.val → ∀ h ∈ H,
          let vh : Fin d → ℝ := ∑ i, (h i : ℝ) • v i
          let correction := linearMonomialCoefficient hk
            (fun i => B b ((1 / 2 : ℝ) • vh - (fun j => Int.fract (vh j))) (v i)) β
          Rj A C N (totalDegree β.val) (fun _ : Fin 1 =>
            a b β + translatedCoefficients h (Y b) β - Y b β + correction)) →
        (∀ b α, 3 ≤ totalDegree α.val →
          Rj A D N (totalDegree α.val) (fun _ : Fin 1 => Y b α)) ∧
        ∃ W : Submodule ℝ (Fin d → ℝ), ControlledSubspace A D W ∧
          (∀ i, ∃ w ∈ W, Rj A D N 1 (v i - w)) ∧
          ∀ b y z, y ∈ W → z ∈ W → B b y z = 0

end

end LocalUniformity.InvMinimalShiftIsotropySpec
