import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZLp

/-! The classical Mihlin multiplier theorem (AN06-D03-08). -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.Multipliers.Mihlin

open Specs.AN06.Fourier (Euclidean L2)

noncomputable section

def exponentType : Type 1 := Type

/-- The finite exponents strictly greater than one. -/
abbrev Exponent : exponentType := P102.U2.CZLpData.Exponent

def strongOperatorType : Type 1 := ℕ → Exponent → Type

abbrev StrongOperator : strongOperatorType := fun d p =>
  Lp ℂ p.val (volume : Measure (Euclidean d)) →L[ℂ]
    Lp ℂ p.val (volume : Measure (Euclidean d))

def agreesType : Type :=
  ∀ {d : ℕ}, (L2 d →L[ℂ] L2 d) → (p : Exponent) → StrongOperator d p → Prop

/-- Agreement for every function in the intersection of L² and Lᵖ. -/
def Agrees : agreesType := fun {d} T p R =>
  ∀ (f : Euclidean d → ℂ) (hp : MemLp f p.val volume) (h2 : MemLp f 2 volume),
    (R (hp.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (T (h2.toLp f) : Euclidean d → ℂ)

def pairwiseCompatibleType : Type :=
  ∀ {d : ℕ}, (∀ p : Exponent, StrongOperator d p) → Prop

/-- Agreement on each full intersection of two Lᵖ spaces. -/
def PairwiseCompatible : pairwiseCompatibleType := fun {d} R =>
  ∀ (p q : Exponent) (f : Euclidean d → ℂ)
      (hp : MemLp f p.val volume) (hq : MemLp f q.val volume),
    (R p (hp.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (R q (hq.toLp f) : Euclidean d → ℂ)

def mihlinType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∃ C : Exponent → ℝ≥0,
    ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A →
      ∃ T : L2 d →L[ℂ] L2 d, HasL2Symbol T m ∧ ‖T‖ ≤ A ∧
        ∃ R : ∀ p : Exponent, StrongOperator d p,
          (∀ p, ‖R p‖ ≤ (C p : ℝ) * A) ∧
          (∀ p, Agrees T p (R p)) ∧ PairwiseCompatible R ∧
          (∀ (p : Exponent) (S : StrongOperator d p), Agrees T p S → S = R p)

def l2UniqueType : Prop :=
  ∀ (d : ℕ) (m : Euclidean d → ℂ) (T U : L2 d →L[ℂ] L2 d),
    HasL2Symbol T m → HasL2Symbol U m → T = U

def originIrrelevantType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (m n : Euclidean d → ℂ),
    (∀ ξ, ξ ≠ 0 → m ξ = n ξ) → ∀ T : L2 d →L[ℂ] L2 d,
      HasL2Symbol T m ↔ HasL2Symbol T n

def extensionsEqOfEqOffOriginType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (m n : Euclidean d → ℂ),
    (∀ ξ, ξ ≠ 0 → m ξ = n ξ) → ∀ (T U : L2 d →L[ℂ] L2 d),
      HasL2Symbol T m → HasL2Symbol U n →
        ∀ (p : Exponent) (R S : StrongOperator d p), Agrees T p R → Agrees U p S → R = S

end

end Specs.AN06.Multipliers.Mihlin
