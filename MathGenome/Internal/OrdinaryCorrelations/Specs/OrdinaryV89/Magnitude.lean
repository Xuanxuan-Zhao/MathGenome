import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRadialLoss
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators Topology
open Filter

namespace OrdinaryV89.MagnitudeSpec

noncomputable section

def smallPrimes (P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter Nat.Prime

/-- The truncated valuation at zero is the cutoff, as in the residue class of zero. -/
def cappedExponent (p K n : ℕ) : ℕ :=
  if n = 0 then K else min (n.factorization p) K

def truncatedMagnitude (b : ArithmeticSequence) (P K n : ℕ) : ℝ :=
  ∏ p ∈ smallPrimes P, ‖b (p ^ cappedExponent p K n)‖

def truncationBound (b : ArithmeticSequence) (P K : ℕ) : ℝ :=
  (∑' p : ℕ, if P < p then radialPrimeLoss b p else 0) +
  (∑' p : ℕ, if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) +
  ∑ p ∈ smallPrimes P, 1 / (p : ℝ) ^ K

/-- An upper limit bound expressed by eventual bounds with arbitrary positive slack. -/
def UpperMeanLE (f : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, radialPrefixAverage f N < B + δ

def RealPeriodicUnitInterval (r : ℕ → ℝ) : Prop :=
  (∀ n, r n ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ q : ℕ, 0 < q ∧ Function.Periodic r q

def affineError (b : ArithmeticSequence) (r : ℕ → ℝ) (L : AffineForm) (n : ℕ) : ℝ :=
  if 0 < L.eval n then |‖zeroExtend b (L.eval n)‖ - r (L.eval n).toNat| else 0

def divergentStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    ¬ Summable (radialPrimeLoss b) →
    Tendsto (radialPrefixAverage (fun n => ‖b n‖)) atTop (𝓝 0)

def truncationStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    Summable (radialPrimeLoss b) → ∀ P K : ℕ,
    RealPeriodicUnitInterval (truncatedMagnitude b P K) ∧
    UpperMeanLE (fun n => |‖b n‖ - truncatedMagnitude b P K n|) (truncationBound b P K)

def affineBoundStatement : Prop :=
  ∀ (b : ArithmeticSequence) (r : ℕ → ℝ) (B : ℝ) (L : AffineForm),
    UpperMeanLE (fun n => |‖b n‖ - r n|) B →
      UpperMeanLE (affineError b r L) ((L.a : ℝ) * B)

def approximationStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℕ → ℝ, RealPeriodicUnitInterval r ∧
      ∀ᶠ N : ℕ in atTop, radialPrefixAverage (fun n => |‖b n‖ - r n|) N < ε

def affineApproximationStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    ∀ (L : AffineForm) (ε : ℝ), 0 < ε → ∃ r : ℕ → ℝ, RealPeriodicUnitInterval r ∧
      ∀ᶠ N : ℕ in atTop,
        radialPrefixAverage (fun n => |‖zeroExtend b (L.eval n)‖ - r n|) N < ε

end
end OrdinaryV89.MagnitudeSpec
