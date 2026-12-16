import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.MarkCovariance
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ValuationCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits.MarkPhaseSpec

noncomputable section

variable {N : ℕ → ℕ+} {r d : ℕ}

def primeValue (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j p : ℕ) : Circle :=
  if p ≤ (N j : ℕ) then
    Circle.exp ((∑ a, if p ∈ C.bins j a then θ a else 0) + ⟪t, M.marks j p⟫)
  else 1

def phase (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j : ℕ) : Phase :=
  Phase.ofPrimeValues (primeValue C M θ t j)

def centering (M : MarksSpec.MarkData N d) (t : MarksSpec.MarkVector d) (j : ℕ) : Circle :=
  Circle.exp (-(∑ p ∈ MarksSpec.primesUpTo (N j), ⟪t, M.marks j p⟫ / (p : ℝ)))

def fourierValue (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d)
    (x : MarksSpec.PrimeCountVector r × MarksSpec.MarkVector d) : Circle :=
  Circle.exp ((∑ a, θ a * (x.1 a : ℝ)) + ⟪t, x.2⟫)

def error (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j : ℕ)
    (outside : ℤ → MarksSpec.PrimeCountVector r × MarksSpec.MarkVector d) (n : ℤ) : ℝ :=
  ‖(centering M t j : ℂ) * (phase C M θ t j).zeroExtend n -
    (fourierValue θ t (MarksSpec.extendObservation (N j)
      (fun m => (MarksSpec.countVector (C.bins j) m,
        MarksSpec.centeredMarkSum (N j) (M.marks j) m)) outside n) : ℂ)‖

def cost (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j : ℕ) : ℝ :=
  ValuationCostSpec.indicatorCost (MarksSpec.primesUpTo (N j)) (phase C M θ t j)

abbrev phaseType := type_of% @phase

def primeStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j p : ℕ), p.Prime →
    phase C M θ t j p = primeValue C M θ t j p

def distanceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j : ℕ),
    Phase.delta (N j) (phase C M θ t j) 1 ≤
      8 * MarksSpec.reciprocalPrimeMass (MarksSpec.countBinsUnion (C.bins j)) +
      2 * ∑ p ∈ MarksSpec.primesUpTo (N j), ⟪t, M.marks j p⟫ ^ 2 / (p : ℝ)

def rowStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d),
    Phase.RowConditions (fun j => (N j : ℕ)) (phase C M θ t)

def meanErrorStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j : ℕ)
    (outside : ℤ → MarksSpec.PrimeCountVector r × MarksSpec.MarkVector d),
    ValuationCostSpec.average (N j) (fun n => error C M θ t j outside n) ≤ cost C M θ t j

def shiftedMeanErrorStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (j : ℕ) (h : ℤ)
    (outside : ℤ → MarksSpec.PrimeCountVector r × MarksSpec.MarkVector d),
    ValuationCostSpec.average (N j) (fun n => error C M θ t j outside ((n : ℤ) + h)) ≤
      cost C M θ t j + 2 * (h.natAbs : ℝ) / (N j : ℕ)

def costTendstoStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d),
    Tendsto (cost C M θ t) atTop (𝓝 0)

def shiftedMeanErrorTendstoStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (θ : Fin r → ℝ) (t : MarksSpec.MarkVector d) (h : ℤ)
    (outside : ℕ → ℤ → MarksSpec.PrimeCountVector r × MarksSpec.MarkVector d),
    Tendsto (fun j => ValuationCostSpec.average (N j)
      (fun n => error C M θ t j (outside j) ((n : ℤ) + h))) atTop (𝓝 0)

end

end ShiftLimits.MarkPhaseSpec
