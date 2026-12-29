import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BoundarySeries

noncomputable section
namespace JointExpansions.AN14
open Filter Topology FormalMultilinearSeries
open scoped ENNReal

def thetaShift (c : ℂ) (f : ℂ → ℂ) (z : ℂ) := z * deriv f z + c * f z

def thetaProduct : {p : ℕ} → (Fin p → ℂ) → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, f => f
  | _+1, a, f => thetaShift (a 0) (thetaProduct (fun i => a i.succ) f)

variable {p q : ℕ}

def generalEquation (a : Fin p → ℂ) (b : Fin q → ℂ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  thetaShift 0 (thetaProduct (fun j => b j - 1) f) z = z * thetaProduct a f z

/-- Coefficient of degree n+1. The degree zero equation is identically zero. -/
def generalRecurrence (a : Fin p → ℂ) (b : Fin q → ℂ) (u : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, ((n : ℂ)+1) * (∏ j, (b j + n)) * u (n+1) = (∏ i, (a i + n)) * u n

namespace Expected

def convergenceAtOne : Prop :=
  ∀ {q : ℕ} (a : Fin (q+1) → ℂ) (b : Fin q → ℂ),
    (∀ i, allowed (a i)) → (∀ j, allowed (b j)) →
    ((∃ L : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, generalCoeff a b n)
      atTop (𝓝 L)) ↔ 0 < ((∑ j, b j) - ∑ i, a i).re)

def generalODE : Prop :=
  ∀ {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ), (∀ j, allowed (b j)) →
    generalCoeff a b 0 = 1 ∧ generalRecurrence a b (generalCoeff a b) ∧
    (∀ u, u 0 = 1 → generalRecurrence a b u → u = generalCoeff a b) ∧
    (∀ z ∈ Metric.eball (0 : ℂ) (ofScalars ℂ (generalCoeff a b)).radius,
      generalEquation a b (generalSeries a b) z) ∧
    (∀ (r : ℝ≥0∞), 0 < r → ∀ (f : ℂ → ℂ) (u : ℕ → ℂ),
      HasFPowerSeriesOnBall f (ofScalars ℂ u) 0 r → u 0 = 1 →
      (∀ z ∈ Metric.eball (0 : ℂ) r, generalEquation a b f z) → u = generalCoeff a b)

def generalized : Prop :=
  termination ∧ entire ∧ radiusOne ∧ radiusZero ∧ boundaryAbsolute ∧
  convergenceAtOne ∧ boundaryOrdinary ∧ generalODE
end Expected
end JointExpansions.AN14
