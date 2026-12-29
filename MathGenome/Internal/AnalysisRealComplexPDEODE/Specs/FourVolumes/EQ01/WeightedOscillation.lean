import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WeightedNorm
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace FourVolumes.EQ01.Weighted
universe u

/-- Intervals may contain the point at either endpoint. Endpoints are null in averages. -/
def LebesgueValue {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E) (x : ℝ) : Prop :=
  ∀ L U : ℕ → ℝ, (∀ n, L n < U n) → (∀ n, x ∈ Icc (L n) (U n)) →
    Tendsto (fun n => U n - L n) atTop (𝓝 0) →
    Tendsto (fun n => ⨍ y in Ioo (L n) (U n), ‖v y - v x‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ⨍ y in Ioo (L n) (U n), v y) atTop (𝓝 (v x))

namespace Spec

def meanOscillation : Prop :=
  ∀ (q : Params) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : ℝ → E), Mem q v → theta q < q.k →
    ∀ r L U : ℝ, 0 < r → r ≤ L → L < U → U ≤ 4*r → U ≤ q.b →
    (⨍⁻ t in Ioo L U, ‖v t - (⨍ s in Ioo L U, v s)‖ₑ ^ q.p ∂volume) ≤
      2 * ENNReal.ofReal (U-L) ^ (q.k*q.p-1) * ENNReal.ofReal r ^ (-a q) * semiPower q v

def aeLebesgueValue : Prop :=
  ∀ (q : Params) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : ℝ → E), Mem q v → theta q < q.k →
    ∀ᵐ x ∂volume.restrict (Ioo 0 q.b), LebesgueValue v x

def deviation : Prop :=
  ∀ (q : Params) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : ℝ → E), Mem q v → theta q < q.k →
    ∀ r L U x : ℝ, 0 < r → r ≤ L → L < U → U ≤ 4*r → U ≤ q.b →
    x ∈ Icc L U → LebesgueValue v x →
    ‖v x - (⨍ s in Ioo L U, v s)‖ ≤
      (4 : ℝ) ^ (1/q.p) / (1 - (1/2 : ℝ) ^ (q.k - 1/q.p)) *
        (U-L) ^ (q.k - 1/q.p) * r ^ (-a q/q.p) * seminorm q v

end Spec
end FourVolumes.EQ01.Weighted
