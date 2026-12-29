import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.MovingFixedPoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Exp

open Set Real
noncomputable section
universe v w

namespace FourVolumes.EQ02.Volterra
variable {d e : ℝ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weight (l : ℝ) (s : Icc d e) (x : C(Icc d e, E)) : C(Icc d e, E) :=
  ⟨fun t => exp (-(l * |t.val - s.val|)) • x t, by fun_prop⟩

-- Clipping extends the integrand continuously and is the identity throughout integration.
def kernel {P : Type v} (h : d ≤ e) (H : Icc d e → Icc d e → E → P → E)
    (p : P) (x : C(Icc d e, E)) (t : Icc d e) (r : ℝ) : E :=
  H t (projIcc d e h r) (x (projIcc d e h r)) p

end FourVolumes.EQ02.Volterra

open FourVolumes.EQ02.Volterra

def Specs.FourVolumes.EQ02.commonRate : Prop :=
  Specs.FourVolumes.EQ02.movingFixedPoint.{v,w}

def Specs.FourVolumes.EQ02.movingLowerLimit : Prop :=
  ∀ {P : Type v} [TopologicalSpace P] {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d e : ℝ} (h : d ≤ e)
    (a : P → Icc d e) (b : Icc d e → P → E) (H : Icc d e → Icc d e → E → P → E)
    (L l : ℝ), 0 ≤ L → L < l → Continuous a →
    Continuous (fun z : Icc d e × P => b z.1 z.2) →
    Continuous (fun z : Icc d e × Icc d e × E × P => H z.1 z.2.1 z.2.2.1 z.2.2.2) →
    (∀ t r x y p, ‖H t r x p - H t r y p‖ ≤ L * ‖x - y‖) →
    ∃ K : P → C(Icc d e, E) → C(Icc d e, E),
      (∀ p x t, K p x t = b t p + ∫ r in (a p).val..t.val, kernel h H p x t r) ∧
      (∀ x, Continuous fun p => K p x) ∧
      (∀ p (x : C(Icc d e, E)), exp (-(l * (e - d))) * ‖x‖ ≤ ‖weight l (a p) x‖ ∧
        ‖weight l (a p) x‖ ≤ ‖x‖) ∧
      (∀ p x y, ‖weight l (a p) (K p x - K p y)‖ ≤
        L / l * ‖weight l (a p) (x - y)‖) ∧
      ∃ u : P → C(Icc d e, E), Continuous u ∧
        (∀ p, K p (u p) = u p) ∧ (∀ p x, K p x = x → x = u p) ∧
        ∀ p r, ‖weight l (a p) (u p - u r)‖ ≤
          ‖weight l (a p) (K p (u r) - K r (u r))‖ / (1 - L / l)
