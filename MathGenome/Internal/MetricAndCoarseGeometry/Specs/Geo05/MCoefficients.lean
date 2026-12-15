import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.Geo05.MCoefficients

open Specs.Geo05.MDistortion

def s_normalizedType : Prop :=
  ∀ k : ℝ, sValue k 0 = 0 ∧ deriv (sValue k) 0 = 1 ∧
    ∀ r : ℝ, HasDerivAt (deriv (sValue k)) (-k * sValue k r) r ∧
      deriv (deriv (sValue k)) r + k * sValue k r = 0

def S_continuousType : Prop :=
  ∀ K N : ℝ, Continuous (SValue K N)

def S_posType : Prop :=
  ∀ K N r : ℝ, 0 < r → ENNReal.ofReal r < DValue K N → 0 < SValue K N r

def w_continuousType : Prop :=
  ∀ K N : ℝ, 1 < N → Continuous (wValue K N)

def w_posType : Prop :=
  ∀ K N r : ℝ, 0 < r → ENNReal.ofReal r < DValue K N → 0 < wValue K N r

def V_posType : Prop :=
  ∀ K N r : ℝ, 1 < N → 0 < r → ENNReal.ofReal r < DValue K N →
    IntervalIntegrable (wValue K N) volume 0 r ∧ 0 < VValue K N r

def tau_continuousOnType : Prop :=
  ∀ K N t : ℝ, 1 < N → 0 < t → t < 1 →
    ContinuousOn (tauValue K N t) {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < DValue K N}

def tau_pos_finiteType : Prop :=
  ∀ K N t r : ℝ, 1 < N → 0 < t → t < 1 →
    0 ≤ r → ENNReal.ofReal r < DValue K N → 0 < tauValue K N t r ∧ tauValue K N t r < ⊤

def tau_rpowType : Prop :=
  ∀ K N t r : ℝ, 1 < N → 0 < t → t < 1 →
    0 < r → ENNReal.ofReal r < DValue K N →
    (tauValue K N t r).toReal ^ N = t * wValue K N (t * r) / wValue K N r

def tau_measurableType : Prop :=
  ∀ K N t : ℝ, Measurable (tauValue K N t)

def D_monoType : Prop :=
  ∀ K N N' : ℝ, 1 < N → N ≤ N' → DValue K N ≤ DValue K N'

/-- The real representative on the closed interval extends continuously by clamping the radius. -/
def tau_clampedType : Prop :=
  ∀ K N t L : ℝ, 1 < N → 0 < t → t < 1 →
    0 ≤ L → ENNReal.ofReal L < DValue K N →
    let f : ℝ → ℝ := fun r => (tauValue K N t (min (max 0 r) L)).toReal
    Continuous f ∧ (∃ M : ℝ, ∀ r : ℝ, |f r| ≤ M) ∧
      ∀ r ∈ Icc 0 L, ENNReal.ofReal (f r) = tauValue K N t r

end Specs.Geo05.MCoefficients
