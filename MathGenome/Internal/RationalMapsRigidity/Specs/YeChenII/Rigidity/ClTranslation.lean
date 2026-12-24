import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClCover

open Set Function Filter Topology
open scoped Topology

noncomputable section

namespace YeChenII.ClTranslationSpec

open ClCurveSpec

/-- A restriction of an original curve chart followed by a locally invertible
primitive of the given form. -/
structure PrimitiveChart (s : Roots) where
  base : Chart s
  coord : OpenPartialHomeomorph ℂ ℂ
  source_subset : coord.source ⊆ base.chart.target
  primitive : ∀ u ∈ coord.source, HasDerivAt coord (omega base u) u
  inverse_analytic : AnalyticOnNhd ℂ coord.symm coord.target

def PrimitiveChart.chart {s : Roots} (c : PrimitiveChart s) :
    OpenPartialHomeomorph (Curve s) ℂ := c.base.chart.trans c.coord

def primitive_chart_covers_type : Prop :=
  ∀ (s : Roots) (x : Curve s), ∃ c : PrimitiveChart s, x ∈ c.chart.source

def primitive_transition_type : Prop :=
  ∀ (s : Roots) (c d : PrimitiveChart s) (x : Curve s),
    x ∈ c.chart.source → x ∈ d.chart.source →
      ∀ᶠ y in 𝓝 x, d.chart y - d.chart x = c.chart y - c.chart x

/-- Admissibility uses the whole straight segment in the primitive coordinate. -/
def Admissible {s : Roots} (c : PrimitiveChart s) (x : Curve s) (a : ℂ) : Prop :=
  x ∈ c.chart.source ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    c.chart x + (t : ℂ) * a ∈ c.chart.target

def JointlyHolomorphic {s : Roots} (U : Set ℂ) (F : ℂ → Curve s → Curve s) : Prop :=
  ContinuousOn (fun p : ℂ × Curve s => F p.1 p.2) (U ×ˢ univ) ∧
    ∀ (c d : Chart s) (a : ℂ) (u : ℂ), a ∈ U → u ∈ c.chart.target →
      F a (c.chart.symm u) ∈ d.chart.source →
      AnalyticAt ℂ (fun p : ℂ × ℂ => d.chart (F p.1 (c.chart.symm p.2))) (a, u)

def local_translations_type : Prop :=
  ∀ s : Roots, ∃ (r : ℝ) (τ : ℂ → Curve s → Curve s), 0 < r ∧
    JointlyHolomorphic (Metric.ball 0 r) τ ∧
    (∀ (a : ℂ) (x : Curve s), ‖a‖ < r → ∃ c : PrimitiveChart s, Admissible c x a) ∧
    (∀ (a : ℂ) (x : Curve s) (c : PrimitiveChart s), ‖a‖ < r → Admissible c x a →
      τ a x = c.chart.symm (c.chart x + a)) ∧
    (∀ x, τ 0 x = x) ∧
    (∀ (a b : ℂ) (x : Curve s), ‖a‖ + ‖b‖ < r → τ (a + b) x = τ b (τ a x))

/-- The orbit pullback is the unit coefficient in the plane coordinate. -/
def OrbitPullback {s : Roots} (F : ℂ → Curve s → Curve s) : Prop :=
  ∀ (x : Curve s) (d : Chart s) (a : ℂ), F a x ∈ d.chart.source →
    pullCoefficient (fun b => d.chart (F b x)) (omega d) a = 1

/-- These are the complete real flows of the constant vectors 1 and i in
primitive coordinates. Their velocities in the original charts are included. -/
def RealTranslationFlows {s : Roots} (F : ℂ → Curve s → Curve s) : Prop :=
  (∀ (v : ℂ), v = 1 ∨ v = Complex.I →
    (∀ x, F ((0 : ℝ) * v) x = x) ∧
    (∀ (t u : ℝ) x, F (((t + u : ℝ) : ℂ) * v) x = F ((t : ℂ) * v) (F ((u : ℂ) * v) x)) ∧
    (∀ (x : Curve s) (d : Chart s) (t : ℝ), F ((t : ℂ) * v) x ∈ d.chart.source →
      HasDerivAt (fun u : ℝ => d.chart (F ((u : ℂ) * v) x))
        (v / omega d (d.chart (F ((t : ℂ) * v) x))) t)) ∧
  (∀ (t u : ℝ) x, F (t : ℂ) (F ((u : ℂ) * Complex.I) x) =
    F ((u : ℂ) * Complex.I) (F (t : ℂ) x))

def translation_action_type : Prop :=
  ∀ s : Roots, ∃ (r : ℝ) (τ F : ℂ → Curve s → Curve s), 0 < r ∧
    (∀ (a : ℂ) (x : Curve s), ‖a‖ < r → ∃ c : PrimitiveChart s, Admissible c x a) ∧
    (∀ (a : ℂ) (x : Curve s) (c : PrimitiveChart s), ‖a‖ < r → Admissible c x a →
      τ a x = c.chart.symm (c.chart x + a)) ∧
    (∀ (a : ℂ) (n : ℕ), 0 < n → ‖a‖ < (n : ℝ) * r →
      F a = (τ (a / (n : ℂ)))^[n]) ∧
    (∀ x, F 0 x = x) ∧
    (∀ a b x, F (a + b) x = F a (F b x)) ∧
    JointlyHolomorphic univ F ∧
    (∀ x y, ∃ a, F a x = y) ∧ OrbitPullback F ∧ RealTranslationFlows F

end YeChenII.ClTranslationSpec
