import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Chapter 6. The Lp family is for finite exponents only.
The Sup family realizes the infinity endpoint in continuous functions.
Difference orders are used at r ≥ 1 and radii at t ≥ 0. -/
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Specs.JointExpansions.AN13.Periodic

abbrev XLp (𝕂 : Type) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] :
    Type :=
  Lp 𝕂 p haar

def XLpType := ∀ (𝕂 : Type) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)], Type

abbrev XSup (𝕂 : Type) [RCLike 𝕂] :
    Type :=
  C(Circle, 𝕂)

def XSupType := ∀ (𝕂 : Type) [RCLike 𝕂], Type

def realTrigDegreeLp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) :
    Submodule ℝ (XLp ℝ p) :=
  (realTrigDegree n).map (ContinuousMap.toLp p haar ℝ).toLinearMap

def realTrigDegreeLpType := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (_n : ℕ), Submodule ℝ (XLp ℝ p)

def realErrorLp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) (f : (XLp ℝ p)) :
    ℝ :=
  Metric.infDist f (realTrigDegreeLp p n : Set (XLp ℝ p))

def realErrorLpType := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (_n : ℕ) (_f : (XLp ℝ p)), ℝ

def complexTrigDegreeLp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) :
    Submodule ℂ (XLp ℂ p) :=
  (complexTrigDegree n).map (ContinuousMap.toLp p haar ℂ).toLinearMap

def complexTrigDegreeLpType := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (_n : ℕ), Submodule ℂ (XLp ℂ p)

def complexErrorLp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) (f : (XLp ℂ p)) :
    ℝ :=
  Metric.infDist f (complexTrigDegreeLp p n : Set (XLp ℂ p))

def complexErrorLpType := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (_n : ℕ) (_f : (XLp ℂ p)), ℝ

def translateLp {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (h : ℝ) :
    Module.End 𝕂 (XLp 𝕂 p) :=
  Lp.compMeasurePreservingₗ 𝕂 _ (measurePreserving_add_right haar (h : Circle))

def translateLpType := ∀ {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (_h : ℝ), Module.End 𝕂 (XLp 𝕂 p)

def differenceLp {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (r : ℕ) (h : ℝ) :
    Module.End 𝕂 (XLp 𝕂 p) :=
  (translateLp p h - 1) ^ r

def differenceLpType := ∀ {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (_r : ℕ) (_h : ℝ), Module.End 𝕂 (XLp 𝕂 p)

def modulusLp {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (r : ℕ) (f : (XLp 𝕂 p)) (t : ℝ) :
    ℝ :=
  ⨆ h : {h : ℝ // |h| ≤ t}, ‖differenceLp p r h.val f‖

def modulusLpType := ∀ {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (_r : ℕ) (_f : (XLp 𝕂 p)) (_t : ℝ), ℝ

def algebraicErrorLp {𝕂 : Type} [RCLike 𝕂] {a b : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (μ : Measure (Set.Icc a b)) [IsFiniteMeasure μ] (n : ℕ) (f : Lp 𝕂 p μ) :
    ℝ :=
  Metric.infDist f
    ((_root_.JointExpansions.AN13.intervalPoly 𝕂 a b n).map (ContinuousMap.toLp p μ 𝕂).toLinearMap : Set (Lp 𝕂 p μ))

def algebraicErrorLpType := ∀ {𝕂 : Type} [RCLike 𝕂] {a b : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (μ : Measure (Set.Icc a b)) [IsFiniteMeasure μ] (_n : ℕ) (_f : Lp 𝕂 p μ), ℝ

def realErrorSup (n : ℕ) (f : (XSup ℝ)) :
    ℝ :=
  Metric.infDist f (realTrigDegree n : Set (XSup ℝ))

def realErrorSupType := ∀ (_n : ℕ) (_f : (XSup ℝ)), ℝ

def complexErrorSup (n : ℕ) (f : (XSup ℂ)) :
    ℝ :=
  Metric.infDist f (complexTrigDegree n : Set (XSup ℂ))

def complexErrorSupType := ∀ (_n : ℕ) (_f : (XSup ℂ)), ℝ

def translateSup {𝕂 : Type} [RCLike 𝕂] (h : ℝ) :
    Module.End 𝕂 (XSup 𝕂) :=
  (ContinuousMap.compCLM 𝕂 𝕂 (⟨fun x : Circle => x + (h : Circle),
    continuous_id.add continuous_const⟩ : C(Circle, Circle))).toLinearMap

def translateSupType := ∀ {𝕂 : Type} [RCLike 𝕂] (_h : ℝ), Module.End 𝕂 (XSup 𝕂)

def differenceSup {𝕂 : Type} [RCLike 𝕂] (r : ℕ) (h : ℝ) :
    Module.End 𝕂 (XSup 𝕂) :=
  (translateSup h - 1) ^ r

def differenceSupType := ∀ {𝕂 : Type} [RCLike 𝕂] (_r : ℕ) (_h : ℝ), Module.End 𝕂 (XSup 𝕂)

def modulusSup {𝕂 : Type} [RCLike 𝕂] (r : ℕ) (f : (XSup 𝕂)) (t : ℝ) :
    ℝ :=
  ⨆ h : {h : ℝ // |h| ≤ t}, ‖differenceSup r h.val f‖

def modulusSupType := ∀ {𝕂 : Type} [RCLike 𝕂] (_r : ℕ) (_f : (XSup 𝕂)) (_t : ℝ), ℝ

def algebraicErrorSup {𝕂 : Type} [RCLike 𝕂] {a b : ℝ} (n : ℕ) (f : C(Set.Icc a b, 𝕂)) :
    ℝ :=
  Metric.infDist f
    ((_root_.JointExpansions.AN13.intervalPoly 𝕂 a b n) : Set (C(Set.Icc a b, 𝕂)))

def algebraicErrorSupType := ∀ {𝕂 : Type} [RCLike 𝕂] {a b : ℝ} (_n : ℕ) (_f : C(Set.Icc a b, 𝕂)), ℝ

end Specs.JointExpansions.AN13.Periodic
