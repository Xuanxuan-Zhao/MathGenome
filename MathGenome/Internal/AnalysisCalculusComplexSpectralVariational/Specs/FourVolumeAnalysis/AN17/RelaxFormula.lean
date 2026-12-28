import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_RELAX_DEF
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN17

universe u

def ballRelaxationType : Type (u + 1) :=
  ∀ {X : Type u} [MetricSpace X], (X → ENNReal) → X → ENNReal

noncomputable def ballRelaxation {X : Type u} [MetricSpace X] (F : X → ENNReal) (x : X) :
    ENNReal :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ⨅ y ∈ Metric.ball x r, F y

def ballRelaxation_isRelaxationType : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : X → ENNReal), IsRelaxation F (ballRelaxation F)

def ballRelaxation_le_liminfType : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : X → ENNReal) (x : X) (s : ℕ → X),
    Tendsto s atTop (𝓝 x) → ballRelaxation F x ≤ liminf (fun j => F (s j)) atTop

def ballRelaxation_recoveryType : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : X → ENNReal) (x : X),
    ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧ Tendsto (fun j => F (s j)) atTop (𝓝 (ballRelaxation F x))

def ballRelaxation_eq_iInfType : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : X → ENNReal) (x : X),
    ballRelaxation F x =
      ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x), liminf (fun j => F (s j)) atTop

end Specs.FourVolumeAnalysis.AN17
