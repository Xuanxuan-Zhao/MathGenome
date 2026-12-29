import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatEdgeExample

noncomputable section
namespace FourVolumes.EQ01.D03_01.Spec
open Set P201Specs P201Specs.Heat.WeakDirichlet
open ExpandedFA.Evolution.HilbertTripleSpec
open MeasureTheory hiding Lp
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

def realHeat : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)), IsBoundedLipschitzOpen Ω →
    ∀ (T : ℝ) (hT : 0 < T) (g : Lp ℝ Ω 2),
      ∃ z : Solution Ω T hT.le 0 g, ∀ w : Solution Ω T hT.le 0 g, w = z

def combine {n : ℕ} {Ω : Domain n} (a b : Lp ℝ Ω 2) : Lp ℂ Ω 2 :=
  Complex.ofRealCLM.compLp a + Complex.I • Complex.ofRealCLM.compLp b

/-- Pair coordinates for the complex energy space and its antidual.
Testing against v + i w gives the two displayed complex terms. -/
def complexHeat : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)), IsBoundedLipschitzOpen Ω →
    ∀ (T : ℝ) (hT : 0 < T) (g : Lp ℂ Ω 2),
    ∃ (a : Solution Ω T hT.le 0 (Complex.reCLM.compLp g))
      (b : Solution Ω T hT.le 0 (Complex.imCLM.compLp g))
      (u : timeLpValue (H10 ℂ Ω) 2 T)
      (r : C(Icc 0 T, Lp ℂ Ω 2)),
      (∀ t, r t = combine (Ω := Ω) (a.curve t) (b.curve t)) ∧
      r ⟨0, le_rfl, hT.le⟩ = g ∧
      (ExpandedFA.Evolution.HilbertTripleTraceSpec.extendCurve r =ᵐ[timeMeasureValue T]
        fun t => hZeroUnderlying Ω (u t)) ∧
      ∀ᵐ t ∂timeMeasureValue T, ∀ v w : H10 ℝ Ω,
        ((a.derivative t v + b.derivative t w : ℝ) : ℂ) +
          Complex.I * ↑(b.derivative t v - a.derivative t w) +
        (↑(heatEnergy Ω (a.value t) v + heatEnergy Ω (b.value t) w) +
          Complex.I * ↑(heatEnergy Ω (b.value t) v - heatEnergy Ω (a.value t) w)) = 0

def edge : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (Ω : Set X) (T : ℝ), 0 < T →
    ∀ (u : X × ℝ → Y) (g : X → Y) (h : X × ℝ → Y),
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) → ContinuousOn g (closure Ω) →
      ContinuousOn h (frontier Ω ×ˢ Icc 0 T) →
      (∀ x ∈ Ω, u (x,0) = g x) →
      (∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, u (x,t) = h (x,t)) →
      ∀ x ∈ frontier Ω, g x = h (x,0)

def Compatible {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (tr : V →L[ℝ] B) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (u : ℝ → V) (g : V) (h : ℝ → B),
    ContinuousOn u (Icc 0 T) → u 0 = g → ContinuousOn h (Icc 0 T) →
    (fun t => tr (u t)) =ᵐ[volume.restrict (Ioo 0 T)] h → tr g = h 0

def sobolevEdge : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    (∃ tr : H ℝ Ω 1 →L[ℝ] Hhalf Ω h, Trace.AgreesWithSmooth tr ∧
      tr.ker = hZeroSubmodule ℝ Ω ∧ Compatible tr) ∧
    ∃ (tr : H ℂ Ω 1 →L[ℝ] SpatialTrace.Spec.Data Ω h)
      (L : SpatialTrace.Spec.Data Ω h →L[ℝ] H ℂ Ω 1),
      SpatialTrace.Spec.Exact tr L ∧ Compatible tr

def intervalExample : Prop :=
  HeatEdgeExample.Spec.basis ∧ HeatEdgeExample.Spec.uniform ∧
  HeatEdgeExample.Spec.solution ∧ HeatEdgeExample.Spec.corners
end FourVolumes.EQ01.D03_01.Spec
