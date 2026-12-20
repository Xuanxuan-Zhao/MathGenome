import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimelikeOrbits

set_option autoImplicit false

namespace Specs.Geo0702.Causal.GradientFlow

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.MaximalFlowData
open _root_.P202.MetricData _root_.Geo0701.PseudoMetricData.Specs
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.TimeFunctions
open Specs.Geo0702.Causal.GlobalHyperbolicity

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The intrinsic gradient divided by its squared Lorentzian pairing. -/
noncomputable def normalizedGradient (X : Spacetime S) (T : GlobalSmooth S)
    (p : M) : TangentSpace S p :=
  (gradientSquare X.metric.toPseudoMetric T p)⁻¹ • gradient X.metric.toPseudoMetric T p

abbrev NormalizedGradientType := type_of% (@normalizedGradient)

/-- Normalization yields a smooth future timelike field with unit derivative of time. -/
def NormalizedGradientField : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (T : GlobalSmooth S), IsTemporalFunction X T →
    ∃ V : SmoothField (tangentStructure S),
      V.val = normalizedGradient X T ∧
      (∀ p, V.val p ∈ X.timeOrientation.future p) ∧
      ∀ p, differential T p (V.val p) = 1

/-- The maximal orbits of the normalized field are defined for all real times
and give a jointly smooth flow, with explicit time translation and inverse. -/
def NormalizedGradientFlow : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (T : GlobalSmooth S), IsTemporalFunction X T → HasCauchyRange X T.val →
    ∃ (V : SmoothField (tangentStructure S)) (F : CurveFamily M),
      V.val = normalizedGradient X T ∧ IsMaximalFamily V F ∧
      (∀ p, (F.interval p).carrier = Set.univ) ∧
      (∀ z : ℝ × M, FlowSmoothAt S F z) ∧
      (∀ p, F.curve p 0 = p) ∧
      (∀ (p : M) (s t : ℝ), F.curve (F.curve p s) t = F.curve p (s + t)) ∧
      (∀ (p : M) (s : ℝ), F.curve (F.curve p s) (-s) = p) ∧
      ∀ (p : M) (s : ℝ), T.val (F.curve p s) = T.val p + s

end Specs.Geo0702.Causal.GradientFlow
