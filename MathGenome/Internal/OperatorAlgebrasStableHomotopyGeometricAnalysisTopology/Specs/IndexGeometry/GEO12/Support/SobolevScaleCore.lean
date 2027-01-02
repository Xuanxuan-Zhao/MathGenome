import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SobolevScale

namespace Specs.IndexGeometry.GEO12.SobolevScaleCore
open Set _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Sobolev
open _root_.IndexGeometry.GEO12.Sobolev.Scale

def comparison : Prop := SobolevScale.comparison
def norms : Prop := SobolevScale.norms
def inclusion : Prop := SobolevScale.inclusion
def transport : Prop := SobolevScale.transport

def compact_scale : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K},
    Closed M → ∀ (P : Partition E univ) (d : PositiveDensity M),
    ∃ R : ∀ s, Model d P s,
      ∀ s t : ℝ, s < t → ∃ T : (R t).V →L[K] (R s).V, IsCompactOperator T ∧
        ∀ x, ((R s).e.symm (T x)).val = ((R t).e.symm x).val

def smooth_regular : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K} {d : PositiveDensity M},
    Closed M → ∀ (P : Partition E univ) (ν : DensityMeasure d) (v : E.Section),
    ∃ u : Distn E d, Regular ν v.val u ∧ ∀ s, u ∈ H P s

end Specs.IndexGeometry.GEO12.SobolevScaleCore
