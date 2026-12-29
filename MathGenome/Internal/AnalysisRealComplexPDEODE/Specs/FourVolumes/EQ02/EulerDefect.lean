import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Polygons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Filter Topology
namespace FourVolumes.EQ02.Specs
universe u

def deltaLimit : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] {B : Set (ℝ × E)} {f : ℝ → E → E} {M : ℝ},
    fieldValue B f M → Tendsto (deltaValue B f M) (𝓝 0) (𝓝 0)

def deltaLinear : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] {I : Set ℝ} {K : Set E}
    {f : ℝ → E → E} {M H L h : ℝ},
    fieldValue (I ×ˢ K) f M → 0 ≤ H → 0 ≤ L → 0 ≤ h →
    (∀ x ∈ K, ∀ t ∈ I, ∀ r ∈ I, ‖f t x - f r x‖ ≤ H * |t - r|) →
    (∀ t ∈ I, ∀ x ∈ K, ∀ y ∈ K, ‖f t x - f t y‖ ≤ L * ‖x - y‖) →
    deltaValue (I ×ˢ K) f M h ≤ (H + L * M) * h

def polygonLip : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set (ℝ × E)} {f : ℝ → E → E} {M s b : ℝ} (p : PolygonData E s b),
    fieldValue B f M → eulerValue p f → (∀ t ∈ Icc s b, (t, p.path t) ∈ B) →
    ∀ t ∈ Icc s b, ∀ r ∈ Icc s b, ‖p.path t - p.path r‖ ≤ M * |t - r|

def polygonResidual : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : Set (ℝ × E)} {f : ℝ → E → E} {M s b : ℝ} (p : PolygonData E s b),
    fieldValue B f M → eulerValue p f → (∀ t ∈ Icc s b, (t, p.path t) ∈ B) →
    ∀ t ∈ Icc s b, ‖p.path t - p.path s - ∫ r in s..t, f r (p.path r)‖ ≤
      (t - s) * deltaValue B f M (meshValue p)

end FourVolumes.EQ02.Specs
