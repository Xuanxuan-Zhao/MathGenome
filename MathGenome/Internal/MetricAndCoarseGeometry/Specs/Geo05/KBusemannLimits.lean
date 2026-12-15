import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KBusemann

/-! Metric estimates and limits for the Busemann functions in C04.10. -/

open Filter Set
open scoped Topology

namespace Geo05.BusemannLimitsSpec

universe u

def busemann_plus_monotoneOn : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ x : X, MonotoneOn (fun t : ℝ => t - dist x (γ.val t)) (Ici 0)

def busemann_plus_approximant_abs_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ (x : X) (t : ℝ), 0 ≤ t → |t - dist x (γ.val t)| ≤ dist x (γ.val 0)

def tendsto_busemann_plus : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ x : X, Tendsto (fun t : ℝ => t - dist x (γ.val t)) atTop (𝓝 (BusemannSpec.busemannPlus γ x))

def lipschitz_busemann_plus : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    LipschitzWith 1 (BusemannSpec.busemannPlus γ)

def busemann_plus_on_line : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ t : ℝ, BusemannSpec.busemannPlus γ (γ.val t) = t

def tendsto_dist_plus_div : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ x : X, Tendsto (fun t : ℝ => dist x (γ.val t) / t) atTop (𝓝 1)

def busemann_minus_monotoneOn : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ x : X, MonotoneOn (fun t : ℝ => t - dist x (γ.val (-t))) (Ici 0)

def busemann_minus_approximant_abs_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ (x : X) (t : ℝ), 0 ≤ t → |t - dist x (γ.val (-t))| ≤ dist x (γ.val 0)

def tendsto_busemann_minus : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ x : X, Tendsto (fun t : ℝ => t - dist x (γ.val (-t))) atTop (𝓝 (BusemannSpec.busemannMinus γ x))

def lipschitz_busemann_minus : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    LipschitzWith 1 (BusemannSpec.busemannMinus γ)

def busemann_minus_on_line : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ t : ℝ, BusemannSpec.busemannMinus γ (γ.val t) = -t

def tendsto_dist_minus_div : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ x : X, Tendsto (fun t : ℝ => dist x (γ.val (-t)) / t) atTop (𝓝 1)

def busemann_sum_nonpos : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X),
    ∀ x : X, BusemannSpec.busemannPlus γ x + BusemannSpec.busemannMinus γ x ≤ 0

end Geo05.BusemannLimitsSpec
