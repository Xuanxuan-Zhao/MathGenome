import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactProduct

noncomputable section
open scoped Manifold
namespace IndexGeometry.GEO12.ProductCorners
open CompactProduct LiftBundleGeometry Psi MeasureTheory

variable {M : Manifold} {K : CompactGroup} {r : BaseAction K M}
  {D T : SmoothBundle M ℂ}

def MetricInvariant (L : LinearAction r D) (h : D.Metric) : Prop :=
  ∀ g x v w, h.h (r.act g x) (L.map g x v) (L.map g x w) = h.h x v w

def DensityInvariant (r : BaseAction K M) {δ : PositiveDensity M}
    (μ : Sobolev.DensityMeasure δ) : Prop :=
  letI := borel M
  (∀ g x (b : Frame M x) (c : Frame M (r.act g x)),
    (∀ i, mfderiv M.model M.model (r.act g) x (b i) = c i) →
      δ.value (r.act g x) c = δ.value x b) ∧
  ∀ g, MeasurePreserving (r.act g) μ.μ μ.μ

def Compatible {d : BundleData} (c : Corners d) : Prop :=
  DensityInvariant d.r c.b.μ ∧ MetricInvariant d.L c.b.h ∧ MetricInvariant d.R c.b.k

def Adjoints : Prop :=
  ∀ {M : Manifold} {D T : SmoothBundle M ℂ} {P : Action D T} {σ : Symbol D T}
    {δ : PositiveDensity M}, Closed M → ∀ (μ : Sobolev.DensityMeasure δ)
    (h : D.Metric) (k : T.Metric), PrincipalSymbol 1 P σ →
    (∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)) →
    ∃ a : AdjointData P σ, a.δ = δ ∧ HEq a.μ μ ∧ a.h = h ∧ a.k = k

namespace Spec
def CompatibleType := {d : BundleData} → Corners d → Prop
def compatibleValue : CompatibleType := @Compatible

def compact : Prop := Adjoints → ∀ d : BundleData, ∃ c : Corners d, Compatible c

def external : Prop := Adjoints → ∀ (d : BundleData) [Subsingleton d.K.G]
    (J : ProductAction d), ∃ (c : Corners d) (Z : LinearAction J.z c.fourth.total),
    Compatible c ∧ TensorAction c.fourth J.i J.globalChart J.e' J.f' Z J.product ∧
    Intertwines J.e' J.e c.a.op ∧ Intertwines J.f' J.f c.b.op
end Spec
end IndexGeometry.GEO12.ProductCorners
