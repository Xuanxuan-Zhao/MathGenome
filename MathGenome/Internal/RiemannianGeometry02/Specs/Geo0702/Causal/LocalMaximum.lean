import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.EndpointCriterion
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimelikeMaximum

set_option autoImplicit false

namespace Specs.Geo0702.Causal.LocalMaximum

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set

universe u

/-- Local causal reachability, exact radial length and rigidity of all maximizers.
The equality criterion is within the locally Lipschitz future causal class.
A null logarithm gives equality for every connector, so each is radial up to
the stated reparametrization. -/
def LocalMaximumType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C →
    ∀ h : RiemannianMetric S, IsInTimeChart o h U → ∀ p q : U,
    let v := N.log p q
    let γ : ℝ → M := fun t => (F.curve ⟨p.val, v⟩ t).1
    let D := Real.sqrt (-N.logEnergy g.toPseudoMetric p q)
    let Connector := fun (c : ℝ → M) (a b : ℝ) =>
      IsFutureCausalOn o c a b ∧ MapsTo c (Icc a b) U ∧ c a = p.val ∧ c b = q.val
    ((∃ (c : ℝ → M) (a b : ℝ), Connector c a b) ↔ v ∈ o.closedFuture p) ∧
    (v ∈ o.closedFuture p → Connector γ 0 1 ∧ lorentzianLength g.toPseudoMetric γ 0 1 = D) ∧
    ∀ (c : ℝ → M) (a b : ℝ), Connector c a b →
      (p.val = q.val → ∀ t ∈ Icc a b, c t = p.val) ∧
      (p.val ≠ q.val →
        let L := lorentzianLength g.toPseudoMetric c a b
        L ≤ D ∧
        (L = D ↔ ∃ ρ : ℝ → ℝ, AbsolutelyContinuousOnInterval ρ a b ∧
          MonotoneOn ρ (Icc a b) ∧ ρ a = 0 ∧ ρ b = 1 ∧
          EqOn c (γ ∘ ρ) (Icc a b)) ∧
        (IsNull g.toPseudoMetric v → L = D))

end Specs.Geo0702.Causal.LocalMaximum
