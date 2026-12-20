import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LocalReach

set_option autoImplicit false

namespace Specs.Geo0702.Causal.RayRigidity

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set MeasureTheory

universe u

/-- On each compact subinterval away from the center, the log is a positive,
nondecreasing scalar times its value at the right endpoint. The scalar is
obtained by applying any linear functional normalized on that endpoint. -/
def RayRigidityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C → ∀ (c : ℝ → M) (a b l r : ℝ),
    IsFutureCausalOn o c a b → MapsTo c (Icc a b) U →
    a ≤ l → l ≤ r → r ≤ b →
    (∀ s ∈ Icc l r, N.log (c a) (c s) ≠ 0) →
    (∀ᵐ s ∂volume.restrict (Ioo l r),
      ∃ (hp : c a ∈ U) (hs : c s ∈ U) (k : ℝ), 0 ≤ k ∧
        velocity S c s = k • N.radialVector ⟨c a, hp⟩ ⟨c s, hs⟩) →
    (∃ L : TangentSpace S (c a) →ₗ[ℝ] ℝ, L (N.log (c a) (c r)) = 1) ∧
    (∀ L : TangentSpace S (c a) →ₗ[ℝ] ℝ, L (N.log (c a) (c r)) = 1 →
      let ρ := fun s => L (N.log (c a) (c s))
      AbsolutelyContinuousOnInterval ρ l r ∧ MonotoneOn ρ (Icc l r) ∧
        ∀ s ∈ Icc l r, 0 < ρ s ∧ N.log (c a) (c s) = ρ s • N.log (c a) (c r))

/-- A causal arc inside a time chart stays constant between equal endpoints. -/
def NoReturnType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} (o : TimeOrientation g)
    (h : RiemannianMetric S) {U : Set M},
    IsInTimeChart o h U →
    ∀ {c : ℝ → M} {a b : ℝ}, IsFutureCausalOn o c a b → MapsTo c (Icc a b) U →
      c b = c a → ∀ s ∈ Icc a b, c s = c a

/-- A zero-energy prefix has zero length. If its endpoints differ, the arc
follows the affine null radial segment with an absolutely continuous,
nondecreasing parameter, which is allowed to have pauses. -/
def NullPrefixType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C →
    ∀ h : RiemannianMetric S, IsInTimeChart o h U →
    ∀ (c : ℝ → M) (a b t : ℝ), IsFutureCausalOn o c a b → MapsTo c (Icc a b) U →
    t ∈ Icc a b → N.logEnergy g.toPseudoMetric (c a) (c t) = 0 →
    let v := N.log (c a) (c t)
    lorentzianLength g.toPseudoMetric c a t = 0 ∧
      ((∀ s ∈ Icc a t, c s = c a) ∨
        (IsNull g.toPseudoMetric v ∧ v ∈ o.closedFuture (c a) ∧
          ∃ ρ : ℝ → ℝ, AbsolutelyContinuousOnInterval ρ a t ∧
            MonotoneOn ρ (Icc a t) ∧ MapsTo ρ (Icc a t) (Icc 0 1) ∧
            SurjOn ρ (Icc a t) (Icc 0 1) ∧
            ρ a = 0 ∧ ρ t = 1 ∧
            (∀ s ∈ Icc a t, N.log (c a) (c s) = ρ s • v ∧
              c s = (F.curve ⟨c a, v⟩ (ρ s)).1) ∧
            (∀ L : TangentSpace S (c a) →ₗ[ℝ] ℝ, L v = 1 →
              EqOn ρ (fun s => L (N.log (c a) (c s))) (Icc a t))))

end Specs.Geo0702.Causal.RayRigidity
