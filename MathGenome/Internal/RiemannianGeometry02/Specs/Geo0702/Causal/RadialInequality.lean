import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoGauss
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LipschitzCalculus

set_option autoImplicit false

namespace Specs.Geo0702.Causal.RadialInequality

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set MeasureTheory

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {C : Connection (tangentBundle S)}
  {F : CurveFamily (Phase S)} {U : Set M}

/-- The ambient form of the open domain of the radial time. -/
def futureLogRegion (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U) :
    Set M := {q | q ∈ U ∧ N.log p q ∈ o.future p}

/-- An ambient representative of the radial time. Its restriction to the
future-timelike logarithm locus is the radial time in NormalData. -/
noncomputable def radialTimeFun (N : ConvexNormalNeighborhood C F U)
    (g : LorentzMetric S) (p : U) (q : M) : ℝ :=
  Real.sqrt (-N.logEnergy g.toPseudoMetric p q)

/-- The computed derivative, its lower bound, and the equality criterion. -/
def RadialDerivativeAt (N : ConvexNormalNeighborhood C F U)
    (o : TimeOrientation g) (p : U) (c : ℝ → M) (t : ℝ)
    (ht : c t ∈ futureLogRegion N o p) : Prop :=
  let P := N.radialVector p ⟨c t, ht.1⟩
  let T := radialTimeFun N g p (c t)
  let v := velocity S c t
  let speed := lorentzianSpeed g.toPseudoMetric c t
  let d := -g.toPseudoMetric.form (c t) (T⁻¹ • P) v
  HasDerivAt (radialTimeFun N g p ∘ c) d t ∧ speed ≤ d ∧
    (d = speed ↔ ∃ r : ℝ, 0 ≤ r ∧ v = r • P)

variable (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U)

def OpenRegion : Prop := IsOpen (futureLogRegion N o p)

def RadialGeometry : Prop :=
  IsLeviCivita g.toPseudoMetric C →
  ∀ q : M, ∀ hq : q ∈ futureLogRegion N o p,
    0 < radialTimeFun N g p q ∧ N.radialVector p ⟨q, hq.1⟩ ∈ o.future q

def Pointwise : Prop :=
  IsLeviCivita g.toPseudoMetric C →
  ∀ (c : ℝ → M) (t : ℝ) (ht : c t ∈ futureLogRegion N o p),
    HasVelocityAt S c t (velocity S c t) → velocity S c t ∈ o.closedFuture (c t) →
    RadialDerivativeAt N o p c t ht

def AlmostEverywhere : Prop :=
  IsLeviCivita g.toPseudoMetric C →
  ∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn o c a b →
    MapsTo c (Icc a b) (futureLogRegion N o p) →
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ ht : c t ∈ futureLogRegion N o p,
      RadialDerivativeAt N o p c t ht

def Integrated : Prop :=
  IsLeviCivita g.toPseudoMetric C →
  ∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn o c a b →
    MapsTo c (Icc a b) (futureLogRegion N o p) →
    let f := radialTimeFun N g p ∘ c
    AbsolutelyContinuousOnInterval f a b ∧
    (∫ t in a..b, deriv f t) = f b - f a ∧
    lorentzianLength g.toPseudoMetric c a b ≤ f b - f a

def OpenRegionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U),
    OpenRegion N o p

def RadialGeometryType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U),
    RadialGeometry N o p

def PointwiseType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U),
    Pointwise N o p

def AlmostEverywhereType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U),
    AlmostEverywhere N o p

def IntegratedType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U),
    Integrated N o p

end Specs.Geo0702.Causal.RadialInequality
