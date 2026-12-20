import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConvexNormal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.RadialInequality

set_option autoImplicit false

namespace Specs.Geo0702.Causal.NormalNeighborhoods

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.RadialInequality
open Set MeasureTheory

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
  {g : LorentzMetric S}

/-- The two radial energy identities and the radial time inequality on a
convex normal neighborhood. The energy differential is given in every chart
at the endpoint. The almost-everywhere assertion includes differentiability. -/
def RadialConclusions (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) : Prop :=
  (∀ p q : U,
    g.toPseudoMetric.form q (N.radialVector p q) (N.radialVector p q) =
      N.logEnergy g.toPseudoMetric p q ∧
    ∀ (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
      (hq : q.val ∈ d.source),
      let D := (tangentStructure S).fiberCoordinates.equiv d hd q hq
      HasFDerivAt (fun x : Euclidean n => N.logEnergy g.toPseudoMetric p
          (d.symm ⟨x, mem_univ x⟩))
        (2 • ((g.toPseudoMetric.form q (N.radialVector p q)).comp
          D.symm.toLinearMap).toContinuousLinearMap) (d q).val) ∧
  ∀ (p : U) (c : ℝ → M) (a b : ℝ), IsFutureCausalOn o c a b →
    MapsTo c (Icc a b) (futureLogRegion N o p) →
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ d : ℝ, HasDerivAt (radialTimeFun N g p ∘ c) d t ∧
        lorentzianSpeed g.toPseudoMetric c t ≤ d

/-- The radial identities and inequality apply to any convex normal data
for the pseudo-Riemannian Levi--Civita connection of the Lorentz metric. -/
def RadialConclusionsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} (o : TimeOrientation g)
    {C : Connection (tangentBundle S)}, IsLeviCivita g.toPseudoMetric C →
    ∀ {F : CurveFamily (Phase S)} {U : Set M} (N : ConvexNormalNeighborhood C F U),
      RadialConclusions N o

/-- Convex normal neighborhoods inside time charts for the given auxiliary
metric. An arbitrary open neighborhood of the center bounds the size of
the chosen set. The connection and maximal family are common to all centers. -/
def SmallNormalNeighborhoods (X : Spacetime S) (h : RiemannianMetric S) : Prop :=
  ∃ (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita X.metric.toPseudoMetric C ∧ IsMaximalFamily S C F ∧
    ∀ (x : M) (O : Set M), IsOpen O → x ∈ O →
      ∃ (U : Set M) (N : ConvexNormalNeighborhood C F U),
        x ∈ U ∧ U ⊆ O ∧ IsInTimeChart X.timeOrientation h U ∧
        (∀ p : U,
          MapsTo (fiberExponential F p) (N.fiberDomain p) U ∧
          LeftInvOn (fiberExponential F p) (N.log p) U ∧
          LeftInvOn (N.log p) (fiberExponential F p) (N.fiberDomain p)) ∧
        RadialConclusions N X.timeOrientation

def ExistsForMetricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S), SmallNormalNeighborhoods X h

def ExistsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), ∃ h : RiemannianMetric S, SmallNormalNeighborhoods X h

end Specs.Geo0702.Causal.NormalNeighborhoods
