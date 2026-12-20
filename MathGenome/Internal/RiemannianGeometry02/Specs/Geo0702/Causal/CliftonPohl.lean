import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CliftonGeodesic

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CliftonPohl

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TensorData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.SphereTorusData
  _root_.SmoothManifolds.StandardCoveringData
open _root_.P202.ConnectionData _root_.P202.GeodesicData
open _root_.P202.MetricData (tangentStructure)
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.DilationQuotient
open Specs.Geo0702.Causal.CliftonMetric
open Set Filter Topology

/-- A sequence of times approaching the endpoint, with a prescribed logarithmic
offset. Offsets zero and one half are the two sequences in the source. -/
noncomputable def sampleTime (a : ℝ) (k : ℕ) : ℝ := 1 - (2 : ℝ) ^ (-((k : ℝ) + a))

def NoLeftEndpoint (c : ℝ → Torus) : Prop :=
  ¬ ∃ y : Torus, Tendsto c (𝓝[<] (1 : ℝ)) (𝓝 y)

def NoContinuousExtension (c : ℝ → Torus) : Prop :=
  ¬ ∃ f : ℝ → Torus, ContinuousWithinAt f (Iio 1) 1 ∧ EqOn f c (Iio 1)

/-- The two radial sequences give distinct constant classes in the second factor,
which preclude a continuous endpoint. -/
def EndpointType : Prop :=
  ∀ p : ℝ → PuncturedPlane,
    (∀ t < 1, (p t).val 0 = 1 / (1 - t) ∧ (p t).val 1 = 0) →
    let c := projectionValue ∘ p
    Tendsto (sampleTime 0) atTop (𝓝[<] (1 : ℝ)) ∧
    Tendsto (sampleTime (1 / 2)) atTop (𝓝[<] (1 : ℝ)) ∧
    (∀ k, (c (sampleTime 0 k)).2 = 0) ∧
    (∀ k, (c (sampleTime (1 / 2) k)).2 = ((1 / 2 : ℝ) : Angle)) ∧
    (0 : Angle) ≠ ((1 / 2 : ℝ) : Angle) ∧
    NoLeftEndpoint c

/-- The Clifton–Pohl metric on the specified smooth torus has an affine future
null geodesic with finite upper endpoint and no continuous extension there. -/
def CliftonPohlType : Prop :=
  IsCompact (univ : Set Torus) ∧ IsConnected (univ : Set Torus) ∧
  IsOpenQuotientMap projectionValue ∧ Fibers ∧
  ∃ (E : SmoothManifold 2 .euclidean (Euclidean 2))
    (h : IsOpen ({x : Euclidean 2 | x ≠ 0} : Set (Euclidean 2)))
    (S : SmoothManifold 2 .euclidean PuncturedPlane)
    (B : ProductCoordinates 1 .euclidean 1 .euclidean .euclidean)
    (T : SmoothManifold 2 .euclidean Torus),
    E.smoothStructure.val = maximalExtension ⊤ (euclideanAtlas 2) ∧
    S.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas E.smoothStructure.val {x | x ≠ 0} h) ∧
    T.smoothStructure.val = maximalExtension ⊤
      (productAtlas B (hemisphereAtlas 1) (transportAtlas angleHomeomorph (angleAtlas 1))) ∧
    ∃ (e : ModelChart 2 .euclidean PuncturedPlane) (he : e ∈ S.smoothStructure.val)
      (hs : ∀ p : PuncturedPlane, p ∈ e.source),
      (∀ p, (e p).val = p.val) ∧
      ∃ (g : LorentzMetric S) (g' : LorentzMetric T)
        (o : TimeOrientation g) (o' : TimeOrientation g')
        (X : ∀ p, TangentSpace S p) (Y : ∀ y, TangentSpace T y)
        (hp : IsLocalDiffeomorphism S T projectionValue),
        let coord := fun p => (tangentStructure S).fiberCoordinates.equiv e he p (hs p)
        (∀ p v w, g.toPseudoMetric.form p v w = planePairing p (coord p v) (coord p w)) ∧
        (∀ p, coord p (X p) = planeField p ∧ X p ∈ o.future p) ∧
        (∀ y, Y y ∈ o'.future y) ∧
        (∀ p v w, g'.toPseudoMetric.form (projectionValue p)
          (differential S T projectionValue hp.1 p v)
          (differential S T projectionValue hp.1 p w) = g.toPseudoMetric.form p v w) ∧
        (∀ p, differential S T projectionValue hp.1 p (X p) = Y (projectionValue p)) ∧
        ∃ (C : Connection (tangentBundle T)) (q : ℝ → Phase S),
          IsLeviCivita g'.toPseudoMetric C ∧
          (∀ t < 1, (q t).1.val 0 = 1 / (1 - t) ∧ (q t).1.val 1 = 0) ∧
          let r : ℝ → Phase T := fun t =>
            ⟨projectionValue (q t).1, differential S T projectionValue hp.1 (q t).1 (q t).2⟩
          IsGeodesicOn T C (Iio 1) r ∧
          (∀ t < 1, IsNull g'.toPseudoMetric (r t).2 ∧ (r t).2 ∈ o'.futureCausal (r t).1) ∧
          NoContinuousExtension (fun t => (r t).1)

end Specs.Geo0702.Causal.CliftonPohl
