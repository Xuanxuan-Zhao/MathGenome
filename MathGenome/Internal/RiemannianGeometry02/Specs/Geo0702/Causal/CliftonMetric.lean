import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.DilationQuotient
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConeTopology
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Tensors

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CliftonMetric

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TensorData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.SphereTorusData
  _root_.SmoothManifolds.StandardCoveringData
open _root_.P202.MetricData (tangentStructure)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.DilationQuotient
open Set

/-- Dilation by the indicated integer power of two on the punctured plane. -/
noncomputable def dilation (k : ℤ) (p : PuncturedPlane) : PuncturedPlane :=
  ⟨(2 : ℝ)^k • p.val, smul_ne_zero (zpow_ne_zero k (by norm_num)) p.property⟩

/-- The standard coordinate formula for the Clifton–Pohl pairing. -/
noncomputable def planePairing (p : PuncturedPlane) (v w : Euclidean 2) : ℝ :=
  (v 0 * w 1 + v 1 * w 0) / squareSum p.val

/-- The standard coordinate components of the field determining the future. -/
noncomputable def planeField (p : PuncturedPlane) : Euclidean 2 :=
  radius p.val • ![1, -1]

def DilationFormulas : Prop :=
  ∀ (k : ℤ) (p : PuncturedPlane) (v w : Euclidean 2),
    planePairing (dilation k p) ((2 : ℝ)^k • v) ((2 : ℝ)^k • w) =
      planePairing p v w ∧
    planeField (dilation k p) = (2 : ℝ)^k • planeField p

/-- The punctured-plane metric and its descent to the specified smooth quotient,
with the time orientations induced by the indicated equivariant timelike field. -/
def MetricDescent : Prop :=
  IsCompact (univ : Set Torus) ∧ IsConnected (univ : Set Torus) ∧
  ∃ (E : SmoothManifold 2 .euclidean (Euclidean 2))
    (h : IsOpen ({x : Euclidean 2 | x ≠ 0} : Set (Euclidean 2)))
    (S : SmoothManifold 2 .euclidean PuncturedPlane)
    (C : ProductCoordinates 1 .euclidean 1 .euclidean .euclidean)
    (T : SmoothManifold 2 .euclidean Torus),
    E.smoothStructure.val = maximalExtension ⊤ (euclideanAtlas 2) ∧
    S.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas E.smoothStructure.val {x | x ≠ 0} h) ∧
    T.smoothStructure.val = maximalExtension ⊤
      (productAtlas C (hemisphereAtlas 1) (transportAtlas angleHomeomorph (angleAtlas 1))) ∧
    ∃ (e : ModelChart 2 .euclidean PuncturedPlane) (he : e ∈ S.smoothStructure.val)
      (hsource : ∀ p : PuncturedPlane, p ∈ e.source),
    (∀ p, (e p).val = p.val) ∧
    ∃ (g : LorentzMetric S) (g' : LorentzMetric T)
      (o : TimeOrientation g) (o' : TimeOrientation g')
      (X : ∀ p, TangentSpace S p) (Y : ∀ q, TangentSpace T q),
      let coord := fun p => (tangentStructure S).fiberCoordinates.equiv e he p (hsource p)
      letI := (tangentStructure S).topology
      letI := (tangentStructure T).topology
      (∀ p v w, g.toPseudoMetric.form p v w = planePairing p (coord p v) (coord p w)) ∧
      (∀ p, coord p (X p) = planeField p ∧ X p ∈ o.future p) ∧
      (∀ q, Y q ∈ o'.future q) ∧
      IsSmoothMap S (tangentStructure S).manifold (fun p => ⟨p, X p⟩) ∧
      IsSmoothMap T (tangentStructure T).manifold (fun q => ⟨q, Y q⟩) ∧
      (∀ k : ℤ, ∃ hd : IsSmoothMap S S (dilation k),
        ∀ p v w,
          let D := differential S S (dilation k) hd p
          g.toPseudoMetric.form (dilation k p) (D v) (D w) = g.toPseudoMetric.form p v w ∧
          D (X p) = X (dilation k p)) ∧
      ∃ hp : IsLocalDiffeomorphism S T projectionValue,
        ∀ p v w,
          let D := differential S T projectionValue hp.1 p
          g'.toPseudoMetric.form (projectionValue p) (D v) (D w) = g.toPseudoMetric.form p v w ∧
          D (X p) = Y (projectionValue p) ∧
          (D v ∈ o'.future (projectionValue p) ↔ v ∈ o.future p) ∧
          (D v ∈ o'.futureCausal (projectionValue p) ↔ v ∈ o.futureCausal p)

end Specs.Geo0702.Causal.CliftonMetric
