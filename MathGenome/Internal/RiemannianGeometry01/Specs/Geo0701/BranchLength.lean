import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointInverse
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus

set_option autoImplicit false

namespace Specs.Geo0701.BranchLength

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ExponentialJacobiData
open scoped Topology

universe u

/-- The length of a regular exponential branch is smooth near its endpoint,
and its differential is pairing with the terminal unit velocity. -/
def branchLengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F →
    ∀ (p : M) (w : TangentSpace S p), w ≠ 0 →
      (⟨p, w⟩ : Phase S) ∈ exponentialDomain F →
      Function.Bijective (fiberDifferential S F p w) →
      let q := fiberExponential F p w
      let E := selectedCoordinates S p
      ∃ (U : Set M) (b : M → TangentSpace S p),
        IsOpen U ∧ q ∈ U ∧ b q = w ∧
        (∀ y ∈ U, (⟨p, b y⟩ : Phase S) ∈ exponentialDomain F ∧
          fiberExponential F p (b y) = y ∧
          ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) S.smoothStructure.val
            (fun z => E (b z)) y) ∧
        (∀ᶠ x in 𝓝 (E w), b (fiberExponential F p (E.symm x)) = E.symm x) ∧
        let L : M → ℝ := fun y => tangentNorm g p (b y)
        let T : TangentSpace S q := (tangentNorm g p w)⁻¹ • fiberDifferential S F p w w
        (∀ y ∈ U, SmoothManifolds.ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val L y) ∧
        L q = tangentNorm g p w ∧ tangentNorm g q T = 1 ∧
        ∀ Z : TangentSpace S q, scalarDerivative S L q Z = pairing g q T Z

end Specs.Geo0701.BranchLength
