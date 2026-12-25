import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_GeodesicNormals
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_AsymptoticDistance

set_option autoImplicit false

namespace JointGeometry.GeodesicClassificationSpecs

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData P202.ModelPolarData
open P202.HyperboloidData (Ambient ambientDifferential)
open LorentzDistanceSpecs SpaceFormSpecs GeodesicNormalsSpecs AsymptoticDistanceSpecs Set

/-- Two complete geodesic images are perpendicular at a common point if
unit-speed parametrizations through that point have orthogonal velocities.
The pairing is the induced metric, evaluated on the ambient differentials. -/
def PerpendicularAt {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (L M : Set (Hyperboloid 2)) (p : Hyperboloid 2) : Prop :=
  ∃ γ η : ℝ → Phase S,
    IsCompleteUnitSpeedGeodesic g C γ ∧ IsCompleteUnitSpeedGeodesic g C η ∧
    L = range (fun t => (γ t).1) ∧ M = range (fun t => (η t).1) ∧
    (γ 0).1 = p ∧ (η 0).1 = p ∧
    lorentz (ambientDifferential S (γ 0).1 (γ 0).2)
      (ambientDifferential S (η 0).1 (η 0).2) = 0

/-- Every two distinct complete geodesics admit unit spacelike normals, and
the three cases hold for every choice of the normals. -/
def classificationType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ L M : Set (Hyperboloid 2), IsGeodesicLine g C L → IsGeodesicLine g C M → L ≠ M →
      (∃ m n : Ambient 2, lorentz m m = 1 ∧ lorentz n n = 1 ∧
        L = sectionOf m ∧ M = sectionOf n) ∧
      ∀ m n : Ambient 2, lorentz m m = 1 → lorentz n n = 1 →
        L = sectionOf m → M = sectionOf n →
        let s := |lorentz m n|
        (s < 1 →
          (∃! p : Hyperboloid 2, p ∈ L ∧ p ∈ M) ∧
          Disjoint (idealPoints L) (idealPoints M)) ∧
        (s = 1 →
          Disjoint L M ∧
          (∃! k : KleinSpecs.E 2, k ∈ idealPoints L ∧ k ∈ idealPoints M) ∧
          ZeroSeparation g L M) ∧
        (1 < s →
          Disjoint L M ∧ Disjoint (idealPoints L) (idealPoints M) ∧
          ∃! N : Set (Hyperboloid 2), ∃ p q : Hyperboloid 2, p ≠ q ∧
            PerpendicularAt g C N L p ∧ PerpendicularAt g C N M q)

end JointGeometry.GeodesicClassificationSpecs
