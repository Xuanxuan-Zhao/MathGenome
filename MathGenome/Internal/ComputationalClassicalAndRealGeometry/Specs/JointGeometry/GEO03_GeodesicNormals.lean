import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Klein

/-! Unit spacelike normals and intersection counts in the upper hyperboloid plane. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.GeodesicNormalsSpecs

open P202.HyperboloidData (Ambient)
open SpaceFormSpecs LorentzDistanceSpecs
open SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.ModelPolarData

/-- The Lorentz orthogonal plane of a vector in the three-dimensional ambient space. -/
def normalPlane (m : Ambient 2) : Submodule ℝ (Ambient 2) where
  carrier := {x | lorentz m x = 0}
  zero_mem' := by
    simp [lorentz, P202.HyperboloidData.lorentz, P202.HyperboloidData.spatialDot]
  add_mem' := by
    intro x y hx hy
    change lorentz m x = 0 at hx
    change lorentz m y = 0 at hy
    change lorentz m (x + y) = 0
    simp [lorentz, P202.HyperboloidData.lorentz, P202.HyperboloidData.spatialDot,
      mul_add, Finset.sum_add_distrib] at *
    linarith
  smul_mem' := by
    intro a x hx
    change lorentz m x = 0 at hx
    change lorentz m (a • x) = 0
    simp only [lorentz, P202.HyperboloidData.lorentz, P202.HyperboloidData.spatialDot,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at *
    simp_rw [show ∀ i : Fin 2, m.1 i * (a * x.1 i) = a * (m.1 i * x.1 i) by
      intro i; ring, ← Finset.mul_sum]
    linear_combination a * hx

def normalPlaneType := Ambient 2 → Submodule ℝ (Ambient 2)
def normalPlaneValue : normalPlaneType := normalPlane

abbrev sectionOf (m : Ambient 2) : Set (Hyperboloid 2) :=
  {p | p.val ∈ normalPlane m}

abbrev idealPoints (L : Set (Hyperboloid 2)) : Set (KleinSpecs.E 2) :=
  closure (KleinSpecs.project '' L) ∩ Metric.sphere 0 1

/-- The Lorentz two-planes are exactly the orthogonals of unit spacelike normals. -/
def lorentzPlane_iffType : Prop :=
  ∀ W : Submodule ℝ (Ambient 2),
    IsLorentzPlane W ↔ ∃ m : Ambient 2, lorentz m m = 1 ∧ W = normalPlane m

/-- Complete geodesic sections correspond to the unit spacelike normals up to sign. -/
def geodesicLine_iffType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ L : Set (Hyperboloid 2),
      IsGeodesicLine g C L ↔ ∃ m : Ambient 2, lorentz m m = 1 ∧ L = sectionOf m

def section_eq_iffType : Prop :=
  ∀ m n : Ambient 2, lorentz m m = 1 → lorentz n n = 1 →
    (sectionOf m = sectionOf n ↔ n = m ∨ n = -m)

/-- The common orthogonal is a line of the indicated Lorentz causal type. -/
def commonOrthogonalType : Prop :=
  ∀ m n : Ambient 2, lorentz m m = 1 → lorentz n n = 1 → sectionOf m ≠ sectionOf n →
    ∃ w : Ambient 2, w ≠ 0 ∧
      (∀ x : Ambient 2, x ∈ normalPlane m ∧ x ∈ normalPlane n ↔
        ∃ a : ℝ, a • w = x) ∧
      (lorentz w w < 0 ↔ |lorentz m n| < 1) ∧
      (lorentz w w = 0 ↔ |lorentz m n| = 1) ∧
      (0 < lorentz w w ↔ 1 < |lorentz m n|)

/-- Counts of common interior points and common ideal endpoints. -/
def intersectionCountsType : Prop :=
  ∀ m n : Ambient 2, lorentz m m = 1 → lorentz n n = 1 → sectionOf m ≠ sectionOf n →
    let s := |lorentz m n|
    (s < 1 →
      (∃! p : Hyperboloid 2, p ∈ sectionOf m ∧ p ∈ sectionOf n) ∧
      Disjoint (idealPoints (sectionOf m)) (idealPoints (sectionOf n))) ∧
    (s = 1 →
      Disjoint (sectionOf m) (sectionOf n) ∧
      (∃! k : KleinSpecs.E 2, k ∈ idealPoints (sectionOf m) ∧ k ∈ idealPoints (sectionOf n))) ∧
    (1 < s →
      Disjoint (sectionOf m) (sectionOf n) ∧
      Disjoint (idealPoints (sectionOf m)) (idealPoints (sectionOf n)))

end JointGeometry.GeodesicNormalsSpecs
