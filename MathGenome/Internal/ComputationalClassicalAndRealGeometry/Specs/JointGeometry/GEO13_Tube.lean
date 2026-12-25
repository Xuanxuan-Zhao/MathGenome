import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth

namespace Specs.JointGeometry.GEO13_Tube

open _root_.JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open _root_.SmoothManifolds.ModelData (Euclidean ModelChart)
open _root_.SmoothManifolds.MapData (ManifoldSmooth ManifoldContDiffToEuclideanAt openSubsetAtlas)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.EuclideanTubularData
open Set Filter Topology
open scoped ContDiff

/-- The disk is measured using the Euclidean dot product in the ambient coordinates. -/
def normalDisk {n q : ℕ} {Q : Set (Euclidean q)} (S : Manifold n .euclidean Q)
    (r : ℝ) : Set (NormalTotal S Subtype.val) :=
  {z | dotProduct z.val.2 z.val.2 < r ^ 2}

/-- The orthogonal projection onto the embedded normal space, smooth in base
coordinates. Testing smoothness on every fixed vector tests all matrix entries. -/
def IsNormalProjector {n q : ℕ} {Q : Set (Euclidean q)} (S : Manifold n .euclidean Q)
    (B : Q → Euclidean q →L[ℝ] Euclidean q) : Prop :=
  (∀ p v, B p v ∈ normalFiber S Subtype.val p) ∧
  (∀ p, ∀ v ∈ ambientTangent S Subtype.val p, B p v = 0) ∧
  (∀ p, ∀ v ∈ normalFiber S Subtype.val p, B p v = v) ∧
  ∀ v p, ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) S.smoothStructure.val (fun x => B x v) p

/-- A smooth normal-addition tube on an entire constant-radius disk bundle. -/
structure UniformTube {n q : ℕ} {Q : Set (Euclidean q)} (S : Manifold n .euclidean Q)
    (T : Manifold q .euclidean (Euclidean q)) where
  normalManifold : Manifold q .euclidean (NormalTotal S Subtype.val)
  normalBundle : IsNormalBundleStructure S Subtype.val normalManifold
  radius : ℝ
  positive : 0 < radius
  openDisk : IsOpen (normalDisk S radius)
  neighborhood : Set (Euclidean q)
  openNeighborhood : IsOpen neighborhood
  containsBase : Q ⊆ neighborhood
  addition : normalDisk S radius ≃ₜ neighborhood
  addition_eq : ∀ z, (addition z).val = normalAddition S Subtype.val z.val
  smoothAddition : ManifoldSmooth
    (openSubsetAtlas normalManifold.smoothStructure.val _ openDisk)
    (openSubsetAtlas T.smoothStructure.val _ openNeighborhood) addition
  smoothInverse : ManifoldSmooth
    (openSubsetAtlas T.smoothStructure.val _ openNeighborhood)
    (openSubsetAtlas normalManifold.smoothStructure.val _ openDisk) addition.symm
  base : neighborhood → Q
  base_eq : ∀ x, base x = (addition.symm x).val.val.1
  fixesBase : ∀ p : Q, base ⟨p.val, containsBase p.property⟩ = p
  smoothBase : ManifoldSmooth (openSubsetAtlas T.smoothStructure.val _ openNeighborhood)
    S.smoothStructure.val base
  nearestBase : ∀ (x : neighborhood) (p : Q),
    dotProduct (x.val - (base x).val) (x.val - (base x).val) ≤
      dotProduct (x.val - p.val) (x.val - p.val)
  uniqueNearest : ∀ (x : neighborhood) (p : Q),
    dotProduct (x.val - (base x).val) (x.val - (base x).val) =
      dotProduct (x.val - p.val) (x.val - p.val) → p = base x
  projector : Q → Euclidean q →L[ℝ] Euclidean q
  isProjector : IsNormalProjector S projector
  projectorRank : ∀ p, Module.finrank ℝ (LinearMap.range (projector p).toLinearMap) = q - n

def uniformTubeType : Prop :=
  ∀ {n q : ℕ} {Q : Set (Euclidean q)} (S : Manifold n .euclidean Q),
    IsCompact Q →
    ∀ (T : Manifold q .euclidean (Euclidean q)),
      euclideanChart q ∈ T.smoothStructure.val →
      IsSmoothEmbedding S T Subtype.val → Nonempty (UniformTube S T)

/-- Smoothness in horizontal manifold charts and the unchanged height
coordinate. Taking ambient extensions in the height coordinate includes the
endpoints of any interval. -/
def ProductIntervalSmooth {k l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set (ModelChart k .euclidean X)) (B : Set (ModelChart l .euclidean Y))
    {I : Set ℝ} (f : X × I → Y × I) : Prop :=
  ∀ p, ContinuousAt f p ∧ ∀ e ∈ A, ∀ d ∈ B,
    p.1 ∈ e.source → (f p).1 ∈ d.source →
    ∃ O : Set (Euclidean k × ℝ), IsOpen O ∧ ((e p.1).val, p.2.val) ∈ O ∧
      ∃ F : Euclidean k × ℝ → Euclidean l × ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F O ∧
        (fun z : X × I => F ((e z.1).val, z.2.val)) =ᶠ[𝓝 p]
          (fun z => ((d (f z).1).val, (f z).2.val))

/-- A product collar carries the same normal addition in each height slice.
The retraction and the projector leave the height fixed and kill the height
direction respectively. Smoothness of the ambient retraction is witnessed on
the open product with the whole height line, so it includes interval endpoints. -/
def collarTubeType : Prop :=
  ∀ {n q : ℕ} {Q : Set (Euclidean q)} {S : Manifold n .euclidean Q}
    {T : Manifold q .euclidean (Euclidean q)}, euclideanChart q ∈ T.smoothStructure.val →
    ∀ (U : UniformTube S T) (I : Set ℝ),
      ∃ (e : (normalDisk S U.radius × I) ≃ₜ (U.neighborhood × I))
        (r : U.neighborhood × I → Q × I)
        (G : Euclidean q × ℝ → Euclidean q × ℝ)
        (B : Q → (Euclidean q × ℝ) →L[ℝ] (Euclidean q × ℝ)),
        ProductIntervalSmooth
          (openSubsetAtlas U.normalManifold.smoothStructure.val _ U.openDisk)
          (openSubsetAtlas T.smoothStructure.val _ U.openNeighborhood) e ∧
        ProductIntervalSmooth
          (openSubsetAtlas T.smoothStructure.val _ U.openNeighborhood)
          (openSubsetAtlas U.normalManifold.smoothStructure.val _ U.openDisk) e.symm ∧
        ProductIntervalSmooth (openSubsetAtlas T.smoothStructure.val _ U.openNeighborhood)
          S.smoothStructure.val r ∧
        (∀ z, ((e z).1.val, (e z).2.val) =
          (normalAddition S Subtype.val z.1.val, z.2.val)) ∧
        (∀ x, r x = (U.base x.1, x.2)) ∧
        (∀ p : Q × I, r (⟨p.1.val, U.containsBase p.1.property⟩, p.2) = p) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) G (U.neighborhood ×ˢ univ) ∧
        (∀ x, G (x.1.val, x.2.val) = ((r x).1.val, (r x).2.val)) ∧
        (∀ p v t, B p (v, t) = (U.projector p v, 0)) ∧
        (∀ (p : Q) (v : Euclidean q) (t : ℝ),
          (∀ w ∈ ambientTangent S Subtype.val p, ∀ u : ℝ, dotProduct v w + t * u = 0) ↔
            v ∈ normalFiber S Subtype.val p ∧ t = 0)

end Specs.JointGeometry.GEO13_Tube
