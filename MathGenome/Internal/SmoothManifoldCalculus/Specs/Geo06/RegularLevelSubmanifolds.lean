import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.BoundaryRegularLevels

/-! Regular levels on ordinary manifolds, with their inherited topology (GEO-06 C06.04). -/
namespace Specs.Geo06.RegularLevelSubmanifolds

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BoundaryRegularLevelData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue faceRestrictionAtlasValue)
open Specs.Geo06.ManifoldMapClasses (IsRegularValueValue IsContDiffEmbeddedInclusionValue)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferentialValue IsSmoothFiberComparison)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set
open scoped ContDiff

universe u v

abbrev fiber {M : Type u} {N : Type v} (f : M → N) (y : N) : Set M :=
  f ⁻¹' {y}

/-- The common face locus of an ordinary atlas of class at least one. -/
def atlasBoundary {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart m a M)) : Set M :=
  mixedIntrinsicBoundaryValue ((fun c => (⟨a, c⟩ : MixedModelChartValue m M)) '' A)

/-- The atlas on the actual boundary consists of the nonempty face
restrictions, with the boundary empty in dimension zero. -/
def boundaryAtlas {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart m a M)) :
    Set (ModelChart (m - 1) .euclidean (atlasBoundary A)) :=
  match m with
  | 0 => ∅
  | _k + 1 => faceRestrictionAtlasValue (atlasBoundary A) A

def finite_boundary_atlasType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞), 1 ≤ r → ∀ (A : Set (ModelChart m a M)), IsContDiffAtlas r A →
      IsContDiffAtlas r (boundaryAtlas A) ∧
      ManifoldContDiff r (boundaryAtlas A) A Subtype.val

/-- At a face, use only the tangential variables to complete the derivative,
leaving the last coordinate unchanged. The inverse has the same order as g. -/
def euclidean_boundary_coordinatesType : Prop :=
  ∀ {n k : ℕ} (r : ℕ∞), 1 ≤ r →
    ∀ (g : Euclidean ((n + k) + 1) → Euclidean n)
      (U : Set (Euclidean ((n + k) + 1))),
      IsOpen U → ContDiffOn ℝ r g U →
      ∀ p ∈ U, ∀ L : Euclidean ((n + k) + 1) →L[ℝ] Euclidean n,
      HasFDerivAt g L p →
      Function.Surjective (fun x : Euclidean (n + k) => L (Fin.snoc x 0)) →
      ∃ c : OpenPartialHomeomorph (Euclidean ((n + k) + 1)) (Euclidean ((n + k) + 1)),
        p ∈ c.source ∧ c.source ⊆ U ∧
        ContDiffOn ℝ r c c.source ∧ ContDiffOn ℝ r c.symm c.target ∧
        (∀ z ∈ c.source, c z (Fin.last (n + k)) = z (Fin.last (n + k))) ∧
        ∀ z ∈ c.source, ∀ i : Fin n,
          c z (Fin.castSucc (Fin.castAdd k i)) = (g z - g p) i

/-- Pointwise two-way compatibility with the original ambient coordinates. -/
def CompatibleChart {m : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (A : Set (ModelChart m a M)) (c : ModelChart m b M) : Prop :=
  ∀ e ∈ A, ∀ p ∈ e.source, p ∈ c.source →
    ChartContDiffAt r e c id p ∧ ChartContDiffAt r c e id p

/-- The exact local submersion form at a boundary point. Target coordinates
come from the given atlas and are centered by subtracting their value at y. -/
def boundary_level_coordinatesType : Prop :=
  ∀ {n k : ℕ} {b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (r : ℕ∞), 1 ≤ r →
    ∀ (A : Set (ModelChart ((n + k) + 1) .halfSpace M))
      (B : Set (ModelChart n b N)), IsContDiffAtlas r A → IsContDiffAtlas r B →
    ∀ (f : M → N), ManifoldContDiff r A B f →
    ∀ (p : atlasBoundary A),
      IsRegularValueValue (boundaryAtlas A) B (fun q => f q.val) (f p.val) →
    ∀ e ∈ A, ∀ d ∈ B, p.val ∈ e.source → f p.val ∈ d.source →
      ∃ c : ModelChart ((n + k) + 1) .halfSpace M,
        CompatibleChart r A c ∧ p.val ∈ c.source ∧ c.source ⊆ e.source ∧
        MapsTo f c.source d.source ∧
        ∀ x ∈ c.source,
          (c x).val (Fin.last (n + k)) = (e x).val (Fin.last (n + k)) ∧
          ∀ i : Fin n, (c x).val (Fin.castSucc (Fin.castAdd k i)) =
            ((d (f x)).val - (d (f p.val)).val) i

/-- Gluing gives the expected-dimensional embedded atlas on the exact subtype,
including its natural boundary atlas and the intrinsic boundary identity. -/
def finite_fiber_structureType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    (r : ℕ∞), 1 ≤ r →
    ∀ (A : Set (ModelChart m a M)) (B : Set (ModelChart n b N)),
    IsContDiffAtlas r A → IsContDiffAtlas r B → atlasBoundary B = ∅ →
    ∀ (f : M → N), ManifoldContDiff r A B f → ∀ y : N,
    IsRegularValueValue A B f y →
    IsRegularValueValue (boundaryAtlas A) B (fun q => f q.val) y →
      IsClosed (fiber f y) ∧ (m < n → fiber f y = ∅) ∧
      ((fiber f y ∩ atlasBoundary A).Nonempty → 0 < m ∧ n ≤ m - 1) ∧
      ∃ R : Set (ModelChart (m - n) a (fiber f y)),
        IsContDiffAtlas r R ∧ IsContDiffEmbeddedInclusionValue R A r ∧
        atlasBoundary R = Subtype.val ⁻¹' atlasBoundary A ∧
        ((fiber f y).Nonempty → (m - n) + n = m) ∧
        IsContDiffAtlas r (boundaryAtlas R) ∧
        ManifoldContDiff r (boundaryAtlas R) R Subtype.val

/-- The full quotient-tangent inclusion identifies the fiber tangent with the
kernel, for any embedding of the exact fiber with the expected dimension. -/
def finite_fiber_tangentType : Prop :=
  ∀ {m n : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (r : ℕ∞), 1 ≤ r →
    ∀ (A : Set (ModelChart m a M)) (B : Set (ModelChart n b N)),
    ∀ (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B),
    ∀ (f : M → N), ManifoldContDiff r A B f → ∀ y : N,
    IsRegularValueValue A B f y →
    ∀ (R : Set (ModelChart (m - n) c (fiber f y))) (hR : IsContDiffAtlas r R),
      IsContDiffEmbeddedInclusionValue R A r →
    ∀ (p : fiber f y) (P : FiberModel R p) (Q : FiberModel A p.val)
      (T : FiberModel B (f p.val)),
      letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
      letI := T.group; letI := T.module
      let K := coordinateDifferentialValue hR.1 hA.1 Subtype.val p P Q
      let L := coordinateDifferentialValue hA.1 hB.1 f p.val Q T
      Function.Injective K ∧ LinearMap.range K = LinearMap.ker L

/-- The full tangent of the actual face atlas maps onto the intersection in
the full ambient tangent, via the composite of the two inclusions. -/
def finite_boundary_fiber_tangentType : Prop :=
  ∀ {m n : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (r : ℕ∞), 1 ≤ r →
    ∀ (A : Set (ModelChart m a M)) (B : Set (ModelChart n b N)),
    ∀ (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B),
    ∀ (f : M → N), ManifoldContDiff r A B f → ∀ y : N,
    IsRegularValueValue A B f y →
    IsRegularValueValue (boundaryAtlas A) B (fun q => f q.val) y →
    ∀ (R : Set (ModelChart (m - n) c (fiber f y))), IsContDiffAtlas r R →
    IsContDiffEmbeddedInclusionValue R A r →
    ∀ (hface : atlasBoundary R = Subtype.val ⁻¹' atlasBoundary A)
      (hAb : IsContDiffAtlas r (boundaryAtlas A))
      (hRb : IsContDiffAtlas r (boundaryAtlas R))
      (p : atlasBoundary R),
      let q : atlasBoundary A := ⟨p.val.val, (Set.ext_iff.mp hface p.val).mp p.property⟩
      ∀ (P : FiberModel (boundaryAtlas R) p) (Q : FiberModel A p.val.val)
        (T : FiberModel B (f p.val.val)) (D : FiberModel (boundaryAtlas A) q),
        letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
        letI := T.group; letI := T.module; letI := D.group; letI := D.module
        let J := coordinateDifferentialValue hRb.1 hA.1 (fun z => z.val.val) p P Q
        let I := coordinateDifferentialValue hAb.1 hA.1 Subtype.val q D Q
        let L := coordinateDifferentialValue hA.1 hB.1 f p.val.val Q T
        Function.Injective J ∧ LinearMap.range J = LinearMap.ker L ⊓ LinearMap.range I

/-- In the smooth case the natural source boundary is constructed from faces.
The regularity hypothesis is then tested on that natural boundary, and the
result uses the canonical smooth germ differential. -/
def smooth_fiberType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    intrinsicBoundary T = ∅ → ∀ (_hf : IsSmoothMap S T f) (y : N),
    IsClosed (fiber f y) ∧
    ∃ B : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S),
      IsNaturalBoundaryStructure S B ∧
      (SmoothManifolds.MapClassData.IsRegularValue S T f y →
        SmoothManifolds.MapClassData.IsRegularValue B T (fun p => f p.val) y →
        (m < n → fiber f y = ∅) ∧
        ((fiber f y ∩ intrinsicBoundary S).Nonempty → 0 < m ∧ n ≤ m - 1) ∧
        ∃ (R : SmoothManifold (m - n) a (fiber f y))
          (C : SmoothManifold (m - n - 1) .euclidean (intrinsicBoundary R)),
          IsNaturalBoundaryStructure R C ∧
          SmoothManifolds.MapClassData.IsSmoothEmbedding R S Subtype.val ∧
          ((fiber f y).Nonempty → (m - n) + n = m) ∧
          ∃ hface : intrinsicBoundary R = Subtype.val ⁻¹' intrinsicBoundary S,
          (∀ p : fiber f y,
            ∀ (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace T (f p.val))
              (K : TangentSpace R p →ₗ[ℝ] TangentSpace S p.val),
              IsDifferential S T f p.val L → IsDifferential R S Subtype.val p K →
              Function.Injective K ∧ LinearMap.range K = LinearMap.ker L) ∧
          (∀ p : intrinsicBoundary R,
            let q : intrinsicBoundary S := ⟨p.val.val, (Set.ext_iff.mp hface p.val).mp p.property⟩
            ∀ (L : TangentSpace S p.val.val →ₗ[ℝ] TangentSpace T (f p.val.val))
              (I : TangentSpace B q →ₗ[ℝ] TangentSpace S p.val.val)
              (J : TangentSpace C p →ₗ[ℝ] TangentSpace S p.val.val),
              IsDifferential S T f p.val.val L → IsDifferential B S Subtype.val q I →
              IsDifferential C S (fun z => z.val.val) p J →
              Function.Injective J ∧ LinearMap.range J = LinearMap.ker L ⊓ LinearMap.range I))

/-- On smooth structures the same chart-compatible linear equivalence
transports the kernel of the ambient differential and the image of an
inclusion differential. This also applies to the composite inclusion of
a fiber face and to the ambient boundary inclusion. -/
def smooth_tangent_transportType : Prop :=
  ∀ {k m n : ℕ} {a b c : ModelKind} {P M N : Type u}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
    (R : SmoothManifold k a P) (S : SmoothManifold m b M) (T : SmoothManifold n c N)
    (g : P → M) (f : M → N) (hg : IsSmoothMap R S g) (hf : IsSmoothMap S T f)
    (p : P),
    let A := R.smoothStructure.val
    let B := S.smoothStructure.val
    let C := T.smoothStructure.val
    ∀ (F : FiberModel A p) (G : FiberModel B (g p)) (H : FiberModel C (f (g p))),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      letI := H.group; letI := H.module
      let K := coordinateDifferentialValue R.smoothStructure.property.1.1
        S.smoothStructure.property.1.1 g p F G
      let L := coordinateDifferentialValue S.smoothStructure.property.1.1
        T.smoothStructure.property.1.1 f (g p) G H
      ∃ E : CoordinateTangent B (g p) ≃ₗ[ℝ] TangentSpace S (g p),
        IsSmoothFiberComparison S (g p) G E ∧
        (LinearMap.range K).map E.toLinearMap = LinearMap.range (differentialValue R S g hg p) ∧
        (LinearMap.ker L).map E.toLinearMap = LinearMap.ker (differentialValue S T f hf (g p))

/-- A zero-dimensional target is discrete already from its ordinary chart
cover, so continuity gives a clopen exact fiber at any order. -/
def finite_zero_target_clopenType : Prop :=
  ∀ {m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [T2Space N] (r : ℕ∞)
    (A : Set (ModelChart m a M)) (B : Set (ModelChart 0 b N)), IsAtlas B →
    ∀ (f : M → N), ManifoldContDiff r A B f → ∀ y : N,
      IsOpen (fiber f y) ∧ IsClosed (fiber f y)

abbrev zero_target_clopenType :=
  Specs.SmoothManifolds.Ch03.BoundaryRegularLevels.zero_target_clopenType.{u,v}

end Specs.Geo06.RegularLevelSubmanifolds
