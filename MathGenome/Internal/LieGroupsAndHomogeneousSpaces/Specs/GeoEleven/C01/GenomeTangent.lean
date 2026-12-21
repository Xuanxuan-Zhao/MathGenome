import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeAtlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.Bundle

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.DifferentialData

namespace GeoEleven.GenomeTangent

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N] {n m : ℕ}
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}

/-- The fiberwise comparison evaluates a germ by the manifold derivative
of any representative. -/
def Evaluates (p : M) (L : _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ]
    SmoothManifolds.TangentData.TangentSpace S p) : Prop :=
  ∀ v (g : SmoothGerm S p) (r : M → ℝ), Germ.ofFun r = g.val →
    (L v).val g = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r p v

/-- The total-space comparison covers the identity on the base. -/
noncomputable def totalEquiv (L : ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ]
    SmoothManifolds.TangentData.TangentSpace S p) :
    TangentBundle 𝓘(ℝ, E) M ≃ TotalSpace S where
  toFun v := ⟨v.proj, L v.proj v.2⟩
  invFun v := ⟨v.1, (L v.1).symm v.2⟩
  left_inv v := by cases v; simp
  right_inv v := by cases v; simp

end GeoEleven.GenomeTangent

namespace Specs.GeoEleven.GenomeTangent

universe u

open _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent
open SmoothManifolds.ProductData

section One
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}

local notation "TM" => TangentBundle 𝓘(ℝ, E) M
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

variable (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M)

/-- In each maximal chart the intrinsic coordinates of the comparison
are the actual derivative of the transported chart. The intrinsic coordinates
are characterized by the Geo06 coordinate-germ evaluations. -/
def fiberComparisonAt : Prop :=
  Matches a S →
  ∃ L : ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p,
    (∀ p, Evaluates p (L p)) ∧
    ∀ (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M →
      ∀ p ∈ c.source, ∀ K : TS S p ≃ₗ[ℝ] Euclidean n,
        IsChartCoordinates S p (chart a c) K →
        ∀ v, K (L p v) = a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p v)

/-- The standard derivation bundle admits a realization and the total
comparison is smooth in both directions for its bundle atlas. -/
noncomputable def bundleComparisonAt [T2Space M] [SecondCountableTopology M] : Prop :=
  Matches a S →
  ∃ (B : TangentBundleStructure S)
    (U : SmoothManifold (n + n) .euclidean TM)
    (L : ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p),
    (∀ p, Evaluates p (L p)) ∧
    letI : ChartedSpace (E × E) TM := inferInstanceAs (ChartedSpace (ModelProd E E) TM)
    Matches ((a.prodCongr a).trans B.productCoordinates.linearEquiv) U ∧
    letI := B.topology
    IsSmoothMap U B.manifold (totalEquiv L) ∧
    IsSmoothMap B.manifold U (totalEquiv L).symm

/-- The comparison on the induced open submanifold agrees with the
ambient comparison via the two differentials of the inclusion. -/
def restrictionComparisonAt : Prop :=
  Matches a S → ∀ V : TopologicalSpace.Opens M,
    ∃ (R : SmoothManifold n .euclidean V)
      (L : ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p)
      (K : ∀ p : V, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS R p),
      R.topologicalManifold.atlas = openSubsetAtlas S.smoothStructure.val V.carrier V.isOpen ∧
      R.smoothStructure.val = maximalExtension ⊤ R.topologicalManifold.atlas ∧
      Matches a R ∧ (∀ p, Evaluates p (L p)) ∧ (∀ p, Evaluates p (K p)) ∧
      ∀ p : V, ∃ D : TS R p →ₗ[ℝ] TS S p.val,
        IsDifferential R S Subtype.val p D ∧
        ∀ v : _root_.TangentSpace 𝓘(ℝ, E) p, D (K p v) = L p.val v

end One

section Maps
variable {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] {n m : ℕ}
  (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
  (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N)

local notation "TS" => SmoothManifolds.TangentData.TangentSpace

/-- Conjugation by the comparisons intertwines the differential on germs
with the Mathlib differential of any smooth map. -/
def naturalityAt : Prop :=
  Matches a S → Matches b T →
  ∀ (L : ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p)
    (K : ∀ q : N, _root_.TangentSpace 𝓘(ℝ, F) q ≃ₗ[ℝ] TS T q),
    (∀ p, Evaluates p (L p)) → (∀ q, Evaluates q (K q)) →
    ∀ (f : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∀ (p : M) (D : TS S p →ₗ[ℝ] TS T (f p)),
      IsDifferential S T f p D →
      ∀ v, D (L p v) = K (f p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p v)

/-- On the product atlas, the intrinsic projection differentials split the
comparison into the comparisons on the two factors. -/
noncomputable def productComparisonAt : Prop :=
  Matches a S → Matches b T →
  ∀ C : ProductCoordinates n .euclidean m .euclidean .euclidean,
    letI : ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N
    ∃ (P : SmoothManifold (n + m) .euclidean (M × N))
      (L : ∀ x : M, _root_.TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TS S x)
      (K : ∀ y : N, _root_.TangentSpace 𝓘(ℝ, F) y ≃ₗ[ℝ] TS T y)
      (J : ∀ p : M × N, _root_.TangentSpace 𝓘(ℝ, E × F) p ≃ₗ[ℝ] TS P p),
      P.topologicalManifold.atlas = productAtlas C S.smoothStructure.val T.smoothStructure.val ∧
      P.smoothStructure.val = maximalExtension ⊤ P.topologicalManifold.atlas ∧
      Matches ((a.prodCongr b).trans C.linearEquiv) P ∧
      (∀ x, Evaluates x (L x)) ∧ (∀ y, Evaluates y (K y)) ∧ (∀ p, Evaluates p (J p)) ∧
      ∀ p, ∃ D : TS P p ≃ₗ[ℝ] (TS S p.1 × TS T p.2),
        IsDifferential P S Prod.fst p ((LinearMap.fst ℝ _ _).comp D.toLinearMap) ∧
        IsDifferential P T Prod.snd p ((LinearMap.snd ℝ _ _).comp D.toLinearMap) ∧
        ∀ v : _root_.TangentSpace 𝓘(ℝ, E × F) p,
          D (J p v) = (L p.1 v.1, K p.2 v.2)

end Maps
def fiberComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    fiberComparisonAt a S

noncomputable def bundleComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    bundleComparisonAt a S

def restrictionComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    restrictionComparisonAt a S

/-- Naturality on the germ algebras also allows different universes for the
source and target manifolds. -/
def naturalityOnGermsType : Prop :=
  ∀ {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ N] {n m : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N),
    Matches a S → Matches b T →
    ∀ (L : ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
      (K : ∀ q : N, _root_.TangentSpace 𝓘(ℝ, F) q ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace T q),
      (∀ p, Evaluates p (L p)) → (∀ q, Evaluates q (K q)) →
      ∀ (f : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
      ∀ (p : M) (g : SmoothGerm T (f p)) (r : N → ℝ), Germ.ofFun r = g.val →
        ∃ k : SmoothGerm S p, Germ.ofFun (r ∘ f) = k.val ∧
          ∀ v, (L p v).val k = (K (f p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p v)).val g

def naturalityType : Prop :=
  ∀ {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ N] {n m : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N),
    naturalityAt a b S T

noncomputable def productComparisonType : Prop :=
  ∀ {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ N] {n m : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N),
    productComparisonAt a b S T

end Specs.GeoEleven.GenomeTangent
