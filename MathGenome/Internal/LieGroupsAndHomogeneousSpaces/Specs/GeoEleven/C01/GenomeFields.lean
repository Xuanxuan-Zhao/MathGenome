import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeSections

open scoped Manifold ContDiff
open SmoothManifolds ModelData AtlasData TangentBundleData VectorFieldData
  LieBracketData FiniteRegularityData DistributionData
open _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent

namespace Specs.GeoEleven.GenomeFields

local notation "TS" => SmoothManifolds.TangentData.TangentSpace

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {S : SmoothManifold n .euclidean M}

/-- The representative in Euclidean coordinates is the pullback by the inverse
of the chart (a ∘ c). Only its germ in the chart target is used. -/
noncomputable abbrev chartField (a : E ≃L[ℝ] Euclidean n)
    (c : OpenPartialHomeomorph M E) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Euclidean n → Euclidean n :=
  VectorField.mpullback 𝓘(ℝ, Euclidean n) 𝓘(ℝ, E) ((c.symm : E → M) ∘ a.symm) X

end

/-- In every fixed maximal chart, the derivative tests agree, and the
transported intrinsic bracket has coordinate expression (DY(X)-DX(Y)). -/
def chartComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {S : SmoothManifold n .euclidean M} (a : E ≃L[ℝ] Euclidean n), Matches a S →
    ∀ (B : TangentBundleStructure S) (L : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TS S x),
    (∀ x, Evaluates x (L x)) →
    ∀ (U : Set M), IsOpen U → ∀ (X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x),
    Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) X U →
    Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) Y U →
    ∀ (c : OpenPartialHomeomorph M E) (_hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
      (he : chart a c ∈ S.smoothStructure.val) (x : M), x ∈ U → x ∈ c.source →
    let e := chart a c
    let P := chartField a c X
    let Q := chartField a c Y
    let z := (e x).val
    DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z ∧
    (∀ D, HasCoordinateDerivative e (coefficients B (fun y => L y (X y)) e he) x D ↔
      HasFDerivAt P D z) ∧
    (∀ D, HasCoordinateDerivative e (coefficients B (fun y => L y (Y y)) e he) x D ↔
      HasFDerivAt Q D z) ∧
    coefficients B (fun y => L y (VectorField.mlieBracket 𝓘(ℝ, E) X Y y)) e he x =
      fderiv ℝ Q z (coefficients B (fun y => L y (X y)) e he x) -
      fderiv ℝ P z (coefficients B (fun y => L y (Y y)) e he x)

/-- On an open domain the local coordinate test characterizes precisely the
transport of the intrinsic bracket. The proposed result is any ambient section. -/
def localBracketComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {S : SmoothManifold n .euclidean M} (a : E ≃L[ℝ] Euclidean n), Matches a S →
    ∀ (B : TangentBundleStructure S) (L : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TS S x),
    (∀ x, Evaluates x (L x)) →
    ∀ (U : Set M), IsOpen U → ∀ (X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x),
    Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) X U →
    Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) Y U →
    ∀ Z : Section S,
      HasLocalBracket B U (fun x => L x (X x)) (fun x => L x (Y x)) Z ↔
        ∀ x ∈ U, Z x = L x (VectorField.mlieBracket 𝓘(ℝ, E) X Y x)

/-- The global commutator on MathGenome's smooth sections agrees pointwise
with the intrinsic bracket via the same tangent identification. -/
def globalBracketComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {S : SmoothManifold n .euclidean M} (a : E ≃L[ℝ] Euclidean n), Matches a S →
    ∀ (B : TangentBundleStructure S) (L : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TS S x),
    (∀ x, Evaluates x (L x)) →
    ∀ (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x),
    Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) X →
    Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) Y →
    ∀ (X' Y' : SmoothField B),
      (∀ x, X'.val x = L x (X x)) → (∀ x, Y'.val x = L x (Y x)) →
      ∀ x, (b X' Y').val x = L x (VectorField.mlieBracket 𝓘(ℝ, E) X Y x)

end Specs.GeoEleven.GenomeFields
