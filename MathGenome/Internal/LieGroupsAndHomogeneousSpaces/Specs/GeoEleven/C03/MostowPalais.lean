import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.IsometryMatrices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.C03.MostowPalais

open _root_.GeoEleven
open Specs.GeoEleven.IsometryMatrices (IsometryModel IsometryNormalModel)
open Specs.GeoEleven.MatrixModels (isometrySubgroupValue)
open Specs.GeoEleven.SmoothActions (SmoothLeftActionValue)

set_option backward.isDefEq.respectTransparency false in
/-- A smooth equivariant embedding in a finite-dimensional real Euclidean space,
with the representation written in orthonormal coordinates in its orthogonal Lie group. -/
def HasOrthogonalEmbedding {A G E H M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace G] [Group G]
    [ChartedSpace A G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    (J : ModelWithCorners ℝ E H) : Prop :=
  ∃ n : ℕ,
    let R := Matrix (Fin n) (Fin n) ℝ
    letI : ChartedSpace R Rˣ := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℝ
    let O := isometrySubgroupValue n ℝ
    ∃ c : ChartedSpace (IsometryModel R) O,
      IsSliceAtlas (E := R) (IsometryNormalModel R) (O : Set Rˣ) c ∧
      (letI := c
       IsManifold 𝓘(ℝ, IsometryModel R) ∞ O ∧ LieGroup 𝓘(ℝ, IsometryModel R) ∞ O ∧
       ∃ (ρ : G →* O) (f : M → EuclideanSpace ℝ (Fin n)),
         ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, IsometryModel R) ∞ ρ ∧
         AmbientSmooth J (𝓡 n) f ∧ SmoothEmbedding J (𝓡 n) f ∧
         ∀ a x, f (a • x) = Matrix.toEuclideanLin (((ρ a : Rˣ) : R)) (f x))

def mostowPalaisType : Prop :=
  ∀ {A G E M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [Group G] [ChartedSpace A G] [IsManifold 𝓘(ℝ, A) ∞ G] [LieGroup 𝓘(ℝ, A) ∞ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction G M],
    SmoothLeftActionValue (G := G) (M := M) (E := A) 𝓘(ℝ, E) →
    HasOrthogonalEmbedding (G := G) (A := A) (M := M) 𝓘(ℝ, E)

/-- The ambient extension convention includes ordinary manifolds with boundary. -/
def mostowPalaisWithBoundaryType : Prop :=
  ∀ {A G E H M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [Group G] [ChartedSpace A G] [IsManifold 𝓘(ℝ, A) ∞ G] [LieGroup 𝓘(ℝ, A) ∞ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace H M] [MulAction G M]
    (J : ModelWithCorners ℝ E H),
    HasAmbientSmoothAtlas J M →
    AmbientSmooth (𝓘(ℝ, A).prod J) J (fun q : G × M => q.1 • q.2) →
    HasOrthogonalEmbedding (G := G) (A := A) (M := M) J

end Specs.GeoEleven.C03.MostowPalais
