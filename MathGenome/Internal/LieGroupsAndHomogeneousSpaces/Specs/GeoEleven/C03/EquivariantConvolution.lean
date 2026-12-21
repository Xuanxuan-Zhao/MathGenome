import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.RealCoefficientKernels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.SmoothParameterIntegral
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.IsometryMatrices

open MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.C03.EquivariantConvolution

open _root_.GeoEleven
open Specs.AN06.Groups.Haar (compactHaar_expected)
open Specs.GeoEleven.IsometryMatrices (IsometryModel IsometryNormalModel)
open Specs.GeoEleven.MatrixModels (isometrySubgroupValue)
open Specs.GeoEleven.C03.RealCoefficientKernels (IsRealCoefficientKernel)

set_option backward.isDefEq.respectTransparency false in
/-- Orthonormal coordinates for a representation preserving the given positive form. -/
def HasSmoothOrthogonalCoordinates {A G V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace G] [Group G]
    [ChartedSpace A G] [AddCommGroup V] [Module ℝ V]
    (ρ : G →* (V ≃ₗ[ℝ] V)) (B : LinearMap.BilinForm ℝ V) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ V),
    (∀ j k, B (b j) (b k) = if j = k then 1 else 0) ∧
    let R := Matrix (Fin n) (Fin n) ℝ
    letI : ChartedSpace R Rˣ := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℝ
    let O := isometrySubgroupValue n ℝ
    ∃ c : ChartedSpace (IsometryModel R) O,
      IsSliceAtlas (E := R) (IsometryNormalModel R) (O : Set Rˣ) c ∧
      (letI := c
       IsManifold 𝓘(ℝ, IsometryModel R) ∞ O ∧
       LieGroup 𝓘(ℝ, IsometryModel R) ∞ O ∧
       ∃ σ : G →* O,
         ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, IsometryModel R) ∞ σ ∧
         ∀ a j k, ((σ a : Rˣ) : R) j k = b.repr (ρ a (b k)) j)

/-- A real finite-coefficient kernel produces the smooth equivariant convolution map.
Smoothness on a manifold with ordinary boundary uses local ambient extensions. -/
def equivariantConvolutionType : Prop :=
  ∀ {A G E H M F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [Group G] [ChartedSpace A G] [IsManifold 𝓘(ℝ, A) ∞ G] [LieGroup 𝓘(ℝ, A) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace H M] [MulAction G M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (J : ModelWithCorners ℝ E H) (i : M → F) (p : C(G, ℝ)),
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, A) ∞
    (AmbientSmooth (𝓘(ℝ, A).prod J) J (fun q : G × M => q.1 • q.2) ∧
      AmbientSmooth J 𝓘(ℝ, F) i ∨
      J.Boundaryless ∧ IsManifold J ∞ M ∧
        SmoothActions.SmoothLeftActionValue (G := G) (M := M) (E := A) J ∧
        ContMDiff J 𝓘(ℝ, F) ∞ i) →
    IsRealCoefficientKernel p →
    let μ := compactHaar_expected G
    ∃ (V : Submodule ℝ C(G, F)) (_ : FiniteDimensional ℝ V)
      (L : G →* (V ≃ₗ[ℝ] V)) (K : M → V)
      (ev : V →L[ℝ] F) (B : LinearMap.BilinForm ℝ V),
      (∀ a (f : V) g, (L a f : C(G, F)) g = (f : C(G, F)) (a⁻¹ * g)) ∧
      Continuous (fun q : G × V => L q.1 q.2) ∧
      AmbientSmooth J 𝓘(ℝ, V) K ∧ ContMDiff J 𝓘(ℝ, V) ∞ K ∧
      (∀ x g, (K x : C(G, F)) g = ∫ h, p h • i ((g * h)⁻¹ • x) ∂μ) ∧
      (∀ x g, (K x : C(G, F)) g = ∫ k, p (g⁻¹ * k) • i (k⁻¹ • x) ∂μ) ∧
      (∀ a x, K (a • x) = L a (K x)) ∧
      (∀ f, ev f = (f : C(G, F)) 1) ∧
      (∀ x, ev (K x) = ∫ h, p h • i (h⁻¹ • x) ∂μ) ∧
      (∀ f h, B f h = ∫ g, inner ℝ ((f : C(G, F)) g) ((h : C(G, F)) g) ∂μ) ∧
      B.IsSymm ∧ (∀ f ≠ 0, 0 < B f f) ∧
      (∀ a f h, B (L a f) (L a h) = B f h) ∧
      HasSmoothOrthogonalCoordinates (A := A) L B

end Specs.GeoEleven.C03.EquivariantConvolution
