import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]

/-- A coordinate germ on a set extends smoothly to an open ambient neighborhood. -/
def HasSmoothExtensionAt (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ (U : Set E) (g : E → F),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ EqOn g f (s ∩ U) ∧ g x = f x

/-- Compatibility of charts in the ordinary boundary convention. The domain of a transition
is relative to the model range. -/
def HasAmbientSmoothAtlas (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : Prop :=
  ∀ e d : OpenPartialHomeomorph M H, e ∈ atlas H M → d ∈ atlas H M →
    ∀ x ∈ I.symm ⁻¹' (e.symm ≫ₕ d).source ∩ range I,
      HasSmoothExtensionAt (I ∘ (e.symm ≫ₕ d) ∘ I.symm)
        (I.symm ⁻¹' (e.symm ≫ₕ d).source ∩ range I) x

/-- The ordinary boundary convention in positive dimension. Dimension zero uses the
boundaryless convention. -/
abbrev SmoothManifoldWithBoundary (n : ℕ) [NeZero n] (M : Type*)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Prop :=
  HasAmbientSmoothAtlas (𝓡∂ n) M

variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)

/-- Smoothness on a set in the local ambient-extension convention. In the coordinate test
we restrict to the chart overlap of the source and the preimage of the target chart. -/
def AmbientSmoothOn (f : M → N) (s : Set M) : Prop :=
  ContinuousOn f s ∧ ∀ x ∈ s,
    HasSmoothExtensionAt (extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (s ∩ f ⁻¹' (extChartAt J (f x)).source))
      (extChartAt I x x)

/-- Smoothness everywhere in the local ambient-extension convention. -/
abbrev AmbientSmooth (f : M → N) : Prop := AmbientSmoothOn I J f univ

/-- A smooth immersion in the differential sense. -/
def SmoothImmersion (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ x, Function.Injective (mfderiv I J f x)

/-- A smooth submersion in the differential sense. -/
def SmoothSubmersion (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ x, Function.Surjective (mfderiv I J f x)

/-- A smooth embedding is a smooth immersion and a topological embedding. -/
def SmoothEmbedding (f : M → N) : Prop :=
  SmoothImmersion I J f ∧ Topology.IsEmbedding f

/-- A diffeomorphism whose underlying map is the identity, allowing distinct charted
structures and model spaces on a fixed topological space. -/
def SameSmoothStructure (M : Type*) [t : TopologicalSpace M]
    (c : ChartedSpace H M) (d : ChartedSpace K M) : Prop :=
  ∃ e : @Diffeomorph ℝ _ E _ _ F _ _ H _ K _ I J M t c M t d ∞,
    ∀ x, e x = x

end GeoEleven

namespace Specs.GeoEleven.Manifolds

open _root_.GeoEleven

set_option linter.checkUnivs false in
def SmoothManifoldType : Type _ :=
  ∀ (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M], Prop

/-- The boundaryless manifold convention, on the given topology and charted space. -/
abbrev SmoothManifoldValue (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] : Prop :=
  IsManifold 𝓘(ℝ, E) ∞ M

def smoothExtensionAt_contDiffWithinAtType : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {x : E},
    HasSmoothExtensionAt f s x → ContDiffWithinAt ℝ ∞ f s x

def fderiv_eq_of_agreeWithinType : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g h : E → F} {s : Set E} {x : E},
    UniqueDiffWithinAt ℝ s x → DifferentiableAt ℝ g x → DifferentiableAt ℝ h x →
    g =ᶠ[𝓝[s] x] h → g x = h x → fderiv ℝ g x = fderiv ℝ h x

def hasAmbientSmoothAtlas_isManifoldType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H},
    HasAmbientSmoothAtlas I M → IsManifold I ∞ M

def ambientSmoothOn_contMDiffOnType : Prop :=
  ∀ {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {f : M → N} {s : Set M},
    AmbientSmoothOn I J f s → ContMDiffOn I J ∞ f s

def contMDiffOn_open_iffType : Prop :=
  ∀ {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {f : M → N} {s : Set M},
    IsOpen s → (ContMDiffOn I J ∞ f s ↔ ∀ x ∈ s, ContMDiffAt I J ∞ f x)

def halfSpace_boundary_iffType : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (x : M),
    (𝓡∂ n).IsBoundaryPoint x ↔ extChartAt (𝓡∂ n) x x 0 = 0

def zeroDimensional_boundary_eq_emptyType : Prop :=
  ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M],
    (𝓡 0).boundary M = ∅

def tangentSpace_finiteDimensionalType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] (x : M), FiniteDimensional ℝ (TangentSpace I x)

set_option linter.checkUnivs false in
def tangentNormedAddCommGroupType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) (x : M),
    NormedAddCommGroup (TangentSpace I x)

noncomputable def tangentNormedAddCommGroupValue : tangentNormedAddCommGroupType :=
  by
  intro E H M _ _ _ _ _ I x
  exact inferInstanceAs (NormedAddCommGroup E)

set_option linter.checkUnivs false in
def tangentNormedSpaceType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) (x : M),
    @NormedSpace ℝ (TangentSpace I x) _ (tangentNormedAddCommGroupValue I x).toSeminormedAddCommGroup

noncomputable def tangentNormedSpaceValue : tangentNormedSpaceType :=
  by
  intro E H M _ _ _ _ _ I x
  exact inferInstanceAs (NormedSpace ℝ E)

def tangentNorm_topologyType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) (x : M),
    (tangentNormedAddCommGroupValue I x).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (TangentSpace I x))

/-- The actual chart derivative at any point of the chart source is a continuous linear
isomorphism from the full tangent fiber, also at points on the boundary. -/
def chartDerivative_isInvertibleType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] {x y : M}, y ∈ (extChartAt I x).source →
    (mvfderiv I (extChartAt I x) y).IsInvertible

def sameSmoothStructure_iff_maximalAtlas_eqType : Prop :=
  ∀ {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (M : Type*) [t : TopologicalSpace M]
    (c d : ChartedSpace H M) (I : ModelWithCorners ℝ E H)
    [@IsManifold ℝ _ E _ _ H _ I ∞ M t c] [@IsManifold ℝ _ E _ _ H _ I ∞ M t d],
    SameSmoothStructure I I M c d ↔
      @IsManifold.maximalAtlas ℝ _ E _ _ H _ I ∞ M t c =
        @IsManifold.maximalAtlas ℝ _ E _ _ H _ I ∞ M t d

end Specs.GeoEleven.Manifolds
