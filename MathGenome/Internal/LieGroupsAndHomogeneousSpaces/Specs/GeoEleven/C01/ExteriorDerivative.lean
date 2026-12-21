import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Forms

open Set Filter
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.ExteriorDerivative

open Specs.GeoEleven.Forms

/-- In every extended chart, the coefficients of the intrinsic derivative
are the within exterior derivative of the original coefficients. -/
def coefficients_exteriorDerivativeType : Prop :=
  ∀ {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {q : ℕ}
    {η : FormValue (M := M) I q V}
    (a : M) (z : E),
  IsSmoothValue I η → z ∈ (extChartAt I a).target →
  coefficientsValue I (exteriorDerivativeValue I η) a z =
    extDerivWithin (coefficientsValue I η a) (extChartAt I a).target z

/-- Any differentiable extension of the coefficient germ gives the same
exterior derivative in that chart. -/
def coefficients_exteriorDerivative_extensionType : Prop :=
  ∀ {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {q : ℕ}
    {η : FormValue (M := M) I q V}
    (a : M) (z : E) {g : E → E [⋀^Fin q]→L[ℝ] V},
  IsSmoothValue I η → z ∈ (extChartAt I a).target →
  DifferentiableAt ℝ g z →
  g =ᶠ[𝓝[(extChartAt I a).target] z] coefficientsValue I η a →
  coefficientsValue I (exteriorDerivativeValue I η) a z = extDeriv g z

def isSmooth_exteriorDerivativeType : Prop :=
  ∀ {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {q : ℕ}
    {η : FormValue (M := M) I q V},
  IsSmoothValue I η → IsSmoothValue I (exteriorDerivativeValue I η)

def exteriorDerivative_exteriorDerivativeType : Prop :=
  ∀ {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {q : ℕ}
    {η : FormValue (M := M) I q V},
  IsSmoothValue I η → exteriorDerivativeValue I (exteriorDerivativeValue I η) = fun _ => 0

def exteriorDerivative_pullbackType : Prop :=
  ∀ {E F H K M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ}
    {f : M → N} {η : FormValue (M := N) J q V},
  ContMDiff I J ∞ f → IsSmoothValue J η →
  exteriorDerivativeValue I (pullbackValue I J f η) =
    pullbackValue I J f (exteriorDerivativeValue J η)

def pullback_idType : Prop :=
  ∀ {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {q : ℕ}
    (η : FormValue (M := M) I q V),
  pullbackValue I I (id : M → M) η = η

def pullback_compType : Prop :=
  ∀ {E F G H K L M N P V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace L P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {D : ModelWithCorners ℝ G L} [IsManifold I ∞ M] [IsManifold J ∞ N]
    [IsManifold D ∞ P] {q : ℕ}
    {f : M → N} {g : N → P} (η : FormValue (M := P) D q V),
  MDifferentiable I J f → MDifferentiable J D g →
  pullbackValue I D (g ∘ f) η = pullbackValue I J f (pullbackValue J D g η)

end Specs.GeoEleven.ExteriorDerivative
