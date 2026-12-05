import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldChartNullSets
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses

/-! Sharp finite-regularity Sard for the projection argument in GEO-06 C06.06. -/

namespace Specs.Geo06.FiniteRegularitySard

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldMapClasses (IsSubmersionAtValue)
open Specs.Geo06.ManifoldChartNullSets (NullInChartsValue)
open MeasureTheory Set

universe u v

/-- Critical values on an open Euclidean domain at the sharp finite order. -/
def euclidean_sardType : Prop :=
  ∀ {d a r : ℕ} {U : Set (Euclidean d)} {f : Euclidean d → Euclidean a},
    d - a + 1 ≤ r → IsOpen U → ContDiffOn ℝ r f U →
    volume (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0

/-- In lower source dimension the entire image of a C¹ map is null. -/
def euclidean_image_null_of_ltType : Prop :=
  ∀ {d a : ℕ} {U : Set (Euclidean d)} {f : Euclidean d → Euclidean a},
    d < a → IsOpen U → ContDiffOn ℝ 1 f U → volume (f '' U) = 0

/-- Critical values, tested by the full tangent differential, are null in the
given target charts. Either endpoint may use the half-space model. -/
def manifold_sardType : Prop :=
  ∀ {d a r : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    {A : Set (ModelChart d k M)} {B : Set (ModelChart a l N)} {f : M → N},
    d - a + 1 ≤ r → IsContDiffAtlas r A → IsContDiffAtlas r B →
    ManifoldContDiff r A B f →
    NullInChartsValue B (f '' {p | ¬ IsSubmersionAtValue A B f p})

/-- In lower source dimension the whole manifold image is chart-null. -/
def manifold_image_null_of_ltType : Prop :=
  ∀ {d a : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    {A : Set (ModelChart d k M)} {B : Set (ModelChart a l N)} {f : M → N},
    d < a → IsContDiffAtlas 1 A → IsContDiffAtlas 1 B → ManifoldContDiff 1 A B f →
    NullInChartsValue B (Set.range f)

end Specs.Geo06.FiniteRegularitySard
