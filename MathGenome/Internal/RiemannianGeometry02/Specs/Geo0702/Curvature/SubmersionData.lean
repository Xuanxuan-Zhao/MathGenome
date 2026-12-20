import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConnectionForms
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.DistributionTests
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Specs.Geo0702.Curvature.SubmersionData

open _root_.SmoothManifolds (differential tangent_dimension manifoldContDiffAt_comp)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.DistributionData
open _root_.SmoothManifolds.DistributionTests (bundle_local_extension)
open _root_.SmoothManifolds.DistributionTests.LocalBracketWork
open P202.MetricData
open scoped Topology

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N}

/-- The vertical tangent space is the kernel of the intrinsic differential. -/
def verticalSpaceValue (hf : IsSmoothMap S T f) (p : M) : Submodule ℝ (TangentSpace S p) :=
  LinearMap.ker (differential S T f hf p)

/-- The horizontal tangent space is orthogonal to the vertical tangent space. -/
def horizontalSpaceValue (g : RiemannianMetric S) (hf : IsSmoothMap S T f) (p : M) :
    Submodule ℝ (TangentSpace S p) :=
  (pairing g p).orthogonal (verticalSpaceValue hf p)

/-- Smooth submersions preserve the metric on horizontal vectors. -/
def riemannianSubmersionValue (g : RiemannianMetric S) (h : RiemannianMetric T)
    (f : M → N) : Prop :=
  ∃ hf : IsSmoothMap S T f,
    (∀ p, Function.Surjective (differential S T f hf p)) ∧
      ∀ (p : M) (v w : horizontalSpaceValue g hf p),
        pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) =
          pairing g p v w

theorem vertical_horizontal_isCompl (g : RiemannianMetric S) (hf : IsSmoothMap S T f)
    (p : M) : IsCompl (verticalSpaceValue hf p) (horizontalSpaceValue g hf p) := by
  letI : FiniteDimensional ℝ (TangentSpace S p) := (tangent_dimension S p).1
  have hSymm : (pairing g p).IsSymm := ⟨g.symmetric p⟩
  change IsCompl (verticalSpaceValue hf p) ((pairing g p).orthogonal (verticalSpaceValue hf p))
  refine @LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate (TangentSpace S p) ℝ
    _ _ _ _ (pairing g p) (verticalSpaceValue hf p) hSymm.isRefl ?_
  constructor
  · intro v hv
    by_contra hne
    exact (g.positive p v (fun h => hne (Subtype.ext h))).ne' (hv v)
  · intro v hv
    by_contra hne
    exact (g.positive p v (fun h => hne (Subtype.ext h))).ne' (hv v)

/-- Orthogonal projection onto the vertical space. -/
noncomputable def verticalProjectionValue (g : RiemannianMetric S)
    (hf : IsSmoothMap S T f) (p : M) : TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
  @Submodule.projection ℝ _ (TangentSpace S p) _ _ (verticalSpaceValue hf p) (horizontalSpaceValue g hf p) (vertical_horizontal_isCompl g hf p)

/-- Orthogonal projection onto the horizontal space. -/
noncomputable def horizontalProjectionValue (g : RiemannianMetric S)
    (hf : IsSmoothMap S T f) (p : M) : TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
  @Submodule.projection ℝ _ (TangentSpace S p) _ _ (horizontalSpaceValue g hf p) (verticalSpaceValue hf p) (vertical_horizontal_isCompl g hf p).symm

/-- A tangent section represented by ambient values, smooth on its open domain. -/
def localFieldValue (S : SmoothManifold n .euclidean M) (U : TopologicalSpace.Opens M) : Type u :=
  {X : (p : M) → TangentSpace S p // IsLocalField (tangentStructure S) U X}

/-- A local smooth horizontal field is a basic lift when it is related to the
local base field on its entire domain. -/
def basicHorizontalLiftValue (g : RiemannianMetric S) (hf : IsSmoothMap S T f)
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X : localFieldValue S U) (X₀ : localFieldValue T V) : Prop :=
  Set.MapsTo f U V ∧ ∀ p ∈ U,
    X.val p ∈ horizontalSpaceValue g hf p ∧
      differential S T f hf p (X.val p) = X₀.val (f p)

/-- A local smooth field has a representative in the connection's field space
on a neighborhood of each point of its domain. -/
theorem localField_extension {U : TopologicalSpace.Opens M} (X : localFieldValue S U)
    (p : M) (hp : p ∈ U) :
    ∃ Y : P202.ConnectionData.Field S, ∀ᶠ q in 𝓝 p, Y.val q = X.val q := by
  let B := tangentStructure S
  let R := tangentRealization S
  letI := B.topology
  letI := R.space.topology
  obtain ⟨Y, hY, he⟩ := bundle_local_extension R.space.bundle U U.isOpen X.val
    (fun q hq => manifoldContDiffAt_comp B.manifold.smoothStructure.property.1.1
      (X.property q hq) (R.smooth_from_original _)) p hp
  exact ⟨⟨Y, hY⟩, he⟩

private theorem localBracket_exists {U : TopologicalSpace.Opens M} (X Y : localFieldValue S U) :
    ∃ Z : (p : M) → TangentSpace S p,
      IsLocalField (tangentStructure S) U Z ∧
      HasLocalBracket (tangentStructure S) U X.val Y.val Z ∧
      ∀ W, HasLocalBracket (tangentStructure S) U X.val Y.val W →
        ∀ p ∈ U, W p = Z p := by
  apply localBracket_exists_of_global_extension U U.isOpen X.val Y.val
  · intro p hp
    obtain ⟨W, hW⟩ := localField_extension X p hp
    exact ⟨P202.ConnectionData.originalField S W, hW⟩
  · intro p hp
    obtain ⟨W, hW⟩ := localField_extension Y p hp
    exact ⟨P202.ConnectionData.originalField S W, hW⟩

/-- The coordinate Lie bracket, with values determined everywhere on the domain. -/
noncomputable def localBracketValue {U : TopologicalSpace.Opens M} (X Y : localFieldValue S U) :
    localFieldValue S U :=
  ⟨Classical.choose (localBracket_exists X Y), (Classical.choose_spec (localBracket_exists X Y)).1⟩

/-- The half-vertical bracket used in the horizontal curvature formula. -/
noncomputable def oneillAValue (g : RiemannianMetric S) (hf : IsSmoothMap S T f)
    {U : TopologicalSpace.Opens M} (X Y : localFieldValue S U) (p : U) : TangentSpace S p :=
  (1 / 2 : ℝ) • verticalProjectionValue g hf p ((localBracketValue X Y).val p)

theorem localBracket_spec {U : TopologicalSpace.Opens M} (X Y : localFieldValue S U) :
    HasLocalBracket (tangentStructure S) U X.val Y.val (localBracketValue X Y).val :=
  (Classical.choose_spec (localBracket_exists X Y)).2.1

def verticalSpaceType := type_of% (@verticalSpaceValue)
def horizontalSpaceType := type_of% (@horizontalSpaceValue)
def riemannianSubmersionType := type_of% (@riemannianSubmersionValue)
def verticalProjectionType := type_of% (@verticalProjectionValue)
def horizontalProjectionType := type_of% (@horizontalProjectionValue)
def localFieldType := type_of% (@localFieldValue)
def basicHorizontalLiftType := type_of% (@basicHorizontalLiftValue)
def localBracketType := type_of% (@localBracketValue)
def oneillAType := type_of% (@oneillAValue)

end Specs.Geo0702.Curvature.SubmersionData
