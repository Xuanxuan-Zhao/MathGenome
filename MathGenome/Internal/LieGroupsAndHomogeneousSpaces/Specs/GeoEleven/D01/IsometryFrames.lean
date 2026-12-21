import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs
import Mathlib.Topology.CompactOpen

open scoped ContDiff Manifold

namespace Specs.GeoEleven.IsometryFrames

open _root_.GeoEleven
open RiemannianDefs

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

section Isometries

variable [IsManifold I ∞ M]

/-- The carrier of the group of smooth Riemannian self-isometries. -/
abbrev isometryGroupValue (g : RiemannianMetricData (M := M) I) :=
  RiemannianIsometryValue g g

/-- The underlying continuous self-map, in the compact-open mapping space. -/
def isometryContinuousMapValue {g : RiemannianMetricData (M := M) I}
    (f : isometryGroupValue g) : C(M, M) :=
  ⟨f.val, f.val.continuous⟩

/-- The topology induced by the inclusion into the compact-open mapping space. -/
abbrev isometryCompactOpenTopologyValue (g : RiemannianMetricData (M := M) I) :
    TopologicalSpace (isometryGroupValue g) :=
  TopologicalSpace.induced isometryContinuousMapValue inferInstance

/-- The group operations are identity, composition (left factor applied last),
and inverse of the underlying diffeomorphisms. -/
def isometryGroupOperationsProp (g : RiemannianMetricData (M := M) I) : Prop :=
  ∃ G : Group (isometryGroupValue g),
    letI := G
    (1 : isometryGroupValue g).val = Diffeomorph.refl I M ∞ ∧
    (∀ f h : isometryGroupValue g, (f * h).val = h.val.trans f.val) ∧
    ∀ f : isometryGroupValue g, (f⁻¹).val = f.val.symm

end Isometries

/-- A frame at a point is a continuous linear equivalence from the model
space onto that point's tangent space. -/
abbrev linearFrameAtValue (I : ModelWithCorners ℝ E H) (p : M) :=
  E ≃L[ℝ] TangentSpace I p

/-- The full frame bundle as a dependent sum over the base points. -/
abbrev linearFrameBundleValue (I : ModelWithCorners ℝ E H) :=
  Σ p : M, linearFrameAtValue I p

section FrameMaps

variable [IsManifold I ∞ M]

/-- Send a frame forward by postcomposing it with the derivative. -/
noncomputable def diffeomorphFrameLiftValue (f : Diffeomorph I I M M ∞)
    (v : linearFrameBundleValue (M := M) I) : linearFrameBundleValue (M := M) I :=
  ⟨f v.1, v.2.trans (f.mfderivToContinuousLinearEquiv (by simp) v.1)⟩

/-- A Riemannian self-isometry lifts to a map on the full frame bundle. -/
noncomputable def isometryFrameLiftValue {g : RiemannianMetricData (M := M) I}
    (f : isometryGroupValue g) : linearFrameBundleValue (M := M) I → linearFrameBundleValue (M := M) I :=
  diffeomorphFrameLiftValue f.val

/-- The map j at a chosen frame u sends f to the frame df at p applied to u. -/
noncomputable def isometryFrameEvaluationValue {g : RiemannianMetricData (M := M) I}
    {p : M} (u : linearFrameAtValue I p) (f : isometryGroupValue g) :
    linearFrameBundleValue (M := M) I :=
  isometryFrameLiftValue f ⟨p, u⟩

/-- Lifting an isometry preserves the Gram form on the model space.
In particular, a frame orthonormal for a chosen inner product is sent
to a frame orthonormal for the same inner product. -/
def isometryFrameLift_preservesGramProp (g : RiemannianMetricData (M := M) I) : Prop :=
  ∀ (f : isometryGroupValue g) (v : linearFrameBundleValue (M := M) I) (a b : E),
    let w := isometryFrameLiftValue f v
    g.inner w.1 (w.2 a) (w.2 b) = g.inner v.1 (v.2 a) (v.2 b)

end FrameMaps

universe uE uM uH

set_option linter.checkUnivs false in
abbrev isometryGroupType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M],
    RiemannianMetricData (M := M) I → Type uM

set_option linter.checkUnivs false in
abbrev isometryContinuousMapType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : RiemannianMetricData (M := M) I}, isometryGroupValue g → C(M, M)

set_option linter.checkUnivs false in
abbrev isometryCompactOpenTopologyType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    (g : RiemannianMetricData (M := M) I), TopologicalSpace (isometryGroupValue g)

set_option linter.checkUnivs false in
abbrev linearFrameAtType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H), M → Type uE

set_option linter.checkUnivs false in
abbrev linearFrameBundleType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H), Type (max uM uE)

set_option linter.checkUnivs false in
abbrev diffeomorphFrameLiftType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H},
    Diffeomorph I I M M ∞ → linearFrameBundleValue (M := M) I → linearFrameBundleValue (M := M) I

set_option linter.checkUnivs false in
abbrev isometryFrameLiftType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : RiemannianMetricData (M := M) I},
    isometryGroupValue (I := I) g → linearFrameBundleValue (M := M) I → linearFrameBundleValue (M := M) I

set_option linter.checkUnivs false in
abbrev isometryFrameEvaluationType : Type _ :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : RiemannianMetricData (M := M) I} {p : M},
    linearFrameAtValue I p → isometryGroupValue (I := I) g → linearFrameBundleValue (M := M) I

set_option linter.checkUnivs false in
abbrev isometryGroupOperationsType : Prop :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    (g : RiemannianMetricData (M := M) I), isometryGroupOperationsProp g

set_option linter.checkUnivs false in
abbrev isometryFrameLift_preservesGramType : Prop :=
  ∀ {E : Type uE} {M : Type uM} {H : Type uH}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    (g : RiemannianMetricData (M := M) I), isometryFrameLift_preservesGramProp g

end Specs.GeoEleven.IsometryFrames
