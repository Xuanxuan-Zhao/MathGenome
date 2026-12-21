import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Bundle Set
open scoped ContDiff Manifold

set_option linter.unusedVariables false

namespace GeoEleven

/-- A covariant bilinear form on each full tangent space. -/
abbrev TangentBilinearForm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) :=
  (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}

open ContinuousLinearMap in
/-- Precompose both arguments of a continuous bilinear form by the same linear map. -/
noncomputable def pullbackBilinear
    {V W : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [IsNormableSpace ℝ V] [IsNormableSpace ℝ W]
    (A : V →L[ℝ] W) (b : W →L[ℝ] W →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((b.comp A).flip.comp A).flip

/-- The bilinear coefficient map in the tangent trivialization centered at `p`.
Its values outside the base set of the trivialization are immaterial. -/
noncomputable def TangentBilinearForm.inFrame [IsManifold I 1 M]
    (b : TangentBilinearForm (M := M) I) (p x : M) : E →L[ℝ] E →L[ℝ] ℝ := by
  letI : IsNormableSpace ℝ (TangentSpace I x) := inferInstanceAs (IsNormableSpace ℝ E)
  exact pullbackBilinear (W := TangentSpace I x) ((trivializationAt E (TangentSpace I) p).symmL ℝ x) (b x)

/-- Smoothness in the canonical local tangent frames. -/
def TangentBilinearForm.Smooth [IsManifold I 1 M] (b : TangentBilinearForm (M := M) I) : Prop :=
  ∀ p, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (TangentBilinearForm.inFrame b p) p

/-- A smooth positive definite symmetric bilinear form on the tangent bundle.
The topology and smooth structure are the ones already given on the manifold. -/
structure RiemannianMetricData (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] where
  inner : TangentBilinearForm (M := M) I
  symm : ∀ x v w, inner x v w = inner x w v
  pos : ∀ x v, v ≠ 0 → 0 < inner x v v
  smooth : TangentBilinearForm.Smooth inner

end GeoEleven

namespace Specs.GeoEleven.RiemannianDefs

open _root_.GeoEleven

universe uE uH uM uF uK uN

set_option linter.checkUnivs false in
abbrev RiemannianMetricType : Type _ :=
  ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M], Type (max uE uM)

noncomputable def RiemannianMetricValue : RiemannianMetricType :=
  by
  intro E H M _ _ _ _ _ I _
  exact RiemannianMetricData (M := M) I

set_option linter.checkUnivs false in
abbrev pullbackTangentFormType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    (f : M → N) (b : TangentBilinearForm (M := N) J), TangentBilinearForm (M := M) I

noncomputable def pullbackTangentFormValue : pullbackTangentFormType :=
  by
  intro E H M _ _ _ _ _ I F K N _ _ _ _ _ J f b x
  letI : IsNormableSpace ℝ (TangentSpace I x) := inferInstanceAs (IsNormableSpace ℝ E)
  letI : IsNormableSpace ℝ (TangentSpace J (f x)) := inferInstanceAs (IsNormableSpace ℝ F)
  exact pullbackBilinear (V := TangentSpace I x) (W := TangentSpace J (f x)) (mfderiv I J f x) (b (f x))

set_option linter.checkUnivs false in
abbrev RiemannianIsometryType : Type _ :=
  ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {F : Type uF} {K : Type uK} {N : Type uN} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] (g : RiemannianMetricData (M := M) I) (h : RiemannianMetricData (M := N) J), Type (max uM uN)

noncomputable def RiemannianIsometryValue : RiemannianIsometryType :=
  by
  intro E H M _ _ _ _ _ I F K N _ _ _ _ _ J _ _ g h
  exact { f : Diffeomorph I J M N ∞ // pullbackTangentFormValue (I := I) (J := J) f h.inner = g.inner }

set_option linter.checkUnivs false in
abbrev IsLocalRiemannianIsometryOnType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] (g : RiemannianMetricData (M := M) I) (h : RiemannianMetricData (M := N) J) (f : M → N) (s : Set M), Prop

noncomputable def IsLocalRiemannianIsometryOnValue : IsLocalRiemannianIsometryOnType :=
  by
  intro E H M _ _ _ _ _ I F K N _ _ _ _ _ J _ _ g h f s
  exact IsLocalDiffeomorphOn I J ∞ f s ∧
    ∀ x ∈ s, pullbackTangentFormValue (I := I) (J := J) f h.inner x = g.inner x

set_option linter.checkUnivs false in
abbrev IsLocalRiemannianIsometryType : Type _ :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] (g : RiemannianMetricData (M := M) I) (h : RiemannianMetricData (M := N) J) (f : M → N), Prop

noncomputable def IsLocalRiemannianIsometryValue : IsLocalRiemannianIsometryType :=
  fun g h f => IsLocalRiemannianIsometryOnValue g h f univ

set_option linter.checkUnivs false in
abbrev pullbackTangentForm_smoothType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {f : M → N} (hf : ContMDiff I J ∞ f)
    {b : TangentBilinearForm (M := N) J} (hb : TangentBilinearForm.Smooth (I := J) b),
    TangentBilinearForm.Smooth (I := I) (pullbackTangentFormValue (I := I) (J := J) f b)

set_option linter.checkUnivs false in
abbrev exists_riemannianMetric_pullbackType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {f : M → N} (hf : SmoothImmersion I J f)
    (h : RiemannianMetricData (M := N) J), ∃ g : RiemannianMetricData (M := M) I, g.inner = pullbackTangentFormValue (I := I) (J := J) f h.inner

end Specs.GeoEleven.RiemannianDefs
