import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.SubmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.TorsionAndMetric

set_option autoImplicit false

namespace Geo0702.SubmersionData

open Specs.Geo0702.Curvature.SubmersionData
open SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open SmoothManifolds.DistributionData SmoothManifolds.DistributionTests.LocalBracketWork
open P202.MetricData P202.ConnectionData
open scoped Topology

universe u

abbrev verticalSpace := @verticalSpaceValue
abbrev horizontalSpace := @horizontalSpaceValue
abbrev IsRiemannianSubmersion := @riemannianSubmersionValue
noncomputable abbrev verticalProjection := @verticalProjectionValue
noncomputable abbrev horizontalProjection := @horizontalProjectionValue
abbrev LocalTangentField := @localFieldValue
abbrev IsBasicHorizontalLift := @basicHorizontalLiftValue
noncomputable abbrev localLieBracket := @localBracketValue
noncomputable abbrev oneillA := @oneillAValue

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N}

theorem verticalProjection_mem (g : RiemannianMetric S) (hf : IsSmoothMap S T f)
    (p : M) (v : TangentSpace S p) : verticalProjection g hf p v ∈ verticalSpace hf p :=
  Submodule.projection_apply_mem (R := ℝ) (E := TangentSpace S p)
    (vertical_horizontal_isCompl g hf p) v

theorem horizontalProjection_mem (g : RiemannianMetric S) (hf : IsSmoothMap S T f)
    (p : M) (v : TangentSpace S p) : horizontalProjection g hf p v ∈ horizontalSpace g hf p :=
  Submodule.projection_apply_mem (R := ℝ) (E := TangentSpace S p)
    (vertical_horizontal_isCompl g hf p).symm v

theorem verticalProjection_add_horizontalProjection (g : RiemannianMetric S)
    (hf : IsSmoothMap S T f) (p : M) (v : TangentSpace S p) :
    verticalProjection g hf p v + horizontalProjection g hf p v = v :=
  Submodule.projection_add_projection_eq_self (R := ℝ) (E := TangentSpace S p)
    (vertical_horizontal_isCompl g hf p) v

/-- At a submersion point the horizontal differential is a linear equivalence. -/
noncomputable def horizontalDifferentialEquiv (g : RiemannianMetric S)
    (hf : IsSmoothMap S T f) (p : M)
    (hsurj : Function.Surjective (differential S T f hf p)) :
    horizontalSpace g hf p ≃ₗ[ℝ] TangentSpace T (f p) := by
  let D := differential S T f hf p
  let H := horizontalSpace g hf p
  refine LinearEquiv.ofBijective (D.comp H.subtype) ⟨?_, ?_⟩
  · intro v w hvw
    change D v.val = D w.val at hvw
    have hVert : v.val - w.val ∈ verticalSpace hf p := by
      change D (v.val - w.val) = 0
      rw [LinearMap.map_sub (R := ℝ) (S := ℝ) (M := TangentSpace S p)
        (M₂ := TangentSpace T (f p)) D, hvw, sub_self]
    have hHoriz : v.val - w.val ∈ horizontalSpace g hf p :=
      Submodule.sub_mem (R := ℝ) (M := TangentSpace S p) H v.property w.property
    have hzero := (Submodule.disjoint_def (R := ℝ) (M := TangentSpace S p)).mp
      (vertical_horizontal_isCompl g hf p).disjoint _ hVert hHoriz
    exact Subtype.ext (sub_eq_zero.mp hzero)
  · intro w
    obtain ⟨v, hv⟩ := hsurj w
    refine ⟨⟨horizontalProjection g hf p v, horizontalProjection_mem g hf p v⟩, ?_⟩
    change D (horizontalProjection g hf p v) = w
    have hzero : D (verticalProjection g hf p v) = 0 := verticalProjection_mem g hf p v
    have hsum := congrArg D (verticalProjection_add_horizontalProjection g hf p v)
    rw [map_add, hzero, zero_add] at hsum
    exact hsum.trans hv

theorem localTangentField_exists_representative {U : TopologicalSpace.Opens M}
    (X : LocalTangentField S U) (p : M) (hp : p ∈ U) :
    ∃ Y : Field S, ∀ᶠ q in 𝓝 p, Y.val q = X.val q :=
  localField_extension X p hp

/-- The local coordinate bracket agrees with the bracket used by the connection
whenever the global representatives have the same germs. -/
theorem localLieBracket_eq_of_eventuallyEq {U : TopologicalSpace.Opens M}
    (X Y : LocalTangentField S U) (p : M) (hp : p ∈ U) (X' Y' : Field S)
    (hX : ∀ᶠ q in 𝓝 p, X'.val q = X.val q) (hY : ∀ᶠ q in 𝓝 p, Y'.val q = Y.val q) :
    (localLieBracket X Y).val p = (P202.TorsionMetricData.bracket X' Y').val p := by
  let B := tangentStructure S
  let b := P202.TorsionMetricData.originalBracket (S := S)
  have hb : SmoothManifolds.LieBracketData.BracketOperation b :=
    (Classical.choose_spec (SmoothManifolds.LieBrackets.bracket_exists S B)).1
  have hcoords := SmoothManifolds.LieBrackets.bracket_coordinates S B b hb
    (originalField S X') (originalField S Y')
  have hGlobal : HasLocalBracket B {p} X'.val Y'.val (P202.TorsionMetricData.bracket X' Y').val :=
    ⟨fun e he q _ hqe => hcoords.1 e he q hqe,
      fun e he q _ hqe => hcoords.2 e he q hqe⟩
  have hLocal := localBracket_congr hGlobal
    (X' := X.val) (Y' := Y.val) (Z' := (P202.TorsionMetricData.bracket X' Y').val)
    (by intro q hq; obtain rfl : q = p := hq; exact hX)
    (by intro q hq; obtain rfl : q = p := hq; exact hY)
    (fun _ _ => rfl)
  exact bracket_point_unique (localBracket_spec X Y) hLocal hp rfl

end Geo0702.SubmersionData
