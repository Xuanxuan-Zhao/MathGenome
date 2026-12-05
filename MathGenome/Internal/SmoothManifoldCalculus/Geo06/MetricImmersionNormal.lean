import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MetricImmersionNormal
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothOrthogonalSplitting

/-! The smooth metric complement realizes the normal quotient of an immersion. -/

set_option autoImplicit false

namespace Geo06.MetricImmersionNormal

universe u

theorem metric_normal : Specs.Geo06.MetricImmersionNormal.metric_normalType.{u} := by
  intro m n N M _ _ T S i hi himm
  refine ⟨ImmersionNormalBundle.exists_normal T S i hi himm, fun R g => ?_⟩
  letI := R.ambientRealization.space.topology
  letI := R.pullback.space.topology
  let B := R.pullback.space.bundle
  let K := fun p => LinearMap.range (R.differential p)
  obtain ⟨W, _, _, restriction⟩ :=
    SmoothOrthogonalSplitting.orthogonal_splitting.{u,u,u,u,u} B g K m R.image_smooth
  exact ⟨W.complement_smooth, W.complementary, W.right, W.right_inclusion,
    restriction R.quotient⟩

end Geo06.MetricImmersionNormal
