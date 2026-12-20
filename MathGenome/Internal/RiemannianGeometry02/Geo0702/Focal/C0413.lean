import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.C0413
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalKernel
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalTransfer
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.RauchLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.RauchScalar

set_option autoImplicit false

namespace Geo0702.Focal.C0413

open Specs.Geo0702.Focal.C0413

universe u

private theorem normalExponentialAtZero : NormalExponentialAtZero.{u} := by
  intro n m M N _ _ S T f g h D
  exact ⟨fun _ => rfl, NormalDifferential.exp_smooth D,
    NormalSplitting.splitting_exists D, NormalDifferential.exp_zero_differential D,
    NormalDifferential.exp_zero_local_diffeomorphism D⟩

theorem normalExponentialAndRauch : NormalExponentialAndRauch.{u} :=
  ⟨normalExponentialAtZero, FocalKernel.focal_kernel, FocalTransfer.noFocalTransfer,
    RauchLength.rauchLength, RauchLength.rauchLengthAtZero,
    RauchScalar.rauchScalar, RauchScalar.rauchScalarAtZero⟩

end Geo0702.Focal.C0413
