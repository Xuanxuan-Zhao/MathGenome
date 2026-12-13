import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct
universe u

namespace Specs.GeoVolumeTwo.EtaGenericIntegral

/-- For the affine smooth family Spec A → Spec R, test geometric integrality
by all field-valued points. The injective structure maps are exactly those
lying over the generic point. The conclusion gives a dense principal open D(r). -/
def genericIntegral : Prop :=
  ∀ (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A],
    (∀ (K : Type u) [Field K] [Algebra R K],
      Function.Injective (algebraMap R K) → IsDomain (K ⊗[R] A)) →
    ∃ r : R, r ≠ 0 ∧ ∀ (K : Type u) [Field K] [Algebra R K],
      algebraMap R K r ≠ 0 → IsDomain (K ⊗[R] A)

end Specs.GeoVolumeTwo.EtaGenericIntegral
