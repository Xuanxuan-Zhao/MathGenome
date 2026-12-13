import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgZero
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgSelf

open AlgebraicGeometry CategoryTheory DerivedFormalization
open Specs.DerivedFormalization.Affine.KoszulZeroLocus
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open GeoVolumeTwo

universe u
namespace Specs.GeoVolumeTwo.DAG03

open GeoVolumeTwo.DgZero in
/-- On a single atlas realizing the dual bundle and evaluation by s, the
resolved pullbacks descend, the augmentation computes the ordinary quotient,
and restriction to that quotient has zero differential. In the regular case
the same atlas contains a cover on which the augmentation resolves it. -/
def zeroLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k],
    ∃ (T : Specs.DerivedFormalization.Affine.Tensor.ModuleTensor.{u,u} k)
      (S : CoproductModel T) (F : ∀ r, PolynomialResolution (CommAlgCat.of k k) r),
    ∀ (X : SchemeOverRing k) (E : X.left.Modules), IsFiniteLocallyFree E →
    ∀ s : Γ(E, ⊤), ∃ A : Atlas X,
      Realizes A E s ∧
      (∃ D : Descent A, Nonempty (Diagram A D)) ∧
      (∀ i, (A.c i).comparison S (F (A.c i).r) ∧
        (A.c i).truncation ∧ (A.c i).restriction) ∧
      (LocalRegular (X := X) E s → Locally A fun C =>
        regular C ∧ QuasiIso (koszulCochainAugmentation C.a))

open GeoVolumeTwo.DgSelf in
/-- The affine Tor computation and its chart compatibility apply to every
choice of regular equations. The sheaf isomorphisms in all degrees come
from exterior powers of the unique degree-one boundary at each stalk. -/
def selfIntersection : Prop :=
  calculation.{u} ∧ comparison.{u} ∧
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i], localEquations i →
    Nonempty (Frames i) ∧
    ∀ F : Frames i,
      ∃ e : ∀ z, Reduced (F z) ≃ₗ[_ ⧸ J i z] (J i z).Cotangent,
        (∀ z, Boundary (F z) (e z) ∧ Graded (F z) (e z) ∧
          ∀ f, Boundary (F z) f → f = e z) ∧
        ∀ n, ∃ φ : (torSheaf i F n).obj ≅ (conormalSheaf i n).obj,
          ∀ (U : Z.Opens) (s : (torSheaf i F n).obj.obj (.op U)) (z : U),
            (φ.hom.app (.op U) s).val z =
              exteriorPower.map n (e z.val).toLinearMap (s.val z)

end Specs.GeoVolumeTwo.DAG03
