import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineFiberProducts
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! Arbitrary base change for the shared relative differential sheaf. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open scoped TensorProduct

universe u

namespace Specs.SchemeFoundations.BaseChangeDifferentials

/-- The pullback comparison on differentials of sections, using the pullback
adjunction unit to view each differential as a section of the pullback. -/
def PreservesDifferential {X X' S S' : Scheme.{u}} (f : X ⟶ S)
    (g : X' ⟶ X) (f' : X' ⟶ S')
    (k : (Scheme.Modules.pullback g).obj (relativeDifferentials f) ⟶
      relativeDifferentials f') : Prop :=
  ∀ (U : X.Opens) (b : Γ(X, U)),
    k.app (g ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (relativeDifferentials f)).app U ((relativeDifferential f).d b)) =
      (relativeDifferential f').d (g.app U b)

/-- For every cartesian square, the comparison respecting the differential
of pulled-back sections is an isomorphism. -/
def base_change : Prop :=
  ∀ {X X' S S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {i : S' ⟶ S}, IsPullback g f' f i →
    ∃ e : (Scheme.Modules.pullback g).obj (relativeDifferentials f) ≅
        relativeDifferentials f',
      PreservesDifferential f g f' e.hom

/-- On the affine fibre product defined by the tensor product, the scalar
extension comparison sends a pure tensor with a differential to the new
differential multiplied by its coefficient. -/
def affine_tensor_comparison : Prop :=
  ∀ {A B A' : CommRingCat.{u}} (f : A ⟶ B) (i : A ⟶ A'),
    letI : Algebra A B := f.hom.toAlgebra
    letI : Algebra A A' := i.hom.toAlgebra
    let B' := B ⊗[A] A'
    letI : Algebra A' B' := Algebra.TensorProduct.rightAlgebra
    ∃ e : B' ⊗[B] KaehlerDifferential A B ≃ₗ[B'] KaehlerDifferential A' B',
      ∀ (c : B') (b : B),
        e (c ⊗ₜ[B] KaehlerDifferential.D A B b) =
          c • KaehlerDifferential.D A' B' (algebraMap B B' b)

end Specs.SchemeFoundations.BaseChangeDifferentials
