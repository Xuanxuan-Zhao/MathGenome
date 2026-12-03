import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.TensorProduct.Finite

/-! The tensor product and multiplication on the projective Grothendieck group. -/

noncomputable section

universe u v w

namespace KTheoryFoundations.Specs

open MulOpposite
open scoped TensorProduct

variable {R : Type u} [CommRing R]

theorem toOppositeInvPair (R : Type u) [CommRing R] :
    RingHomInvPair (RingEquiv.toOpposite R).toRingHom (RingEquiv.toOpposite R).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)

theorem fromOppositeInvPair (R : Type u) [CommRing R] :
    RingHomInvPair (RingEquiv.toOpposite R).symm.toRingHom (RingEquiv.toOpposite R).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)

attribute [local instance] toOppositeInvPair fromOppositeInvPair

/-- A right module over a commutative ring, viewed as a left module by the same action. -/
abbrev commutativeModule (P : FiniteProjective.{u,v} R) : Module R P.obj :=
  Module.compHom P.obj (RingEquiv.toOpposite R).toRingHom

/-- Tensor product in the right-module model. The opposite ring is commutative. -/
abbrev tensor (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R) :
    FiniteProjective.{u,max v w} R :=
  letI : Module.Finite Rᵐᵒᵖ P.obj := P.property.1
  letI : Module.Projective Rᵐᵒᵖ P.obj := P.property.2
  letI : Module.Finite Rᵐᵒᵖ Q.obj := Q.property.1
  letI : Module.Projective Rᵐᵒᵖ Q.obj := Q.property.2
  ⟨ModuleCat.of Rᵐᵒᵖ (P.obj ⊗[Rᵐᵒᵖ] Q.obj), inferInstance, inferInstance⟩

set_option linter.checkUnivs false in
def CommutativeModuleType :=
  ∀ {R : Type u} [CommRing R] (P : FiniteProjective.{u,v} R), Module R P.obj

set_option linter.checkUnivs false in
def TensorType :=
  ∀ {R : Type u} [CommRing R],
    FiniteProjective.{u,v} R → FiniteProjective.{u,w} R → FiniteProjective.{u,max v w} R

/-- The transported left action is the original right action. -/
def CommutativeModuleSMul : Prop :=
  ∀ {R : Type u} [CommRing R] (P : FiniteProjective.{u,v} R) (r : R) (x : P.obj),
    letI := commutativeModule P
    r • x = op r • x

/-- The tensor over the opposite ring identifies with the usual tensor over R,
with the same pure tensors and scalars identified by unop. -/
def TensorComparison : Prop :=
  ∀ {R : Type u} [CommRing R] (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R),
    letI := commutativeModule P
    letI := commutativeModule Q
    ∃ e : (tensor P Q).obj ≃ₛₗ[(RingEquiv.toOpposite R).symm.toRingHom] (P.obj ⊗[R] Q.obj),
      ∀ (x : P.obj) (y : Q.obj), e (x ⊗ₜ[Rᵐᵒᵖ] y) = x ⊗ₜ[R] y

/-- The ring on the original additive group realizes the bilinear tensor product
and has unit the class of the regular right module. -/
def TensorRing : Prop :=
  ∀ (R : Type u) [CommRing R],
    ∃ (b : KZero R →+ KZero R →+ KZero R) (s : CommRing (KZero R)),
      s.toRing.toAddCommGroup = (inferInstance : AddCommGroup (KZero R)) ∧
      (∀ x y, s.mul x y = b x y) ∧
      s.one = KZero.of (KZero.regularModule R) ∧
      ∀ (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R),
        b (KZero.of P) (KZero.of Q) = KZero.of (tensor P Q)

end KTheoryFoundations.Specs
