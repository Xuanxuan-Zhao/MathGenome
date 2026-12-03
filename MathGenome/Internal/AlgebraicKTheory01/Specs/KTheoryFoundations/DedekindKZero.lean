import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.SteinitzDecomposition
import Mathlib.RingTheory.PicardGroup

noncomputable section

open MulOpposite
open scoped TensorProduct nonZeroDivisors
open _root_.Specs.KTheoryFoundations.SteinitzDecomposition

namespace KTheoryFoundations.Specs.DedekindKZero

universe u v w

variable {R : Type u} [CommRing R]

/-- A right module over a commutative ring, viewed as a left module by (r m = m r). -/
abbrev leftModule (P : FiniteProjective.{u,v} R) : Module R P.obj :=
  Module.compHom P.obj (RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)

/-- A finite projective left module over a commutative ring, viewed as a right module. -/
def asRight (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : FiniteProjective.{u,v} R :=
  letI : Module Rᵐᵒᵖ M := Module.compHom M ((RingEquiv.toOpposite R).symm : Rᵐᵒᵖ →+* R)
  haveI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
  let e : LinearEquiv (RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)
      (σ' := ((RingEquiv.toOpposite R).symm : Rᵐᵒᵖ →+* R)) M M :=
    { AddEquiv.refl M with map_smul' := fun _ _ => rfl }
  ⟨ModuleCat.of Rᵐᵒᵖ M, Module.Finite.of_surjective e.toLinearMap e.surjective,
    Module.Projective.of_equiv (σ' := ((RingEquiv.toOpposite R).symm : Rᵐᵒᵖ →+* R)) e⟩

def DeterminantInvertible : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDedekindDomain R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
    Module.Invertible R (determinant R (FractionRing R) M)

def DeterminantProd : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDedekindDomain R]
    (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N],
    Nonempty (determinant R (FractionRing R) (M × N) ≃ₗ[R]
      (determinant R (FractionRing R) M ⊗[R] determinant R (FractionRing R) N))

def RankDeterminant : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDedekindDomain R],
    ∃ e : KZero R ≃+ ℤ × Additive (CommRing.Pic R),
      (∀ P : FiniteProjective.{u,v} R,
        letI := leftModule P
        ∃ h : Module.Invertible R (determinant R (FractionRing R) P.obj),
          letI := h
          e (KZero.of P) =
            (↑(genericRank R (FractionRing R) P.obj),
              Additive.ofMul (CommRing.Pic.mk R (determinant R (FractionRing R) P.obj)))) ∧
      (∀ (a : ℤ) (L : CommRing.Pic R),
        e.symm (a, Additive.ofMul L) =
          a • KZero.freeClass R + KZero.of (asRight L) - KZero.freeClass R)

def IdealClassComparison : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDedekindDomain R],
    ∃ e : ((FractionalIdeal R⁰ (FractionRing R))ˣ ⧸
        (toPrincipalIdeal R (FractionRing R)).range) ≃* CommRing.Pic R,
      ∀ I : (FractionalIdeal R⁰ (FractionRing R))ˣ,
        ∃ h : Module.Invertible R (↑(I : FractionalIdeal R⁰ (FractionRing R)) :
          Submodule R (FractionRing R)),
          letI := h
          e (QuotientGroup.mk' _ I) =
            CommRing.Pic.mk R (↑(I : FractionalIdeal R⁰ (FractionRing R)) :
              Submodule R (FractionRing R))

end KTheoryFoundations.Specs.DedekindKZero
