import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Basic

open scoped TensorProduct
universe u

namespace Specs.GeoVolumeTwo

def etaGenericChart : Prop :=
  ∀ (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A],
    (∀ (L : Type u) [Field L] [Algebra R L],
      Function.Injective (algebraMap R L) → IsDomain (L ⊗[R] A)) →
    ∃ (n : ℕ) (P : MvPolynomial (Fin n) R) (t : A)
      (g : MvPolynomial (Fin n) R ⧸ Ideal.span {P}),
      (1 : FractionRing R) ⊗ₜ[R] t ≠ 0 ∧
      (∀ (L : Type u) [Field L] (f : R →+* L), Function.Injective f →
        Irreducible (MvPolynomial.map f P)) ∧
      Nonempty ((FractionRing R ⊗[R] Localization.Away t) ≃ₐ[FractionRing R]
        (FractionRing R ⊗[R] Localization.Away g))

end Specs.GeoVolumeTwo
