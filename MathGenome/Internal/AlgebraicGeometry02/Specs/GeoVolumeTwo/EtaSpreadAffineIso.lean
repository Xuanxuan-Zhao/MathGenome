import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Noetherian.Basic

open scoped TensorProduct
universe u

def Specs.GeoVolumeTwo.etaSpreadAffineIso : Prop :=
  ∀ (R B C : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    [CommRing C] [Algebra R C] [Algebra.FiniteType R C],
    Nonempty ((FractionRing R ⊗[R] B) ≃ₐ[FractionRing R] (FractionRing R ⊗[R] C)) →
    ∃ s : R, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L], algebraMap R L s ≠ 0 →
      Nonempty ((L ⊗[R] B) ≃ₐ[L] (L ⊗[R] C))
