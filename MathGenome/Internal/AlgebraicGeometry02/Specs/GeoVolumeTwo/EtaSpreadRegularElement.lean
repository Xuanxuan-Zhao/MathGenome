import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct
universe u

def Specs.GeoVolumeTwo.spreadRegularElement : Prop :=
  ∀ (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    [IsDomain (FractionRing R ⊗[R] A)] (t : A),
    (1 : FractionRing R) ⊗ₜ[R] t ≠ 0 →
    ∃ s : R, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L],
      algebraMap R L s ≠ 0 → Nontrivial (L ⊗[R] A) ∧
      Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L)
        (IsScalarTower.toAlgHom R A (Localization.Away t)))
