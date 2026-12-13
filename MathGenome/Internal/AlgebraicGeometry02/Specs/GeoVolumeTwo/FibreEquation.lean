import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Quotient

open IsLocalRing TensorProduct
universe u v w
namespace Specs.GeoVolumeTwo.FibreEquation

def conclusion (A : Type u) {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (f : B) : Prop :=
  IsSMulRegular B f ∧
  (∀ I : Ideal A, IsSMulRegular (B ⧸ I.map (algebraMap A B)) f) ∧
  Module.Flat A (B ⧸ Ideal.span {f})

def noetherian : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] (f : B),
    IsSMulRegular (B ⧸ (maximalIdeal A).map (algebraMap A B)) f → conclusion A f

/-- Take the local base at the image point and any affine chart of the fixed family.
The localization allows arbitrary germs, including equations on smaller opens. -/
def fixedChart : Prop :=
  ∀ (k : Type u) (C : Type v) (R : Type w) [CommRing k] [CommRing C] [CommRing R]
    [Algebra k C] [Algebra k R] [IsNoetherianRing k] [Algebra.FiniteType k C]
    [Module.Flat k C] [IsLocalRing R] (q : Ideal (R ⊗[k] C)) [q.IsPrime],
    q.comap (algebraMap R _) = maximalIdeal R →
    ∀ f : Localization.AtPrime q,
    IsSMulRegular (Localization.AtPrime q ⧸
      (maximalIdeal R).map (algebraMap R (Localization.AtPrime q))) f → conclusion R f

def smoothChart : Prop :=
  ∀ (A : Type u) (C : Type v) [CommRing A] [CommRing C] [Algebra A C]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra.Smooth A C]
    (q : Ideal C) [q.IsPrime], q.comap (algebraMap A C) = maximalIdeal A →
    ∀ f : Localization.AtPrime q,
    IsSMulRegular (Localization.AtPrime q ⧸
      (maximalIdeal A).map (algebraMap A (Localization.AtPrime q))) f → conclusion A f

def baseChange : Prop :=
  ∀ (A : Type u) (B : Type v) (T : Type w) [CommRing A] [CommRing B] [CommRing T]
    [Algebra A B] [Algebra A T] [Module.Flat A B] (f : B),
    IsSMulRegular B f → Module.Flat A (B ⧸ Ideal.span {f}) →
    conclusion T (1 ⊗ₜ[A] f : T ⊗[A] B)

end Specs.GeoVolumeTwo.FibreEquation
