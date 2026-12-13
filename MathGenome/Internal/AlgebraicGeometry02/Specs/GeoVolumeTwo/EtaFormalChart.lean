import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RingHom.FaithfullyFlat

open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFormalChart

variable {D : Type u} [CommRing D] [IsLocalRing D]

def DepthTwo (D : Type u) [CommRing D] [IsLocalRing D] : Prop :=
  ∃ a b : D, a ∈ maximalIdeal D ∧ b ∈ maximalIdeal D ∧
    RingTheory.Sequence.IsRegular D [a,b]

/-- A finite tower, each step finite free with field special fibre. -/
inductive Tower (D : Type u) [CommRing D] [IsLocalRing D] :
    (E : Type u) → [CommRing E] → [IsLocalRing E] → (D →+* E) → Prop
  | refl : Tower D D (RingHom.id D)
  | step {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
      {f : D →+* A} (h : Tower D A f) [Algebra A B] [Module.Finite A B] [Module.Free A B]
      (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
      Tower D B ((algebraMap A B).comp f)

def Change {E : Type u} [CommRing E] [IsLocalRing E] (f : D →+* E) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (g : D →+* A), Tower D A g ∧
    ∃ (B : Type u) (_ : CommRing B) (h : A →+* B), h.Etale ∧
      ∃ (p : Ideal B) (_ : p.IsPrime) (_ : Algebra B E),
        IsLocalization.AtPrime E p ∧ f = (algebraMap B E).comp (h.comp g)

/-- The section factors through an affine open. The contracted prime is
minimal in the special fibre and specializes to the section's closed value. -/
def Chart (X : SchemeOverRing D) (s : Spec (.of D) ⟶ X.left) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra D B)
    (j : Spec (.of B) ⟶ X.left) (r : B →ₐ[D] D),
    IsOpenImmersion j ∧ j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap D B)) ∧
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ j = s ∧
    ∃ e : AdicCompletion (RingHom.ker r) B ≃ₐ[D] PowerSeries D,
      let c := e.toRingEquiv.toRingHom.comp (algebraMap B _)
      let P := (maximalIdeal D).map (algebraMap D (PowerSeries D))
      PowerSeries.constantCoeff.comp c = r.toRingHom ∧ c.Flat ∧ P.IsPrime ∧
      P.comap c ∈ ((maximalIdeal D).map (algebraMap D B)).minimalPrimes ∧
      P.comap c ≤ (maximalIdeal D).comap r.toRingHom

end GeoVolumeTwo.EtaFormalChart

namespace Specs.GeoVolumeTwo.EtaFormalChart
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaFormalChart

def completionChart : Prop :=
  ∀ {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (s : Spec (.of D) ⟶ X.left), s ≫ X.hom = 𝟙 _ → Chart X s

def liftSection : Prop :=
  ∀ {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (x : X.left), X.hom x = closedPoint D → (X.hom.residueFieldMap x).hom.Finite →
    ∃ (E : Type u) (_ : CommRing E) (_ : IsLocalRing E) (_ : IsNoetherianRing E)
      (f : D →+* E) (s : Spec (.of E) ⟶ X.left),
      Change f ∧ IsLocalHom f ∧ f.FaithfullyFlat ∧
      s ≫ X.hom = Spec.map (CommRingCat.ofHom f) ∧ s (closedPoint E) = x ∧
      (∀ p : PrimeSpectrum E, PrimeSpectrum.comap f p = closedPoint D ↔ p = closedPoint E) ∧
      (DepthTwo D → DepthTwo E)

end Specs.GeoVolumeTwo.EtaFormalChart
