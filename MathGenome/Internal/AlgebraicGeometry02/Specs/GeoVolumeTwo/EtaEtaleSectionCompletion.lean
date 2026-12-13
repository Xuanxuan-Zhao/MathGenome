import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RingHom.Etale

universe u

def Specs.GeoVolumeTwo.etaEtaleSectionCompletion : Prop :=
  ∀ {D B : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing B] [Algebra D B] [IsNoetherianRing B]
    (r : B →ₐ[D] D) (g : MvPolynomial Unit D →ₐ[D] B),
    g.toRingHom.Etale → r (g (MvPolynomial.X ())) = 0 →
    ∃ e : AdicCompletion (RingHom.ker r) B ≃ₐ[D] PowerSeries D,
      PowerSeries.constantCoeff.comp (e.toRingEquiv.toRingHom.comp (algebraMap B _)) =
        r.toRingHom
