import Mathlib.FieldTheory.Minpoly.Field

open Polynomial

namespace JointFoundations.FND01

theorem aeval_transport {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a))
    (x : E) (p : F[X]) :
    aeval (h x) (p.map σ.toRingHom) = h (aeval x p) := by
  have comm : (algebraMap F' E').comp σ.toRingHom =
      h.toRingHom.comp (algebraMap F E) := RingHom.ext fun a => (compat a).symm
  rw [aeval_def, eval₂_map, comm, aeval_def]
  exact (hom_eval₂ p (algebraMap F E) h.toRingHom x).symm

theorem isAlgebraic_transport_iff {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a))
    (x : E) :
    IsAlgebraic F' (h x) ↔ IsAlgebraic F x := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective σ.toRingHom σ.surjective p
    refine ⟨q, (Polynomial.map_ne_zero_iff σ.toRingHom.injective).mp hp, h.injective ?_⟩
    rw [← aeval_transport σ h compat, he, map_zero]
  · rintro ⟨p, hp, he⟩
    refine ⟨p.map σ.toRingHom, (Polynomial.map_ne_zero_iff σ.toRingHom.injective).mpr hp, ?_⟩
    rw [aeval_transport σ h compat, he, map_zero]

theorem minpoly_transport {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a))
    (x : E) (hx : IsAlgebraic F x) :
    minpoly F' (h x) = (minpoly F x).map σ.toRingHom := by
  have hm := (minpoly.monic hx.isIntegral).map σ.toRingHom
  have hm' := minpoly.monic ((isAlgebraic_transport_iff σ h compat x).mpr hx).isIntegral
  have hd : minpoly F' (h x) ∣ (minpoly F x).map σ.toRingHom := by
    apply minpoly.dvd
    rw [aeval_transport σ h compat, minpoly.aeval, map_zero]
  refine eq_of_monic_of_dvd_of_natDegree_le hm hm' ?_ (natDegree_le_of_dvd hd hm.ne_zero)
  obtain ⟨q, hq⟩ := Polynomial.map_surjective σ.toRingHom σ.surjective (minpoly F' (h x))
  rw [← hq]
  apply Polynomial.map_dvd
  apply minpoly.dvd
  apply h.injective
  rw [← aeval_transport σ h compat, hq, minpoly.aeval, map_zero]

end JointFoundations.FND01
