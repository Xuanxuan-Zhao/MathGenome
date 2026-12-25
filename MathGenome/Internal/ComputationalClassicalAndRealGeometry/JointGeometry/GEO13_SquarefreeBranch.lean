import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SquarefreeBranch
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.Tactic.Ring

namespace JointGeometry

open Polynomial UniqueFactorizationMonoid
open scoped nonZeroDivisors

private theorem clearPolynomialDenominators {A : Type*} [CommRing A] [IsDomain A]
    (p : Polynomial (FractionRing A)) :
    ∃ (d : A) (q : Polynomial A), d ≠ 0 ∧
      q.map (algebraMap A (FractionRing A)) = C (algebraMap A (FractionRing A) d) * p := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples A⁰ p.support p.coeff
  have h := (lifts_iff_coeff_lifts (f := algebraMap A (FractionRing A))
    (C (algebraMap A (FractionRing A) (d : A)) * p)).2 (fun j => by
      rw [coeff_C_mul]
      by_cases hj : j ∈ p.support
      · obtain ⟨c, hc⟩ := hd j hj
        exact ⟨c, by simpa only [Algebra.smul_def] using hc⟩
      · rw [notMem_support_iff.mp hj, mul_zero]
        exact ⟨0, map_zero _⟩)
  obtain ⟨q, hq⟩ := (mem_lifts _).1 h
  exact ⟨d, q, nonZeroDivisors.coe_ne_zero d, hq⟩

private theorem clearDivisibility {A : Type*} [CommRing A] [IsDomain A]
    {p q : Polynomial A}
    (h : p.map (algebraMap A (FractionRing A)) ∣ q.map (algebraMap A (FractionRing A))) :
    ∃ (d : A) (r : Polynomial A), d ≠ 0 ∧ C d * q = p * r := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨d, r, hd, hr⟩ := clearPolynomialDenominators s
  refine ⟨d, r, hd, Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A)) ?_⟩
  simp only [Polynomial.map_mul, Polynomial.map_C, hs, hr]
  ring

private theorem clearBezout {A : Type*} [CommRing A] [IsDomain A]
    {q : Polynomial A} (h : (q.map (algebraMap A (FractionRing A))).Separable) :
    ∃ (d : A) (u v : Polynomial A), d ≠ 0 ∧ u * q + v * q.derivative = C d := by
  let f := algebraMap A (FractionRing A)
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨e, u, he, hu⟩ := clearPolynomialDenominators s
  obtain ⟨g, v, hg, hv⟩ := clearPolynomialDenominators t
  refine ⟨e * g, C g * u, C e * v, mul_ne_zero he hg, ?_⟩
  apply Polynomial.map_injective f (IsFractionRing.injective A (FractionRing A))
  change s * q.map f + t * (q.map f).derivative = 1 at hst
  change u.map f = C (f e) * s at hu
  change v.map f = C (f g) * t at hv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, hv,
    ← derivative_map q f, f.map_mul]
  calc
    _ = (C (f e) * C (f g)) * (s * q.map f + t * (q.map f).derivative) := by ring
    _ = _ := by rw [hst, mul_one, C_mul]

private theorem existsSeparableSpecialization {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    (P : Polynomial A) (hP : P ≠ 0) (hdeg : 0 < P.natDegree) :
    ∃ (Q : Polynomial A) (b : A), b ≠ 0 ∧ 0 < Q.natDegree ∧
      ∀ (K : Type) [Field K] (ev : A →+* K), ev b ≠ 0 →
        (P.map ev).natDegree = P.natDegree ∧
        (Q.map ev).natDegree = Q.natDegree ∧
        (Q.map ev).Separable ∧
        ∀ z : K, (P.map ev).eval z = 0 ↔ (Q.map ev).eval z = 0 := by
  classical
  let f := algebraMap A (FractionRing A)
  have hf : Function.Injective f := IsFractionRing.injective A (FractionRing A)
  let p := P.map f
  let r := radical p
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff hf).2 hP
  have hpd : 0 < p.natDegree := by simpa only [p, natDegree_map_eq_of_injective hf] using hdeg
  have hrp : r ∣ p := radical_dvd_self
  obtain ⟨m, hm⟩ := exists_dvd_radical_self_pow hp
  have hrd : 0 < r.natDegree := by
    by_contra! hz
    have hrc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
    have hru : IsUnit r := hrc.symm ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h
      exact radical_ne_zero (by simpa [h] using hrc)))
    exact (not_isUnit_of_natDegree_pos p hpd) (isUnit_of_dvd_unit hm (hru.pow m))
  have hrs : r.Separable := PerfectField.separable_iff_squarefree.mpr squarefree_radical
  obtain ⟨a, Q, ha, hQ⟩ := clearPolynomialDenominators r
  have hfa : f a ≠ 0 := fun h => ha (hf (h.trans (map_zero f).symm))
  have hQd : 0 < Q.natDegree := by
    rw [← natDegree_map_eq_of_injective hf, hQ, natDegree_C_mul hfa]
    exact hrd
  have hassoc : Associated r (Q.map f) := by
    rw [hQ]
    exact (associated_unit_mul_left r (C (f a)) (isUnit_C.mpr hfa.isUnit)).symm
  obtain ⟨d, D, hd, hD⟩ := clearDivisibility (p := Q) (q := P) (hassoc.dvd_iff_dvd_left.mp hrp)
  have hpow : p ∣ (Q ^ m).map f := by
    rw [Polynomial.map_pow]
    exact hassoc.pow_pow.dvd_iff_dvd_right.mp hm
  obtain ⟨e, E, he, hE⟩ := clearDivisibility (p := P) (q := Q ^ m) hpow
  obtain ⟨s, U, V, hs, hUV⟩ := clearBezout (q := Q) (hassoc.separable hrs)
  have hPl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hQl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro heq
    simp [heq] at hQd)
  refine ⟨Q, d * e * s * P.leadingCoeff * Q.leadingCoeff, by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd he) hs) hPl) hQl,
    hQd, ?_⟩
  intro K _ ev hb
  simp only [map_mul, mul_ne_zero_iff] at hb
  obtain ⟨⟨⟨⟨hde, hee⟩, hse⟩, hPle⟩, hQle⟩ := hb
  refine ⟨natDegree_map_of_leadingCoeff_ne_zero ev hPle,
    natDegree_map_of_leadingCoeff_ne_zero ev hQle, ?_, ?_⟩
  · have h := congrArg (Polynomial.map ev) hUV
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← derivative_map Q ev] at h
    rw [separable_def']
    refine ⟨C (ev s)⁻¹ * U.map ev, C (ev s)⁻¹ * V.map ev, ?_⟩
    calc
      _ = C (ev s)⁻¹ * (U.map ev * Q.map ev + V.map ev * (Q.map ev).derivative) := by ring
      _ = 1 := by rw [h, ← C_mul, inv_mul_cancel₀ hse, C_1]
  · intro z
    have h1 := congrArg ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom ev)) hD
    have h2 := congrArg ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom ev)) hE
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, coe_evalRingHom, eval_mul, eval_pow,
      eval_C] at h1 h2
    constructor
    · intro hz
      rw [hz, zero_mul] at h2
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left hee)
    · intro hz
      rw [hz, zero_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hde

/-- A polynomial equation in the last variable admits a separable replacement
on the complement of a single exceptional polynomial in the parameters. -/
theorem squarefreeBranch : Specs.squarefreeBranch := by
  intro n P hP hdeg
  obtain ⟨Q, b, hb, hQ, h⟩ := existsSeparableSpecialization P hP hdeg
  exact ⟨Q, b, hb, hQ, fun K _ i x => h K (MvPolynomial.eval₂Hom i x)⟩

end JointGeometry
