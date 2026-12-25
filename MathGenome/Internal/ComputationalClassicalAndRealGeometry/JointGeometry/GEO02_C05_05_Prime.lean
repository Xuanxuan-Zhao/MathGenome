import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_05_Prime
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO02.GoodPrime

open Polynomial Specs.GEO02.GoodPrime nonZeroDivisors

def search : Specs.GEO02.GoodPrime.searchType :=
  Specs.GEO02.GoodPrime.search

theorem integerBezout : Specs.GEO02.GoodPrime.integerBezout := by
  intro f hf
  let q := f.map (Int.castRingHom ℚ)
  obtain ⟨s, t, hst⟩ := PerfectField.separable_iff_squarefree.mpr hf
  let u : Polynomial ℤ := IsLocalization.integerNormalization (ℤ⁰) s
  let v : Polynomial ℤ := IsLocalization.integerNormalization (ℤ⁰) t
  obtain ⟨b, hb, hbu⟩ := IsLocalization.integerNormalization_spec (ℤ⁰) s
  obtain ⟨d, hd, hdv⟩ := IsLocalization.integerNormalization_spec (ℤ⁰) t
  have hu : u.map (Int.castRingHom ℚ) = C (b : ℚ) * s := by
    simpa only [u, algebraMap_int_eq, ← Int.cast_smul_eq_zsmul ℚ,
      smul_eq_C_mul] using hbu
  have hv : v.map (Int.castRingHom ℚ) = C (d : ℚ) * t := by
    simpa only [v, algebraMap_int_eq, ← Int.cast_smul_eq_zsmul ℚ,
      smul_eq_C_mul] using hdv
  refine ⟨C d * u, C b * v, b * d, mul_ne_zero
    (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hd), ?_⟩
  apply Polynomial.map_injective (f := Int.castRingHom ℚ) Rat.intCast_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, map_C, map_C, map_C, hu, hv, ← derivative_map]
  change C (d : ℚ) * (C (b : ℚ) * s) * q +
    C (b : ℚ) * (C (d : ℚ) * t) * q.derivative = C ((b * d : ℤ) : ℚ)
  rw [Int.cast_mul, C_mul, ← mul_one (C (b : ℚ) * C (d : ℚ)), ← hst]
  ring

theorem avoidingGood : Specs.GEO02.GoodPrime.avoidingGood := by
  intro f u v c p heq hp hav
  let : Fact p.Prime := ⟨hp⟩
  have ha : ¬ (p : ℤ) ∣ f.leadingCoeff := fun hd => hav (dvd_mul_of_dvd_left hd _)
  have hc : ¬ (p : ℤ) ∣ c := fun hd => hav (dvd_mul_of_dvd_right hd _)
  let ρ := Int.castRingHom (ZMod p)
  have hρa : ρ f.leadingCoeff ≠ 0 :=
    fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hρc : ρ c ≠ 0 :=
    fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  refine ⟨hp, ha, degree_map_eq_of_leadingCoeff_ne_zero ρ hρa, Separable.squarefree ?_⟩
  have h := congrArg (Polynomial.map ρ) heq
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map] at h
  refine ⟨C (ρ c)⁻¹ * u.map ρ, C (ρ c)⁻¹ * v.map ρ, ?_⟩
  change C (ρ c)⁻¹ * u.map ρ * f.map ρ +
    C (ρ c)⁻¹ * v.map ρ * (f.map ρ).derivative = 1
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hρc, C_1]

private theorem coeff_toPolynomial (a : List ℤ) (n : ℕ) :
    (toPolynomial a).coeff n = a.getD n 0 := by
  by_cases hn : n < a.length
  · simp [toPolynomial, hn]
  · rw [toPolynomial, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hn),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hn)]
    rfl

private theorem toPolynomial_surjective : Function.Surjective toPolynomial := by
  intro f
  refine ⟨List.ofFn (fun i : Fin (f.natDegree + 1) => f.coeff i), ?_⟩
  ext i
  rw [coeff_toPolynomial, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hi : i < f.natDegree + 1
  · simp [hi]
  · simp [hi, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]

private theorem toPolynomial_natDegree_le (a : List ℤ) :
    (toPolynomial a).natDegree ≤ a.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun _ hi => ofFn_coeff_eq_zero_of_ge _ hi.le

private theorem coeff_certificate (f : Polynomial ℤ) (w : Certificate) (i : ℕ) :
    (toPolynomial w.1 * f + toPolynomial w.2.1 * f.derivative).coeff i =
      productCoeff (fun j => w.1.getD j 0) f.coeff i +
      productCoeff (fun j => w.2.1.getD j 0)
        (fun j => f.coeff (j + 1) * (j + 1 : ℕ)) i := by
  simp only [productCoeff, coeff_add, coeff_mul, coeff_toPolynomial, coeff_derivative, Nat.cast_add, Nat.cast_one]

private theorem test_iff (f : Polynomial ℤ) (w : Certificate) :
    test f w = true ↔
      w.2.2 ≠ 0 ∧ toPolynomial w.1 * f + toPolynomial w.2.1 * f.derivative = C w.2.2 := by
  unfold test
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hw⟩
    refine ⟨hc, ?_⟩
    ext i
    by_cases hi : i < testLength f w
    · rw [coeff_certificate, coeff_C]
      exact hw ⟨i, hi⟩
    · have h₁ := toPolynomial_natDegree_le w.1
      have h₂ := toPolynomial_natDegree_le w.2.1
      have hd : f.derivative.natDegree ≤ f.natDegree :=
        (natDegree_derivative_le f).trans (Nat.sub_le _ _)
      have hl := le_max_left w.1.length w.2.1.length
      have hr := le_max_right w.1.length w.2.1.length
      unfold testLength at hi
      have hu : (toPolynomial w.1 * f).natDegree < i :=
        natDegree_mul_le.trans_lt (by omega)
      have hv : (toPolynomial w.2.1 * f.derivative).natDegree < i :=
        natDegree_mul_le.trans_lt (by omega)
      have hi0 : i ≠ 0 := by omega
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt hu, coeff_eq_zero_of_natDegree_lt hv,
        coeff_C, ite_eq_right hi0, add_zero]
  · rintro ⟨hc, hw⟩
    refine ⟨hc, fun i => ?_⟩
    rw [← coeff_certificate, hw, coeff_C]

theorem terminates : Specs.GEO02.GoodPrime.terminates := by
  intro f _ _ _ hf
  obtain ⟨u, v, c, hc, huv⟩ := integerBezout f hf
  obtain ⟨us, rfl⟩ := toPolynomial_surjective u
  obtain ⟨vs, rfl⟩ := toPolynomial_surjective v
  let w : Certificate := (us, vs, c)
  have hw : test f w = true := (test_iff _ _).mpr ⟨hc, huv⟩
  refine ⟨Encodable.encode w, ?_⟩
  unfold candidate
  rw [Encodable.encodek, Option.filter_some, ite_eq_left hw]
  rfl

private theorem minFac_avoids (m : ℤ) (hm : m ≠ 0) :
    (m.natAbs + 1).minFac.Prime ∧ ¬ ((m.natAbs + 1).minFac : ℤ) ∣ m := by
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  let p := (m.natAbs + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  refine ⟨hp, fun h => hp.not_dvd_one ?_⟩
  have hd : p ∣ m.natAbs := Int.natCast_dvd.mp h
  exact (Nat.dvd_add_iff_right hd).mpr (Nat.minFac_dvd _)

theorem searchExact : Specs.GEO02.GoodPrime.searchExact := by
  intro f h ha
  let n := Nat.find (show ∃ n, (candidate f n).isSome = true from h)
  let w := (candidate f n).get (Nat.find_spec h)
  have hw : w ∈ candidate f n := (Option.some_get (Nat.find_spec h)).symm
  obtain ⟨hc, huv⟩ := (test_iff f w).mp (Option.mem_filter_iff.mp hw).2
  obtain ⟨hp, hav⟩ := minFac_avoids _ (mul_ne_zero ha hc)
  exact avoidingGood f _ _ _ _ huv hp hav

/-- The coefficient search is total on the inputs of the good-prime step. -/
def goodPrime (f : Polynomial ℤ) (hd : 0 < f.natDegree) (hp : f.IsPrimitive)
    (ha : 0 < f.leadingCoeff) (hf : Squarefree (f.map (Int.castRingHom ℚ))) : ℕ :=
  search f (terminates f hd hp ha hf)

theorem goodPrime_spec (f : Polynomial ℤ) (hd : 0 < f.natDegree) (hp : f.IsPrimitive)
    (ha : 0 < f.leadingCoeff) (hf : Squarefree (f.map (Int.castRingHom ℚ))) :
    Good f (goodPrime f hd hp ha hf) :=
  searchExact f (terminates f hd hp ha hf) (ne_of_gt ha)

end JointGeometry.GEO02.GoodPrime
