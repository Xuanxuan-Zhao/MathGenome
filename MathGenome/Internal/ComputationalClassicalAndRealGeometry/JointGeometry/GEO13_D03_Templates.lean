import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Templates

/-! Finite coefficient templates for bounded sign certificates. -/

namespace JointGeometry.GEO13_D03_Templates

open MvPolynomial
open scoped BigOperators

variable {A R : Type*} {n B m : ℕ}

abbrev SizeLE {R : Type*} [CommSemiring R] {n ng nh nu nf : ℕ}
    (c : Specs.JointGeometry.GEO02.SignCertificateData R n ng nh nu nf) (B : ℕ) : Prop :=
  Specs.JointGeometry.GEO13_D03_Templates.SizeLE c B

abbrev HasBoundedCertificate {A R : Type*} [CommRing A] [CommRing R] {n ng nh nu nf : ℕ}
    (S : Specs.JointGeometry.GEO02.SignSystem A n ng nh nu nf)
    (φ : A →+* R) (B : ℕ) : Prop :=
  Specs.JointGeometry.GEO13_D03_Templates.HasBoundedCertificate S φ B

abbrev BoundedMonomial := Specs.JointGeometry.GEO13_D03_Templates.BoundedMonomial

abbrev exponent (e : BoundedMonomial n B) : Fin n →₀ ℕ :=
  Specs.JointGeometry.GEO13_D03_Templates.exponent e

abbrev CoefficientArray := Specs.JointGeometry.GEO13_D03_Templates.CoefficientArray

noncomputable abbrev polynomialOfCoefficients {A : Type*} [CommSemiring A] {n B : ℕ}
    (a : CoefficientArray A n B) : MvPolynomial (Fin n) A :=
  Specs.JointGeometry.GEO13_D03_Templates.polynomialOfCoefficients a

noncomputable abbrev coefficientsOfPolynomial {A : Type*} [CommSemiring A] {n : ℕ}
    (p : MvPolynomial (Fin n) A) (B : ℕ) : CoefficientArray A n B :=
  Specs.JointGeometry.GEO13_D03_Templates.coefficientsOfPolynomial p B

noncomputable abbrev specializePolynomial {A R : Type*} [CommSemiring A] [CommSemiring R]
    {m n B : ℕ} (φ : A →+* R) (x : Fin m → R)
    (a : CoefficientArray (MvPolynomial (Fin m) A) n B) : MvPolynomial (Fin n) R :=
  Specs.JointGeometry.GEO13_D03_Templates.specializePolynomial φ x a

private theorem exponent_injective :
    Function.Injective (exponent : BoundedMonomial n B → (Fin n →₀ ℕ)) := by
  intro e f h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrArg (fun d : Fin n →₀ ℕ => d i) h)

private theorem exponent_degree_le (e : BoundedMonomial n B) :
    (exponent e).sum (fun _ k => k) ≤ B := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact e.property

private theorem exists_exponent_of_degree_le (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ k => k) ≤ B) :
    ∃ e : BoundedMonomial n B, exponent e = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
  have coordinate_le (i : Fin n) : d i ≤ B :=
    (Finset.single_le_sum (f := fun j => d j) (fun j _ => Nat.zero_le (d j))
      (Finset.mem_univ i)).trans hd
  let e : BoundedMonomial n B :=
    ⟨fun i => ⟨d i, Nat.lt_succ_of_le (coordinate_le i)⟩, hd⟩
  exact ⟨e, Finsupp.ext fun _ => rfl⟩

private theorem coeff_at_exponent [CommSemiring A] (a : CoefficientArray A n B)
    (e : BoundedMonomial n B) :
    (polynomialOfCoefficients a).coeff (exponent e) = a e := by
  classical
  simp [Specs.JointGeometry.GEO13_D03_Templates.polynomialOfCoefficients, coeff_monomial,
    exponent_injective.eq_iff]

private theorem coeff_outside_exponents [CommSemiring A] (a : CoefficientArray A n B)
    (d : Fin n →₀ ℕ) (h : ¬ ∃ e : BoundedMonomial n B, exponent e = d) :
    (polynomialOfCoefficients a).coeff d = 0 := by
  classical
  change (∑ e : BoundedMonomial n B, monomial (exponent e) (a e)).coeff d = 0
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  have he : exponent e ≠ d := fun he => h ⟨e, he⟩
  simp [coeff_monomial, he]

theorem totalDegree_polynomialOfCoefficients_le {A : Type*} [CommSemiring A] {n B : ℕ}
    (a : CoefficientArray A n B) : (polynomialOfCoefficients a).totalDegree ≤ B := by
  apply Finset.sup_le
  intro d hd
  have ⟨e, he⟩ : ∃ e : BoundedMonomial n B, exponent e = d := by
    by_contra h
    exact (mem_support_iff.mp hd) (coeff_outside_exponents a d h)
  rw [← he]
  exact exponent_degree_le e

theorem coefficientsOfPolynomial_polynomialOfCoefficients {A : Type*} [CommSemiring A] {n B : ℕ}
    (a : CoefficientArray A n B) :
    coefficientsOfPolynomial (polynomialOfCoefficients a) B = a :=
  funext (coeff_at_exponent a)

theorem polynomialOfCoefficients_coefficientsOfPolynomial {A : Type*} [CommSemiring A] {n B : ℕ}
    (p : MvPolynomial (Fin n) A) (hp : p.totalDegree ≤ B) :
    polynomialOfCoefficients (coefficientsOfPolynomial p B) = p := by
  ext d
  by_cases h : ∃ e : BoundedMonomial n B, exponent e = d
  · obtain ⟨e, rfl⟩ := h
    exact coeff_at_exponent _ _
  · rw [coeff_outside_exponents _ _ h]
    by_contra hcoeff
    have hd : d ∈ p.support := mem_support_iff.mpr (Ne.symm hcoeff)
    exact h (exists_exponent_of_degree_le d ((le_totalDegree hd).trans hp))

@[simp] theorem polynomialOfCoefficients_zero {A : Type*} [CommSemiring A] {n B : ℕ} :
    polynomialOfCoefficients (0 : CoefficientArray A n B) = 0 := by
  simp [Specs.JointGeometry.GEO13_D03_Templates.polynomialOfCoefficients]

theorem map_polynomialOfCoefficients {A R : Type*} [CommSemiring A] [CommSemiring R]
    {n B : ℕ}
    (φ : A →+* R) (a : CoefficientArray A n B) :
    MvPolynomial.map φ (polynomialOfCoefficients a) =
      polynomialOfCoefficients (fun e => φ (a e)) := by
  simp [Specs.JointGeometry.GEO13_D03_Templates.polynomialOfCoefficients, map_monomial]

theorem map_eval₂Hom_polynomialOfCoefficients {A R : Type*} [CommSemiring A] [CommSemiring R]
    {m n B : ℕ}
    (φ : A →+* R) (x : Fin m → R)
    (a : CoefficientArray (MvPolynomial (Fin m) A) n B) :
    MvPolynomial.map (eval₂Hom φ x) (polynomialOfCoefficients a) = specializePolynomial φ x a :=
  map_polynomialOfCoefficients (eval₂Hom φ x) a

end JointGeometry.GEO13_D03_Templates
