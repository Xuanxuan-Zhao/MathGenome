import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PowerSeries.Derivative

open scoped Polynomial PowerSeries BigOperators

namespace Specs.OrdinaryV89.ApPolynomialEuler

universe u v

variable {K : Type u} {R : Type v} [Field K]

/-- Polynomials of bounded degree are determined by finitely many coefficients. -/
theorem finite_degree_bound [Finite K] (d : ℕ) :
    Set.Finite {f : K[X] | f.natDegree ≤ d} := by
  let S := {f : K[X] | f.natDegree ≤ d}
  let : Finite S :=
    Finite.of_injective (fun f : S => fun i : Fin (d + 1) => f.val.coeff i) (by
      intro f g h
      apply Subtype.ext
      ext i
      by_cases hi : i < d + 1
      · exact congrFun h ⟨i, hi⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (f.prop.trans_lt (by omega)),
            Polynomial.coeff_eq_zero_of_natDegree_lt (g.prop.trans_lt (by omega))])
  exact Set.toFinite S

/-- The monic polynomials of exactly degree `d`. -/
noncomputable def monicDegree [Finite K] (d : ℕ) : Finset K[X] :=
  (Set.Finite.subset (finite_degree_bound (K := K) d)
    (show {f : K[X] | f.Monic ∧ f.natDegree = d} ⊆ {f | f.natDegree ≤ d}
      from fun _ hf => hf.2.le)).toFinset

/-- The monic irreducibles that can contribute in degrees up to `d`. -/
noncomputable def irreduciblesThrough [Finite K] (d : ℕ) : Finset K[X] :=
  (Set.Finite.subset (finite_degree_bound (K := K) d)
    (show {f : K[X] | f.Monic ∧ Irreducible f ∧ f.natDegree ≤ d} ⊆ {f | f.natDegree ≤ d}
      from fun _ hf => hf.2.2)).toFinset

def MultiplicativeWeight [CommSemiring R] (w : K[X] → R) : Prop :=
  w 1 = 1 ∧ ∀ f g, f.Monic → g.Monic → IsCoprime f g → w (f * g) = w f * w g

def CompletelyMultiplicativeWeight [CommSemiring R] (w : K[X] → R) : Prop :=
  w 1 = 1 ∧ ∀ f g, f.Monic → g.Monic → w (f * g) = w f * w g

/-- The series with one term `w (P ^ a) z ^ (a * P.natDegree)` for each exponent `a`.
For irreducible `P`, its degree is positive, so at most one such term contributes. -/
noncomputable def localFactor [CommSemiring R] (w : K[X] → R) (P : K[X]) : R⟦X⟧ :=
  PowerSeries.mk fun d => if P.natDegree ∣ d then w (P ^ (d / P.natDegree)) else 0

noncomputable def degreeSeries [Finite K] [CommSemiring R] (w : K[X] → R) : R⟦X⟧ :=
  PowerSeries.mk fun d => ∑ f ∈ monicDegree d, w f

/-- Every coefficient of the local factor is given by a finite sum over prime powers. -/
def LocalFactorExpansion : Prop :=
  ∀ {K : Type u} [Field K] {R : Type v} [CommSemiring R]
    (w : K[X] → R) (P : K[X]), Irreducible P →
    ∀ d N : ℕ, d ≤ N →
      PowerSeries.coeff d (localFactor w P) =
        PowerSeries.coeff d (∑ a ∈ Finset.range (N + 1),
          PowerSeries.monomial (a * P.natDegree) (w (P ^ a)))

/-- Coefficientwise Euler expansion, stable under adjoining any further monic irreducibles. -/
def EulerExpansion : Prop :=
  ∀ {K : Type u} [Field K] [Finite K] {R : Type v} [CommSemiring R]
    (w : K[X] → R), MultiplicativeWeight w →
    ∀ (d : ℕ) (s : Finset K[X]), irreduciblesThrough d ⊆ s →
      (∀ P ∈ s, P.Monic ∧ Irreducible P) →
      PowerSeries.coeff d (∏ P ∈ s, localFactor w P) = PowerSeries.coeff d (degreeSeries w)

/-- The power series derivative is the differentiated coefficient series. -/
def TermwiseDifferentiation : Prop :=
  ∀ {K : Type u} [Field K] [Finite K] {R : Type v} [CommSemiring R]
    (w : K[X] → R) (d : ℕ),
    PowerSeries.coeff d (PowerSeries.derivative (degreeSeries w)) =
      (∑ f ∈ monicDegree (d + 1), w f) * (d + 1)

/-- The formal product rule in degree `d` uses factors through degree `d+1`. -/
def EulerProductRule : Prop := by
  classical
  exact ∀ {K : Type u} [Field K] [Finite K] {R : Type v} [CommSemiring R]
    (w : K[X] → R), MultiplicativeWeight w →
    ∀ (d : ℕ) (s : Finset K[X]), irreduciblesThrough (d + 1) ⊆ s →
      (∀ P ∈ s, P.Monic ∧ Irreducible P) →
      PowerSeries.coeff d (PowerSeries.derivative (degreeSeries w)) =
        PowerSeries.coeff d (∑ P ∈ s,
          (∏ Q ∈ s.erase P, localFactor w Q) * PowerSeries.derivative (localFactor w P))

/-- For complete multiplicativity the local series is the inverse of `1 - w(P) z^deg P`. -/
def GeometricFactor : Prop :=
  ∀ {K : Type u} [Field K] [Finite K] {R : Type v} [CommRing R]
    (w : K[X] → R), CompletelyMultiplicativeWeight w →
    ∀ P, P.Monic → Irreducible P →
      localFactor w P * (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree) = 1

end Specs.OrdinaryV89.ApPolynomialEuler
