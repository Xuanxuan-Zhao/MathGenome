import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Gram
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MonomialCount
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_Weighted
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

namespace JointGeometry.BoundedGram

open MvPolynomial MonomialCount WeightedPSD

noncomputable section

private theorem exponent_sum {n : ℕ} (d : Fin n →₀ ℕ) :
    d.sum (fun _ e => e) = exponentDegree (fun i => d i) := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem coefficientDegree {A : Type*} [CommSemiring A] {n B : ℕ}
    (c : Index n B → A) : (ofCoefficients c).totalDegree ≤ B := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_monomial_le _ _).trans ?_
  change (exponent i).sum (fun _ e => e) ≤ B
  rw [exponent_sum]
  exact (memExponentsUpTo _ _ _).mp i.property

private theorem exponent_injective {n B : ℕ} :
    Function.Injective (exponent : Index n B → Fin n →₀ ℕ) :=
  fun _ _ h => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem coefficientExpansion {A : Type*} [CommSemiring A] {n B : ℕ}
    (p : MvPolynomial (Fin n) A) (hp : p.totalDegree ≤ B) :
    ofCoefficients (fun i : Index n B => p.coeff (exponent i)) = p := by
  classical
  ext d
  rw [ofCoefficients, coeff_sum]
  by_cases hd : d ∈ p.support
  · let i : Index n B := ⟨fun j => d j, (memExponentsUpTo _ _ _).mpr (by
      rw [← exponent_sum]
      exact (le_totalDegree hd).trans hp)⟩
    have hi : exponent i = d := Finsupp.equivFunOnFinite.symm_apply_apply d
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      have hne : exponent j ≠ d := fun h => hj (exponent_injective (h.trans hi.symm))
      simp [coeff_monomial, hne]
    · simp
  · have hz : p.coeff d = 0 := notMem_support_iff.mp hd
    rw [hz]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : exponent i = d
    · simp [h, hz]
    · simp [coeff_monomial, h]

private theorem ofCoefficients_eq_sum {A : Type*} [CommSemiring A] {n B : ℕ}
    (c : Index n B → A) :
    ofCoefficients c = ∑ i, C (c i) * basisMonomial A i := by
  simp [ofCoefficients, basisMonomial, C_mul_monomial]

private theorem quadratic_gram {A : Type*} [CommRing A] {n B m : ℕ}
    (z : Fin m → Index n B → A) (x : Index n B → A) :
    quadratic (gramMatrix z) x = ∑ k, (∑ i, z k i * x i) ^ 2 := by
  simp only [quadratic, gramMatrix, pow_two, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, ∑ k, (z k i * x i) * (z k j * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl
    _ = ∑ i, ∑ k, ∑ j, (z k i * x i) * (z k j * x j) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, (z k i * x i) * (z k j * x j) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem map_gramMatrix {A S : Type*} [CommRing A] [CommRing S]
    (f : A →+* S) {n B m : ℕ} (z : Fin m → Index n B → A) :
    (gramMatrix z).map f = gramMatrix (fun k i => f (z k i)) := by
  ext i j
  simp [gramMatrix, map_sum]

theorem gramIdentity {A : Type*} [CommRing A] {n B m : ℕ}
    (z : Fin m → Index n B → A) :
    gramPolynomial (gramMatrix z) = ∑ k, ofCoefficients (z k) ^ 2 := by
  simp_rw [gramPolynomial, map_gramMatrix, quadratic_gram, ofCoefficients_eq_sum]

theorem gramSpecialization : Specs.JointGeometry.BoundedGram.GramSpecialization := by
  intro A S _ _ f n B m z
  have h (k : Fin m) :
      map f (ofCoefficients (z k)) = ofCoefficients (fun i => f (z k i)) := by
    simp [ofCoefficients, map_sum]
  refine ⟨map_gramMatrix f z, h, ?_, gramIdentity _⟩
  rw [gramIdentity, gramIdentity]
  simp only [map_sum, map_pow, h]

private theorem eval_gramPolynomial {A : Type*} [CommRing A] {n B : ℕ}
    (Q : Matrix (Index n B) (Index n B) A) (x : Fin n → A) :
    eval x (gramPolynomial Q) = quadratic Q (fun i => eval x (basisMonomial A i)) := by
  simp [gramPolynomial, quadratic, map_sum, map_mul, Matrix.map_apply]

theorem compressSquares : Specs.JointGeometry.BoundedGram.CompressSquares := by
  intro R _ _ _ _ n B m p hp
  let z (k : Fin m) (i : Index n B) : R := (p k).coeff (exponent i)
  have hpoly (k : Fin m) : ofCoefficients (z k) = p k :=
    coefficientExpansion (p k) (hp k)
  have hs : (gramMatrix z).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [gramMatrix, mul_comm]
  have hpsd : Nonnegative (gramMatrix z) := by
    intro x
    rw [quadratic_gram]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨c, hw, hc⟩ := (finiteDecomposition hs).mp hpsd
  have hroot (k : Fin (Fintype.card (Index n B))) : ∃ r : R, c.1 k = r ^ 2 := by
    obtain ⟨r, hr⟩ := IsSquare.of_nonneg (hw k)
    exact ⟨r, by simpa only [pow_two] using hr⟩
  choose r hr using hroot
  let q (k : Fin (Fintype.card (Index n B))) :=
    ofCoefficients (fun i => r k * c.2 k i)
  have hdegree (k : Fin (Fintype.card (Index n B))) : (q k).totalDegree ≤ B :=
    coefficientDegree _
  have hq (x : Fin n → R) (k : Fin (Fintype.card (Index n B))) :
      eval x (q k) = r k * (∑ i, c.2 k i * eval x (basisMonomial R i)) := by
    simp [q, ofCoefficients_eq_sum, map_sum, map_mul, Finset.mul_sum, mul_assoc]
  have heq : (∑ k, p k ^ 2) = ∑ k, q k ^ 2 := by
    simp_rw [← hpoly]
    rw [← gramIdentity]
    apply MvPolynomial.funext
    intro x
    rw [eval_gramPolynomial, hc]
    simp only [map_sum, map_pow, hq, hr, mul_pow]
  have hcard : Fintype.card (Index n B) = Nat.choose (n + B) n :=
    (Fintype.card_coe _).trans (cardExponentsUpTo n B)
  rw [← hcard]
  exact ⟨q, hdegree, heq⟩

end

end JointGeometry.BoundedGram
