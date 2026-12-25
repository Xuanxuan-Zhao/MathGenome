import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_04_Projective
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02_C03_04

open Polynomial

open private actual_resultant_eq_zero_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_04_Projective

/-- The Sylvester determinant with the powers multiplying `f` in the first block. -/
noncomputable def sylvesterDet {A : Type*} [CommRing A]
    (f g : A[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) : A :=
  Specs.sylvesterDetValue f g m n hf hg

theorem coefficientMap_toMatrix {A : Type*} [CommRing A]
    (f g : A[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (Specs.coefficientMap f g m n hf hg).toMatrix
      (((degreeLT.basis A n).prod (degreeLT.basis A m)).reindex finSumFinEquiv)
      (degreeLT.basis A (n + m)) = g.sylvester f n m := by
  have hmap : Specs.coefficientMap f g m n hf hg = sylvesterMap g f hg hf := by
    apply LinearMap.ext
    intro ab
    apply Subtype.ext
    change ab.1.val * f + ab.2.val * g = g * ab.2.val + f * ab.1.val
    ac_rfl
  rw [hmap, toMatrix_sylvesterMap']

private theorem sylvesterDet_eq_resultant_swap {A : Type*} [CommRing A]
    (f g : A[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    sylvesterDet f g m n hf hg = g.resultant f n m := by
  unfold sylvesterDet Specs.sylvesterDetValue
  rw [coefficientMap_toMatrix]
  rfl

theorem sylvesterDet_eq_signed_resultant {A : Type*} [CommRing A]
    (f g : A[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    sylvesterDet f g m n hf hg = (-1) ^ (m * n) * f.resultant g m n := by
  rw [sylvesterDet_eq_resultant_swap, resultant_comm g f n m, Nat.mul_comm n m]

theorem sylvesterDet_specialization {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f g : A[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    sylvesterDet (f.map φ) (g.map φ) m n
      (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) =
      φ (sylvesterDet f g m n hf hg) := by
  simp only [sylvesterDet_eq_resultant_swap, resultant_map_map]

private theorem sylvesterDet_eq_zero_iff_resultant {K : Type*} [Field K]
    (f g : K[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    sylvesterDet f g m n hf hg = 0 ↔ f.resultant g m n = 0 := by
  rw [sylvesterDet_eq_signed_resultant, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

theorem sylvesterDet_eq_zero_iff_common_root {K : Type*} [Field K]
    (f g : K[X]) (m n : ℕ) (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hm : 0 < m) (_hn : 0 < n) :
    sylvesterDet f g m n hf.le hg.le = 0 ↔
      ∃ x : AlgebraicClosure K,
        f.eval₂ (algebraMap K (AlgebraicClosure K)) x = 0 ∧
        g.eval₂ (algebraMap K (AlgebraicClosure K)) x = 0 := by
  rw [sylvesterDet_eq_zero_iff_resultant, ← hf, ← hg]
  have hf0 : f ≠ 0 := by
    intro hz
    simp [hz, ← hf] at hm
  exact actual_resultant_eq_zero_iff (Or.inl hf0)

theorem sylvesterDet_eq_zero_iff_projective_root {K : Type*} [Field K]
    (f g : K[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hm : 0 < m) (hn : 0 < n) :
    sylvesterDet f g m n hf hg = 0 ↔
      ∃ x : Fin 2 → AlgebraicClosure K, x ≠ 0 ∧
        MvPolynomial.eval x ((f.map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
        MvPolynomial.eval x ((g.map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0 := by
  rw [sylvesterDet_eq_zero_iff_resultant]
  exact GEO02_C03_04_Projective.resultant_eq_zero_iff_projective_root f g m n hf hg hm hn

theorem specialized_sylvesterDet_eq_zero_iff_projective_root {A K : Type*}
    [CommRing A] [Field K] (φ : A →+* K) (f g : A[X]) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) (hn : 0 < n) :
    φ (sylvesterDet f g m n hf hg) = 0 ↔
      ∃ x : Fin 2 → AlgebraicClosure K, x ≠ 0 ∧
        MvPolynomial.eval x
          (((f.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
        MvPolynomial.eval x
          (((g.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0 := by
  rw [← sylvesterDet_specialization φ f g m n hf hg]
  exact sylvesterDet_eq_zero_iff_projective_root (f.map φ) (g.map φ) m n _ _ hm hn

theorem infinity_is_common_root_iff {A K : Type*} [CommRing A] [Field K]
    (φ : A →+* K) (f g : A[X]) (m n : ℕ)
    (_hf : f.natDegree ≤ m) (_hg : g.natDegree ≤ n) (_hm : 0 < m) (_hn : 0 < n) :
    (MvPolynomial.eval (![1, 0] : Fin 2 → AlgebraicClosure K)
        (((f.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
      MvPolynomial.eval (![1, 0] : Fin 2 → AlgebraicClosure K)
        (((g.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0) ↔
      φ (f.coeff m) = 0 ∧ φ (g.coeff n) = 0 := by
  simp only [GEO02_C03_04_Projective.homogenize_eval_at_infinity, coeff_map, map_eq_zero]

end JointGeometry.GEO02_C03_04
