import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_04_Projective

namespace JointGeometry.GEO02_C03_04.Specs

open Polynomial

universe u v

/-- The source orders the multipliers as `(a,b)`, with `a` multiplying `f`.
The target bound is written `n + m` to match the ordered concatenation of bases. -/
noncomputable def coefficientMap {A : Type u} [CommRing A] (f g : A[X]) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (degreeLT A n × degreeLT A m) →ₗ[A] degreeLT A (n + m) where
  toFun ab := ⟨ab.1.val * f + ab.2.val * g, by
    have h := (sylvesterMap g f hg hf ab).property
    change g * ab.2.val + f * ab.1.val ∈ degreeLT A (n + m) at h
    simpa only [mul_comm, add_comm] using h⟩
  map_add' a b := by
    apply Subtype.ext
    simp [add_mul]
    ac_rfl
  map_smul' r a := by
    apply Subtype.ext
    simp [smul_add]

def sylvesterDetType : Type (u + 1) :=
  ∀ {A : Type u} [CommRing A] (f g : A[X]) (m n : ℕ),
    f.natDegree ≤ m → g.natDegree ≤ n → A

/-- The domain basis consists of powers in the first summand followed by powers
in the second summand. The target basis consists of powers in increasing order. -/
noncomputable def sylvesterDetValue : sylvesterDetType.{u} :=
  fun {A} _ f g m n hf hg =>
    ((coefficientMap f g m n hf hg).toMatrix
      (((degreeLT.basis A n).prod (degreeLT.basis A m)).reindex finSumFinEquiv)
      (degreeLT.basis A (n + m))).det

def coefficientMap_toMatrix : Prop :=
  ∀ {A : Type u} [CommRing A] (f g : A[X]) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n),
    (coefficientMap f g m n hf hg).toMatrix
      (((degreeLT.basis A n).prod (degreeLT.basis A m)).reindex finSumFinEquiv)
      (degreeLT.basis A (n + m)) = g.sylvester f n m

def sylvesterDet_eq_signed_resultant : Prop :=
  ∀ {A : Type u} [CommRing A] (f g : A[X]) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n),
    sylvesterDetValue f g m n hf hg = (-1) ^ (m * n) * f.resultant g m n

def sylvesterDet_specialization : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B)
    (f g : A[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n),
    sylvesterDetValue (f.map φ) (g.map φ) m n
      (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) =
      φ (sylvesterDetValue f g m n hf hg)

def sylvesterDet_eq_zero_iff_common_root : Prop :=
  ∀ {K : Type u} [Field K] (f g : K[X]) (m n : ℕ)
    (hf : f.natDegree = m) (hg : g.natDegree = n), 0 < m → 0 < n →
    (sylvesterDetValue f g m n hf.le hg.le = 0 ↔
      ∃ x : AlgebraicClosure K,
        f.eval₂ (algebraMap K (AlgebraicClosure K)) x = 0 ∧
        g.eval₂ (algebraMap K (AlgebraicClosure K)) x = 0)

def sylvesterDet_eq_zero_iff_projective_root : Prop :=
  ∀ {K : Type u} [Field K] (f g : K[X]) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n), 0 < m → 0 < n →
    (sylvesterDetValue f g m n hf hg = 0 ↔
      ∃ x : Fin 2 → AlgebraicClosure K, x ≠ 0 ∧
        MvPolynomial.eval x ((f.map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
        MvPolynomial.eval x ((g.map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0)

def specialized_sylvesterDet_eq_zero_iff_projective_root : Prop :=
  ∀ {A : Type u} {K : Type v} [CommRing A] [Field K] (φ : A →+* K)
    (f g : A[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n),
    0 < m → 0 < n →
    (φ (sylvesterDetValue f g m n hf hg) = 0 ↔
      ∃ x : Fin 2 → AlgebraicClosure K, x ≠ 0 ∧
        MvPolynomial.eval x
          (((f.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
        MvPolynomial.eval x
          (((g.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0)

def infinity_is_common_root_iff : Prop :=
  ∀ {A : Type u} {K : Type v} [CommRing A] [Field K] (φ : A →+* K)
    (f g : A[X]) (m n : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → 0 < m → 0 < n →
    ((MvPolynomial.eval (![1, 0] : Fin 2 → AlgebraicClosure K)
        (((f.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
      MvPolynomial.eval (![1, 0] : Fin 2 → AlgebraicClosure K)
        (((g.map φ).map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0) ↔
      φ (f.coeff m) = 0 ∧ φ (g.coeff n) = 0)

end JointGeometry.GEO02_C03_04.Specs
