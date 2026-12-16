import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDifferences
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace Specs.ShiftLimits.Classical.Algebra

open Function Finset Polynomial
open OrdinaryV89.ApDifferencesSpec (binomialPolynomial mixedDifference)
open scoped InnerProductSpace Matrix

universe u v w

/-- Values at distinct nodes determine a polynomial under the specified degree bound. -/
def InterpolationUniqueness : Prop :=
  ∀ {K : Type u} [Field K] {d : ℕ} {x : Fin (d + 1) → K} {P Q : K[X]},
    Function.Injective x → P.degree ≤ (d : WithBot ℕ) → Q.degree ≤ (d : WithBot ℕ) →
    (∀ i, P.eval (x i) = Q.eval (x i)) → P = Q

/-- Each product factor is the linear polynomial divided by the corresponding node difference. -/
def LagrangeFormula : Prop :=
  ∀ {K : Type u} [Field K] {d : ℕ} {x : Fin (d + 1) → K} {P : K[X]},
    Function.Injective x → P.degree ≤ (d : WithBot ℕ) →
    P = ∑ i : Fin (d + 1), C (P.eval (x i)) *
      ∏ j ∈ Finset.univ.erase i, C (x i - x j)⁻¹ * (X - C (x j))

def VandermondeDeterminant : Prop :=
  ∀ {K : Type u} [Field K] {d : ℕ} (x : Fin (d + 1) → K),
    (Matrix.of fun i j : Fin (d + 1) => x i ^ (j : ℕ)).det =
      ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (x j - x i)

def BinomialDifference : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (j : ℕ) (x : K),
    fwdDiff (1 : K) (binomialPolynomial K (j + 1)).eval x =
      (binomialPolynomial K j).eval x

/-- The binomial used in the Newton formulas is defined at every field argument. -/
def BinomialEvaluation : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (j : ℕ) (x : K),
    (binomialPolynomial K j).eval x =
      (∏ k ∈ range j, (x - (k : K))) / (j.factorial : K)

def PolynomialNewton : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (P : K[X]) (d : ℕ),
    P.natDegree ≤ d → ∀ x : K,
      P.eval x = ∑ j ∈ range (d + 1),
        (binomialPolynomial K j).eval x * (fwdDiff (1 : K))^[j] P.eval 0

def IntegerNewton : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (f : ℤ → K) (d : ℕ),
    (fwdDiff (1 : ℤ))^[d + 1] f = 0 → ∀ n : ℤ,
      f n = ∑ j ∈ range (d + 1),
        (binomialPolynomial K j).eval (n : K) * (fwdDiff (1 : ℤ))^[j] f 0

def IntegerUniqueness : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (f g : ℤ → G) (d : ℕ),
    (fwdDiff (1 : ℤ))^[d + 1] f = 0 →
    (fwdDiff (1 : ℤ))^[d + 1] g = 0 →
    (∀ m : ℕ, m ≤ d → f (m : ℤ) = g (m : ℤ)) → f = g

def CoordinateNewton : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (r : ℕ)
    (f : (Fin r → ℤ) → K) (d : Fin r → ℕ),
    (∀ i, (fwdDiff (Pi.single i (1 : ℤ)))^[d i + 1] f = 0) →
    ∀ x : Fin r → ℤ,
      f x = ∑ a : (∀ i, Fin (d i + 1)),
        (∏ i, (binomialPolynomial K (a i).val).eval (x i : K)) *
          mixedDifference (fun i => (a i).val) f 0

/-- The unit maximizer of the real quadratic form is an eigenvector. -/
def QuadraticMaximum : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E), IsSelfAdjoint A → 0 < Module.finrank 𝕜 E →
    ∃ v : E, ‖v‖ = 1 ∧
      (∀ w : E, ‖w‖ = 1 → RCLike.re ⟪w, A w⟫_𝕜 ≤ RCLike.re ⟪v, A v⟫_𝕜) ∧
      A v = (RCLike.re ⟪v, A v⟫_𝕜 : 𝕜) • v

def MaximizerEigenvector : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E), IsSelfAdjoint A →
    ∀ v : E, ‖v‖ = 1 →
      (∀ w : E, ‖w‖ = 1 → RCLike.re ⟪w, A w⟫_𝕜 ≤ RCLike.re ⟪v, A v⟫_𝕜) →
      A v = (RCLike.re ⟪v, A v⟫_𝕜 : 𝕜) • v

def SelfAdjointEigenbasis : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E), IsSelfAdjoint A →
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (eigenvalue : Fin (Module.finrank 𝕜 E) → ℝ),
      ∀ j, A (b j) = (eigenvalue j : 𝕜) • b j

def CommutingSelfAdjointEigenbasis : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {ι : Type w}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (A : ι → E →ₗ[𝕜] E), (∀ i, IsSelfAdjoint (A i)) →
    (∀ i j, Commute (A i) (A j)) →
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (eigenvalue : ι → Fin (Module.finrank 𝕜 E) → 𝕜),
      ∀ i j, A i (b j) = eigenvalue i j • b j

def CommutingUnitaryEigenbasis : Prop :=
  ∀ {E : Type u} {ι : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : ι → E →ₗ[ℂ] E), (∀ i, U i ∈ unitary (E →ₗ[ℂ] E)) →
    (∀ i j, Commute (U i) (U j)) →
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (eigenvalue : ι → Fin (Module.finrank ℂ E) → ℂ),
      ∀ i j, U i (b j) = eigenvalue i j • b j

/-- The standard Euclidean action of a matrix gives the same hypotheses on operators. -/
def MatrixOperatorCorrespondence : Prop :=
  ∀ {𝕜 : Type u} {n : Type v} [RCLike 𝕜] [Fintype n] [DecidableEq n],
    (∀ A : Matrix n n 𝕜, IsSelfAdjoint A.toEuclideanLin ↔ A.IsHermitian) ∧
    (∀ A : Matrix n n 𝕜,
      A.toEuclideanLin ∈ unitary (EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) ↔
        A ∈ unitary (Matrix n n 𝕜)) ∧
    (∀ A B : Matrix n n 𝕜, Commute A.toEuclideanLin B.toEuclideanLin ↔ Commute A B)

def MatrixQuadraticMaximum : Prop := by
  classical
  exact ∀ {𝕜 : Type u} {n : Type v} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜), A.IsHermitian → 0 < Fintype.card n →
    ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧
      (∀ w : EuclideanSpace 𝕜 n, ‖w‖ = 1 →
        RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜) ∧
      A.toEuclideanLin v = (RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 : 𝕜) • v

def HermitianMatrixEigenbasis : Prop := by
  classical
  exact ∀ {𝕜 : Type u} {n : Type v} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜), A.IsHermitian →
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (eigenvalue : n → ℝ),
      ∀ j, A.toEuclideanLin (b j) = (eigenvalue j : 𝕜) • b j

def CommutingHermitianMatrixEigenbasis : Prop :=
  ∀ {𝕜 : Type u} {n : Type v} {ι : Type w} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n 𝕜), (∀ i, (A i).IsHermitian) →
    (∀ i j, Commute (A i) (A j)) →
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (eigenvalue : ι → n → 𝕜),
      ∀ i j, (A i).toEuclideanLin (b j) = eigenvalue i j • b j

def CommutingUnitaryMatrixEigenbasis : Prop :=
  ∀ {n : Type u} {ι : Type v} [Fintype n] [DecidableEq n]
    (U : ι → Matrix n n ℂ), (∀ i, U i ∈ unitary (Matrix n n ℂ)) →
    (∀ i j, Commute (U i) (U j)) →
    ∃ (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (eigenvalue : ι → n → ℂ),
      ∀ i j, (U i).toEuclideanLin (b j) = eigenvalue i j • b j

/-- Includes rectangular matrices and vanishing singular values. -/
def SingularValues : Prop := by
  classical
  exact ∀ {𝕜 : Type u} {m : Type v} {n : Type w} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜),
    ∃ (e : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (σ : n → ℝ),
      (∀ j, 0 ≤ σ j) ∧
      (∀ j, (Mᴴ * M).toEuclideanLin (e j) = (σ j : 𝕜) ^ 2 • e j) ∧
      Orthonormal 𝕜 (fun j : {j : n // 0 < σ j} =>
        (((σ j.val)⁻¹ : ℝ) : 𝕜) • M.toEuclideanLin (e j.val)) ∧
      (∀ j, σ j = 0 → M.toEuclideanLin (e j) = 0)

end Specs.ShiftLimits.Classical.Algebra
