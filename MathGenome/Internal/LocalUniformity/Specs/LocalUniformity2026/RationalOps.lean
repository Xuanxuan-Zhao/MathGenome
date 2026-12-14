import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators Matrix

namespace LocalUniformity.RationalOpsSpec

/-- Height uses the reduced numerator and the positive reduced denominator. -/
def height (q : ℚ) : ℕ := max q.num.natAbs q.den

def Bounded {ι : Type} (M : ℕ) (f : ι → ℚ) : Prop :=
  ∀ i, height (f i) ≤ M

def MatrixBounded {ι κ : Type} (M : ℕ) (B : Matrix ι κ ℚ) : Prop :=
  ∀ i j, height (B i j) ≤ M

/-- The numerator in a common-denominator representation is unrestricted. -/
def Clears {ι : Type} (D : ℕ) (f : ι → ℚ) : Prop :=
  0 < D ∧ ∀ i, ∃ a : ℤ, f i = (a : ℚ) / (D : ℚ)

def sumBound (n M : ℕ) : ℕ := max 1 n * M ^ n
def detBound (n M : ℕ) : ℕ := n.factorial * (M ^ (n * n + 1)) ^ n
def inverseBound (n M : ℕ) : ℕ := M ^ (n * n) * detBound n M

def commonDenominatorStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → ℚ) (M : ℕ), 1 ≤ M →
    (∀ i, (f i).den ≤ M) →
    ∃ D ≤ M ^ Fintype.card ι, Clears D f

def sumProductStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → ℚ) (M : ℕ), 1 ≤ M → Bounded M f →
    height (∑ i, f i) ≤ sumBound (Fintype.card ι) M ∧
    height (∏ i, f i) ≤ M ^ Fintype.card ι

def arithmeticStatement : Prop :=
  ∀ (a b : ℚ),
    height (a * b) ≤ height a * height b ∧
    height (a + b) ≤ 2 * (height a * height b) ∧
    height (a - b) ≤ 2 * (height a * height b) ∧
    height a⁻¹ ≤ height a

def determinantStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℚ) (M : ℕ),
    1 ≤ M → MatrixBounded M B → height B.det ≤ detBound (Fintype.card ι) M

def inverseStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℚ) (M : ℕ),
    1 ≤ M → MatrixBounded M B → B.det ≠ 0 →
    MatrixBounded (inverseBound (Fintype.card ι) M) B⁻¹

def matrixProductStatement : Prop :=
  ∀ {ι κ η : Type} [Fintype κ] (A : Matrix ι κ ℚ) (B : Matrix κ η ℚ)
    (M N : ℕ), 1 ≤ M → 1 ≤ N → MatrixBounded M A → MatrixBounded N B →
    MatrixBounded (sumBound (Fintype.card κ) (M * N)) (A * B)

/-- A section on the image extended to the full target. Both identities give
complementary projections, including for a matrix of rank zero. -/
def sectionStatement : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) (M : ℕ),
    1 ≤ M → MatrixBounded M A →
    ∃ S : Matrix κ ι ℚ, MatrixBounded (inverseBound (Fintype.card κ) M) S ∧
      A * S * A = A ∧ S * A * S = S

def imageBasisStatement : Prop :=
  ∀ {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℚ) (M : ℕ),
    MatrixBounded M A →
    ∃ (r : ℕ) (j : Fin r ↪ κ), r ≤ Fintype.card κ ∧
      LinearIndependent ℚ (fun a => A.col (j a)) ∧
      Submodule.span ℚ (Set.range fun a => A.col (j a)) = LinearMap.range A.mulVecLin ∧
      MatrixBounded M (A.submatrix id j)

def projectionBound (n M N : ℕ) : ℕ := 2 * sumBound n (M * N)

def kernelBasisStatement : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) (M : ℕ),
    1 ≤ M → MatrixBounded M A →
    ∃ (r : ℕ) (K : Matrix κ (Fin r) ℚ), r ≤ Fintype.card κ ∧
      LinearIndependent ℚ K.col ∧ LinearMap.range K.mulVecLin = LinearMap.ker A.mulVecLin ∧
      MatrixBounded (projectionBound (Fintype.card ι) M (inverseBound (Fintype.card κ) M)) K

/-- A common ambient basis whose nested subsets span the given increasing flag.
The generating vectors for the layers and the standard ambient basis suffice. -/
def adaptedBasisStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (l M : ℕ) (s : ℕ → Set (ι → ℚ)), 1 ≤ M →
    (∀ k ≤ l, ∀ v ∈ s k, Bounded M v) →
    Monotone (fun k => Submodule.span ℚ (s k)) →
    ∃ (b : Module.Basis ι ℚ (ι → ℚ)) (I : ℕ → Set ι),
      (∀ j, Bounded M (b j)) ∧ Monotone I ∧
      ∀ k ≤ l, Submodule.span ℚ (b '' I k) = Submodule.span ℚ (s k)

/-- Coordinates on the quotient by the column space, with a rational lift.
The dimensions in the bounds refer to the ambient space, the given generating
family, and the actual dimension of the quotient. -/
def quotientStatement : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) (M : ℕ),
    1 ≤ M → MatrixBounded M A →
    ∃ (r : ℕ) (Q : Matrix (Fin r) ι ℚ) (L : Matrix ι (Fin r) ℚ),
      r ≤ Fintype.card ι ∧ Q * L = 1 ∧ LinearMap.ker Q.mulVecLin = LinearMap.range A.mulVecLin ∧
      let P := projectionBound (Fintype.card κ) M (inverseBound (Fintype.card κ) M)
      MatrixBounded (sumBound (Fintype.card ι) (P * inverseBound r P)) Q ∧ MatrixBounded P L

/-- Stacked equations compute intersections without iteration through the spaces. -/
def intersectionStatement : Prop :=
  ∀ {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    (A : η → Matrix ι κ ℚ) (M : ℕ), 1 ≤ M → (∀ a, MatrixBounded M (A a)) →
    ∃ (r : ℕ) (K : Matrix κ (Fin r) ℚ), r ≤ Fintype.card κ ∧
      LinearIndependent ℚ K.col ∧ LinearMap.range K.mulVecLin = (⨅ a, LinearMap.ker (A a).mulVecLin) ∧
      MatrixBounded (projectionBound (Fintype.card (η × ι)) M (inverseBound (Fintype.card κ) M)) K

/-- The real operator bound uses the sup norm on both coordinate spaces. -/
def realSizeStatement : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) (M : ℕ),
    MatrixBounded M A → ∀ x : κ → ℝ,
      ‖A.map ((↑) : ℚ → ℝ) *ᵥ x‖ ≤ (Fintype.card κ : ℝ) * (M : ℝ) * ‖x‖

/-- Count arrays in fixed coordinates by encoding reduced numerators and denominators. -/
def countStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (M : ℕ),
    Nonempty ({f : ι → ℚ // Bounded M f} ↪ (ι → Fin (2 * M + 1) × Fin M))

/-- Intersect subspaces supplied by spanning columns, allowing redundant generators.
The simultaneous equations use one projection per input and one stacked kernel. -/
def intersectionOfImagesStatement : Prop :=
  ∀ {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    (A : η → Matrix ι κ ℚ) (M : ℕ), 1 ≤ M → (∀ a, MatrixBounded M (A a)) →
    ∃ (r : ℕ) (K : Matrix ι (Fin r) ℚ), r ≤ Fintype.card ι ∧
      LinearIndependent ℚ K.col ∧ LinearMap.range K.mulVecLin =
        (⨅ a, LinearMap.range (A a).mulVecLin) ∧
      let P := projectionBound (Fintype.card κ) M (inverseBound (Fintype.card κ) M)
      MatrixBounded (projectionBound (Fintype.card (η × ι)) P
        (inverseBound (Fintype.card ι) P)) K

/-- Exponent for a determinant after clearing the denominators of an entire matrix. -/
def detExponent (d e : ℕ) : ℕ := d + e * ((d * d + 1) * d)

/-- Uniform exponent for one of the stated operations when all heights
are at most `B ^ e` and all total dimensions and array sizes at most `d`. -/
def operationExponent (d e : ℕ) : ℕ :=
  e + d * d * e + (1 + 2 * e * d) + (d * d * e + detExponent d e) + (2 + 2 * e * d) +
    ((2 + 2 * e) * d)

def BoundsAt (n M H : ℕ) : Prop :=
  M ≤ H ∧ M ^ (n * n) ≤ H ∧ sumBound n (M * M) ≤ H ∧
    detBound n M ≤ H ∧ inverseBound n M ≤ H ∧ projectionBound n M M ≤ H ∧
    ((2 * M + 1) * M) ^ n ≤ H

def growthStatement : Prop :=
  ∀ (d B e n : ℕ), 1 ≤ e → 2 ≤ B → d ≤ B → n ≤ d →
    BoundsAt n (B ^ e) (B ^ operationExponent d e)

/-- An integral power budget gives the exponential scale in varying dimension,
and is polynomial in the height for fixed dimension and exponent. -/
def exponentialBudgetStatement : Prop :=
  ∀ (d M e : ℕ), 1 ≤ M →
    ((((d + 2) * M) ^ e : ℕ) : ℝ) ≤
      Real.exp ((e : ℝ) * ((d : ℝ) + 1 + Real.log (2 * (M : ℝ))))

/-- The same polynomial exponent schedule bounds any fixed number of successive
operations. Here `d` bounds all total array dimensions used along the way. -/
def iteratedBudget (d M k : ℕ) : ℕ := ((d + 2) * M) ^ ((d + 2) ^ (3 * k))

def iteratedGrowthStatement : Prop :=
  ∀ (d M k n : ℕ), 1 ≤ M → n ≤ d →
    BoundsAt n (iteratedBudget d M k) (iteratedBudget d M (k + 1)) ∧
    ((iteratedBudget d M k : ℕ) : ℝ) ≤
      Real.exp (((d : ℝ) + 2 + Real.log (2 * (M : ℝ))) ^ (3 * k + 1))

def unboundedNumeratorsStatement : Prop :=
  ∀ M : ℕ, ∃ q : ℚ, q.den = 1 ∧ M < q.num.natAbs

end LocalUniformity.RationalOpsSpec
