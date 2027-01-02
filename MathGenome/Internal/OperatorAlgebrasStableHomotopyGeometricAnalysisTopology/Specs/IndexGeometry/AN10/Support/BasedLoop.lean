import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Banach
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

/-! AN-10, linearizing polynomial loops. We use GL as the subset of
invertible matrices with its subspace topology. The definitions make sense
even before imposing Banach.IsUnitalBanach A. The operator norm scope is
local, so C*-matrix users can keep their own norm on the same product topology. -/
noncomputable section
namespace Specs.IndexGeometry.AN10.BasedLoop
universe u
open scoped Matrix.Norms.Operator

abbrev Mat (A : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) A

abbrev matrixNormType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    Mat A n → ℝ

abbrev matrixNorm : matrixNormType.{u} :=
  fun _ _ _ _ X => ‖X‖

abbrev IsLoopType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    (Circle → Mat A n) → Prop

abbrev IsLoop : IsLoopType.{u} :=
  fun _ _ _ _ g => Continuous g ∧ g 1 = 1 ∧ ∀ z, IsUnit (g z)

abbrev IsHomotopyType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    (Circle → Mat A n) → (Circle → Mat A n) → (unitInterval → Circle → Mat A n) → Prop

abbrev IsHomotopy : IsHomotopyType.{u} :=
  fun A _ _ n g h H =>
    Continuous (Function.uncurry H) ∧ H 0 = g ∧ H 1 = h ∧ ∀ t, IsLoop A n (H t)

abbrev HomotopicType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    (Circle → Mat A n) → (Circle → Mat A n) → Prop

abbrev Homotopic : HomotopicType.{u} :=
  fun A _ _ n g h => ∃ H, IsHomotopy A n g h H

abbrev stabilizeType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n k : ℕ),
    (Circle → Mat A n) → Circle → Mat A (n + k)

abbrev stabilize : stabilizeType.{u} :=
  fun A _ _ _ k g z =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (g z) 0 0 (1 : Mat A k))

abbrev StablyHomotopicType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n m : ℕ),
    (Circle → Mat A n) → (Circle → Mat A m) → Prop

abbrev StablyHomotopic : StablyHomotopicType.{u} :=
  fun A _ _ n m g h =>
    IsLoop A n g ∧ IsLoop A m h ∧ ∃ k l : ℕ, ∃ e : m + l = n + k,
      Homotopic A (n + k) (stabilize A n k g)
        (fun z => Matrix.reindex (finCongr e) (finCongr e) (stabilize A m l h z))

abbrev polynomialValueType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n _d : ℕ),
    (ℕ → Mat A n) → Circle → Mat A n

abbrev polynomialValue : polynomialValueType.{u} :=
  fun _ _ _ _ d a z => ∑ j ∈ Finset.range (d + 1), ((z : ℂ) ^ j) • a j

abbrev IsPolynomialOfDegreeLEType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n _d : ℕ),
    (Circle → Mat A n) → Prop

abbrev IsPolynomialOfDegreeLE : IsPolynomialOfDegreeLEType.{u} :=
  fun A _ _ n d g => IsLoop A n g ∧ ∃ a, g = polynomialValue A n d a

abbrev IsPolynomialLoopType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    (Circle → Mat A n) → Prop

abbrev IsPolynomialLoop : IsPolynomialLoopType.{u} :=
  fun A _ _ n g => ∃ d, IsPolynomialOfDegreeLE A n d g

abbrev laurentValueType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n _d : ℕ),
    (ℤ → Mat A n) → Circle → Mat A n

abbrev laurentValue : laurentValueType.{u} :=
  fun _ _ _ _ d a z => ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ((z : ℂ) ^ j) • a j

abbrev IsLaurentOfDegreeLEType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n _d : ℕ),
    (Circle → Mat A n) → Prop

abbrev IsLaurentOfDegreeLE : IsLaurentOfDegreeLEType.{u} :=
  fun A _ _ n d g => IsLoop A n g ∧ ∃ a, g = laurentValue A n d a

abbrev IsLaurentLoopType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    (Circle → Mat A n) → Prop

abbrev IsLaurentLoop : IsLaurentLoopType.{u} :=
  fun A _ _ n g => ∃ d, IsLaurentOfDegreeLE A n d g

def normMulLE : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    ∀ X Y : Mat A n, matrixNorm A n (X * Y) ≤ matrixNorm A n X * matrixNorm A n Y

def entrywiseTopology : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ),
    ∀ (X : Type u) [TopologicalSpace X] (g : X → Mat A n),
      @Continuous X (Mat A n) _ (Matrix.linftyOpNormedRing.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) g ↔ ∀ i j, Continuous (fun x => g x i j)

end Specs.IndexGeometry.AN10.BasedLoop
