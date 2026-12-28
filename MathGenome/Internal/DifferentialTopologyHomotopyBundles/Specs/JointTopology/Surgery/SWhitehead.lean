import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadGroup
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! TOP02-6.8. Whitehead classes and finite matrix reduction. -/

noncomputable section
namespace JointTopology.Surgery.Whitehead
open KTheoryFoundations
open scoped MonoidAlgebra

universe u
variable {G : Type u} [Group G] {n m : ℕ}

/-- A finite stage together with its size, including size zero. -/
abbrev Stage (G : Type u) [Group G] := Σ n : ℕ, FiniteGL ℤ[G] n

/-- Upper cores index rows, lower cores index columns. Each output
coordinate is the sum of the left coefficients times the matrix entries. -/
def rowAction (A : Matrix (Fin n) (Fin m) ℤ[G]) (x : Fin n → ℤ[G]) : Fin m → ℤ[G] :=
  Matrix.vecMul x A

/-- The stable class modulo signed deck transformations. -/
def matrixClass (A : FiniteGL ℤ[G] n) : WhiteheadGroup G :=
  WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite n A))

/-- All permutations, bundled as invertible matrices. -/
def permutation (G : Type u) [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n)) : FiniteGL ℤ[G] n :=
  Matrix.permMatrixHom.toHomUnits σ

/-- A change allowed on either side of the matrix at the current size. -/
def generator (B : FiniteGL ℤ[G] n) : Prop :=
  (∃ i a, B = WhiteheadGroup.signedBasisChange G i a) ∨
  (∃ σ, B = permutation G σ) ∨
  (∃ i j, ∃ h : i ≠ j, ∃ a, B = finiteTransvection i j h a)

/-- One move. Stabilization appends an identity block and never shrinks the stage. -/
def move (X Y : Stage G) : Prop :=
  (∃ B : FiniteGL ℤ[G] X.1, generator B ∧
    (Y = ⟨X.1, B * X.2⟩ ∨ Y = ⟨X.1, X.2 * B⟩)) ∨
  (∃ (m : ℕ) (h : X.1 ≤ m), Y = ⟨m, blockGL h X.2⟩)

/-- Finite sequences may pass through different matrix sizes. -/
def reduction (X Y : Stage G) : Prop := Relation.ReflTransGen move X Y

def reducesToIdentity (A : FiniteGL ℤ[G] n) : Prop :=
  ∃ m : ℕ, reduction (G := G) ⟨n, A⟩ ⟨m, 1⟩

namespace Expected
abbrev RowActionType := ∀ {G : Type u} [Group G] {n m : ℕ},
  Matrix (Fin n) (Fin m) ℤ[G] → (Fin n → ℤ[G]) → Fin m → ℤ[G]
abbrev MatrixClassType := ∀ {G : Type u} [Group G] {n : ℕ}, FiniteGL ℤ[G] n → WhiteheadGroup G
abbrev PermutationType := ∀ (G : Type u) [Group G] {n : ℕ}, Equiv.Perm (Fin n) → FiniteGL ℤ[G] n
abbrev PredicateType := ∀ {G : Type u} [Group G] {n : ℕ}, FiniteGL ℤ[G] n → Prop
abbrev RelationType := ∀ {G : Type u} [Group G], Stage G → Stage G → Prop
end Expected
end JointTopology.Surgery.Whitehead
