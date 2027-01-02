import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Whitehead
import Mathlib.LinearAlgebra.Matrix.Permutation

noncomputable section
namespace IndexGeometry.TOP08.MatrixCriterion
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

def perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : FiniteGL ℤ n :=
  ⟨σ.permMatrix ℤ, (σ⁻¹).permMatrix ℤ,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩

/-- Finite words in shears, changes of lift and orientation, and permutations. -/
def operations (G : Type u) [Group G] (n : ℕ) : Subgroup (FiniteGL ℤ[G] n) :=
  FiniteElementarySubgroup ℤ[G] n ⊔ Subgroup.closure
    {A | (∃ i a, WhiteheadGroup.signedBasisChange G i a = A) ∨
      ∃ σ, FiniteGL.map (Int.castRingHom ℤ[G]) n (perm σ) = A}

def reducibleMatrix {G : Type u} [Group G] {n : ℕ} (A : FiniteGL ℤ[G] n) : Prop :=
  ∃ (m : ℕ) (h : n ≤ m) (L R : FiniteGL ℤ[G] m),
    L ∈ operations G m ∧ R ∈ operations G m ∧ L * blockGL h A * R = 1

def stable : Prop := ∀ (R : Type u) [Ring R],
  (ElementarySubgroup R).Normal ∧ ElementarySubgroup R = commutator (StableGL R) ∧
  ∀ x y : StableGL R, KOne.of (x * y) = KOne.of (y * x)

def block : Prop := ∀ (R : Type u) [Ring R] {n m : ℕ} (A : FiniteGL R n) (B : FiniteGL R m),
  KOne.addClass (StableGL.ofFinite _ (ElementaryBlockFactorization.blockDiagonal A B)) =
    KOne.addClass (StableGL.ofFinite n A) + KOne.addClass (StableGL.ofFinite m B)

def criterion : Prop := ∀ (G : Type u) [Group G] {n : ℕ} (A : FiniteGL ℤ[G] n),
  Wh.ofStable (StableGL.ofFinite n A) = 0 ↔ reducibleMatrix A

def inner : Prop := ∀ (G : Type u) [Group G] (g : G),
  Wh.map (MulAut.conj g).toMonoidHom = AddMonoidHom.id (Wh G)

def integerReduction : Prop := ∀ {n : ℕ} (A : FiniteGL ℤ n),
  ∃ (m : ℕ) (h : n ≤ m) (p : 1 ≤ m) (s : ℤˣ),
    blockGL h A * (FiniteGL.unitDiagonal p s)⁻¹ ∈ FiniteElementarySubgroup ℤ m

def trivial : Prop := ∀ (G : Type u) [Group G] [Subsingleton G], Subsingleton (Wh G)
end IndexGeometry.TOP08.MatrixCriterion
