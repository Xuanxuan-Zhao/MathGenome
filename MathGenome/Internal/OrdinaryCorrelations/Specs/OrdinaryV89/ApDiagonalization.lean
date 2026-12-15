import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace OrdinaryV89.ApDiagonalization.Specs

open scoped InnerProductSpace

section RCLike

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The eigenvalues of a self-adjoint operator can be taken real. -/
def SelfAdjointEigenbasis : Prop :=
  ∀ A : E →ₗ[𝕜] E, IsSelfAdjoint A →
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (eigenvalue : Fin (Module.finrank 𝕜 E) → ℝ),
      ∀ j, A (b j) = (eigenvalue j : 𝕜) • b j

/-- In positive dimension the real quadratic form has a unit maximizer. -/
def QuadraticMaximum : Prop :=
  ∀ A : E →ₗ[𝕜] E, IsSelfAdjoint A → 0 < Module.finrank 𝕜 E →
    ∃ v : E, ‖v‖ = 1 ∧
      ∀ w : E, ‖w‖ = 1 → RCLike.re ⟪A w, w⟫_𝕜 ≤ RCLike.re ⟪A v, v⟫_𝕜

/-- Every unit maximizer is an eigenvector, with eigenvalue its quadratic value. -/
def MaximizerEigenvector : Prop :=
  ∀ (A : E →ₗ[𝕜] E), IsSelfAdjoint A →
    ∀ v : E, ‖v‖ = 1 →
      (∀ w : E, ‖w‖ = 1 → RCLike.re ⟪A w, w⟫_𝕜 ≤ RCLike.re ⟪A v, v⟫_𝕜) →
      A v = (RCLike.re ⟪A v, v⟫_𝕜 : 𝕜) • v

/-- The same orthonormal basis diagonalizes all members of the family. -/
def CommutingSelfAdjointEigenbasis (ι : Type*) : Prop :=
  ∀ A : ι → E →ₗ[𝕜] E, (∀ i, IsSelfAdjoint (A i)) →
    (∀ i j, Commute (A i) (A j)) →
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (eigenvalue : ι → Fin (Module.finrank 𝕜 E) → 𝕜),
      ∀ i j, A i (b j) = eigenvalue i j • b j

end RCLike

/-- A commuting family of complex unitary operators has a common orthonormal eigenbasis. -/
def CommutingUnitaryEigenbasis (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Prop :=
  ∀ U : ι → E →ₗ[ℂ] E, (∀ i, U i ∈ unitary (E →ₗ[ℂ] E)) →
    (∀ i j, Commute (U i) (U j)) →
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (eigenvalue : ι → Fin (Module.finrank ℂ E) → ℂ),
      ∀ i j, U i (b j) = eigenvalue i j • b j

/-- The matrix action on Euclidean space preserves the hypotheses for diagonalization. -/
def MatrixOperatorCorrespondence (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] : Prop :=
  (∀ A : Matrix n n 𝕜, IsSelfAdjoint A.toEuclideanLin ↔ A.IsHermitian) ∧
  (∀ A : Matrix n n 𝕜, A.toEuclideanLin ∈ unitary (EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) ↔
    A ∈ unitary (Matrix n n 𝕜)) ∧
  (∀ A B : Matrix n n 𝕜, Commute A.toEuclideanLin B.toEuclideanLin ↔ Commute A B)

universe u v w

def SelfAdjointEigenbasisStatement : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E], SelfAdjointEigenbasis 𝕜 E

def QuadraticMaximumStatement : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E], QuadraticMaximum 𝕜 E

def MaximizerEigenvectorStatement : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E], MaximizerEigenvector 𝕜 E

def CommutingSelfAdjointEigenbasisStatement : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {ι : Type w} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E], CommutingSelfAdjointEigenbasis 𝕜 E ι

def CommutingUnitaryEigenbasisStatement : Prop :=
  ∀ {E : Type u} {ι : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E], CommutingUnitaryEigenbasis E ι

def MatrixOperatorCorrespondenceStatement : Prop :=
  ∀ {𝕜 : Type u} {n : Type v} [RCLike 𝕜] [Fintype n] [DecidableEq n],
    MatrixOperatorCorrespondence 𝕜 n

end OrdinaryV89.ApDiagonalization.Specs
