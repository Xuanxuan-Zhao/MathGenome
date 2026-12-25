import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_InvariantDefs

namespace Specs.GEO02.D01_01.Average

open JointGeometry.GEO02.Invariants
open MvPolynomial

universe u v

def substitutionOne : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ},
    substitution (1 : Matrix (Fin n) (Fin n) k) = AlgHom.id k (MvPolynomial (Fin n) k)

def substitutionMul : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ}, ∀ M N : Matrix (Fin n) (Fin n) k,
    substitution (M * N) = (substitution M).comp (substitution N)

def substitutionGradedEquiv : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (G : Type v) [Group G], ∀ (A : MatrixRepresentation k n G) (g : G),
    ∃ e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k,
      e.toAlgHom = substitution (A g) ∧
        ∀ (d : ℕ) (f : MvPolynomial (Fin n) k), e f ∈ degreePiece k n d ↔ f ∈ degreePiece k n d

def substitutionMemDegree : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ}, ∀ (M : Matrix (Fin n) (Fin n) k) (d : ℕ) {f : MvPolynomial (Fin n) k},
    f ∈ degreePiece k n d → substitution M f ∈ degreePiece k n d

def reynoldsMemFixed : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] [Fintype G],
  ∀ (A : MatrixRepresentation k n G) (f : MvPolynomial (Fin n) k),
    reynolds A f ∈ fixedSubalgebra A

def reynoldsOfFixed : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] [Fintype G],
  ∀ (A : MatrixRepresentation k n G), IsUnit (Fintype.card G : k) →
    ∀ {f : MvPolynomial (Fin n) k}, f ∈ fixedSubalgebra A → reynolds A f = f

def reynoldsMulOfFixed : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] [Fintype G],
  ∀ (A : MatrixRepresentation k n G) {a : MvPolynomial (Fin n) k},
    a ∈ fixedSubalgebra A → ∀ f, reynolds A (a * f) = a * reynolds A f

def reynoldsMemDegree : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] [Fintype G],
  ∀ (A : MatrixRepresentation k n G) (d : ℕ) {f : MvPolynomial (Fin n) k},
    f ∈ degreePiece k n d → reynolds A f ∈ degreePiece k n d

/-- Inside the degree piece, the simultaneous fixed subspace is exactly the
image of averaging applied to that degree piece. -/
def reynoldsImageDegree : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] [Fintype G],
  ∀ (A : MatrixRepresentation k n G), IsUnit (Fintype.card G : k) →
    ∀ d, ((degreePiece k n d).map (reynolds A)).comap (degreePiece k n d).subtype =
      degreeFixed A d

end Specs.GEO02.D01_01.Average
