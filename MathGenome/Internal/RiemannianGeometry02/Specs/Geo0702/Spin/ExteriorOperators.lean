import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

namespace Geo0702.Spin.ExteriorSpecs

abbrev Monomial (m : ℕ) := Finset (Fin m)

/-- The exterior algebra in orthonormal increasing monomial coordinates. -/
abbrev Space (m : ℕ) := EuclideanSpace ℂ (Monomial m)

abbrev End (m : ℕ) := Space m →ₗ[ℂ] Space m

noncomputable def coordinates (m : ℕ) :
    ExteriorAlgebra ℂ (EuclideanSpace ℂ (Fin m)) ≃ₗ[ℂ] Space m :=
  ((EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ExteriorAlgebra).equivFun.trans
    (EuclideanSpace.basisFun (Monomial m) ℂ).toBasis.equivFun.symm

noncomputable def sign {m : ℕ} (j : Fin m) (s : Monomial m) : ℂ :=
  (-1 : ℂ) ^ (s.filter (· < j)).card

variable {m : ℕ}

/-- The row is the output monomial and the column is the input monomial. -/
noncomputable def insertionMatrix (j : Fin m) : Matrix (Monomial m) (Monomial m) ℂ :=
  Matrix.of fun t s => if j ∉ s ∧ t = insert j s then sign j s else 0

noncomputable def deletionMatrix (j : Fin m) : Matrix (Monomial m) (Monomial m) ℂ :=
  Matrix.of fun t s => if j ∈ s ∧ t = s.erase j then sign j s else 0

noncomputable def insertion (j : Fin m) : End m := (insertionMatrix j).toEuclideanLin

noncomputable def deletion (j : Fin m) : End m := (deletionMatrix j).toEuclideanLin

/-- The two generators at index `j`, in the order `ε - ι`, `I • (ε + ι)`. -/
noncomputable def generator : Fin m ⊕ Fin m → End m
  | Sum.inl j => insertion j - deletion j
  | Sum.inr j => Complex.I • (insertion j + deletion j)

def CoordinatesType : Type :=
  (m : ℕ) → ExteriorAlgebra ℂ (EuclideanSpace ℂ (Fin m)) ≃ₗ[ℂ] Space m

def InsertionType : Type := {m : ℕ} → Fin m → End m

def DeletionType : Type := {m : ℕ} → Fin m → End m

def GeneratorType : Type := {m : ℕ} → (Fin m ⊕ Fin m) → End m

def InsertionEqWedge : Prop :=
  ∀ (m : ℕ) (j : Fin m) (x : ExteriorAlgebra ℂ (EuclideanSpace ℂ (Fin m))),
    insertion j (coordinates m x) =
      coordinates m (ExteriorAlgebra.ι ℂ (EuclideanSpace.basisFun (Fin m) ℂ j) * x)

def Adjoint : Prop :=
  ∀ (m : ℕ) (j : Fin m), (insertion j).adjoint = deletion j

def InsertionAnticommutator : Prop :=
  ∀ (m : ℕ) (i j : Fin m), insertion i * insertion j + insertion j * insertion i = 0

def DeletionAnticommutator : Prop :=
  ∀ (m : ℕ) (i j : Fin m), deletion i * deletion j + deletion j * deletion i = 0

def MixedAnticommutator : Prop :=
  ∀ (m : ℕ) (i j : Fin m),
    deletion i * insertion j + insertion j * deletion i = if i = j then 1 else 0

def GeneratorSkewAdjoint : Prop :=
  ∀ (m : ℕ) (a : Fin m ⊕ Fin m), (generator a).adjoint = -generator a

def GeneratorSquare : Prop :=
  ∀ (m : ℕ) (a : Fin m ⊕ Fin m), generator a * generator a = -1

def GeneratorAnticommutator : Prop :=
  ∀ (m : ℕ) (a b : Fin m ⊕ Fin m), a ≠ b → generator a * generator b + generator b * generator a = 0

end Geo0702.Spin.ExteriorSpecs
