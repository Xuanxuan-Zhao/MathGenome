import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sigma

open Matrix BigOperators

namespace JointGeometry.GramProjection

/-- One coordinate for each diagonal or upper triangular entry, in each block. -/
abbrev UpperEntry (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

abbrev Entry {B : Type} (n : B → ℕ) := Σ k, UpperEntry (n k)

abbrev Blocks (K : Type) {B : Type} (n : B → ℕ) :=
  (k : B) → {M : Matrix (Fin (n k)) (Fin (n k)) K // M.IsSymm}

def coordinates {K B : Type} {n : B → ℕ} (X : Blocks K n) : Entry n → K :=
  fun p => (X p.1).val p.2.val.1 p.2.val.2

def weight {B : Type} {n : B → ℕ} (p : Entry n) : ℚ :=
  if p.2.val.1 = p.2.val.2 then 1 else 2

def realVector {I : Type} (x : I → ℚ) : I → ℝ := fun i => x i

noncomputable def realMatrix {I J : Type} (A : Matrix I J ℚ) : Matrix I J ℝ :=
  A.map (Rat.castHom ℝ)

noncomputable def realBlocks {B : Type} {n : B → ℕ} (X : Blocks ℚ n) : Blocks ℝ n :=
  fun k => ⟨realMatrix (X k).val, Matrix.IsSymm.ext fun i j => by
    exact congrArg (Rat.castHom ℝ) ((X k).property.apply i j)⟩

/-- Feasibility and orthogonality to every displacement within the affine space,
using the sum of the block Frobenius inner products. -/
def IsFrobeniusProjection {B E : Type} [Fintype B] {n : B → ℕ}
    (A : Matrix E (Entry n) ℚ) (b : E → ℚ) (Y Q : Blocks ℝ n) : Prop :=
  realMatrix A *ᵥ coordinates Q = realVector b ∧
  ∀ X : Blocks ℝ n, realMatrix A *ᵥ coordinates X = realVector b →
    (∑ k, ∑ i, ∑ j,
      ((Y k).val i j - (Q k).val i j) * ((X k).val i j - (Q k).val i j)) = 0

/-- The rational formula with the inverse diagonal weight matrix. -/
noncomputable def projectionFormula {E I : Type} [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I]
    (w : I → ℚ) (A : Matrix E I ℚ) (b : E → ℚ) (y : I → ℚ) : I → ℚ :=
  let Dinv := diagonal (fun i => (w i)⁻¹)
  y - Dinv *ᵥ (Aᵀ *ᵥ ((A * Dinv * Aᵀ)⁻¹ *ᵥ (A *ᵥ y - b)))

namespace Expected

def frobenius_coordinates : Prop :=
  ∀ {B : Type} [Fintype B] {n : B → ℕ} (U V : Blocks ℝ n),
    (∑ k, ∑ i, ∑ j, (U k).val i j * (V k).val i j) =
    ∑ p : Entry n, (weight p : ℝ) * coordinates U p * coordinates V p

def independent_projection_formula : Prop :=
  ∀ {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    (w : I → ℚ) (_ : ∀ i, 0 < w i)
    (A : Matrix E I ℚ) (_ : LinearIndependent ℚ A.row) (b : E → ℚ) (y : I → ℚ),
    let q := realVector (projectionFormula w A b y)
    realMatrix A *ᵥ q = realVector b ∧
    ∀ v : I → ℝ, realMatrix A *ᵥ v = 0 →
      (∑ i, (w i : ℝ) * (realVector y i - q i) * v i) = 0

def rational_frobenius_projection : Prop :=
  ∀ {B E : Type} [Fintype B] {n : B → ℕ}
    (A : Matrix E (Entry n) ℚ) (b : E → ℚ)
    (_ : ∃ X : Blocks ℝ n, realMatrix A *ᵥ coordinates X = realVector b)
    (Y : Blocks ℚ n),
    ∃ Q : Blocks ℚ n, IsFrobeniusProjection A b (realBlocks Y) (realBlocks Q) ∧
      ∀ Q' : Blocks ℝ n, IsFrobeniusProjection A b (realBlocks Y) Q' → Q' = realBlocks Q

def empty_projection : Prop :=
  ∀ {E I : Type} [Fintype E] [DecidableEq E] [IsEmpty E] [Fintype I] [DecidableEq I]
    (w : I → ℚ) (A : Matrix E I ℚ) (b : E → ℚ) (y : I → ℚ),
    projectionFormula w A b y = y

end Expected
end JointGeometry.GramProjection
