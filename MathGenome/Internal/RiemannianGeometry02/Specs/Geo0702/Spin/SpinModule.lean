import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Clifford
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ExteriorOperators

/-! # The complex Euclidean spinor module -/

noncomputable section

open scoped InnerProductSpace

namespace Geo0702.Spin.SpinModuleSpec

open CliffordSpec (V Cl ι CliffordModule)

abbrev Spinors (m : ℕ) := ExteriorSpecs.Space m

abbrev End (m : ℕ) := Module.End ℂ (Spinors m)

/-- With zero-based indices, the two generators for the j-th exterior direction
occur at positions 2j and 2j+1. -/
def evenGenerator (m : ℕ) (i : Fin (2 * m)) : End m :=
  let j := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) i)
  ExteriorSpecs.generator (if j.2 = 0 then Sum.inl j.1 else Sum.inr j.1)

/-- The ordered product in increasing coordinate order is a noncommutative list product. -/
def volume (m : ℕ) : End m :=
  (List.ofFn (evenGenerator m)).prod

def oddGenerator (m : ℕ) : End m :=
  Complex.I ^ (m + 1) • volume m

def basisAction (n m : ℕ) (i : Fin n) : End m :=
  if h : i.val < 2 * m then evenGenerator m ⟨i.val, h⟩ else oddGenerator m

def ActionType : Type := (n m : ℕ) → V n →ₗ[ℝ] End m

/-- Extend the prescribed operators real-linearly from the standard orthonormal basis. -/
def action : ActionType := fun n m =>
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ (basisAction n m)

def Dimension : Prop :=
  ∀ m : ℕ, Module.finrank ℂ (Spinors m) = 2 ^ m

def OddGeneratorRelations : Prop :=
  ∀ m : ℕ,
    (oddGenerator m).adjoint = -oddGenerator m ∧
    oddGenerator m * oddGenerator m = -1 ∧
    ∀ i : Fin (2 * m),
      oddGenerator m * evenGenerator m i + evenGenerator m i * oddGenerator m = 0

/-- The prescribed action supplies a Hermitian Clifford module and extends to
a unital real algebra representation for each even or odd dimension in scope. -/
def Construction : Prop :=
  ∀ n m : ℕ, 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
    ∃ spin : CliffordModule n (Spinors m),
      spin.c = action n m ∧
      ∃ ρ : Cl n →ₐ[ℝ] End m, ∀ v : V n, ρ (ι n v) = spin.c v

end Geo0702.Spin.SpinModuleSpec
