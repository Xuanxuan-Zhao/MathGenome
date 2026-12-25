import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignTests
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Polynomial

universe u v

section Signature

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]

/-- The positive count minus the negative count of diagonal entries. -/
noncomputable abbrev diagonalSignature {ι : Type v} [Fintype ι] (d : ι → R) : ℤ :=
  Specs.JointGeometry.GEO13_SignTests.diagonalSignature d

/-- The signature of a symmetric bilinear form on a finite-dimensional space. -/
noncomputable abbrev signature (B : LinearMap.BilinForm R V) (hB : B.IsSymm) : ℤ :=
  Specs.JointGeometry.GEO13_SignTests.signature B hB

open private exists_orthogonal_basis from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignTests in
theorem signature_diagonalization (B : LinearMap.BilinForm R V) (hB : B.IsSymm) :
    ∃ b : Module.Basis (Fin (Module.finrank R V)) R V,
      B.IsOrthoᵢ b ∧ signature B hB = diagonalSignature (fun i => B (b i) (b i)) := by
  exact ⟨_, (exists_orthogonal_basis B hB).choose_spec, rfl⟩

end Signature

section Trace

variable {R : Type u} [Field R]

/-- The trace pairing weighted by the class of `H` in `R[X]/(P)`. -/
noncomputable abbrev weightedTraceForm (P H : R[X]) : LinearMap.BilinForm R (AdjoinRoot P) :=
  Specs.JointGeometry.GEO13_SignTests.weightedTraceForm P H

theorem weightedTraceForm_apply (P H : R[X]) (x y : AdjoinRoot P) :
    weightedTraceForm P H x y =
      LinearMap.trace R (AdjoinRoot P) (Algebra.lmul R (AdjoinRoot P) (AdjoinRoot.mk P H * x * y)) := by
  change Algebra.trace R (AdjoinRoot P) (AdjoinRoot.mk P H * (x * y)) = _
  rw [Algebra.trace_apply, mul_assoc]

theorem weightedTraceForm_isSymm (P H : R[X]) : (weightedTraceForm P H).IsSymm := by
  constructor
  intro x y
  change Algebra.trace R (AdjoinRoot P) (AdjoinRoot.mk P H * (x * y)) =
    Algebra.trace R (AdjoinRoot P) (AdjoinRoot.mk P H * (y * x))
  rw [mul_comm x y]

end Trace

/-- Finite ternary decision trees with integer polynomial tests. -/
abbrev SignTestTree (n : ℕ) (α : Type u) :=
  Specs.JointGeometry.GEO13_SignTests.signTestTree n α

namespace SignTestTree

export Specs.JointGeometry.GEO13_SignTests.SignTestTree (leaf test)

variable {n : ℕ} {α : Type u} {R : Type v} [CommRing R] [LinearOrder R]

/-- Evaluate a sign-test tree on a tuple of scalars. -/
abbrev eval (input : Fin n → R) (tree : SignTestTree n α) : α :=
  Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval input tree

/-- The list of leaf labels contains all possible results of a tree. -/
abbrev outputs (tree : SignTestTree n α) : List α :=
  Specs.JointGeometry.GEO13_SignTests.SignTestTree.outputs tree

theorem eval_mem_outputs (input : Fin n → R) (tree : SignTestTree n α) :
    eval input tree ∈ outputs tree := by
  unfold eval outputs
  induction tree with
  | leaf value => simp [Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval,
      Specs.JointGeometry.GEO13_SignTests.SignTestTree.outputs]
  | test polynomial neg zero pos ihNeg ihZero ihPos =>
    simp only [Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval,
      Specs.JointGeometry.GEO13_SignTests.SignTestTree.outputs]
    split <;> simp [ihNeg, ihZero, ihPos]

end SignTestTree

end JointGeometry.GEO13
