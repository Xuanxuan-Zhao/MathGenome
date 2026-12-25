import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Sign.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Trace.Defs

namespace Specs.JointGeometry.GEO13_SignTests

open Polynomial

universe u v

section Signature

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]

/-- The number of positive coefficients minus the number of negative coefficients. -/
noncomputable def diagonalSignature {ι : Type v} [Fintype ι] (d : ι → R) : ℤ :=
  ((Finset.univ.filter fun i => 0 < d i).card : ℤ) -
    ((Finset.univ.filter fun i => d i < 0).card : ℤ)

private theorem exists_orthogonal_basis (B : LinearMap.BilinForm R V) (hB : B.IsSymm) :
    ∃ b : Module.Basis (Fin (Module.finrank R V)) R V, B.IsOrthoᵢ b := by
  let : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  exact LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)

/-- The signature obtained by counting the diagonal in a congruence diagonalization. -/
noncomputable def signature (B : LinearMap.BilinForm R V) (hB : B.IsSymm) : ℤ :=
  let b := (exists_orthogonal_basis B hB).choose
  diagonalSignature fun i => B (b i) (b i)

set_option linter.checkUnivs false in
def diagonalSignatureType : Type (max u v + 1) :=
  ∀ {R : Type u} [Field R] [LinearOrder R]
    {ι : Type v} [Fintype ι], (ι → R) → ℤ

set_option linter.checkUnivs false in
def signatureType : Type (max u v + 1) :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (B : LinearMap.BilinForm R V), B.IsSymm → ℤ

def signatureDiagonalizationStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (B : LinearMap.BilinForm R V) (hB : B.IsSymm),
    ∃ b : Module.Basis (Fin (Module.finrank R V)) R V,
      B.IsOrthoᵢ b ∧ signature B hB = diagonalSignature (fun i => B (b i) (b i))

end Signature

section Trace

variable {R : Type u} [Field R]

/-- The weighted trace form on `R[X]/(P)`, with weight the class of `H`. -/
noncomputable def weightedTraceForm (P H : R[X]) : LinearMap.BilinForm R (AdjoinRoot P) :=
  LinearMap.compr₂ (Algebra.lmul R (AdjoinRoot P)).toLinearMap
    ((Algebra.trace R (AdjoinRoot P)).comp (Algebra.lmul R (AdjoinRoot P) (AdjoinRoot.mk P H)))

def weightedTraceFormType : Type (u + 1) :=
  ∀ {R : Type u} [Field R] (P : R[X]) (_H : R[X]), LinearMap.BilinForm R (AdjoinRoot P)

def weightedTraceFormApplyStatement : Prop :=
  ∀ {R : Type u} [Field R] (P H : R[X]) (x y : AdjoinRoot P),
    weightedTraceForm P H x y =
      LinearMap.trace R (AdjoinRoot P) (Algebra.lmul R (AdjoinRoot P) (AdjoinRoot.mk P H * x * y))

def weightedTraceFormSymmStatement : Prop :=
  ∀ {R : Type u} [Field R] (P H : R[X]), (weightedTraceForm P H).IsSymm

end Trace

/-- A finite ternary decision tree on `n` scalar inputs. Each path
ends at a leaf labelled by an output of type `α`. -/
inductive SignTestTree (n : ℕ) (α : Type u) : Type u
  | leaf (value : α)
  | test (polynomial : MvPolynomial (Fin n) ℤ) (neg zero pos : SignTestTree n α)

def signTestTreeType : Type (u + 1) := ℕ → Type u → Type u

abbrev signTestTree (n : ℕ) (α : Type u) : Type u := SignTestTree n α

namespace SignTestTree

variable {n : ℕ} {α : Type u} {R : Type v} [CommRing R] [LinearOrder R]

/-- Evaluate integer polynomials in the field of the inputs and select the sign branch. -/
def eval (input : Fin n → R) : SignTestTree n α → α
  | .leaf value => value
  | .test polynomial neg zero pos =>
    match SignType.sign (polynomial.eval₂ (Int.castRingHom R) input) with
    | .neg => eval input neg
    | .zero => eval input zero
    | .pos => eval input pos

/-- The finite list of outputs labelling the leaves. -/
def outputs : SignTestTree n α → List α
  | .leaf value => [value]
  | .test _ neg zero pos => neg.outputs ++ zero.outputs ++ pos.outputs

end SignTestTree

set_option linter.checkUnivs false in
def signTestTreeEvalType : Type (max u v + 1) :=
  ∀ {n : ℕ} {α : Type u} {R : Type v} [CommRing R] [LinearOrder R],
    (Fin n → R) → SignTestTree n α → α

def signTestTreeOutputsType : Type (u + 1) :=
  ∀ {n : ℕ} {α : Type u}, SignTestTree n α → List α

def signTestTreeEvalMemOutputsStatement : Prop :=
  ∀ {n : ℕ} {α : Type u} {R : Type v} [CommRing R] [LinearOrder R]
    (input : Fin n → R) (tree : SignTestTree n α),
    tree.eval input ∈ tree.outputs

end Specs.JointGeometry.GEO13_SignTests
