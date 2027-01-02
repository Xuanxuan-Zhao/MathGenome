import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Complement
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section
namespace IndexGeometry.TOP05.Projectives
open IndexGeometry.TOP05.Complement
variable {X : Type*} [TopologicalSpace X] {N : ℕ}

abbrev Columns (X : Type*) [TopologicalSpace X] (N : ℕ) := Fin N → C(X, ℂ)

def entries (A : C(X, Mat ℂ N)) : Matrix (Fin N) (Fin N) C(X, ℂ) :=
  Matrix.of fun i j => ⟨fun x => A x i j, by fun_prop⟩

def sectionsType : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {N : ℕ}
    (A : C(X, Mat ℂ N)), (∀ x, A x * A x = A x) →
    let e := (entries A).mulVecLin
    (∀ s : Columns X N, s ∈ LinearMap.range e ↔
      ∀ x, (fun i => s i x) ∈ LinearMap.range (A x).mulVecLin) ∧
    IsCompl (LinearMap.range e) (LinearMap.ker e) ∧
    Module.Finite C(X, ℂ) (LinearMap.range e) ∧
    Module.Projective C(X, ℂ) (LinearMap.range e)

def presentationType : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (M : Type*) [AddCommGroup M] [Module C(X, ℂ) M],
    Module.Finite C(X, ℂ) M ∧ Module.Projective C(X, ℂ) M ↔
    ∃ (N : ℕ) (A : C(X, Mat ℂ N)) (i : M →ₗ[C(X, ℂ)] Columns X N)
      (r : Columns X N →ₗ[C(X, ℂ)] M),
      (∀ x, A x * A x = A x) ∧ r.comp i = LinearMap.id ∧
      i.comp r = (entries A).mulVecLin ∧ LinearMap.range i = LinearMap.range (entries A).mulVecLin

end IndexGeometry.TOP05.Projectives
