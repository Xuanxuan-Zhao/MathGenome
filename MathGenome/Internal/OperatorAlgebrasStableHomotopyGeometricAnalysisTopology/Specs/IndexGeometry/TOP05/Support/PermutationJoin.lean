import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationUnionUnit

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace IndexGeometry.TOP05.PermutationUnit.Unions.SingularTests
open PermutationSpec
universe u

def vertexEdge (q : Deg) (i : Fin 2) : Edge q :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ i)

structure Cylinder {X Z : SimSpec.{u}} (a b : X ⟶ Z) where
  run : ∀ n q, (X.level n).obj.obj q → Edge q → (Z.level n).obj.obj q
  nat : ∀ n {p q} (f : p ⟶ q) x s, (Z.level n).obj.map f (run n p x s) =
    run n q ((X.level n).obj.map f x) ((Δ[1] : SSet.{0}).map f s)
  base : ∀ n q s, run n q ((X.level n).pt q) s = (Z.level n).pt q
  act : ∀ {q m n} (i : PermutationSpec.Arrow q m n) x s,
    run n q (X.act i x) s = Z.act i (run m q x s)
  start : ∀ n q x, run n q x (vertexEdge q 0) = ((show PermutationSpec.Hom X Z from a).app n).app q x
  finish : ∀ n q x, run n q x (vertexEdge q 1) = ((show PermutationSpec.Hom X Z from b).app n).app q x

def joinsOverTrivial : Prop :=
  ∀ {X T D : SimSpec.{u}}, cofibrant X → ∀ (p : T ⟶ D), PermutationSpec.trivial p →
    ∀ (a b : X ⟶ T), a ≫ p = b ≫ p → Nonempty (Cylinder a b)

