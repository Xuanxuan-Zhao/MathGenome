import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellComparison
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.DirectSum.Module

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular JointTopology.CellComparison
universe u v w
namespace JointTopology.BFiniteModel

def empty (X : Type w) [TopologicalSpace X] [CWStructure X] : Subcomplex X :=
  ⟨fun _ => ∅, fun _ _ h => False.elim h⟩

variable (R : Type u) [CommRing R]

def extend : ModuleCat.{w} ℤ ⥤ ModuleCat.{max u w} R where
  obj M := ModuleCat.of R (TensorProduct ℤ R M)
  map f := ModuleCat.ofHom (f.hom.baseChange R)
  map_id M := by
    apply ModuleCat.hom_ext
    ext a
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext a
    rfl

instance : (extend.{u,w} R).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    exact LinearMap.baseChange_add (A := R) f.hom g.hom

def dual : (ModuleCat.{v} R)ᵒᵖ ⥤ ModuleCat.{max u v} R where
  obj M := ModuleCat.of R (Module.Dual R M.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (dual.{u,v} R).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact a.map_add _ _

abbrev base (C : ChainComplex (ModuleCat.{w} ℤ) ℕ) :=
  ((extend R).mapHomologicalComplex _).obj C

abbrev co (C : ChainComplex (ModuleCat.{v} R) ℕ) : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  ((dual R).mapHomologicalComplex _).obj C.op

abbrev back (C : CochainComplex (ModuleCat.{v} R) ℕ) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ((dual R).mapHomologicalComplex _).obj C.op

def graded (C : CochainComplex (ModuleCat.{v} R) ℕ) : CochainComplex (ModuleCat.{v} R) ℕ where
  X n := C.homology n
  d _ _ := 0
  shape _ _ _ := rfl

variable (X : Type w) [TopologicalSpace X] [CWStructure X]
abbrev cellular := CCell (empty X)
abbrev singular := Sing (empty X)
abbrev cochains := co R (base R (singular X))
abbrev totalH := DirectSum ℕ fun i => ↥((cochains R X).homology i)

def Expected.model : Prop :=
  ∀ (X : Type w) [TopologicalSpace X] [CWStructure X] [Finite (Σ n, Cell X n)],
    Nonempty (HomotopyEquiv (cellular X) (singular X)) ∧
    (∀ n, Module.Free ℤ ((cellular X).X n) ∧ Module.Finite ℤ ((cellular X).X n)) ∧
    (∃ N, ∀ n : ℕ, N ≤ n → Subsingleton ((cellular X).X n)) ∧
    ∀ (R : Type u) [CommRing R],
      Nonempty (HomotopyEquiv (base R (cellular X)) (base R (singular X))) ∧
      Nonempty (HomotopyEquiv (co R (base R (cellular X))) (cochains R X)) ∧
      (Module.Free R (totalH R X) → Module.Finite R (totalH R X) →
        Nonempty (HomotopyEquiv (co R (base R (cellular X))) (graded R (cochains R X))) ∧
        Nonempty (HomotopyEquiv (base R (cellular X)) (back R (graded R (cochains R X)))))
end JointTopology.BFiniteModel
