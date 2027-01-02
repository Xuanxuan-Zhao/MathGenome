import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SmallFamily
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetTrees

universe u
namespace PC2D1.FND04.C04_06.Expected
open SetFamilies SetTrees ZFSet
open scoped Classical

/-- The singleton is both the unit type and the ordinal one.
The two products tag coproduct elements with zero and one. -/
def finiteData : Prop := ∀ (κ : Cardinal.{u}), κ.IsInaccessible →
  let U := vonNeumann κ.ord
  let one : ZFSet.{u} := {∅}
  one ∈ U ∧
  (∀ A ∈ U, ∀ D ∈ U, prod {(∅ : ZFSet)} A ∪ prod {one} D ∈ U) ∧
  (∀ A ∈ U, ∀ a b : A, (if a = b then one else ∅) ∈ U)

/-- Words are finite ordinal graphs. W uses only graphs satisfying
SetTrees.Valid, including well-foundedness in the ambient theory. -/
def trees : Prop := ∀ (κ : Cardinal.{u}), κ.IsInaccessible →
  let U := vonNeumann κ.ord
  ∀ (A : ZFSet) (_ : A ∈ U) (B : Family A), (∀ a, B a ∈ U) →
    let words := ZFSet.range (wordCode B)
    words ⊆ powerset (prod Ordinal.omega0.toZFSet (extend B)) ∧
    words ∈ U ∧ W B ⊆ powerset (prod words A) ∧ W B ∈ U

/-- Includes empty and omega, the external family graph, total space
(dependent sum), union and full set of section graphs (dependent product). -/
def rankClosure : Prop :=
  SmallFamily.Expected.closure.{u} ∧ SmallFamily.Expected.families.{u} ∧
  finiteData.{u} ∧ trees.{u}

end PC2D1.FND04.C04_06.Expected
