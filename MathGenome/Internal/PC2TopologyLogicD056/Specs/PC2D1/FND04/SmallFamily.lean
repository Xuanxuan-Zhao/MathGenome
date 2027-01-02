import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetFamilies
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular

universe u
namespace PC2D1.FND04.SmallFamily
open SetFamilies ZFSet Ordinal
noncomputable section

def functionSet {A : ZFSet.{u}} (B : Family A) : ZFSet.{u} :=
  ZFSet.range (termGraph (A := B))

namespace Expected

def closure : Prop := ∀ (κ : Cardinal.{u}), κ.IsInaccessible →
  let U := vonNeumann κ.ord
  ZFSet.IsTransitive U ∧ (∅ : ZFSet) ∈ U ∧ Ordinal.omega0.toZFSet ∈ U ∧
  ∀ x ∈ U, ZFSet.card x < κ ∧ powerset x ∈ U ∧ ⋃₀ x ∈ U ∧
    (∀ z : ZFSet, z ⊆ x → z ∈ U) ∧
    ∀ y ∈ U, insert x y ∈ U ∧ x ∪ y ∈ U ∧ pair x y ∈ U ∧ prod x y ∈ U

def families : Prop := ∀ (κ : Cardinal.{u}), κ.IsInaccessible →
  let U := vonNeumann κ.ord
  ∀ (A : ZFSet) (_ : A ∈ U) (B : Family A), (∀ a, B a ∈ U) →
    (∃ β < κ.ord, ∀ a, (B a).rank < β) ∧
    ZFSet.range B ∈ U ∧ graph A B ∈ U ∧ extend B ∈ U ∧ ZFSet.iUnion B ∈ U ∧
    functionSet B ⊆ powerset (extend B) ∧ functionSet B ∈ U

end Expected
end
end PC2D1.FND04.SmallFamily
