import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchLimit
import Mathlib.SetTheory.ZFC.Ordinal

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.IllFoundedLimit
open BranchLimit

abbrev Z := ZFSet.{1}
abbrev R (x y : Z) := x ∈ y
abbrev Dom (S : SetTheory.SetStructure R) := {x // R x S.domain}
abbrev Rel (S : SetTheory.SetStructure R) (x y : Dom S) :=
  graphValue R S.edges x.val y.val

def Expected.exampleLimit : Prop :=
  ∃ (S : SetTheory.SetStructure R) (C : Chain.{2}),
    (∀ i, C.M i = Dom S) ∧
    (∀ i, WellFounded (C.E i) ∧ IsStrictTotalOrder _ (C.E i)) ∧
    (∃ e : ∀ i, C.M i ≃ Dom S, (∀ i x y, C.E i x y ↔ Rel S (e i x) (e i y)) ∧
      ∀ {i k} (h : i ≤ k) {n} (p : TupleForm n) s,
        SetTheory.codedTruth S p (e i ∘ s) ↔
        SetTheory.codedTruth S p (e k ∘ C.j h ∘ s)) ∧
    ¬ WellFounded C.edge
end PC2D1.FND06.IllFoundedLimit
