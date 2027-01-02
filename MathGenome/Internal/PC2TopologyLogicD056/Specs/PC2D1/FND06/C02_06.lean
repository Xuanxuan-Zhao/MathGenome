import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TreeOrder

namespace PC2D1.FND06.C02_06
open FND05.SequenceTrees TreeOrder Analytic TopologicalSpace
universe u

def IF : Set Tr := {T | (body (asTree T)).Nonempty}

namespace Expected
def trees_closed : Prop := IsClosed trees
def trees_polish : Prop := PolishSpace Tr

def if_complete : Prop :=
  ∀ [PolishSpace Tr], analytic IF ∧
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
      (A : Set X), analytic A → ∃ f : X → Tr, Continuous f ∧ A = f ⁻¹' IF

def wf_complete : Prop :=
  ∀ [PolishSpace Tr], coanalytic WF ∧
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
      (A : Set X), coanalytic A → ∃ f : X → Tr, Continuous f ∧ A = f ⁻¹' WF

def wo_complete : Prop :=
  coanalytic WO ∧
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
      (A : Set X), coanalytic A → ∃ f : X → Code, Continuous f ∧ A = f ⁻¹' WO
end Expected
end PC2D1.FND06.C02_06
