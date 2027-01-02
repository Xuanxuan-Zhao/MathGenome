import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Homogeneity

namespace PC2D1.FND06.D01_09d1.Expected
open Homogeneity JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
universe u

def equivalence : Prop :=
  ∀ {A : Type u} [Nonempty A] (E : A → A → Prop) (ω X γ T η : A),
    homogeneous E ω X γ T η ↔ modelHomogeneous E ω X γ T η

def filterBranch : Prop :=
  ∀ {A : Type u} [Nonempty A] (E : A → A → Prop) (ω X γ T η μ : A),
    filterSystem E ω X γ T η μ → ∀ x, finiteSeq E X ω x →
      (projects E ω X γ T x ↔ simultaneous E ω γ μ x)

def modelBranch : Prop :=
  ∀ {A : Type u} [Nonempty A] (E : A → A → Prop) (ω X γ T η : A)
    (M : A → Set A) (j : A → A → A → A) (f : A),
    modelSystem E ω X γ T η M j f → ∀ x, finiteSeq E X ω x →
      (projects E ω X γ T x ↔ limitWF E ω x M j)

end PC2D1.FND06.D01_09d1.Expected
