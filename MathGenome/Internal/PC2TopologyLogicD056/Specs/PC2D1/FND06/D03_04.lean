import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinSections
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_06
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_07

namespace PC2D1.FND06.D03_04.Expected
open FND05 SequenceTrees KBOrder Presented
universe u v

def kleeneTree : Prop :=
  ∃ T : SequenceTrees.Tree ℕ, Lightface.RecursiveTree none T ∧
    (body T).Nonempty ∧ ∀ x ∈ body T, x ∉ C05_05.HYP none

def gandyBasis : Prop :=
  ∀ A : Set Baire, A.Nonempty → Lightface.Sigma11 none (C05_02.reals A) →
    ∃ x ∈ A, omegaOne (some (Lightface.graph x)) = churchKleene ∧
      churchKleene = omegaOne none

def countable : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Lightface.Base) (D : Data X),
    FastCodes.Available z D → ∀ A : Set X, Sigma11 z D A → A.Countable →
      ∀ x ∈ A, Lightface.Delta11 (m := 2) (r := 0) z
        (fun a _ => canonical D x (a 0) = a 1)

def sections : Prop := ThinSections.Expected.sections.{u,v}

end PC2D1.FND06.D03_04.Expected
