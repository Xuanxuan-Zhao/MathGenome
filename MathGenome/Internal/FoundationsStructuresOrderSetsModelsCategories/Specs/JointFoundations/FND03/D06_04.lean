import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TameEquiv
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AngularRetraction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MixedExample

namespace JointFoundations.FND03.AKE
open FirstOrder FirstOrder.Language Valued ValuedSyntax Interpret RingTranslation
universe u

def tameEquivalenceType : Prop :=
  ∀ {K L : Type u} [Field K] [Field L]
    (A : ValuationSubring K) (B : ValuationSubring L)
    (p : ℕ) [CharP K p] [CharP L p] [CharP (Residue A) p] [CharP (Residue B) p],
    Tame A → Tame B →
    letI := divStructure A
    letI := divStructure B
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (K ≅[divLanguage] L) ↔
      (Gamma A ≅[orderedGroup] Gamma B) ∧ (Residue A ≅[pureRing] Residue B)

def tameElementaryType : Prop :=
  ∀ {K L : Type u} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (i : IsValuedEmbedding A B f), Tame A → Tame B → AngularRetraction.Sides i →
    letI := divStructure A
    letI := divStructure B
    Preserves divLanguage f

def mixedObstructionType : Prop :=
  ∃ (h : Fact (¬ IsSquare (3 : ℚ_[3]))) (k : Fact (¬ IsSquare (6 : ℚ_[3]))),
    letI := h
    letI := k
    ∃ (A : ValuationSubring (Mixed.K 3)) (B : ValuationSubring (Mixed.K 6)),
      letI := divStructure A
      letI := divStructure B
      CharZero (Mixed.K 3) ∧ CharZero (Mixed.K 6) ∧ Henselian A ∧ Henselian B ∧
      Nonempty (Gamma A ≃+o ℤ) ∧ Nonempty (Gamma B ≃+o ℤ) ∧
      Nonempty (Residue A ≃+* ZMod 3) ∧ Nonempty (Residue B ≃+* ZMod 3) ∧
      Nonempty (Gamma A ≃+o Gamma B) ∧ Nonempty (Residue A ≃+* Residue B) ∧
      (∃ x : Mixed.K 3, x^2 = 3) ∧ ¬ (∃ x : Mixed.K 6, x^2 = 3) ∧
      ¬ (Mixed.K 3 ≅[divLanguage] Mixed.K 6)

end JointFoundations.FND03.AKE
