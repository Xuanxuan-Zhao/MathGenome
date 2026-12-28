import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PasSides
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AngularRetraction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LargePrime

namespace JointFoundations.FND03.AKE
open JointFoundations.FND03.Valued ValuedSyntax Interpret RingTranslation FirstOrder FirstOrder.Language Sorted
universe u v

def equivalenceType : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] (A : ValuationSubring K) (B : ValuationSubring L)
    [CharZero (Residue A)] [CharZero (Residue B)], Henselian A → Henselian B →
    letI := divStructure A
    letI := divStructure B
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (K ≅[divLanguage] L) ↔ (Gamma A ≅[orderedGroup] Gamma B) ∧ (Residue A ≅[pureRing] Residue B)

def inclusionType : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L] (A : ValuationSubring K) (B : ValuationSubring L)
    [CharZero (Residue A)] [CharZero (Residue B)], Henselian A → Henselian B →
    ∀ (f : K →+* L) (h : IsValuedEmbedding A B f),
    letI := divStructure A
    letI := divStructure B
    Preserves divLanguage f ↔ AngularRetraction.Sides h

def primeTransferType : Prop :=
  ∀ φ : Sorted.Sentence (signature true), ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
    ∃ (hq : IsAngularComponent (PAdic.integers p) (PAdic.angular p))
      (ht : IsAngularComponent (Laurent.ringOfIntegers (ZMod p)) Laurent.angular),
      Holds (denefPas (PAdic.integers p) ⟨PAdic.angular p, hq⟩) φ (fun j => j.elim) ↔
      Holds (denefPas (Laurent.ringOfIntegers (ZMod p)) ⟨Laurent.angular, ht⟩) φ (fun j => j.elim)

def threeTransferType : Prop :=
  ∀ φ : Sorted.Sentence (signature false), ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
    (Holds (threeSorted (PAdic.integers p)) φ (fun j => j.elim) ↔
    Holds (threeSorted (Laurent.ringOfIntegers (ZMod p))) φ (fun j => j.elim))

def divTransferType : Prop :=
  ∀ φ : divLanguage.Sentence, ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
    letI := divStructure (PAdic.integers p)
    letI := divStructure (Laurent.ringOfIntegers (ZMod p))
    (ℚ_[p] ⊨ φ) ↔ (LaurentSeries (ZMod p) ⊨ φ)

end JointFoundations.FND03.AKE
