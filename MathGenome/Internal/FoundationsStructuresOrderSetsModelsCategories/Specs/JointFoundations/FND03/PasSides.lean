import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pas
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedInterpret

namespace JointFoundations.FND03.Pas
open Sorted ValuedSyntax Valued Interpret RingTranslation FirstOrder FirstOrder.Language
universe u

def sidesEquivType : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] (A : ValuationSubring K) (B : ValuationSubring L)
    [CharZero (Residue A)] [CharZero (Residue B)], Henselian A → Henselian B →
    ∀ (ac : Angular A) (bc : Angular B),
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (Gamma A ≅[orderedGroup] Gamma B) → (Residue A ≅[pureRing] Residue B) →
    ∀ p : Sorted.Sentence (signature true),
      Holds (denefPas A ac) p (fun j => j.elim) ↔ Holds (denefPas B bc) p (fun j => j.elim)

def sidesElementaryType : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] (A : ValuationSubring K) (B : ValuationSubring L)
    [CharZero (Residue A)] [CharZero (Residue B)], Henselian A → Henselian B →
    ∀ (ac : Angular A) (bc : Angular B) (f : K →+* L) (h : IsValuedEmbedding A B f),
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (∀ z, bc.val (f z) = residueMap h (ac.val z)) →
    Preserves orderedGroup (valueMap h) → Preserves pureRing (residueMap h) →
    Sorted.Elementary (M := denefPas A ac) (N := denefPas B bc)
      (fun s => match s with
        | .field => f
        | .residueField => residueMap h
        | .group => WithTop.map (valueMap h))

end JointFoundations.FND03.Pas
