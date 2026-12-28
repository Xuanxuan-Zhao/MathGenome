import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LiftResidue
import Mathlib.GroupTheory.OrderOfElement

namespace JointFoundations.FND03.Valued.Laws
open IntermediateField
universe u v w

/-- The base can be any Henselian field over which the power is defined. -/
def radical_defectless : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) (r : Lˣ) (n : ℕ) (a : K),
    Henselian A → 0 < n → n.Coprime (ringExpChar (Residue A)) →
    (r : L) ^ n = algebraMap K L a → K⟮(r : L)⟯ = ⊤ →
    FiniteDimensional K L ∧ DegreeEquality h ∧
    let m := addOrderOf (↑(finiteValue B r) : Gamma B ⧸ (valueHom h).range)
    m ∣ n ∧ ∃ b : Kˣ, valueHom h (finiteValue A b) = m • finiteValue B r ∧
      ∃ s : B, IsUnit s ∧ (s : L) = (r : L) ^ m / algebraMap K L b ∧
        (s : L) ^ (n / m) ∈ Set.range (algebraMap K L) ∧ UnramifiedGenerator h s ∧
        let S := K⟮(s : L)⟯
        ∃ j : IsValuedEmbedding (B.comap S.val.toRingHom) B (algebraMap S L),
          Module.finrank S L = m ∧ ramificationIndex j = m

def radical_base_change : Prop :=
  ∀ {F : Type w} [Field F] {K : Type u} [Field K] {L : Type v} [Field L]
    [Algebra F K] [Algebra K L] {V : ValuationSubring F}
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding V A (algebraMap F K) →
    ∀ (h : IsValuedEmbedding A B (algebraMap K L)) (r : Lˣ) (n : ℕ) (a : F),
    Henselian A → 0 < n → n.Coprime (ringExpChar (Residue V)) →
    (r : L) ^ n = algebraMap K L (algebraMap F K a) → K⟮(r : L)⟯ = ⊤ →
    FiniteDimensional K L ∧ DegreeEquality h

end JointFoundations.FND03.Valued.Laws
