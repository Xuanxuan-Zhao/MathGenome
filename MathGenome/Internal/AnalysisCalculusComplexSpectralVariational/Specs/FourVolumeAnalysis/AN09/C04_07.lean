import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric

noncomputable section
open ExpandedFA.Unbounded SymmetryAndDeficienciesSpec
namespace FourVolumeAnalysis.AN09.CayleySpec
open SymmetricSpec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : Operator ℂ H H)

def extensions : Set (Operator ℂ H H) := {T | S ≤ T ∧ selfAdjoint T}

abbrev Parameter := deficiencyPlus S ≃ₗᵢ[ℂ] deficiencyMinus S

def boundary (L : Parameter S) : deficiencyPlus S →ₗ[ℂ] H :=
  (deficiencyPlus S).subtype - (deficiencyMinus S).subtype.comp L.toLinearEquiv.toLinearMap

def classification (hd : Dense (S.domain : Set H)) : Prop :=
  (∃ e : Parameter S ≃ ↥(extensions S), ∀ L : Parameter S,
    (e L).val.domain = S.domain ⊔ (boundary S L).range ∧
    Disjoint S.domain (boundary S L).range ∧ Function.Injective (boundary S L) ∧
    ∀ (x : S.domain) (u : deficiencyPlus S),
      ((x : H) + (u : H) - (L u : H), S x + Complex.I • ((u : H) + (L u : H))) ∈
        (e L).val.graph) ∧
  ((extensions S).Nonempty ↔ deficiencyIndexPlusValue S hd = deficiencyIndexMinusValue S hd)

def closedExpected :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Operator ℂ H H) (h : symmetric S), S.IsClosed → classification S h.1

def closureExpected :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Operator ℂ H H) (h : symmetric S), S.IsClosable →
    extensions S = extensions S.closure ∧
    classification S.closure (h.1.mono S.le_closure.1)

end FourVolumeAnalysis.AN09.CayleySpec
