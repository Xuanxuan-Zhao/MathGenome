import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeData

namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Forms

def boundaryDistance_pos : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n},
    admissibleValue F U y → 1 ≤ n → U.Nonempty → 0 < boundaryDistanceValue F U y

def exists_choice : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n},
    admissibleValue F U y → 1 ≤ n → U.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ G w, choiceValue F U y G w ∧ approximationValue F U ε G ∧ testFormValue y ε w

def choiceIntegral_eq : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n}
    {G H : E n → E n} {w v : fieldValue n n},
    choiceValue F U y G w → choiceValue F U y H v →
      choiceIntegralValue U G w = choiceIntegralValue U H v

end Specs.FourVolumeAnalysis.AN17.Brouwer
