import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CofactorBound
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cofactor

open Filter LocalUniformity

namespace OrdinaryV89.CofactorBound

open CofactorBoundSpec

theorem cofactor_bound : cofactorBoundStatement := by
  intro t X Y h P ν r κ ht hdil hκ hlong
  classical
  -- The dilation law supplies a prime coefficient family at each sufficiently
  -- large index. The cofactor polynomial depends only on the remainder.
  let a (j : ℕ) : ArithmeticSequence :=
    if hj : ∃ b, DilSpec.DilationHypotheses t.B (X j) (r j) b then
      Classical.choose hj
    else 0
  have ha : ∀ᶠ j in atTop, TerminalDataSpec.IsRemainder t (X j) (r j) (a j) :=
    hdil.mono fun j hj => by
      simpa only [a, dite_eq_left hj, TerminalDataSpec.IsRemainder] using Classical.choose_spec hj
  exact Cofactor.cofactor_bound t X Y h P ν r a κ
    (TransferData.terminalData_to_companion atTop t X Y h P ν ht) ha hκ hlong

theorem cofactor_bound_of_long_criterion : cofactorBoundOfLongCriterionStatement := by
  intro t X Y h P ν r ht hdil hlong
  obtain ⟨κ, hκ, hbound⟩ := hlong
  exact ⟨κ, hκ, cofactor_bound t X Y h P ν r κ ht hdil hκ hbound⟩

theorem recombination : recombinationStatement := by
  intro t X Y h P ν r a ht ha
  exact Cofactor.recombination t X Y h P ν r a
    (TransferData.terminalData_to_companion atTop t X Y h P ν ht) ha

theorem second_majorant : secondMajorantStatement := by
  intro t X Y h P ν r a ht ha
  exact Cofactor.second_majorant t X Y h P ν r a
    (TransferData.terminalData_to_companion atTop t X Y h P ν ht) ha

end OrdinaryV89.CofactorBound
