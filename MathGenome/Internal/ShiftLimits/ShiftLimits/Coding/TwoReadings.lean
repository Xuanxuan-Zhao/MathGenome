import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.TwoReadings
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineTwoReadings

namespace ShiftLimits.Coding.TwoReadings

open TwoReadingsSpec
open OrdinaryV89
open AffineRecordCodeSpec AffineRecordAccessSpec AffineFieldsSpec

theorem addresses : Addresses :=
  AffineTwoReadings.addresses

theorem reports : Reports :=
  AffineTwoReadings.reports

theorem recorded : Recorded :=
  AffineTwoReadings.recorded

theorem storedReports : StoredReports := by
  classical
  intro k v A R hR lambda Y T₀ n i partition e
  filter_upwards [reports R hR e i.val] with y hreports huse l
  have hdiv := (Finset.mem_filter.mp huse.1).2.1
  obtain ⟨h₀, h₁⟩ := hreports hdiv
  have hread (j : Fin 2) :
      readAt R j (AffineTwoReadingsSpec.address e (i.val : ℤ) j) y =
        readAt R j (R.forms j).intercept (dividedSample A e (i.val : ℤ) y) := by
    fin_cases j
    · simpa [readAt, hR, AffineTwoReadingsSpec.forms, AffineTwoReadingsSpec.address,
        A.prefixModel.dilate_one] using h₀.symm
    · simpa [readAt, hR, AffineTwoReadingsSpec.forms, AffineTwoReadingsSpec.address]
        using h₁.symm
  obtain ⟨hj, hrecord⟩ := recorded R hR lambda Y T₀ n i partition e y huse l
  exact ⟨hj, by simpa [AffineRecordCodeSpec.reports, hrecord] using congrArg Fin.succ (hread l)⟩

theorem factorsDivide : FactorsDivide :=
  AffineTwoReadings.factors

theorem residues : Residues :=
  AffineTwoReadings.residues

theorem twoHit : TwoHit :=
  AffineTwoReadings.twoHit

theorem zeroIntercept : ZeroIntercept :=
  AffineTwoReadings.zeroIntercept

end ShiftLimits.Coding.TwoReadings
