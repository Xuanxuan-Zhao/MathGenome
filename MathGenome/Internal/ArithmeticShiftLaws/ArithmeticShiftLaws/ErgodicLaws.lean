import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ErgodicLaws
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueRepresentation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueConverse
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.NecessityD

open MeasureTheory

namespace ArithmeticShiftLaws

universe u v

theorem ergodicModelLaws : ErgodicLawsSpec.ergodicModelLawsStatement.{u, v} := by
  intro E _ _ law
  constructor
  · rintro ⟨hmodel, hergodic⟩
    exact residueRepresentation.{u, v} law hmodel hergodic
  · intro hresidue
    obtain ⟨hergodic, hmodel⟩ := residueSamplingErgodic.{u, v} law hresidue
    exact ⟨hmodel, hergodic⟩

theorem ergodicResidueRealization : ErgodicLawsSpec.ergodicResidueRealizationStatement := by
  intro r d law hresidue
  exact deterministicResidueRealization r law d hresidue

theorem ergodicOrdinaryShiftLaws : ErgodicLawsSpec.ergodicOrdinaryShiftLawsStatement := by
  intro hI hL r d law
  constructor
  · rintro ⟨hergodic, N, X, hN, hphase, hlimit⟩
    obtain ⟨marked, hproj, hext⟩ :=
      ordinaryNecessity hI hL r d X N hN.2 law hphase hlimit
    obtain ⟨I, hIcountable, φ, t, κ, joint, _, _, _, hmarked, hmodel, _⟩ := hext
    have hobs : ModelSpec.observationLaw joint = law := by
      rw [← hproj, ← hmarked]
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ModelSpec.observationLaw, ProbabilityMeasure.toMeasure_map]
      symm
      exact Measure.map_map (by fun_prop) (by fun_prop)
    exact (ergodicModelLaws.{0, 0} law).1
      ⟨⟨I, hIcountable, joint.map Prod.fst, κ, joint, hmodel, hobs⟩, hergodic⟩
  · intro hresidue
    obtain ⟨hergodic, N, X, hN, hphase, halong⟩ := ergodicResidueRealization r d law hresidue
    exact ⟨hergodic, N, X, hN, hphase, id, strictMono_id, halong⟩

end ArithmeticShiftLaws
