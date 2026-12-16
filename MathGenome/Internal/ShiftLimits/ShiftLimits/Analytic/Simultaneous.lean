import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Simultaneous
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Simultaneous
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelDefs

open LocalUniformity
open LocalUniformity.SimultaneousModelSpec (meanLocalGowers)

namespace ShiftLimits.Analytic.Simultaneous

universe u v

theorem simultaneousApproximation :
    SimultaneousSpec.simultaneousApproximationStatement.{u,v} := by
  have hchoiceRule : ModelSpec.choiceRuleStatement := by
    obtain ⟨select, hselect⟩ := OrdinaryV89.ModelDefs.choice_rule
    exact ⟨select, fun f X hf hm hX =>
      hselect f X hf ((OrdinaryV89.multiplicative_dichotomy f).mp hm) hX⟩
  obtain ⟨hcoeff, hmean, hlong, hdist⟩ := OrdinaryV89.Simultaneous.simultaneousApproximation
  refine ⟨hchoiceRule, hcoeff, ?_, hlong, hdist⟩
  intro N k d M B F hF j hj ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨X₁, H₁, hcorr⟩ :=
    OrdinaryV89.Simultaneous.localCorrelations B F hF (ε / 2) hhalf
  obtain ⟨X₂, H₂, hgowers⟩ := hmean j hj (ε / 2) hhalf
  refine ⟨max X₁ X₂, max H₁ H₂, ?_⟩
  intro X H f a hX hH hadm hf hm ha
  let b := ModelSpec.remainder f X a
  have hcorr' := hcorr X H f a ((le_max_left _ _).trans hX)
    ((le_max_left _ _).trans hH) hadm hf hm ha
  have hgowers' := hgowers X H f a ((le_max_right _ _).trans hX)
    ((le_max_right _ _).trans hH) hadm hf hm ha
  change |AtomSpec.localUniformity F b X H / (X * H) + meanLocalGowers j b X H| < ε
  calc
    _ ≤ |AtomSpec.localUniformity F b X H / (X * H)| + |meanLocalGowers j b X H| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hcorr' hgowers'
    _ = ε := add_halves ε

end ShiftLimits.Analytic.Simultaneous
