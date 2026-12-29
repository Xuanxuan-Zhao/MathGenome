import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeriesData

noncomputable section
namespace JointExpansions.AN14

-- Export the canonical definitions shared with downstream specifications.
namespace SeriesData
abbrev rising := AN14.rising
abbrev allowed := AN14.allowed
abbrev gaussSeries := AN14.gaussSeries
abbrev regularizedGaussSeries := AN14.regularizedGaussSeries
abbrev gaussOperator := AN14.gaussOperator
abbrev wronskian := AN14.wronskian
abbrev principalPower := AN14.principalPower
abbrev gaussDomain := AN14.gaussDomain
end SeriesData

theorem rising_eq_prod (a : ℂ) (n : ℕ) :
    rising a n = ∏ j ∈ Finset.range n, (a + j) := by
  unfold rising
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_right, Finset.prod_range_succ, ih]

end JointExpansions.AN14
