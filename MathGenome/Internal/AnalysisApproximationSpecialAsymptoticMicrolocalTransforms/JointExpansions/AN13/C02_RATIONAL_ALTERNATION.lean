import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_EXISTENCE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.RationalDescent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.RationalRigidity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best

namespace JointExpansions.AN13

variable {a b : ℝ}

theorem rationalAlternation (hab : a < b) {m n : ℕ} (f r : C(Set.Icc a b, ℝ))
    (hr : r ∈ rationalClass a b m n) (he : 0 < ‖f - r‖) :
    IsBest f (rationalClass a b m n) r ↔
      HasIntervalAlternant (f - r) (m + n - rationalDefect m n r + 2) := by
  rw [isBest_iff]
  constructor
  · intro hbest
    by_contra hnone
    obtain ⟨g, hg, hlt⟩ := rationalDescent hab f r hr he hnone
    exact (hbest.2 g hg).not_gt hlt
  · rintro ⟨_, _, x, ε, hx, hε, halt⟩
    refine ⟨hr, fun g hg => le_of_not_gt ?_⟩
    intro hlt
    have hgr := rationalRigidity hab hr he x hx ε hε halt g hg hlt.le
    exact hlt.ne (congrArg (fun s => ‖f - s‖) hgr)

theorem rationalUniqueBest (hab : a < b) (m n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    ∃! r, IsBest f (rationalClass a b m n) r := by
  obtain ⟨r, hr⟩ := rationalExistence hab m n f
  refine ⟨r, hr, ?_⟩
  intro g hg
  have herr : ‖f - g‖ = ‖f - r‖ := hg.2.trans hr.2.symm
  rcases (norm_nonneg (f - r)).eq_or_lt with hz | he
  · have hfr : f = r := sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
    have hfg : f = g := sub_eq_zero.mp (norm_eq_zero.mp (herr.trans hz.symm))
    exact hfg.symm.trans hfr
  · obtain ⟨_, _, x, ε, hx, hε, halt⟩ := (rationalAlternation hab f r hr.1 he).mp hr
    exact rationalRigidity hab hr.1 he x hx ε hε halt g hg.1 herr.le

end JointExpansions.AN13
