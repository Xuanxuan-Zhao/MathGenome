import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_02

namespace FourVolumes.EQ01.C07_02
universe u

theorem convexConstraint : Spec.convexConstraint.{u} := by
  intro V _ _ _ a M α hb hα hc f K hn hcl hcv
  apply FourVolumeAnalysis.AN17.stampacchia K hn hcl hcv a.toLinearMap₁₂ M α _ hα hc f
  intro x y
  rw [← Real.norm_eq_abs]
  exact hb x y

theorem affineConstraint : Spec.affineConstraint.{u} := by
  intro V _ _ a f K w Z hK u hu
  have huw := (hK u).mp hu
  constructor
  · intro h z hz
    have test : ∀ d ∈ Z, f d ≤ a u d := by
      intro d hd
      have hm : u + d ∈ K := by
        apply (hK _).mpr
        rw [add_sub_right_comm]
        exact Z.add_mem huw hd
      simpa only [add_sub_cancel_left] using h (u + d) hm
    refine le_antisymm ?_ (test z hz)
    simpa only [map_neg, neg_le_neg_iff] using test (-z) (Z.neg_mem hz)
  · intro h v hv
    have hd := Z.sub_mem ((hK v).mp hv) huw
    rw [sub_sub_sub_cancel_right] at hd
    exact (h _ hd).ge

theorem skewEnergy : Spec.skewEnergy.{u} := by
  intro V _ _ a b f h v
  have hz : b v v = 0 := by linarith [h v v]
  exact ⟨hz, by change (a v v + b v v) / 2 - f v = _; rw [hz, add_zero]⟩

end FourVolumes.EQ01.C07_02
