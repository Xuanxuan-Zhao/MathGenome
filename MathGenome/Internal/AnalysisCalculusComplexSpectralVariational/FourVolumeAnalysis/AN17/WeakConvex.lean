import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.WeakConvex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Weak
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.WeakLowerSemicontinuity

open VariationalNotes.Existence.Specs
universe u
namespace FourVolumeAnalysis.AN17

/-- Real thresholds suffice even at the two infinite values. -/
private theorem lsc_of_real_sublevels {Y : Type u} [TopologicalSpace Y] (f : Y → EReal)
    (h : ∀ r : ℝ, IsClosed (f ⁻¹' Set.Iic (r : EReal))) :
    LowerSemicontinuous f := by
  intro x b hb
  obtain ⟨r, hbr, hrx⟩ := EReal.exists_between_coe_real hb
  have ho : IsOpen (f ⁻¹' Set.Ioi (r : EReal)) := by
    rw [← Set.compl_Iic, Set.preimage_compl]
    exact (h r).isOpen_compl
  exact Filter.Eventually.mono (ho.mem_nhds (show x ∈ f ⁻¹' Set.Ioi (r : EReal) from hrx))
    (fun _ hy => hbr.trans hy)

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem weakClosed_of_isClosed_convex (C : Set X) (hC : IsClosed C) (hc : Convex ℝ C) :
    @IsClosed X (weakTopology X) C :=
  (weakClosed_iff C).2
    (VariationalNotes.ConvexAnalysis.normClosed_convex_isWeaklyClosed C hC hc)

theorem weakLowerSemicontinuous_of_convex (f : X → EReal)
    (hc : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hl : LowerSemicontinuous f) :
    @LowerSemicontinuous X EReal (weakTopology X) _ f := by
  apply @lsc_of_real_sublevels X (weakTopology X) f
  intro r
  apply weakClosed_of_isClosed_convex _ (hl.isClosed_preimage (r : EReal))
  intro x hx y hy a b ha hb hab
  have h := hc (x := (x, r)) (y := (y, r)) hx hy ha hb hab
  change f (a • x + b • y) ≤ ((a * r + b * r : ℝ) : EReal) at h
  rw [← add_mul, hab, one_mul] at h
  exact h

end FourVolumeAnalysis.AN17
