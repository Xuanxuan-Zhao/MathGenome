import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBiconjugacy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFenchel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInteriorPotential
import Mathlib.Analysis.Calculus.Rademacher

open MeasureTheory
open scoped NNReal RealInnerProductSpace
namespace A056.OTPotential

theorem biconjugacy {n : ℕ} {u : E n → EReal} {K : ℝ≥0} (hu : ProperConvex u)
    (hfin : finiteDomain u = Set.univ) (hl : LipschitzWith K (realPart u)) :
    conjugate (conjugate u) = u := by
  have val (x : E n) : (realPart u x : EReal) = u x := by
    have hx : x ∈ finiteDomain u := by rw [hfin]; trivial
    exact EReal.coe_toReal hx.2 hx.1
  funext z
  apply le_antisymm
  · apply iSup_le
    intro y
    exact (EReal.sub_le_iff_le_add (.inl (conjugate_ne_bot hu y)) (.inr (hu.1 z))).mpr
      (fenchel hu z y)
  have hd : Dense {x | _root_.DifferentiableAt ℝ (realPart u) x} :=
    Measure.dense_of_ae (hl.ae_differentiableAt (μ := volume))
  -- A continuous lower bound for the supporting plane evaluated at z.
  let f (x : E n) : EReal := ((realPart u x - K * dist x z : ℝ) : EReal)
  have hc : Continuous f := continuous_coe_real_ereal.comp
    (hl.continuous.sub (continuous_const.mul (continuous_id.dist continuous_const)))
  have bound : {x | _root_.DifferentiableAt ℝ (realPart u) x} ⊆
      {x | f x ≤ conjugate (conjugate u) z} := by
    intro x hx
    have hs := hu.gradient_mem_subdifferential (x := x)
      ⟨by simp [hfin], hx⟩
    -- Evaluate support along x - z to control the loss along z - x.
    have ha := (affine_bounds hs).1 (x + (x - z))
    rw [← val, EReal.coe_le_coe_iff, add_sub_cancel_left] at ha
    have hb := hl.le_add_mul (x + (x - z)) x
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm] at hb
    change f x ≤ conjugate (conjugate u) z
    refine le_trans ?_ (le_iSup (fun y => (⟪z, y⟫ : EReal) - conjugate u y) (gradient u x))
    unfold f
    rw [conjugate_at_support hu hs, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      real_inner_comm (gradient u x) z]
    rw [inner_sub_right] at ha
    linarith only [ha, hb]
  have hz : f z ≤ conjugate (conjugate u) z :=
    closure_minimal bound (isClosed_le hc continuous_const) (hd z)
  simpa [f, val] using hz

end A056.OTPotential
