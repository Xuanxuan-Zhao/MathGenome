import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDeterminantConcavity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTTransportJacobian

open MeasureTheory
open scoped ENNReal
namespace A056.OT

private lemma densityRoot {r w : ℝ≥0∞} {J : ℝ} (hJ : 0 < J)
    (h : r = w * ENNReal.ofReal J) (q : ℝ) :
    w.toReal ^ (-q) = J ^ q * r.toReal ^ (-q) := by
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le,
    Real.mul_rpow ENNReal.toReal_nonneg hJ.le, mul_left_comm, Real.rpow_neg hJ.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hJ q).ne', mul_one]

private lemma detBound {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {L M : E d →L[ℝ] E d} (he : a • L + b • M = ContinuousLinearMap.id ℝ (E d))
    (B : Module.Basis (Fin d) ℝ (E d))
    (hL : (L.toLinearMap.toMatrix B B).PosDef)
    (hM : (M.toLinearMap.toMatrix B B).PosDef) :
    a * LinearMap.det L.toLinearMap ^ (1 / (d : ℝ)) +
    b * LinearMap.det M.toLinearMap ^ (1 / (d : ℝ)) ≤ 1 := by
  have he' : a • L.toLinearMap + b • M.toLinearMap = LinearMap.id :=
    congrArg (fun f : E d →L[ℝ] E d => f.toLinearMap) he
  have h := (concaveOn_detRoot hd).2 (x := L.toLinearMap.toMatrix B B)
    (y := M.toLinearMap.toMatrix B B) hL hM ha hb hab
  dsimp only at h
  rw [← map_smul, ← map_smul, ← map_add, he', LinearMap.toMatrix_id,
    Matrix.det_one, Real.one_rpow, LinearMap.det_toMatrix, LinearMap.det_toMatrix] at h
  exact h

theorem inverseInterpolation : Spec.inverseInterpolation := by
  intro d hd μ ν w v hw ew hv ev π ho t ht ht' a b m
  have ha : (μ.law : Measure (E d)) ≪ volume := ew ▸ withDensity_absolutelyContinuous volume w
  have hb : (ν.law : Measure (E d)) ≪ volume := ev ▸ withDensity_absolutelyContinuous volume v
  obtain ⟨hac, u, S, T, _, _, hsupp, hl, _, hinv, gs, gt, ls, lt, _, ms, mt,
    F, R, D, _, _, _, _, _, hD, hf, _, _, _, hi, hi', _⟩ :=
    inverseTransport hd μ.2 ν.2 ha hb (π := π) (.inr ho) t ht ht'
  obtain ⟨r, hr, er, _⟩ := density_exists hac
  have hder := OTPotential.resolventDerivatives ht ht' (u := u) hl gs gt ls lt
  refine ⟨hac, r, S, T, hr, er, ls, lt, fun p hp => hinv _ _ (hsupp p hp),
    hl, ms, mt, hder, ?_⟩
  have es := (transportJacobian hr.aemeasurable er hw ew ls ms hD hf hi
    (hder.mono fun _ h => h.2.2.1)).2
  have et := (transportJacobian hr.aemeasurable er hv ev lt mt hD hf hi'
    (hder.mono fun _ h => h.2.2.2.1)).2
  filter_upwards [es, et, hac.ae_le hder] with z hs ht₁ hz
  obtain ⟨pr, fr, pw, fw, p, j, i⟩ := hs
  obtain ⟨_, _, pv, fv, q, k, l⟩ := ht₁
  refine ⟨pr, fr, pw, fw, pv, fv, i, l, ?_⟩
  have bound := detBound hd (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel _ _)
    hz.2.2.2.2 (EuclideanSpace.basisFun (Fin d) ℝ).toBasis p q
  rw [densityRoot j i, densityRoot k l, ← mul_assoc, ← mul_assoc, ← add_mul]
  exact (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans_eq
    (one_mul _)

end A056.OT
