import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_MEYER_BESOV
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.MeyerNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BasisLorentz
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.StrongTail
import Batteries.Tactic.OpenPrivate

open MeasureTheory Specs.AN06.Fourier FourierAN06.Meyer.Spec Specs.FourierAN06.Scales
open scoped ENNReal NNReal

namespace JointExpansions.AN13
open private inner_inc from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.MeyerPairing
open Specs.JointExpansions.AN13 (approximationBounds frequencyGauge)
variable {ι 𝕂 H : Type} [RCLike 𝕂] [NormedAddCommGroup H] [InnerProductSpace 𝕂 H]

private lemma rankIdentity (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ)
    (hc : IsCoeffRearrangement b f c) (α : ℝ) (q : ScaleExponent)
    (hp : 0 < q.val.toReal) (he : 1 / q.val.toReal = 1/2 + α) :
    weightedEllQ q (fun n => (n.val : ℝ≥0∞) ^ (1/2 + α) * ENNReal.ofReal (c n.val)) =
    ellQ q (fun i => ‖b.repr f i‖ₑ) := by
  have ht := (ENNReal.toReal_pos_iff.mp hp).2.ne
  simp only [weightedEllQ, ellQ, ScaleDataSpec.weightedEllQ, ScaleDataSpec.ellQ, if_neg ht]
  apply congrArg (fun a : ℝ≥0∞ => a ^ q.val.toReal⁻¹)
  let g (x : ℝ) := ENNReal.ofReal x ^ q.val.toReal
  have gz : g 0 = 0 := by simp [g, ENNReal.zero_rpow_of_pos hp]
  have supp {X : Type} (a : X → ℝ) (h : ∀ i, 0 ≤ a i) :
      Function.support (fun i => g (a i)) ⊆ {i | 0 < a i} := by
    intro i hi
    exact (h i).lt_of_ne fun hz => hi (by simp only [← hz, gz])
  have pos : Function.support (fun i => g (c i)) ⊆ {i | 0 < i} := by
    intro i hi
    exact Nat.pos_of_ne_zero fun hz => hi (by simp only [hz, hc.1, gz])
  obtain ⟨e,heq⟩ := hc.2.2.2
  calc
    _ = ∑' n : ℕ+, g (c n.val) := by
      apply tsum_congr
      intro n
      have hn : (n.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.property.ne'
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← he,
        one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one, div_eq_mul_inv,
        mul_comm (n.val : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hn (by finiteness), mul_one]
    _ = ∑' n, g (c n) := tsum_subtype_eq_of_support_subset pos
    _ = ∑' i, g (coeffModulus b f i) := by
      rw [← tsum_subtype_eq_of_support_subset (supp c hc.2.1),
          ← tsum_subtype_eq_of_support_subset (supp (coeffModulus b f) (fun _ => norm_nonneg _))]
      refine Eq.trans ?_ (e.tsum_eq (fun i => g (coeffModulus b f i.val)))
      exact tsum_congr fun i => congrArg g (heq i)
    _ = _ := by simp only [g, coeffModulus, Specs.JointExpansions.AN13.coeffModulus, ofReal_norm]

private lemma transfer [CompleteSpace H] [Countable ι] (b : HilbertBasis ι 𝕂 H)
    (α : ℝ) (q : ScaleExponent) (ha : 0 < α) (hp : 0 < q.val.toReal)
    (he : 1 / q.val.toReal = 1/2 + α) (F : H → ℝ≥0∞)
    (hF : scaleEquivalent F (fun f => ellQ q (fun i => ‖b.repr f i‖ₑ))) :
    approximationBounds b α q F := by
  obtain ⟨A,D,hA,hD,h⟩ := hF
  constructor
  · obtain ⟨C,K,hC,hK,hb⟩ := basisLorentz.{0,0,0} α ha q
    refine ⟨C*D,A*K,mul_pos hC hD,mul_pos hA hK,?_⟩
    intro f
    obtain ⟨c,hc⟩ := exists_coeffRearrangement b f
    have hh := hb b f c hc
    dsimp only at hh
    rw [rankIdentity b f c hc α q hp he] at hh
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc (A : ℝ≥0∞)]
    exact ⟨hh.1.trans (mul_le_mul_right (h f).2 _),
      (h f).1.trans (mul_le_mul_right hh.2 _)⟩
  · have ht := (ENNReal.toReal_pos_iff.mp hp).2.ne
    have hd : 0 < 2 / q.val.toReal - 1 := by
      rw [show 2 / q.val.toReal = 2 * (1 / q.val.toReal) by ring, he]
      linarith
    let L := (2 / q.val.toReal - 1) ^ (-(1/2 : ℝ))
    have hl : 0 < L := Real.rpow_pos_of_pos hd _
    refine ⟨⟨L, hl.le⟩ * D, mul_pos hl hD, ?_⟩
    intro f hf n hn
    have bound := (h f).2
    simp only [ellQ, ScaleDataSpec.ellQ, if_neg ht] at bound
    have fin : (D : ℝ≥0∞) * F f ≠ ⊤ := ENNReal.mul_ne_top (by simp) hf.ne
    have sumfin : (∑' i, ‖b.repr f i‖ₑ ^ q.val.toReal) ≠ ⊤ := by
      intro hz
      exact fin (top_unique ((ENNReal.rpow_eq_top_iff.mpr
        (.inr ⟨hz, inv_pos.mpr hp⟩)).symm.le.trans bound))
    have sm := ENNReal.summable_toReal sumfin
    have realBound := ENNReal.toReal_mono fin bound
    rw [← ENNReal.toReal_rpow, ENNReal.tsum_toReal_eq (fun i =>
      ENNReal.rpow_ne_top_of_nonneg hp.le (by finiteness)), ENNReal.toReal_mul,
      ENNReal.coe_toReal] at realBound
    simp only [← ENNReal.toReal_rpow, toReal_enorm] at sm realBound
    refine (strongTail b f α q.val.toReal ha hp he sm n hn).trans ?_
    change L * (n : ℝ) ^ (-α) * _ ≤ (L * (D : ℝ)) * _ * _
    rw [one_div, mul_right_comm L (D : ℝ), mul_assoc (L * _)]
    exact mul_le_mul_of_nonneg_left realBound (by positivity)

theorem meyerBesov : Specs.JointExpansions.AN13.meyerBesov := by
  intro d hd χ hχ hev hone hzero
  obtain ⟨c,r,hc,_,_,_,hfreq,_⟩ := meyerResolution hd χ hχ hev hone hzero
  refine ⟨c,hc,?_⟩
  intro φ ψ U V hl ht B hb s q hs hsd he
  have ha : 0 < s / (d : ℝ) := div_pos hs (by exact_mod_cast hd)
  have hcoeff (f : EuclideanL2 d) (i : InhomogeneousIndex d) :
      inhomogeneousCoefficients U (Lp.toTemperedDistribution f) i = B.repr f i := by
    have hr := FourierAN06.Scales.inhomogeneousWavelet_real ht i
    rw [B.repr_apply_apply, hb, L2.inner_def, inhomogeneousCoefficients,
      Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [(inhomogeneousWavelet U i).coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply', Complex.conj_eq_iff_im.mpr (hr x)]
    simp [mul_comm]
  obtain ⟨h1,h2,hcomplex,hreal⟩ := meyerNorm hd hl ht B hcoeff r s q hs hsd he
  have hp := ENNReal.toReal_pos q.property.ne' (h2.trans (by simp)).ne
  have eq (f : EuclideanL2 d) :
      inhomogeneousBesovNorm r s q.val q.val (Lp.toTemperedDistribution f) =
        frequencyGauge c s q f := hfreq f s q.val h1 h2
  constructor
  · apply transfer B _ q ha hp he
    simp only [eq] at hcomplex
    exact hcomplex
  · intro R hR
    have hrepr (f : MeyerPairing.RealL2 d) (i : InhomogeneousIndex d) :
        B.repr (Complex.ofRealCLM.compLp f) i = ↑(R.repr f i) := by
      rw [B.repr_apply_apply, ← hR, R.repr_apply_apply]
      exact inner_inc _ _
    apply transfer R _ q ha hp he
    specialize hreal R hrepr
    simp only [eq] at hreal
    exact hreal

end JointExpansions.AN13
