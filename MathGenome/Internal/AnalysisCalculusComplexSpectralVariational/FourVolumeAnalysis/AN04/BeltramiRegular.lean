import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BeltramiRegular
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SobolevBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SobolevEmbed
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ContinuousWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.DilatationAlgebra
import Batteries.Tactic.OpenPrivate

open MeasureTheory Complex
open scoped ContDiff
namespace FourVolumeAnalysis.AN04
open private pair_congr from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D05_05

private lemma realPartials {v a b : ℂ → ℂ}
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (ma : MemLp a 2 volume) (mb : MemLp b 2 volume)
    (lv : LocallyL2On Set.univ v)
    (ea : ∀ φ, IsPlaneTest Set.univ φ →
      planePairing Set.univ a φ = -planePairing Set.univ v (wirtinger φ))
    (eb : ∀ φ, IsPlaneTest Set.univ φ →
      planePairing Set.univ b φ = -planePairing Set.univ v (dbar φ)) :
    HasWeakPartialsL2 Set.univ v (fun x => a x + b x) (fun x => I * (a x - b x)) := by
  refine ⟨isOpen_univ, lv, fun C _ _ => (ma.add mb).restrict C,
    fun C _ _ => ((ma.sub mb).const_mul I).restrict C, ?_⟩
  intro φ hφ
  have hi (e : ℂ) : Integrable (fun z => v z * fderiv ℝ φ z e) volume :=
    (hv.mul ((hφ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ e).mul_left
  have ia : Integrable (fun z => a z * φ z) volume :=
    (ha.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have ib : Integrable (fun z => b z * φ z) volume :=
    (hb.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have A := ea φ hφ
  have B := eb φ hφ
  simp only [planePairing, setIntegral_univ, wirtinger, dbar, ← mul_div_assoc,
    mul_sub, mul_add, mul_left_comm (v _) I] at A B
  rw [integral_div, integral_sub (hi 1) ((hi I).const_mul I), integral_const_mul] at A
  rw [integral_div, integral_add (hi 1) ((hi I).const_mul I), integral_const_mul] at B
  simp only [planePairing, setIntegral_univ, add_mul, mul_assoc I, sub_mul]
  rw [integral_add ia ib, integral_const_mul, integral_sub ia ib, A, B]
  constructor
  · ring
  · generalize (∫ z, v z * fderiv ℝ φ z 1) = x
    generalize (∫ z, v z * fderiv ℝ φ z I) = y
    calc
      _ = I * I * y := by ring
      _ = _ := by simp

private lemma classical {v a b : ℂ → ℂ}
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hw : HasWeakPartialsL2 Set.univ v (fun x => a x + b x)
      (fun x => I * (a x - b x))) :
    ContDiff ℝ 1 v ∧ wirtinger v = a ∧ dbar v = b := by
  obtain ⟨hc, hd⟩ := ContinuousWeak.continuousWeak _ _ _ hv (ha.add hb)
    (continuous_const.mul (ha.sub hb)) hw
  refine ⟨hc, ?_, ?_⟩ <;> funext z <;>
    simp [wirtinger, dbar, (hd z).fderiv, weakDifferential, ← mul_assoc] <;> ring

private lemma plusId {v : ℂ → ℂ} (hv : ContDiff ℝ 1 v) (z : ℂ) :
    wirtinger (fun x => x + v x) z = 1 + wirtinger v z ∧
    dbar (fun x => x + v x) z = dbar v z := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) z).add
    ((hv.differentiable (by simp)) z).hasFDerivAt).fderiv
  unfold wirtinger dbar
  erw [hd]
  simp [mul_add]
  constructor <;> ring

theorem beltramiRegular : Expected.beltramiRegular := by
  obtain ⟨CE, hCE, embed⟩ := sobolevEmbed
  obtain ⟨CM, hCM, small⟩ := beltrami_h2Bound
  refine ⟨CE, CM, hCE, hCM, fun R => ?_⟩
  obtain ⟨CR, hCR, bound⟩ := small R
  refine ⟨CR, hCR, ?_⟩
  intro μ M hμ hs hM hm hcm h he
  obtain ⟨_, k, _, hk, hn, hu⟩ := bound μ M hμ hs hM hm hcm
  have ek := hu h he
  subst k
  obtain ⟨a, ha, ea, ba⟩ := embed (beurling h) ((memPlaneH2_beurling h).mpr hk)
  obtain ⟨b, hb, eb, bb⟩ := embed h hk
  have supp : ∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → h z = 0 := by
    filter_upwards [hs, he] with z hz ez using fun hz' => by rw [ez, hz hz', zero_mul]
  have ht : MemLp (⇑h) ⊤ volume := by
    apply memLp_top_of_bound (Lp.memLp h).aestronglyMeasurable (CE * planeH2Norm h)
    filter_upwards [eb] with z hz using hz ▸ bb z
  obtain ⟨hi, hv⟩ := PotentialBound.potential_continuous h 0 R ht supp
  obtain ⟨lv, db, dz⟩ := cauchyPotentialWeak h (Lp.memLp h)
    ⟨_, isCompact_closedBall 0 R, supp⟩
  rw [Lp.toLp_coeFn] at dz
  have hw := realPartials hv ha hb ((Lp.memLp _).ae_eq ea.symm)
    ((Lp.memLp _).ae_eq eb.symm) lv
    (fun φ hφ => (pair_congr ea φ).trans (dz.2 φ hφ))
    (fun φ hφ => (pair_congr eb φ).trans (db.2 φ hφ))
  obtain ⟨hc, da, ds⟩ := classical hv ha hb hw
  have eq : b = fun z => μ z * (1 + a z) := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ hb (hμ.continuous.mul (continuous_const.add ha))
    filter_upwards [eb, ea, he] with z ez az hz
    exact ez.trans (hz.trans (by rw [az]))
  dsimp only
  refine ⟨hi, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [da]
    exact ha
  · rw [ds]
    exact hb
  · rw [da]
    exact ea
  · rw [ds]
    exact eb
  · intro z
    rw [DilatationAlgebra.operatorNorm]
    change ‖wirtinger (cauchyPotential h) z‖ + ‖dbar (cauchyPotential h) z‖ ≤ _
    rw [da, ds]
    have h1 := ba z
    rw [planeH2Norm_beurling] at h1
    calc
      _ ≤ CE * planeH2Norm h + CE * planeH2Norm h := add_le_add h1 (bb z)
      _ ≤ CE * (2 * CR * M) + CE * (2 * CR * M) :=
        add_le_add (mul_le_mul_of_nonneg_left hn hCE.le) (mul_le_mul_of_nonneg_left hn hCE.le)
      _ = _ := by ring
  · intro z
    obtain ⟨e₁, e₂⟩ := plusId hc z
    refine ⟨e₁, e₂, ?_⟩
    rw [e₁, e₂, ds, da]
    exact congrFun eq z

end FourVolumeAnalysis.AN04
