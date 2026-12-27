import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PowerModel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_01
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.PowerWeights

noncomputable section
open MeasureTheory ProbabilityTheory AN06.Geometry AN06.Weighted
open scoped ENNReal
open P102.Specs.U3 (Euclidean)
namespace JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.Diagonal
abbrev tangential := @Specs.JointAnalysis.AN11.PowerModel.tangential
abbrev vertical := @Specs.JointAnalysis.AN11.PowerModel.vertical
abbrev joinPoint := @Specs.JointAnalysis.AN11.PowerModel.joinPoint
abbrev tangentialAxis := @Specs.JointAnalysis.AN11.PowerModel.tangentialAxis
abbrev linePower := @Specs.JointAnalysis.AN11.PowerModel.linePower
abbrev weight := @Specs.JointAnalysis.AN11.PowerModel.weight
abbrev sigma := @Specs.JointAnalysis.AN11.PowerModel.sigma
abbrev besovRange := @Specs.JointAnalysis.AN11.PowerModel.besovRange
abbrev triebelRange := @Specs.JointAnalysis.AN11.PowerModel.triebelRange
abbrev slice := @Specs.JointAnalysis.AN11.PowerModel.slice
abbrev traceBlock := @Specs.JointAnalysis.AN11.PowerModel.traceBlock
abbrev HasTrace := @Specs.JointAnalysis.AN11.PowerModel.HasTrace

private def emb : ℝ ≃ᵐ Euclidean 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 _)

private lemma mp : MeasurePreserving emb volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private def cube (x : ℝ) {r : ℝ} (hr : 0 < r) : Cube 1 :=
  (emb x, ⟨2*r, by positivity⟩)

private lemma pre (x : ℝ) {r : ℝ} (hr : 0 < r) :
    emb ⁻¹' cubeSet (cube x hr) = Set.Icc (x-r) (x+r) := by
  ext y
  change (∀ _ : Fin 1, |y - x| ≤ 2*r/2) ↔ x-r ≤ y ∧ y ≤ x+r
  rw [forall_const, abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private lemma avg (w : Euclidean 1 → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t, ENNReal.ofReal (w (emb t)) ∂cond volume (interval x r)) =
      weightAverage w (cube x hr) := by
  unfold ProbabilityTheory.cond interval weightAverage
  rw [lintegral_smul_measure, smul_eq_mul, restrict_Ioo_eq_restrict_Icc,
    ← Measure.restrict_apply_univ, restrict_Ioo_eq_restrict_Icc, Measure.restrict_apply_univ,
    ← pre x hr, mp.measure_preimage_emb emb.measurableEmbedding,
    (mp.restrict_preimage_emb emb.measurableEmbedding _).lintegral_comp_emb
      emb.measurableEmbedding (fun y => ENNReal.ofReal (w y)), div_eq_mul_inv, mul_comm]

private lemma power_emb (γ t : ℝ) :
    powerWeight γ (0 ^ γ) (emb t) = linePower γ t := by
  have hn : ‖emb t‖ = |t| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    exact Real.norm_eq_abs t
  unfold powerWeight linePower Specs.JointAnalysis.AN11.PowerModel.linePower
  split
  · rename_i he
    rw [← hn, he, norm_zero]
  · rw [hn]

theorem lineAh : lineAhType := by
  intro γ h hγ hh hu
  let w := powerWeight (d := 1) γ (0 ^ γ)
  have hw : IsAp h w := (isAp_powerWeight_iff (by decide) hh _ _).mpr (by
    norm_num
    constructor <;> linarith)
  refine ⟨hh, ⟨?_, ?_⟩, lt_of_le_of_lt ?_ hw.2.2⟩
  · exact ((continuous_abs.measurable.pow measurable_const) : Measurable (fun t : ℝ => |t| ^ γ)).aemeasurable
  · exact (Measure.ae_ne volume (0 : ℝ)).mono fun t ht =>
      Real.rpow_pos_of_pos (abs_pos.mpr ht) _
  refine iSup_le fun x => iSup_le fun r => iSup_le fun hr => ?_
  rw [apCharacteristic, ite_eq_right hh.ne']
  refine le_iSup_of_le (cube x hr) ?_
  have hn (t : ℝ) : 0 ≤ linePower γ t := Real.rpow_nonneg (abs_nonneg _) _
  have hq : 0 < 1 / (h-1) := one_div_pos.mpr (sub_pos.mpr hh)
  have h1 (t : ℝ) : ‖linePower γ t‖ₑ = ENNReal.ofReal (w (emb t)) := by
    rw [Real.enorm_eq_ofReal (hn t), show w (emb t) = _ from power_emb γ t]
  have h2 (t : ℝ) : ‖(linePower γ t)⁻¹‖ₑ ^ (1 / (h-1)) =
      ENNReal.ofReal (dualWeight h w (emb t)) := by
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (hn t)),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hn t)) hq.le,
      Real.inv_rpow (hn t), dualWeight, show w (emb t) = _ from power_emb γ t,
      Real.rpow_neg (hn t)]
  rw [← avg w x hr, ← avg (dualWeight h w) x hr]
  unfold characteristic eLpNorm'
  simp only [one_div, inv_one, inv_inv, ENNReal.rpow_one]
  simp only [one_div] at h2
  simp only [h1, h2, le_refl]

private lemma factors {n : ℕ} {γ h : ℝ} (hγ : -1 < γ) (hh : 1 < h) (hu : 1 + γ < h) :
    ∃ v : Fin (n+1) → ℝ → ℝ, weight γ = productWeight v ∧ ∀ i, LineAh h (v i) := by
  let v := fun (i : Fin (n+1)) => if i = Fin.last n then linePower γ else linePower 0
  refine ⟨v, ?_, ?_⟩
  · funext x
    unfold productWeight
    rw [Finset.prod_eq_single (Fin.last n)]
    · simp [v, weight, Specs.JointAnalysis.AN11.PowerModel.weight,
        Specs.JointAnalysis.AN11.PowerModel.vertical]
    · intro i _ hi
      simp [v, hi, linePower, Specs.JointAnalysis.AN11.PowerModel.linePower]
    · simp
  · intro i
    unfold v
    split
    · exact lineAh hγ hh hu
    · exact lineAh (by norm_num) hh (by simpa)

theorem allowed : allowedType := by
  intro n a γ hγ
  let h := max 1 (1 + γ) + 1
  have hh : 1 < h := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hu : 1 + γ < h := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  obtain ⟨v, hv, hl⟩ := factors (n := n) hγ hh hu
  exact Or.inr ⟨v, hv, fun i => ⟨h, hl i⟩⟩

theorem powerAh : powerAhType := by
  intro n a γ h hγ hh hu
  obtain ⟨v, hv, hl⟩ := factors (n := n) hγ hh hu
  change Ah a h (weight γ)
  rw [hv]
  exact Diagonal.product a hh hl

end JointAnalysis.AN11.PowerModel
