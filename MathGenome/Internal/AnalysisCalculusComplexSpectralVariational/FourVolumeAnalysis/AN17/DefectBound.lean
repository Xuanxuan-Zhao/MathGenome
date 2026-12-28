import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DefectBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevCutoff
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DefectMeasures
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory TopologicalSpace Filter VariationalNotes.Sobolev
open scoped Topology ContDiff NNReal ENNReal
namespace FourVolumeAnalysis.AN17.DefectBound
open FourVolumeAnalysis.AN17.DefectMeasures.Spec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

private theorem weightedRoot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : Measure (Domain d)} {q : ℝ} (hq : 0 < q) (φ : Domain d → ℝ)
    {f g : Domain d → E} (hf : StronglyMeasurable f)
    (hg : MemLp g (ENNReal.ofReal q) ρ) (he : ∀ᵐ x ∂ρ, g x = φ x • f x) :
    (∫ x, |φ x| ^ q ∂(ρ.withDensity fun x => ENNReal.ofReal (‖f x‖ ^ q))) ^ q⁻¹ =
      (eLpNorm g (ENNReal.ofReal q) ρ).toReal := by
  have hm : Measurable (fun x => ENNReal.ofReal (‖f x‖ ^ q)) :=
    (hf.norm.measurable.pow_const q).ennreal_ofReal
  have hn : 0 ≤ ∫ x, ‖g x‖ ^ q ∂ρ := integral_nonneg fun x => by positivity
  rw [hg.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hn _),
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

private theorem coordBound (A : Gradient 1 d) :
    ‖A‖ ≤ ∑ i, ‖A i‖ := by
  have h : A = ∑ i, PiLp.single 2 i (A i) := by
    ext k
    simp
  calc
    _ = ‖∑ i, (PiLp.single 2 i (A i) : Gradient 1 d)‖ := congrArg norm h
    _ ≤ _ := by simpa only [PiLp.norm_single] using
                  (norm_sum_le Finset.univ (fun i => (PiLp.single 2 i (A i) : Gradient 1 d)))

private theorem dm : domainMeasure (⊤ : Opens (Domain d)) = volume :=
  Measure.restrict_univ

private def cost (d : ℕ) (L : ℝ≥0) : ℝ :=
  ∑ i : Fin 1 × Fin d, (L : ℝ) * ‖P102.U4.coordinateVector d i.2‖

private theorem productError (A B : Gradient 1 d)
    (u : VariationalNotes.Sobolev.Vector 1) (a : ℝ) (D : Domain d →L[ℝ] ℝ)
    (L : ℝ≥0) (hD : ‖D‖ ≤ L)
    (h : ∀ i j, A (i,j) = a * B (i,j) + u i * D (P102.U4.coordinateVector d j)) :
    ‖A - a • B‖ ≤ cost d L * ‖u‖ := by
  apply (coordBound _).trans
  rw [cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  change ‖A (i,j) - a * B (i,j)‖ ≤ _
  rw [h, add_sub_cancel_left, norm_mul, mul_comm]
  exact mul_le_mul ((D.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (PiLp.norm_apply_le u i)
      (norm_nonneg _) (by positivity)

local notation "V" => value ⊤ 1 Exponent.two
local notation "G" => gradient ⊤ 1 Exponent.two

private theorem gradientRoot (v : H1 (⊤ : Opens (Domain d)) 1)
    (φ : Domain d → ℝ) (b : GradientLp (⊤ : Opens (Domain d)) 1 Exponent.two)
    (hb : ∀ᵐ x ∂domainMeasure ⊤, b x = φ x • G v x) :
    (∫ x, |φ x| ^ 2 ∂gradientDensity ⊤ v) ^ (2 : ℝ)⁻¹ = ‖b‖ := by
  have h := weightedRoot (q := (2 : ℝ)) (by norm_num) φ (Lp.stronglyMeasurable (G v))
    (Lp.memLp b) hb
  rw [Lp.norm_def]
  simp only [Real.rpow_two] at h
  exact h

private theorem criticalRoot {S : ℝ} (hs : Admissible d S)
    (hq : 0 < criticalExponent d)
    (v w : H1 (⊤ : Opens (Domain d)) 1) (φ : Domain d → ℝ)
    (hw : ∀ᵐ x ∂domainMeasure ⊤, V w x = φ x • V v x) :
    (∫ x, |φ x| ^ criticalExponent d ∂criticalDensity ⊤ v) ^ (2 / criticalExponent d) =
    (eLpNorm (V w) (ENNReal.ofReal (criticalExponent d)) volume).toReal ^ 2 := by
  have hm := (hs.2.2 w).1
  rw [← dm] at hm ⊢
  have h := weightedRoot hq φ (Lp.stronglyMeasurable (V v)) hm hw
  unfold criticalDensity
  rw [← h, ← Real.rpow_mul_natCast (integral_nonneg fun x => by positivity)]
  congr 1
  push_cast
  ring

private theorem estimate {S : ℝ} (hs : Admissible d S)
    (hq : 0 < criticalExponent d) (φ : Domain d → ℝ)
    (L : ℝ≥0) (hl : LipschitzWith L φ) (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B)
    (v : H1 (⊤ : Opens (Domain d)) 1) :
    S * (∫ x, |φ x| ^ criticalExponent d ∂criticalDensity ⊤ v) ^ (2 / criticalExponent d) ≤
    ((∫ x, |φ x| ^ 2 ∂gradientDensity ⊤ v) ^ (2 : ℝ)⁻¹ + cost d L * ‖V v‖) ^ 2 := by
  obtain ⟨w,hw⟩ := SobolevCutoff.multiplier ⊤ Exponent.two (by norm_num [Exponent.two])
    φ L hl.lipschitzOnWith B (fun x _ => hB x) v
  have hp : MemLp φ ∞ (domainMeasure ⊤) := memLp_top_of_bound
    hl.continuous.aestronglyMeasurable B (Eventually.of_forall hB)
  have hb : MemLp (φ • ⇑(G v)) Exponent.two.ennreal (domainMeasure ⊤) :=
    hp.smul (Lp.memLp _)
  let b := hb.toLp _
  have he : ∀ᵐ x ∂domainMeasure ⊤, b x = φ x • G v x := hb.coeFn_toLp
  rw [criticalRoot hs hq v w φ (hw.mono fun _ hx => hx.2.2.1), gradientRoot v φ b he]
  apply (hs.2.2 w).2.trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  have herr : ‖G w - b‖ ≤ cost d L * ‖V v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (G w) b, he, hw] with x hx hex hwx
    rw [hx, Pi.sub_apply, hex]
    exact productError _ _ _ _ _ L hwx.2.1 hwx.2.2.2
  rw [norm_sub_rev] at herr
  exact (norm_le_norm_add_norm_sub b (G w)).trans (add_le_add_right herr _)

theorem localEstimate : Spec.LocalEstimate := by
  intro d S hs v μ ν hv hμ hν φ hφ hc
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast hs.1
  have hq : 0 < criticalExponent d :=
    div_pos (by positivity) (by linarith)
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ.continuous
  have ht := hν (fun x => |φ x| ^ criticalExponent d)
    (hφ.continuous.abs.rpow_const fun _ => Or.inr hq.le)
    (hc.comp_left (g := fun t : ℝ => |t| ^ criticalExponent d)
      (by simp [Real.zero_rpow hq.ne']))
  have hu := hμ (fun x => |φ x| ^ 2) (hφ.continuous.abs.pow 2)
    (hc.comp_left (g := fun t : ℝ => |t| ^ 2) (by simp))
  have left := (ht.rpow_const (p := 2 / criticalExponent d)
    (Or.inr (by positivity))).const_mul S
  have right := ((hu.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by positivity))).add
    (hv.const_mul (cost d L))).pow 2
  have h := le_of_tendsto_of_tendsto left right
    (Eventually.of_forall fun j => estimate hs hq φ L hl B hB (v j))
  have hn : 0 ≤ ∫ x, |φ x| ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [mul_zero, add_zero, ← Real.rpow_mul_natCast hn] at h
  norm_num at h ⊢
  exact h

end FourVolumeAnalysis.AN17.DefectBound
