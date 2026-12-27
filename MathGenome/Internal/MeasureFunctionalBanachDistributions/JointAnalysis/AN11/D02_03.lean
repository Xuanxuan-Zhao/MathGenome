import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreGrowth

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered Test)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.ScaledKernels
open Specs.JointAnalysis.AN11.Peetre
namespace JointAnalysis.AN11.Peetre
open private rhoNN wp wsub from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreIntegral
open private geometric from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreGrowth

theorem powered : poweredType := by
  intro d hd a ha C₀ b r hr hr1 hb
  obtain ⟨C,D,_,_,he⟩ := estimate ha C₀ b r hr hr1 hb
  let S := ∑' l : ℕ, ENNReal.ofReal (((2:ℝ)^l)^(Q a - b*r))
  have hs : S < ∞ := geometric (sub_neg.mpr ((div_lt_iff₀ hr).mp hb))
  let T := ENNReal.ofReal C * (ENNReal.ofReal D * S)
  have ht : T < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs)
  refine ⟨T^(1/r), (ENNReal.rpow_ne_top_of_nonneg (by positivity) ht.ne).lt_top, ?_⟩
  intro j u hu g hg hm x
  have hf : maximalRatio a j b g x < ∞ := by
    rcases hm with hm | ⟨p,w,hp,hw,hm⟩
    · have h : ∀ z, ‖g z‖ₑ ≤ eLpNormEssSup g volume := by
        intro z
        exact closure_minimal (Set.Subset.refl _)
          (isClosed_le hg.choose.1.continuous.enorm continuous_const)
          (Measure.dense_of_ae (ae_le_eLpNormEssSup (f := g) (μ := volume)) z)
      refine lt_of_le_of_lt (b := eLpNormEssSup g volume) (iSup_le fun y => ?_) ?_
      · have hq : 0 ≤ Q a := Finset.sum_nonneg fun i _ => zero_le_one.trans (ha i)
        have hy := rhoNN a y
        have hw : 1 ≤ weight a j b y := Real.one_le_rpow
          (le_add_of_nonneg_right (by positivity)) ((div_nonneg hq hr.le).trans hb.le)
        exact (ENNReal.ofReal_le_ofReal (div_le_self (norm_nonneg _) hw)).trans
          ((ofReal_norm _).le.trans (h _))
      · exact eLpNormEssSup_le_eLpNorm_top.trans_lt hm
    · obtain ⟨_,_,_,_,H⟩ := growth ha hr hr1 hp hw C₀ b hb
      exact (H j u hu g hg hm x).1
  refine ⟨hf,?_⟩
  let M := maximal a (fun z => (↑(‖g z‖ ^ r) : ℂ)) x
  have sh : shells a j b r g x ≤ S * M := by
    unfold S shells
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro l
    apply mul_le_mul_right
    refine le_iSup_of_le ((2:ℝ)^l / 2^j) (le_iSup_of_le (by positivity) ?_)
    apply lintegral_mono
    intro z
    simp [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_nonneg (norm_nonneg (g z)) r)]
  obtain ⟨h₁,h₂⟩ := (he j u hu).2 g hg x hf
  have v : maximalRatio a j b g x ^ r ≤ T * M := by
    unfold T
    simp only [mul_assoc]
    exact h₁.trans (mul_le_mul_right (h₂.trans (mul_le_mul_right sh _)) _)
  have z := ENNReal.rpow_le_rpow v (by positivity : 0 ≤ 1/r)
  rw [← ENNReal.rpow_mul, show r*(1/r) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at z
  exact z

variable {d : ℕ} [NeZero d] {a : Axis d}

private lemma majorant (ha : Valid a) {b : ℝ} (hb : 0 ≤ b) (F : Set (Test d))
    (hF : ∀ k n : ℕ, ∃ B : ℝ, ∀ L ∈ F, SchwartzMap.seminorm ℂ k n L ≤ B) :
    ∃ H : Euclidean d → ℝ, Measurable H ∧ Integrable H ∧
      ∀ L ∈ F, ∀ z, ‖L z‖ * (1 + rho a z)^b ≤ H z := by
  let l := (volume : Measure (Euclidean d)).integrablePower
  obtain ⟨n,hn⟩ := exists_nat_ge (b + l)
  choose B hB using hF
  let s := Finset.Iic (n, (0 : ℕ))
  let A := s.sup fun i => (B i.1 i.2).toNNReal
  let R : ℝ := 2^b * (2^n * (A : ℝ))
  refine ⟨fun z => R * (1 + ‖z‖)^(-(l:ℝ)), by fun_prop,
    (Measure.integrable_pow_neg_integrablePower volume).const_mul R, ?_⟩
  intro L hL z
  have hρ : rho a z ≤ 1 + ‖z‖ := by
    apply ciSup_le
    intro i
    have hi := ha i
    have hi' : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hp : 0 < a i := by linarith
    refine (Real.rpow_le_rpow (abs_nonneg _) (show |z i| ≤ 1 + ‖z‖ by linarith)
      (by positivity : 0 ≤ 1 / a i)).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + ‖z‖ by simp)
      (show 1 / a i ≤ 1 by rw [div_le_iff₀ hp]; simpa)
  have hs : (s.sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) L ≤ (A : ℝ) := by
    rw [Seminorm.finset_sup_apply, NNReal.coe_le_coe]
    apply Finset.sup_le
    intro i hi
    refine le_trans ?_ (Finset.le_sup (f := fun i => (B i.1 i.2).toNNReal) hi)
    exact (NNReal.coe_le_coe.mp ((hB _ _ L hL).trans (Real.le_coe_toNNReal _)))
  have h : (1 + ‖z‖)^n * ‖L z‖ ≤ 2^n * (A : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^n))
    simpa [s] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl L z
  have hz := rhoNN a z
  have hw := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + rho a z)
    (show 1 + rho a z ≤ 2 * (1 + ‖z‖) by linarith [norm_nonneg z]) hb
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hw
  have he := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + ‖z‖ by simp) hn
  rw [Real.rpow_add (by positivity), Real.rpow_natCast _ n] at he
  dsimp only
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖L z‖ * (2^b * (1 + ‖z‖)^b) * (1 + ‖z‖)^(l:ℝ) := by gcongr
    _ = 2^b * (((1 + ‖z‖)^b * (1 + ‖z‖)^(l:ℝ)) * ‖L z‖) := by ring
    _ ≤ R := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he
      (norm_nonneg _)).trans h) (by positivity)

omit [NeZero d] in
private lemma rescaledIntegral (a : Axis d) (j : ℕ) {H : Euclidean d → ℝ}
    (hm : Measurable H) :
    (∫⁻ v, ENNReal.ofReal (((2:ℝ)^j)^Q a) *
      ENNReal.ofReal (H (dilation a (2^j) v))) = ∫⁻ z, ENNReal.ofReal (H z) := by
  have ht : 0 < (2:ℝ)^j := by positivity
  have hq : 0 < ((2:ℝ)^j)^Q a := by positivity
  have hd := Diagonal.determinant a ht
  have hme := (dilation a (2^j)).continuous_of_finiteDimensional.measurable
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map hm.ennreal_ofReal hme,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.trans_ne hq.ne'),
    hd, abs_of_pos (inv_pos.mpr hq), ENNReal.ofReal_inv_of_pos hq,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top, one_mul]

theorem convolution : convolutionType := by
  intro d hd a ha b hb F hF
  obtain ⟨H,hm,hi,h⟩ := majorant ha hb F hF
  let C := ∫⁻ z, ENNReal.ofReal (H z)
  refine ⟨C + 1, ENNReal.add_lt_top.mpr ⟨hi.lintegral_lt_top, by simp⟩, ?_⟩
  intro L hL j g x
  let P := maximalRatio a j b g x
  change _ ≤ (C + 1) * P
  by_cases hf : P = ∞
  · simp [hf]
  refine le_trans ?_ (mul_le_mul_left (show C ≤ C + 1 from le_self_add) P)
  refine iSup_le fun y => ?_
  have hy := wp a j b y
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ofReal_norm]
  refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans ?_
  unfold C
  rw [← rescaledIntegral a j hm, ← lintegral_mul_const' _ _ hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  let z := dilation a (2^j) v
  have hv := wp a j b v
  have hk : ‖L z‖ * weight a j b v ≤ H z := by
    simpa only [z, weight, Diagonal.homogeneous ha (by positivity : 0 < (2:ℝ)^j)] using h L hL z
  have hn := (mul_nonneg (norm_nonneg _) hv.le).trans hk
  have hp : ‖g (x-y-v)‖ / weight a j b (y+v) ≤ P.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hf).mp
    rw [sub_sub]
    exact le_iSup (fun w => ENNReal.ofReal (‖g (x-w)‖ / weight a j b w)) (y+v)
  have hs : weight a j b (y+v) ≤ weight a j b y * weight a j b v := by
    simpa only [sub_sub_cancel, show x-(x-y-v) = y+v by abel] using wsub ha j hb x y (x-y-v)
  have hg := ((div_le_iff₀ (wp a j b (y+v))).mp hp).trans
    (mul_le_mul_of_nonneg_left hs ENNReal.toReal_nonneg)
  have ht : 0 < ((2:ℝ)^j)^Q a := by positivity
  dsimp only
  rw [← ofReal_norm, norm_mul, norm_smul, Real.norm_of_nonneg ht.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ht.le]
  have he := ENNReal.ofReal_toReal hf
  refine le_trans ?_ (le_of_eq (congrArg (fun q => ENNReal.ofReal (((2:ℝ)^j)^Q a * H z) * q) he))
  rw [← ENNReal.ofReal_mul (mul_nonneg ht.le hn)]
  apply ENNReal.ofReal_le_ofReal
  apply (inv_mul_le_iff₀ hy).mpr
  calc
    _ ≤ (((2:ℝ)^j)^Q a * ‖L z‖) * (P.toReal * (weight a j b y * weight a j b v)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = weight a j b y * ((((2:ℝ)^j)^Q a * (‖L z‖ * weight a j b v)) * P.toReal) := by ring
    _ ≤ _ := by gcongr

omit [NeZero d] in
/-- For the representatives in the powered estimate the Bochner integral
in the convolution estimate exists at every point. -/
theorem convolution_integrable (a : Axis d) (L : Test d) (j : ℕ)
    {u : WeakTempered d} {g : Euclidean d → ℂ} (hg : Represents u g) (z : Euclidean d) :
    Integrable (fun v => ((((2 : ℝ)^j)^Q a) • L (dilation a (2^j) v)) * g (z-v)) := by
  let t := (2:ℝ)^j
  have ht : 0 < t := by unfold t; positivity
  let e : Euclidean d ≃ₗ[ℝ] Euclidean d :=
    { dilation a t with
      invFun := dilation a t⁻¹
      left_inv := ScaledKernels.dilate_cancel a ht
      right_inv := fun y => by simpa using ScaledKernels.dilate_cancel a (inv_pos.mpr ht) y }
  let K := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv L
  have h : (fun v => g (z-v)).HasTemperateGrowth :=
    hg.choose.comp (f := fun v => z-v) (by fun_prop)
  have hi := (SchwartzMap.smulLeftCLM ℂ (fun v => g (z-v)) K).integrable (μ := volume)
  refine (hi.smul (t^Q a)).congr ?_
  filter_upwards with v
  rw [Pi.smul_apply, SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul, mul_comm, smul_mul_assoc]
  rfl

end JointAnalysis.AN11.Peetre
