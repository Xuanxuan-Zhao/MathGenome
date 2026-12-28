import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.AnnularPartition
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevCutoff
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ConcentrationFunction
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Metric
open scoped NNReal Topology
namespace FourVolumeAnalysis.AN17.AnnularPartition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d : ℕ}

private def Rule (u v : Whole d) (χ : Domain d → ℝ) : Prop :=
  ∀ᵐ x, ∀ i j, gradFn v x (i,j) = χ x * gradFn u x (i,j) +
    valFn u x i * fderiv ℝ χ x (P102.U4.coordinateVector d j)

private theorem mult (u : Whole d) (χ : Domain d → ℝ) (L : ℝ≥0)
    (h : LipschitzWith L χ) (hb : ∀ x, ‖χ x‖ ≤ 1) :
    ∃ v : Whole d, Rule u v χ ∧ ∀ᵐ x, DifferentiableAt ℝ χ x ∧
      valFn v x = χ x • valFn u x := by
  obtain ⟨v,hv⟩ := SobolevCutoff.multiplier ⊤ Exponent.two (by norm_num [Exponent.two])
    χ L h.lipschitzOnWith 1 (fun x _ => hb x) u
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at hv
  exact ⟨v,hv.mono fun _ hx => hx.2.2.2,hv.mono fun _ hx => ⟨hx.1,hx.2.2.1⟩⟩

private theorem construct (u : Whole d) (y : Domain d) (r R : ℝ) (hr : r < R) :
    ∃ v w θ χ η L, Cut y r R u v w θ χ η L ∧ Rule u v χ ∧ Rule u w η := by
  have hp := Real.pi_pos
  have hg := sub_pos.mpr hr
  let L : ℝ≥0 := ⟨Real.pi / 2 / (R-r), by positivity⟩
  let f := fun x => (L : ℝ) * (dist x y - r)
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simp only [Real.dist_eq,f, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
      abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x z y) L.coe_nonneg
  let θ := fun x => min (max (f x) 0) (Real.pi / 2)
  have ht : LipschitzWith L θ := (hf.max_const 0).min_const _
  have rangeθ (x) : θ x ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨le_min (le_max_right _ _) (by positivity), min_le_right _ _⟩
  have hc : LipschitzWith L (Real.cos ∘ θ) := by
    simpa using Real.lipschitzWith_cos.comp ht
  have hs : LipschitzWith L (Real.sin ∘ θ) := by
    simpa using Real.lipschitzWith_sin.comp ht
  obtain ⟨v,hv,hv'⟩ := mult u _ L hc (fun x => Real.norm_eq_abs _ ▸
    Real.abs_cos_le_one (θ x))
  obtain ⟨w,hw,hw'⟩ := mult u _ L hs (fun x => Real.norm_eq_abs _ ▸
    Real.abs_sin_le_one (θ x))
  refine ⟨v,w,θ,_,_,L,⟨rfl,?_,rangeθ,ht,rfl,rfl,⟨hc,hs⟩,?_,?_,?_,?_,?_⟩,hv,hw⟩
  · intro x z h
    simp [θ,f,h]
  · intro x
    obtain ⟨ha,hb⟩ := rangeθ x
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith,hb⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith), Real.cos_sq_add_sin_sq _⟩
  · intro x hx
    have h : f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg (sub_nonpos.mpr hx)
    have he : θ x = 0 := (congrArg (fun t => min t (Real.pi / 2))
      (max_eq_right h)).trans (min_eq_left (by positivity))
    simp [he]
  · intro x hx
    have h : Real.pi / 2 ≤ f x := calc
      _ = (L : ℝ) * (R-r) := (div_mul_cancel₀ _ hg.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub hx (le_refl r)) L.coe_nonneg
    have he : θ x = Real.pi / 2 := min_eq_right (h.trans (le_max_left _ _))
    simp [he]
  · filter_upwards [hv',hw'] with x a b
    exact ⟨a.1,b.1,norm_fderiv_le_of_lipschitz ℝ hc,norm_fderiv_le_of_lipschitz ℝ hs⟩
  · filter_upwards [hv',hw'] with x a b
    exact ⟨a.2,b.2⟩

theorem density_integrable (u : Whole d) : Integrable (density u) := by
  have h := Lp.memLp (valFn u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at h
  apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
  simpa [Exponent.two, Exponent.ennreal] using h

theorem kinetic_integrable (u : Whole d) : Integrable (kinetic u) := by
  have h := Lp.memLp (gradFn u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at h
  apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
  simpa [Exponent.two, Exponent.ennreal] using h

private theorem cancel {χ η : Domain d → ℝ} {x : Domain d}
    (hc : DifferentiableAt ℝ χ x) (hs : DifferentiableAt ℝ η x)
    (hp : ∀ z, χ z ^ 2 + η z ^ 2 = 1) (e : Domain d) :
    χ x * fderiv ℝ χ x e + η x * fderiv ℝ η x e = 0 := by
  have ha := (hc.hasFDerivAt.mul hc.hasFDerivAt).add (hs.hasFDerivAt.mul hs.hasFDerivAt)
  have he : χ * χ + η * η = fun _ => (1 : ℝ) := by
    ext z
    simpa [sq] using hp z
  rw [he] at ha
  have h := DFunLike.congr_fun (ha.unique (hasFDerivAt_const (1 : ℝ) x)) e
  simp only [add_apply, smul_apply,
    smul_eq_mul, zero_apply] at h
  linarith

private theorem scalar (c s a b g t : ℝ) (hp : c^2+s^2=1) (h : c*a+s*b=0) :
    (c*g+t*a)^2 + (s*g+t*b)^2 - g^2 = t^2 * (a^2+b^2) := by
  linear_combination g^2 * hp + 2*g*t * h

variable {y : Domain d} {r R : ℝ} {u v w : Whole d} {θ χ η : Domain d → ℝ} {L : ℝ≥0}

private theorem directional (F : Domain d →L[ℝ] ℝ) (h : ‖F‖ ≤ L) (j : Fin d) :
    F (P102.U4.coordinateVector d j) ^ 2 ≤ (L : ℝ)^2 := by
  have he : ‖P102.U4.coordinateVector d j‖ = 1 :=
    (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one j
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) ((F.le_opNorm _).trans (by rw [he,mul_one]; exact h)) _

private theorem pointwise (h : Cut y r R u v w θ χ η L) (hv : Rule u v χ)
    (hw : Rule u w η) :
    ∀ᵐ x, kinetic v x + kinetic w x - kinetic u x ∈
      Set.Icc 0 ((d : ℝ) * (2 * (L : ℝ)^2) * density u x) := by
  filter_upwards [h.derivatives,hv,hw] with x hd a b
  let f := fun ij : Fin 1 × Fin d =>
    gradFn v x ij ^ 2 + gradFn w x ij ^ 2 - gradFn u x ij ^ 2
  have bound (ij : Fin 1 × Fin d) :
      f ij ∈ Set.Icc 0 (2 * (L : ℝ)^2 * density u x) := by
    rcases ij with ⟨i,j⟩
    unfold f
    rw [a i j,b i j,scalar _ _ _ _ _ _ (h.partition x).2.2
      (cancel hd.1 hd.2.1 (fun z => (h.partition z).2.2) _)]
    refine ⟨by positivity,?_⟩
    rw [mul_comm]
    apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
    · rw [two_mul]
      exact add_le_add (directional _ hd.2.2.1 j) (directional _ hd.2.2.2 j)
    · rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) _
  have he : kinetic v x + kinetic w x - kinetic u x = ∑ ij, f ij := by
    simp only [kinetic,EuclideanSpace.real_norm_sq_eq,f,Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [he]
  refine ⟨Finset.sum_nonneg (fun i _ => (bound i).1),?_⟩
  calc
    _ ≤ ∑ _ : Fin 1 × Fin d, 2 * (L : ℝ)^2 * density u x :=
      Finset.sum_le_sum fun i _ => (bound i).2
    _ = _ := by simp [mul_assoc]

private theorem integrated (h : Cut y r R u v w θ χ η L) (hv : Rule u v χ)
    (hw : Rule u w η) :
    (∫ x, kinetic v x) + (∫ x, kinetic w x) - (∫ x, kinetic u x) ∈
      Set.Icc 0 ((d : ℝ) * (2 * (L : ℝ)^2) * ∫ x, density u x) := by
  have hi : Integrable (fun x => kinetic v x + kinetic w x) := (kinetic_integrable v).add (kinetic_integrable w)
  rw [← integral_add (kinetic_integrable v) (kinetic_integrable w),
    ← integral_sub hi (kinetic_integrable u), ← integral_const_mul]
  have hp := pointwise h hv hw
  exact ⟨integral_nonneg_of_ae (hp.mono fun _ hx => hx.1),
    integral_mono_ae (hi.sub (kinetic_integrable u)) ((density_integrable u).const_mul _)
      (hp.mono fun _ hx => hx.2)⟩

private theorem masses (h : Cut y r R u v w θ χ η L) :
    (∫ x, density v x) + (∫ x, density w x) = (∫ x, density u x) ∧
    (∫ x in ball y r, density u x) ≤ (∫ x, density v x) ∧
    (∫ x in (ball y R)ᶜ, density u x) ≤ (∫ x, density w x) := by
  refine ⟨?_,?_,?_⟩
  · rw [← integral_add (density_integrable v) (density_integrable w)]
    apply integral_congr_ae
    filter_upwards [h.products] with x hx
    simp only [density,hx.1,hx.2,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      ← add_mul,(h.partition x).2.2,one_mul]
  · apply le_of_eq_of_le _ (setIntegral_le_integral (s := ball y r)
      (density_integrable v) (Eventually.of_forall fun _ => sq_nonneg _))
    apply setIntegral_congr_ae measurableSet_ball
    filter_upwards [h.products] with x hx hxr
    rw [density,density,hx.1,(h.inner x (mem_ball.mp hxr).le).2.1,one_smul]
  · apply le_of_eq_of_le _ (setIntegral_le_integral (s := (ball y R)ᶜ)
      (density_integrable w) (Eventually.of_forall fun _ => sq_nonneg _))
    apply setIntegral_congr_ae measurableSet_ball.compl
    filter_upwards [h.products] with x hx hxR
    have he : R ≤ dist x y := le_of_not_gt fun ht => hxR (mem_ball.mpr ht)
    rw [density,density,hx.2,(h.outer x he).2.2,one_smul]

theorem partition : Partition := by
  intro d u y r R m a hr hg ha hb hc
  choose v w θ χ η L h using fun j => construct (u j) (y j) (r j) (R j) (hr j)
  have hm (j) := masses (h j).1
  have ht : Tendsto (fun j => ∫ x, density (u j) x) atTop (𝓝 m) := by
    have hh := (ha.add hb).add hc
    rw [add_zero,add_sub_cancel] at hh
    apply hh.congr
    intro j
    rw [setIntegral_sdiff measurableSet_ball (density_integrable (u j)).integrableOn
      (ball_subset_ball (hr j).le),add_sub_cancel,
      integral_add_compl measurableSet_ball (density_integrable (u j))]
  refine ⟨v,w,θ,χ,η,L,fun j => (h j).1,?_,?_,?_⟩
  · have hu := ht.sub hc
    rw [sub_sub_cancel] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le ha hu (fun j => (hm j).2.1)
    intro j
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (hm j).2.2).trans (hm j).1.le)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hc (ht.sub ha) (fun j => (hm j).2.2)
    intro j
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    exact (add_le_add (hm j).2.1 le_rfl).trans (hm j).1.le
  · have hl : Tendsto (fun j => (L j : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := Real.pi / 2) |>.div_atTop hg).congr
        (fun j => (h j).1.rate.symm)
    have hu := ((hl.pow 2).const_mul (2 : ℝ) |>.const_mul (d : ℝ)).mul ht
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul] at hu
    have hi (j) := integrated (h j).1 (h j).2.1 (h j).2.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => (hi j).1) (fun j => (hi j).2)

end FourVolumeAnalysis.AN17.AnnularPartition
