import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVTranslation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff
namespace A056.BV
variable {n : ℕ} {Ω : Set (E n)} {u η : E n → ℝ} {X : E n → E n}

lemma action_le (hv : bvVariation u Ω < ⊤) (hx : IsBVTest Ω X)
    {A : ℝ} (ha : 0 < A) (hb : ∀ x, ‖X x‖ ≤ A) :
    action u X ≤ A * (bvVariation u Ω).toReal := by
  have ht : IsBVTest Ω (A⁻¹ • X) := ⟨contDiff_const.smul hx.1,
    hx.2.1.smul_left (f := fun _ => A⁻¹), (tsupport_smul_subset_right (fun _ => A⁻¹) X).trans hx.2.2⟩
  have h1 (x) : ‖(A⁻¹ • X) x‖ ≤ 1 := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      inv_mul_le_iff₀ ha,mul_one]
    exact hb x
  have he : action u (A⁻¹ • X) ≤ (bvVariation u Ω).toReal := by
    rw [← action_eq _ ht.2.2]
    exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp
      (le_iSup_of_le _ (le_iSup_of_le ht (le_iSup_of_le h1 le_rfl)))
  rw [← inv_mul_le_iff₀ ha]
  refine le_trans (le_of_eq ?_) he
  unfold action
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold divergence
  rw [fderiv_const_smul (hx.1.differentiable one_ne_zero x),
    ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul,mul_left_comm]

lemma div_smul (he : ContDiff ℝ 1 η) (hx : ContDiff ℝ 1 X) (x : E n) :
    divergence (η • X) x = η x * divergence X x + fderiv ℝ η x (X x) := by
  unfold divergence
  rw [fderiv_smul (he.differentiable one_ne_zero x) (hx.differentiable one_ne_zero x),
    ContinuousLinearMap.toLinearMap_add,map_add,ContinuousLinearMap.toLinearMap_smul,map_smul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (fderiv ℝ η x).toLinearMap (X x))

theorem cutoff : BVTranslationSpec.cutoff := by
  intro n Ω _ u η hu he hk hs
  have h1 : ContDiff ℝ 1 η := he.of_le (by simp)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous he.continuous
  have hi : Integrable (η * u) (euclideanVolume n) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport η) (by
      intro x hx
      exact subset_tsupport _ (fun e => hx (by simp [e])))).mp
    exact (hu _ hk hs).bdd_mul he.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have ht (X) (hx : IsBVTest univ X) : IsBVTest Ω (η • X) :=
    ⟨h1.smul hx.1,hk.smul_right,(tsupport_smul_subset_left η X).trans hs⟩
  let R := fun (X : E n → E n) x => u x * fderiv ℝ η x (X x)
  have hz (X) (x) (h : x ∉ tsupport η) : R X x = 0 := by
    have e : fderiv ℝ η x = 0 := not_not.mp fun a => h (support_fderiv_subset ℝ a)
    simp [R,e]
  have eq (X) (hx : IsBVTest univ X) :
      action u (η • X) - action (η * u) X = ∫ x, R X x ∂euclideanVolume n := by
    have hl : L1Loc univ (η * u) := fun _ _ _ => hi.integrableOn
    unfold action
    rw [← integral_sub (intTest hu (ht X hx)) (intTest hl hx)]
    congr 1
    funext x
    simp only [R,div_smul h1 hx.1,Pi.mul_apply]
    ring
  refine ⟨hi,fun x hx => by simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)],
    fun X hx => ⟨ht X hx,?_⟩,?_⟩
  · unfold distributionalGradient
    rw [action_eq _ hx.2.2,action_eq _ (ht X hx).2.2,
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := R X)
        (fun x hx => hz X x (mt (@hs x) hx)),← eq X hx]
    ring
  intro hv A B ha hb b d
  refine iSup_le fun X => iSup_le fun hx => iSup_le fun bx => ?_
  rw [action_eq _ hx.2.2]
  apply ENNReal.ofReal_le_ofReal
  have a := action_le hv (ht X hx) ha (fun x => by
    change ‖η x • X x‖ ≤ A
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bx x) |>.trans (b x))
  have r : ‖∫ x, R X x ∂euclideanVolume n‖ ≤
      B * ∫ x in tsupport η, ‖u x‖ ∂euclideanVolume n := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hz X),← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hu _ hk hs).norm.const_mul B) ?_
    refine Eventually.of_forall fun x => ?_
    unfold R
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ η x).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (bx x)).trans (d x))) (norm_nonneg _)
  rw [Real.norm_eq_abs,← eq X hx] at r
  linarith [(abs_le.mp r).1]

lemma test_shift (hu : Integrable u (euclideanVolume n)) (hv : bvVariation u univ < ⊤)
    (h : E n) (hn : h ≠ 0) (he : ContDiff ℝ 1 η) (hk : HasCompactSupport η)
    (hb : ∀ x, ‖η x‖ ≤ 1) :
    (∫ x, (u (x + h) - u x) * η x ∂euclideanVolume n) ≤
      ‖h‖ * (bvVariation u univ).toReal := by
  let F := fun (t : ℝ) (x : E n) => u x * η (x + t • (-h))
  let G := fun (t : ℝ) (x : E n) => u x * fderiv ℝ η (x + t • (-h)) (-h)
  have fi (t) : Integrable (F t) (euclideanVolume n) :=
    hu.mul_bdd (he.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hb (x + t • (-h)))
  have hc := he.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (hk.fderiv ℝ).exists_bound_of_continuous hc
  have der (t : ℝ) : HasDerivAt (fun s => ∫ x, F s x ∂euclideanVolume n)
      (∫ x, G t x ∂euclideanVolume n) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (s := univ) univ_mem (Eventually.of_forall fun s => (fi s).aestronglyMeasurable)
      (fi t) ?_ ?_ (hu.norm.mul_const (C * ‖-h‖)) ?_).2
    · have c : Continuous (fun x => fderiv ℝ η (x + t • (-h)) (-h)) :=
        (hc.comp (continuous_id.add continuous_const)).clm_apply continuous_const
      exact hu.aestronglyMeasurable.mul c.aestronglyMeasurable
    · refine Eventually.of_forall fun x s _ => ?_
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ η _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (norm_nonneg _)
    · refine Eventually.of_forall fun x s _ => ?_
      have hd : HasDerivAt (fun r : ℝ => x + r • (-h)) (-h) s := by
        simpa using (((hasDerivAt_id' s).smul_const (-h)).const_add x)
      exact (((he.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hd).const_mul (u x))
  obtain ⟨t,_,eq⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (der t).continuousAt).continuousOn
    (fun t _ => der t)
  let φ := fun x : E n => η (x + t • (-h))
  have hp : ContDiff ℝ 1 φ := he.comp (contDiff_id.add contDiff_const)
  have hs : HasCompactSupport φ := hk.comp_homeomorph (Homeomorph.addRight _)
  let Y := fun x => φ x • (-h)
  have hy : IsBVTest univ Y :=
    ⟨hp.smul contDiff_const,hs.smul_right (f' := fun _ => -h),subset_univ _⟩
  have a := action_le hv hy (norm_pos_iff.mpr hn) (fun x => by
    unfold Y
    rw [norm_smul,norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _))
  have eg : action u Y = ∫ x, G t x ∂euclideanVolume n := by
    unfold action
    congr 1
    funext x
    unfold G divergence Y
    rw [fderiv_smul_const (hp.differentiable one_ne_zero x)]
    unfold φ
    rw [fderiv_comp_add_right]
    exact congrArg (u x * ·) (LinearMap.trace_smulRight _ _)
  have e1 : (∫ x, F 1 x ∂euclideanVolume n) = ∫ x, u (x + h) * η x ∂euclideanVolume n := by
    rw [← integral_add_right_eq_self (F 1) h]
    simp [F]
  rw [eg,eq,sub_zero,div_one,e1] at a
  simp only [F,zero_smul,add_zero] at a
  simp only [sub_mul]
  rw [integral_sub ((hu.comp_add_right h).mul_bdd he.continuous.aestronglyMeasurable
    (Eventually.of_forall hb)) (hu.mul_bdd he.continuous.aestronglyMeasurable
      (Eventually.of_forall hb))]
  exact a

lemma smooth_sign {g : E n → ℝ} (hc : Continuous g) (hk : HasCompactSupport g) :
    ∃ φ : ℕ → E n → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i) ∧
      ∀ x, ‖φ i x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun i => g x * φ i x) atTop (𝓝 ‖g x‖) := by
  obtain ⟨δ,_,pos,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let ψ := fun i x => g x / (‖g x‖ + δ i)
  have aux (i) : ∃ f : E n → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ ∀ x, dist (f x) (ψ i x) < δ i := by
    have cp : Continuous (ψ i) := hc.div (hc.norm.add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (norm_nonneg _) (pos i)).ne')
    have kp : HasCompactSupport (ψ i) := by
      refine hk.isCompact.of_isClosed_subset isClosed_closure (closure_mono ?_)
      intro x hx he
      exact hx (by simp [ψ,show g x = 0 from he])
    obtain ⟨f,hf,kf,_,bf,af⟩ := TestApproximation.continuousApprox isOpen_univ
      _ cp kp (subset_univ _) _ (pos i)
    refine ⟨f,hf.of_le (by simp),kf,bf fun x => ?_,af⟩
    have hp := add_pos_of_nonneg_of_pos (norm_nonneg (g x)) (pos i)
    unfold ψ
    rw [norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,one_mul]
    exact le_add_of_nonneg_right (pos i).le
  choose φ hf kf bf af using aux
  refine ⟨φ,fun i => ⟨hf i,kf i,bf i⟩,fun x => ?_⟩
  by_cases hx : g x = 0
  · simp [hx]
  have tp : Tendsto (fun i => ψ i x) atTop (𝓝 (g x / ‖g x‖)) := by
    simpa only [add_zero,ψ,Pi.div_def] using!
      (tendsto_const_nhds (x := g x)).div (ht.const_add ‖g x‖)
        (by simpa using hx)
  have tf := tp.congr_dist (f₂ := fun i => φ i x)
    (squeeze_zero (fun i => dist_nonneg) (fun i => by rw [dist_comm]; exact (af i x).le) ht)
  have e : g x * (g x / ‖g x‖) = ‖g x‖ := by
    rw [← mul_div_assoc,div_eq_iff (norm_ne_zero_iff.mpr hx),Real.norm_eq_abs,← sq,← sq,sq_abs]
  exact e ▸ tf.const_mul (g x)

lemma integral_norm_le_of_tests {C : ℝ} (hu : Integrable u (euclideanVolume n))
    (test : ∀ η : E n → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → (∀ x, ‖η x‖ ≤ 1) →
      (∫ x, u x * η x ∂euclideanVolume n) ≤ C) :
    (∫ x, ‖u x‖ ∂euclideanVolume n) ≤ C := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨g,hk,ha,hc,hg⟩ := hu.exists_hasCompactSupport_integral_sub_le (half_pos he)
  obtain ⟨φ,hφ,ht⟩ := smooth_sign hc hk
  have bound (i x) : ‖g x * φ i x‖ ≤ ‖g x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hφ i).2.2 x)
  have ig (i) := hg.mul_bdd (hφ i).1.continuous.aestronglyMeasurable
    (Eventually.of_forall (hφ i).2.2)
  have lim : Tendsto (fun i => ∫ x, g x * φ i x ∂euclideanVolume n)
      atTop (𝓝 (∫ x, ‖g x‖ ∂euclideanVolume n)) :=
    tendsto_integral_of_dominated_convergence _ (fun i => (ig i).aestronglyMeasurable)
      hg.norm (fun i => Eventually.of_forall (bound i)) (Eventually.of_forall ht)
  have diff := (hu.sub hg).norm
  have b : (∫ x, ‖g x‖ ∂euclideanVolume n) ≤ C + ε / 2 := by
    apply le_of_tendsto lim
    refine Eventually.of_forall fun i => ?_
    obtain ⟨hs,ks,bs⟩ := hφ i
    have iu := hu.mul_bdd hs.continuous.aestronglyMeasurable (Eventually.of_forall bs)
    have r : ‖(∫ x, u x * φ i x ∂euclideanVolume n) -
        ∫ x, g x * φ i x ∂euclideanVolume n‖ ≤ ε / 2 := by
      rw [← integral_sub iu (ig i)]
      refine le_trans (norm_integral_le_of_norm_le diff (Eventually.of_forall fun x => ?_)) ha
      simp only [Pi.sub_apply,← sub_mul,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bs x)
    rw [Real.norm_eq_abs] at r
    linarith [(abs_le.mp r).1,test _ hs ks bs]
  have a := integral_mono hu.norm (diff.add hg.norm) (fun x => by
    simp only [Pi.add_apply,Pi.sub_apply]
    exact norm_le_norm_sub_add _ _)
  simp only [Pi.add_apply] at a
  rw [integral_add diff hg.norm] at a
  simp only [Pi.sub_apply] at a
  linarith

theorem translation : BVTranslationSpec.translation := by
  intro n u hu hv h
  by_cases hn : h = 0
  · simp [hn]
  exact integral_norm_le_of_tests (u := fun x => u (x + h) - u x)
    ((hu.comp_add_right h).sub hu) (fun _ => test_shift hu hv h hn)

end A056.BV
