import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfResolvent
noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace JointExpansions.AN19.Defect
open HalfResolvent Flat
variable {n : ℕ}
set_option maxHeartbeats 800000
private lemma kap (η : E n) : 1 ≤ kappa η := by
  unfold kappa rho
  exact Real.one_le_sqrt.mpr (by nlinarith)

private lemma kn (η : E n) (v : ℝ) :
    ‖kernel η v‖ = Real.exp (-kappa η * |v|) / (2 * kappa η) := by
  have h := kap η
  simp [kernel, Complex.norm_exp, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ kappa η by linarith)]

private lemma kb (η : E n) (v : ℝ) : ‖kernel η v‖ ≤ 1 := by
  have h := kap η
  rw [kn, div_le_iff₀ (by linarith)]
  have : -kappa η * |v| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
  linarith [Real.exp_le_one_iff.mpr this]

private lemma mass (η : E n) : (∫ v, ‖kernel η v‖) ≤ 1 := by
  have h := ((normal η).2 0).1
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  simp at h
  have hc (v : ℝ) : (‖kernel η v‖ : ℂ) = kernel η v := by
    rw [kn]; simp [kernel]
  have he : (↑(∫ v, ‖kernel η v‖) : ℂ) = ↑((rho (point η 0) ^ 2)⁻¹) := by
    rw [← integral_complex_ofReal]
    simp only [hc, h, symbol, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [Complex.ofReal_injective he]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (kap (point η 0)))

private lemma ci (η : E n) {g : ℝ → ℂ} (hg : MemLp g 2 volume) (t : ℝ) :
    Integrable (fun s => kernel η (t-s) * g s) := by
  have hk := (normal η).1.comp_sub_left t
  refine MemLp.integrable_mul (show MemLp (fun s => kernel η (t-s)) 2 volume from ?_) hg
  apply (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).2
  apply hk.norm.mono' (hk.aestronglyMeasurable.norm.pow 2)
  filter_upwards with s
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_of_le_one (norm_nonneg _) (kb η _) (by decide)

private lemma slice (η : E n) {g : ℝ → ℂ} (hm : StronglyMeasurable g)
    (hg : Integrable (fun s => ‖g s‖ ^ 2)) :
    Integrable (fun t => ‖conv η g t‖ ^ 2) ∧
    (∫ t, ‖conv η g t‖ ^ 2) ≤ ∫ s, ‖g s‖ ^ 2 := by
  let F := fun x : ℝ × ℝ => ‖kernel η (x.1-x.2)‖ * ‖g x.2‖ ^ 2
  let M := ∫ v, ‖kernel η v‖
  have hM : 0 ≤ M := integral_nonneg fun v => norm_nonneg _
  have hf (s : ℝ) : (∫ t, F (t,s)) = M * ‖g s‖ ^ 2 := by
    dsimp [F, M]
    rw [integral_mul_const, integral_sub_right_eq_self (fun v => ‖kernel η v‖)]
  have hn (x) : 0 ≤ F x := by unfold F; positivity
  have hi : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff' (by apply StronglyMeasurable.aestronglyMeasurable; unfold F kernel; fun_prop)).2
    refine ⟨Filter.Eventually.of_forall fun s => ((normal η).1.norm.comp_sub_right s).mul_const (‖g s‖ ^ 2), ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _), hf]
    exact hg.const_mul M
  have hq : StronglyMeasurable (conv η g) := by
    apply StronglyMeasurable.integral_prod_right' (f := fun x : ℝ × ℝ => kernel η (x.1-x.2) * g x.2)
    unfold kernel
    fun_prop
  have bound : ∀ᵐ t ∂volume, ‖conv η g t‖ ^ 2 ≤ ∫ s, F (t,s) := by
    filter_upwards [hi.prod_right_ae] with t ht
    let a := ‖conv η g t‖
    have hk := (normal η).1.norm.comp_sub_left t
    have hc := (ci η ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hg) t).norm
    have hh := integral_mono (hc.const_mul (2*a)) ((hk.mul_const (a^2)).add ht)
      (show ∀ s, 2*a * ‖kernel η (t-s) * g s‖ ≤ ‖kernel η (t-s)‖ * a^2 + F (t,s) from by
        intro s
        rw [norm_mul]
        unfold F
        nlinarith [mul_nonneg (norm_nonneg (kernel η (t-s))) (sq_nonneg (a - ‖g s‖))])
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul, integral_add (hk.mul_const _) ht, integral_mul_const,
      integral_sub_left_eq_self (fun v => ‖kernel η v‖)] at hh
    have ha : a ≤ ∫ s, ‖kernel η (t-s) * g s‖ := norm_integral_le_integral_norm _
    change a^2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ a from norm_nonneg _),
      mul_le_mul_of_nonneg_right (mass η) (sq_nonneg a)]
  have hq' := hi.integral_prod_left.mono' (hq.aestronglyMeasurable.norm.pow 2)
    (by simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using bound)
  refine ⟨hq', (integral_mono_ae hq' hi.integral_prod_left bound).trans ?_⟩
  rw [← integral_prod F hi, integral_prod_symm F hi]
  simp_rw [hf, integral_const_mul]
  exact mul_le_of_le_one_left (integral_nonneg fun s => sq_nonneg _) (mass η)

private def A (f : Full n) (x : E n × ℝ) := conv x.1 (fun s => f (x.1,s)) x.2

private lemma am (f : Full n) : StronglyMeasurable (A f) := by
  apply StronglyMeasurable.integral_prod_right' (f := fun x : (E n × ℝ) × ℝ =>
    kernel x.1.1 (x.1.2-x.2) * f (x.1.1,x.2))
  have := (Lp.stronglyMeasurable f)
  unfold kernel kappa rho
  fun_prop

private lemma fsq (f : Full n) : Integrable (fun x => ‖f x‖ ^ 2) (volume.prod volume) :=
  (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable f).aestronglyMeasurable).1 (Lp.memLp f)

private lemma slices (f : Full n) : ∀ᵐ η ∂volume,
    MemLp (fun s => f (η,s)) 2 volume := by
  filter_upwards [(fsq f).prod_right_ae] with η h
  exact (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable f).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).2 h

private lemma globalBound (f : Full n) : MemLp (A f) 2 volume ∧
    (∫ x, ‖A f x‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2 := by
  have hs : ∀ᵐ η ∂volume, Integrable (fun t => ‖A f (η,t)‖ ^ 2) ∧
      (∫ t, ‖A f (η,t)‖ ^ 2) ≤ ∫ t, ‖f (η,t)‖ ^ 2 := by
    filter_upwards [(fsq f).prod_right_ae] with η h
    exact slice η (g := fun s => f (η,s))
      ((Lp.stronglyMeasurable f).comp_measurable (measurable_const.prodMk measurable_id)) h
  have hi : Integrable (fun x => ‖A f x‖ ^ 2) (volume.prod volume) := by
    apply (integrable_prod_iff (by have := am f; fun_prop)).2
    refine ⟨hs.mono fun _ h => h.1, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (fsq f).integral_prod_left.mono'
    · apply AEStronglyMeasurable.integral_prod_right' (f := fun x => ‖A f x‖ ^ 2)
      have := am f
      fun_prop
    filter_upwards [hs] with η h
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact h.2
  refine ⟨(memLp_two_iff_integrable_sq_norm (am f).aestronglyMeasurable).2 hi, ?_⟩
  change (∫ x, ‖A f x‖^2 ∂volume.prod volume) ≤ ∫ x, ‖f x‖^2 ∂volume.prod volume
  rw [integral_prod _ hi, integral_prod _ (fsq f)]
  exact integral_mono_ae hi.integral_prod_left (fsq f).integral_prod_left (hs.mono fun _ h => h.2)

private lemma ns (f : Full n) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma splitAE {f g : E n × ℝ → ℂ} (h : f =ᵐ[volume] g) :
    ∀ᵐ η ∂volume, (fun s => f (η,s)) =ᵐ[volume] fun s => g (η,s) :=
  Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (p := fun x => f x = g x) h

private lemma cc (η : E n) {g h : ℝ → ℂ} (e : g =ᵐ[volume] h) (t : ℝ) :
    conv η g t = conv η h t := by
  apply integral_congr_ae
  filter_upwards [e] with s hs using congrArg (kernel η (t-s) * ·) hs

private def ql (n : ℕ) : Full n →ₗ[ℂ] Full n where
  toFun f := (globalBound f).1.toLp _
  map_add' f g := by
    apply Lp.ext
    refine ((globalBound (f+g)).1.coeFn_toLp).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    refine Filter.EventuallyEq.trans ?_ (((globalBound f).1.coeFn_toLp).add
      ((globalBound g).1.coeFn_toLp)).symm
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (am (f+g)).measurable
      ((am f).add (am g)).measurable)).2
    filter_upwards [splitAE (Lp.coeFn_add f g), slices f, slices g] with η he hf hg
    filter_upwards with t
    change conv η _ t = conv η (fun s => f (η,s)) t + conv η (fun s => g (η,s)) t
    rw [cc η he]
    simp only [Pi.add_apply, conv, mul_add]
    exact integral_add (ci η hf t) (ci η hg t)
  map_smul' c f := by
    apply Lp.ext
    refine ((globalBound (c • f)).1.coeFn_toLp).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    have hh : c • ⇑((globalBound f).1.toLp _) =ᵐ[volume] c • A f := by
      filter_upwards [(globalBound f).1.coeFn_toLp] with x hx
      simp only [Pi.smul_apply, hx]
    refine Filter.EventuallyEq.trans ?_ hh.symm
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (am (c • f)).measurable
      ((am f).const_smul c).measurable)).2
    filter_upwards [splitAE (Lp.coeFn_smul c f)] with η he
    filter_upwards with t
    change conv η _ t = c * conv η (fun s => f (η,s)) t
    rw [cc η he]
    simp only [Pi.smul_apply, smul_eq_mul, conv, ← integral_const_mul, mul_left_comm c]

private lemma qb (f : Full n) : ‖ql n f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [ns, ns]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (globalBound f).2
  filter_upwards [(globalBound f).1.coeFn_toLp] with x hx
  exact congrArg (fun z : ℂ => ‖z‖^2) hx

private lemma pm (f : Full n) : MemLp ((side n).indicator ⇑f) 2 volume :=
  (Lp.memLp f).indicator (show MeasurableSet (side n) from measurableSet_lt measurable_const measurable_snd).nullMeasurableSet

private def pl (n : ℕ) : Full n →ₗ[ℂ] Full n where
  toFun f := (pm f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(pm (f+g)).coeFn_toLp, (pm f).coeFn_toLp, (pm g).coeFn_toLp,
      Lp.coeFn_add f g, Lp.coeFn_add ((pm f).toLp _) ((pm g).toLp _)] with x h a b c d
    rw [h,d,Pi.add_apply,a,b]
    by_cases hx : x ∈ side n
    · simp only [indicator_of_mem hx, c, Pi.add_apply]
    · simp [hx]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(pm (c • f)).coeFn_toLp, (pm f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((pm f).toLp _)] with x h a b d
    rw [h, RingHom.id_apply, d, Pi.smul_apply, a]
    by_cases hx : x ∈ side n <;> simp [hx,b]

private lemma pb (f : Full n) : ‖pl n f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(pm f).coeFn_toLp] with x hx
  change ‖(pm f).toLp _ x‖ ≤ _
  rw [hx]
  by_cases h : x ∈ side n <;> simp [h]

private def weight (η : E n) (v : ℝ) := Complex.exp ((2 * (kappa η : ℂ)) * v) * (2 * kappa η)

private lemma factor (η : E n) {t v s : ℝ} (ht : 0 < t) (hv : v ≤ 0) (hs : 0 < s) :
    kernel η (t-v) * kernel η (v-s) = weight η v * boundary η t s := by
  unfold kernel weight boundary
  rw [abs_of_pos (show 0 < t-v by linarith), abs_of_neg (show v-s < 0 by linarith)]
  push_cast
  have hk : (kappa η : ℂ) ≠ 0 := by exact_mod_cast (show 0 < kappa η by linarith [kap η]).ne'
  field_simp
  rw [← Complex.exp_add, mul_assoc ((2:ℂ)^3), ← Complex.exp_add, mul_comm _ (8:ℂ)]
  norm_num
  congr 1
  ring

private lemma wi (η : E n) (z : ℂ) :
    (∫ v in Iic (0:ℝ), weight η v * z) = z := by
  have hp : 0 < (2 * (kappa η : ℂ)).re := by simp; linarith [kap η]
  have hn : 2 * (kappa η : ℂ) ≠ 0 := fun h => by simp [h] at hp
  unfold weight
  rw [integral_mul_const, integral_mul_const, integral_exp_mul_complex_Iic hp]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_mul_cancel₀ _ hn, one_mul]

private lemma calcDiff (η : E n) (f g p : ℝ → ℂ)
    (hf : f =ᵐ[volume] (Ioi 0).indicator f) (hg : g =ᵐ[volume] conv η f)
    (hp : p =ᵐ[volume] (Ioi 0).indicator g) (mg : MemLp g 2 volume)
    {t : ℝ} (ht : 0 < t) :
    conv η g t - conv η p t = ∫ s in Ioi (0:ℝ), boundary η t s * f s := by
  rw [cc η hp]
  have he (v : ℝ) : kernel η (t-v) * (Ioi 0).indicator g v =
      (Ioi (0:ℝ)).indicator (fun s => kernel η (t-s) * g s) v := by
    by_cases h : v ∈ Ioi (0:ℝ) <;> simp [h]
  unfold conv
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, ← integral_add_compl measurableSet_Iic (ci η mg t),
    compl_Iic, add_sub_cancel_right, ← wi η (∫ s in Ioi (0:ℝ), boundary η t s * f s)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hg] with v hv h
  rw [h, cc η hf]
  have he' (s : ℝ) : kernel η (v-s) * (Ioi 0).indicator f s =
      (Ioi (0:ℝ)).indicator (fun r => kernel η (v-r) * f r) s := by
    by_cases h' : s ∈ Ioi (0:ℝ) <;> simp [h']
  unfold conv
  simp_rw [he']
  rw [integral_indicator measurableSet_Ioi, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← mul_assoc, factor η ht hv hs, mul_assoc]

theorem defect : Expected.defect := by
  intro n
  refine ⟨fun η => (normal η).2, ?_, ?_⟩
  · intro η t s ht hs
    rw [← wi η (boundary η t s)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv using factor η ht hv hs
  let Q := (ql n).mkContinuous 1 (by simpa using @qb n)
  let P := (pl n).mkContinuous 1 (by simpa using @pb n)
  have q (f : Full n) : ⇑(Q f) =ᵐ[volume] A f := (globalBound f).1.coeFn_toLp
  have p (f : Full n) : ⇑(P f) =ᵐ[volume] (side n).indicator ⇑f := (pm f).coeFn_toLp
  refine ⟨Q, P, fun f => ⟨qb f, q f⟩, p, ?_, ?_⟩
  · intro η g mg t ht
    have hn : weight η 0 ≠ 0 := by
      have hk : (kappa η : ℂ) ≠ 0 := by exact_mod_cast (show 0 < kappa η by linarith [kap η]).ne'
      simp [weight, hk]
    refine (((ci η mg 0).const_mul (kernel η (t-0))).div_const (weight η 0)).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← mul_assoc, factor η ht le_rfl hs, mul_assoc, mul_div_cancel_left₀ _ hn]
  intro f hf
  have hf' := p f
  rw [hf] at hf'
  filter_upwards [splitAE hf', splitAE (q f), splitAE (p (Q f)), slices (Q f),
    splitAE (Lp.coeFn_sub (Q (Q f)) (Q (P (Q f)))), splitAE (q (Q f)),
    splitAE (q (P (Q f)))] with η a b c d e u w
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae e,
    ae_restrict_of_ae u, ae_restrict_of_ae w] with t ht he hu hw
  simp only [Pi.sub_apply] at he
  rw [he, hu, hw]
  apply calcDiff η (fun s => f (η,s)) (fun s => Q f (η,s)) (fun s => P (Q f) (η,s)) _ b _ d ht
  · filter_upwards [a] with s h
    by_cases hs : 0 < s <;> simp [side, hs] at h ⊢ <;> assumption
  · filter_upwards [c] with s h
    by_cases hs : 0 < s <;> simpa [side, hs] using h

end JointExpansions.AN19.Defect
