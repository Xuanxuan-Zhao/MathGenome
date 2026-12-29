import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SignProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SignInverse
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology
open JointExpansions.AN19
namespace JointExpansions.AN16.SignProduct
open private pv_eq diff sign_bound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SignInverse

private def split2 : E 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma mp : MeasurePreserving split2 :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp _)

private lemma mps : MeasurePreserving split2.symm := mp.symm _


private lemma lip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (φ : SchwartzMap (E 2) F) (x y : E 2) :
    ‖φ x - φ y‖ ≤ SchwartzMap.seminorm ℂ 0 1 φ * ‖x-y‖ := by
  apply (convex_univ : Convex ℝ (univ : Set (E 2))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => φ.differentiable z) _ (mem_univ y) (mem_univ x)
  intro z _
  simpa [norm_iteratedFDeriv_one] using φ.norm_iteratedFDeriv_le_seminorm ℂ 1 z

private lemma dy (x y : ℝ) : ‖plane x y - plane x (-y)‖ = 2 * |y| := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, plane, sub_neg_eq_add, ← two_mul, Real.sqrt_sq_eq_abs, abs_mul]

private lemma rect (φ : SchwartzTests 2) (x y : ℝ) :
    ‖(φ (plane x y) - φ (plane x (-y))) - (φ (plane (-x) y) - φ (plane (-x) (-y)))‖ ≤
      SchwartzMap.seminorm ℂ 0 1 (SchwartzMap.fderivCLM ℂ _ _ φ) * (2 * |y|) * (2 * |x|) := by
  let a := plane 0 y
  let b := plane 0 (-y)
  let g := fun z : E 2 => φ (z+a) - φ (z+b)
  have hd (z : E 2) : HasFDerivAt g (fderiv ℝ φ (z+a) - fderiv ℝ φ (z+b)) z := by
    have h (c : E 2) := (φ.differentiable (z+c)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).add_const c)
    simpa [Function.comp_def, g, Pi.sub_def] using (h a).sub (h b)
  have h := (convex_univ : Convex ℝ (univ : Set (E 2))).norm_image_sub_le_of_norm_fderiv_le
    (f := g) (fun z _ => (hd z).differentiableAt)
    (C := SchwartzMap.seminorm ℂ 0 1 (SchwartzMap.fderivCLM ℂ _ _ φ) * (2 * |y|))
    (by
      intro z _
      rw [(hd z).fderiv]
      simpa only [SchwartzMap.fderivCLM_apply, add_sub_add_left_eq_sub, a, b, dy] using
        lip (SchwartzMap.fderivCLM ℂ _ _ φ) (z+a) (z+b))
    (mem_univ (plane (-x) 0)) (mem_univ (plane x 0))
  have he (u v : ℝ) : plane u 0 + plane 0 v = plane u v := by
    ext i; fin_cases i <;> simp [plane]
  have hx : ‖plane x 0 - plane (-x) 0‖ = 2 * |x| := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, plane, sub_neg_eq_add, ← two_mul, Real.sqrt_sq_eq_abs, abs_mul]
  simpa only [g, a, b, he, hx] using h

private def w (z : E 2) : ℝ := (1 + z 0 ^ 2) * (1 + z 1 ^ 2)
private lemma wt : w.HasTemperateGrowth := by
  change (fun z : E 2 => (1 + (EuclideanSpace.proj (𝕜 := ℝ) 0 z)^2) *
    (1 + (EuclideanSpace.proj (𝕜 := ℝ) 1 z)^2)).HasTemperateGrowth
  fun_prop

private lemma pm : Measurable (Function.uncurry plane) := mps.measurable

private def weighted (φ : SchwartzTests 2) := SchwartzMap.smulLeftCLM ℂ w φ

private lemma we (φ : SchwartzTests 2) (x y : ℝ) :
    weighted φ (plane x y) = (Complex.ofReal ((1+x^2)*(1+y^2)) : ℂ) * φ (plane x y) := by
  rw [weighted, SchwartzMap.smulLeftCLM_apply_apply wt, Complex.real_smul]
  rfl

private lemma qi (φ : SchwartzTests 2) : Integrable (quotient φ) := by
  let c := SchwartzMap.seminorm ℂ 0 1 (SchwartzMap.fderivCLM ℂ _ _ (weighted φ))
  have hc : 0 ≤ c := apply_nonneg _ _
  refine ((integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul
    (4*c)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have h (f g : ℝ × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
        Measurable (fun p => φ (plane (f p) (g p))) :=
      φ.continuous.measurable.comp (pm.comp (hf.prodMk hg))
    unfold quotient
    exact ((h _ _ measurable_fst measurable_snd |>.sub
      (h _ _ measurable_fst measurable_snd.neg)).sub
      ((h _ _ measurable_fst.neg measurable_snd).sub
      (h _ _ measurable_fst.neg measurable_snd.neg))).div (by fun_prop)
  filter_upwards with ⟨x,y⟩
  simp only [quotient, norm_div, norm_mul, norm_real, Real.norm_eq_abs]
  by_cases hx : x = 0
  · simp [hx]; positivity
  by_cases hy : y = 0
  · simp [hy]; positivity
  have h := rect (weighted φ) x y
  simp only [we, neg_sq, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1+x^2 by positivity), abs_of_pos (show 0 < 1+y^2 by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  apply (le_div_iff₀' (show 0 < (1+x^2)*(1+y^2) by positivity)).mpr h |>.trans
  dsimp [c]
  exact le_of_eq (by field_simp; ring)

private lemma yi (φ : SchwartzTests 2) (x : ℝ) : Integrable (fun y : ℝ =>
    (φ (plane x y) - φ (plane x (-y))) / (y : ℂ)) := by
  let c := SchwartzMap.seminorm ℂ 0 1 (weighted φ)
  have hc : 0 ≤ c := apply_nonneg _ _
  refine (integrable_inv_one_add_sq.const_mul (2*c/(1+x^2))).mono' ?_ ?_
  · have hm : Measurable (fun y => φ (plane x y)) :=
      φ.continuous.measurable.comp (pm.comp (measurable_const.prodMk measurable_id))
    exact (Measurable.div (hm.sub (hm.comp measurable_neg)) (by fun_prop)).aestronglyMeasurable
  filter_upwards with y
  rw [norm_div, norm_real, Real.norm_eq_abs]
  by_cases hy : y = 0
  · simp [hy]; positivity
  have h := lip (weighted φ) (plane x y) (plane x (-y))
  simp only [we, neg_sq, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, dy,
    abs_of_pos (show 0 < 1+x^2 by positivity), abs_of_pos (show 0 < 1+y^2 by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  apply (le_div_iff₀' (show 0 < (1+x^2)*(1+y^2) by positivity)).mpr h |>.trans
  dsimp [c]
  exact le_of_eq (by field_simp)

private def split1 : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
  (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma mp1 : MeasurePreserving split1 :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)

theorem tensor : Expected.tensor := by
  constructor
  · intro ψ
    rw [pv_eq, ← (mp1.symm split1).integral_comp']
    unfold reflectedPV
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    have hn : -split1.symm x = (!₂[-x] : E 1) := by
      ext i; fin_cases i; rfl
    unfold diff
    rw [hn]
    rw [show split1.symm x = (!₂[x] : E 1) by ext i; fin_cases i; rfl]
    rfl
  intro φ
  refine ⟨qi φ, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ (qi φ)]
  unfold tensorPV reflectedPV
  rw [show (4 : ℂ) = 2 * 2 by norm_num, ← div_div]
  congr 1
  conv_rhs => rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [← sub_div, ← integral_sub (yi φ x) (yi φ (-x)), ← integral_div, ← integral_div]
  simp only [quotient, ← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  ring

private def d (ε t : ℝ) : ℂ := dampedSign ε (!₂[t])
private def k (ε t : ℝ) : ℂ := t / ((t : ℂ)^2 + (ε : ℂ)^2)
local notation "cπ" => (-(Real.pi : ℂ)⁻¹ ^ 2)
private lemma di {ε : ℝ} (he : 0 < ε) : Integrable (regularized ε) := by
  have h : Integrable (d ε) := by
    apply ((mp1.symm split1).integrable_comp_emb split1.symm.measurableEmbedding).mpr
      (SignInverse.damped ε he).1
  exact (mp.integrable_comp_emb split2.measurableEmbedding).mpr (h.mul_prod h)

private lemma inv {ε : ℝ} (he : 0 < ε) (x y : ℝ) :
    inverseFourier (regularized ε) (plane x y) = cπ * (k ε x * k ε y) := by
  let f (a t : ℝ) := exp (I * ↑(t*a)) * d ε t
  have hi (a : ℝ) : (2 * (Real.pi : ℂ))⁻¹ * (∫ t, f a t) =
      I / (Real.pi : ℂ) * k ε a :=
    ((FourierScale.realCoordinates (d ε) (!₂[a])).2).symm.trans ((SignInverse.damped ε he).2 _)
  have eq (p : ℝ × ℝ) : exp (I * ↑(dot (plane x y) (split2.symm p))) *
      regularized ε (split2.symm p) = f x p.1 * f y p.2 := by
    have hd : dot (plane x y) (split2.symm p) = p.1*x + p.2*y := by
      rw [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [plane, split2]
    rw [hd, ofReal_add, mul_add, exp_add]
    change _ * (d ε p.1 * d ε p.2) = _
    unfold f
    ring
  unfold inverseFourier euclideanVolume
  rw [← mps.integral_comp']
  simp_rw [eq]
  rw [Measure.volume_eq_prod, integral_prod_mul]
  rw [show ∀ A B : ℂ, ((2 * (Real.pi : ℂ))^2)⁻¹ * (A*B) = ((2 * (Real.pi : ℂ))⁻¹ * A) * ((2 * (Real.pi : ℂ))⁻¹ * B) by intros; ring, hi, hi]
  simp only [div_eq_mul_inv]
  ring_nf
  simp

private def rx := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
private def ry := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
private lemma mx : MeasurePreserving rx :=
  (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
private lemma my : MeasurePreserving ry :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private lemma double (f : ℝ × ℝ → ℂ) (hf : Integrable f) :
    (∫ p, (f p + f (ry p)) + (f (rx p) + f (ry (rx p)))) = 4 * ∫ p, f p := by
  let g := fun p => f p + f (ry p)
  have hg : Integrable g := hf.add ((my.integrable_comp_emb ry.measurableEmbedding).mpr hf)
  change (∫ p, g p + g (rx p)) = _
  rw [integral_add (g := fun p => g (rx p)) hg ((mx.integrable_comp_emb rx.measurableEmbedding).mpr hg), mx.integral_comp']
  unfold g
  rw [integral_add (g := fun p => f (ry p)) hf ((my.integrable_comp_emb ry.measurableEmbedding).mpr hf), my.integral_comp']
  ring

private def r (ε t : ℝ) := t^2 / (t^2 + ε^2)
private def dampQ (φ : SchwartzTests 2) (ε : ℝ) (p : ℝ × ℝ) :=
  (r ε p.1 : ℂ) * r ε p.2 * quotient φ p

private lemma pairing (φ : SchwartzTests 2) {ε : ℝ} (he : 0 < ε) :
    cπ * ((∫ p, dampQ φ ε p) / 4) =
    ∫ z, regularized ε z * inverseFourierSchwartz 2 φ z := by
  obtain ⟨hs, _, hi⟩ := TemperedTransform.l1 _ (di he)
  rw [← (hs (inverseFourierSchwartz 2 φ)).2]
  change _ = inverseFourierDual (P102.Specs.U3.TemperedFourier.regularLp_value (memLp_one_iff_integrable.mpr (di he)).toLp) φ
  rw [(hi φ).2, ← mps.integral_comp']
  let f := fun p => inverseFourier (regularized ε) (split2.symm p) * φ (split2.symm p)
  have hf : Integrable f := (mps.integrable_comp_emb split2.symm.measurableEmbedding).mpr (hi φ).1
  rw [← mul_div_assoc, div_eq_iff (by norm_num : (4:ℂ) ≠ 0), mul_comm _ (4 : ℂ),
    ← double f hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ⟨x,y⟩
  have eq (u v : ℝ) : f (u,v) = cπ * (k ε u * k ε v) * φ (plane u v) := by
    have hh : split2.symm (u,v) = plane u v := by ext i; fin_cases i <;> rfl
    simp only [f, hh, inv he]
  change _ = (f (x,y) + f (x,-y)) + (f (-x,y) + f (-x,-y))
  simp only [eq, k, ofReal_neg, neg_sq, dampQ, quotient, r, ofReal_div, ofReal_add, ofReal_pow]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hx' := ofReal_ne_zero.mpr hx
  have hy' := ofReal_ne_zero.mpr hy
  have hd (t : ℝ) : (t : ℂ)^2 + (ε : ℂ)^2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, ofReal_ne_zero]
    positivity
  field_simp
  ring

private lemma rb (ε t : ℝ) : ‖(r ε t : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ r ε t by unfold r; positivity)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

private lemma spatial (φ : SchwartzTests 2) :
    Tendsto (fun ε => ∫ p, dampQ φ ε p) (𝓝[>] 0) (𝓝 (∫ p, quotient φ p)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖quotient φ p‖)
  · filter_upwards with ε
    exact AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable
      (show Measurable (fun p : ℝ × ℝ => (r ε p.1 : ℂ) * r ε p.2) by unfold r; fun_prop))
      (qi φ).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with p
    rw [dampQ, norm_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (rb _ _) (norm_nonneg _) (rb _ _))
  · exact (qi φ).norm
  filter_upwards with ⟨x,y⟩
  by_cases hx : x = 0
  · simp [hx, dampQ, quotient]
  by_cases hy : y = 0
  · simp [hy, dampQ, quotient]
  have h (t : ℝ) (ht : t ≠ 0) : Tendsto (fun ε => (r ε t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hd : t^2 + (0:ℝ)^2 ≠ 0 := by simp [ht]
    have hc : ContinuousAt (fun ε => (r ε t : ℂ)) 0 := by unfold r; fun_prop
    simpa [r, ht] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  simpa [dampQ] using ((h x hx).mul (h y hy)).mul_const (quotient φ (x,y))

private lemma spectral (ψ : SchwartzTests 2) :
    Tendsto (fun ε => ∫ z, regularized ε z * ψ z) (𝓝[>] 0)
      (𝓝 (∫ z, symbol z * ψ z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖ψ z‖)
  · filter_upwards [eventually_mem_nhdsWithin] with ε he
    exact (di he).aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with ε he
    change 0 < ε at he
    have hb (u : E 1) : ‖dampedSign ε u‖ ≤ 1 := by
      rw [dampedSign, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_one₀ (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (abs_nonneg _)))
          (norm_nonneg _) (sign_bound u)
    filter_upwards with z
    rw [norm_mul, regularized, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hb _) (norm_nonneg _) (hb _))
  · exact ψ.integrable.norm
  filter_upwards with z
  have hc : Continuous (fun ε => regularized ε z * ψ z) := by
    unfold regularized dampedSign
    fun_prop
  simpa [regularized, dampedSign, symbol] using
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

theorem identity : Expected.identity := by
  intro φ
  have h : Tendsto (fun ε => ∫ z, regularized ε z * inverseFourierSchwartz 2 φ z)
      (𝓝[>] 0) (𝓝 (cπ * tensorPV φ)) := by
    rw [(tensor.2 φ).2]
    apply (((spatial φ).div_const 4).const_mul cπ).congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε he
    exact pairing φ he
  exact ⟨h, tendsto_nhds_unique (spectral _) h⟩

end JointExpansions.AN16.SignProduct
