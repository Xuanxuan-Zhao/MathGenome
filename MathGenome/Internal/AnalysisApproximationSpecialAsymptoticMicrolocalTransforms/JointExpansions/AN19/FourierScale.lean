import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.EuclideanTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Filter Complex
open scoped Topology
namespace JointExpansions.AN19.FourierScale
open AN06.Fourier (integralFourier integralFourierInv Schwartz L2 schwartzFourier l2Fourier)
variable {n : ℕ}
local notation "aπ" => (2 * Real.pi)
local notation "cπ" => (2 * (Real.pi : ℂ))
private lemma pos : 0 < aπ := by positivity
private lemma nz : cπ ≠ 0 := by exact_mod_cast pos.ne'

private lemma forward (f : E n → ℂ) (x : E n) :
    fourier f x = integralFourier f (aπ⁻¹ • x) := by
  rw [AN06.Fourier.integralFourier_apply, fourier, euclideanVolume]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [mul_comm (f y)]
  congr 2
  unfold AN06.Fourier.dot Specs.AN06.Fourier.dot dot
  rw [real_inner_smul_right]
  push_cast
  have h := nz
  field_simp

private lemma backward (f : E n → ℂ) (x : E n) :
    inverseFourier f x = (cπ ^ n)⁻¹ * integralFourierInv f (aπ⁻¹ • x) := by
  rw [AN06.Fourier.integralFourierInv_apply, inverseFourier, euclideanVolume]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  rw [mul_comm (f y)]
  congr 2
  unfold AN06.Fourier.dot Specs.AN06.Fourier.dot dot
  rw [real_inner_smul_left]
  push_cast
  have h := nz
  field_simp

theorem scaling : Expected.scaling := by
  intro n f x
  refine ⟨forward f x, ?_⟩
  change inverseFourier f x = integralFourierInv (fun y => f (aπ • y)) x
  rw [AN06.Fourier.integralFourierInv_apply, inverseFourier, euclideanVolume]
  let g := fun y => exp (I * ↑(dot x y)) * f y
  have h := Measure.integral_comp_smul_of_nonneg volume g aπ (hR := pos.le)
  rw [finrank_euclideanSpace_fin, Complex.real_smul] at h
  push_cast at h
  change (cπ ^ n)⁻¹ * (∫ y, g y) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [mul_comm (f _)]
  dsimp [g, dot, AN06.Fourier.dot, Specs.AN06.Fourier.dot]
  rw [real_inner_smul_right]
  push_cast
  ring_nf

theorem zeroDim : Expected.zeroDim := by
  have h : (volume : Measure (E 0)) = Measure.dirac 0 := volume_euclideanSpace_eq_dirac _
  refine ⟨h, ?_⟩
  intro f x
  simp [fourier, inverseFourier, euclideanVolume, h, dot]

private def dil (r : ℝ) (hr : r ≠ 0) : E n ≃L[ℝ] E n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := inv_smul_smul₀ hr x
  right_inv x := smul_inv_smul₀ hr x
  map_add' := smul_add r
  map_smul' := fun s x => smul_comm r s x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma undo (f : E n → ℂ) :
    (fun y => fourier f (aπ • y)) = integralFourier f := by
  funext y
  rw [forward, inv_smul_smul₀ pos.ne']

private lemma invScale (f : E n → ℂ) :
    inverseFourier f = integralFourierInv (fun y => f (aπ • y)) :=
  funext fun x => (scaling f x).2

theorem l1 : Expected.l1 := by
  intro n f hf
  rcases n.eq_zero_or_pos with h | h
  · subst n
    have hf' : fourier f = fun _ => f 0 := funext fun x => (zeroDim.2 f x).1
    have hi : inverseFourier (fourier f) = f := by
      funext x
      rw [(zeroDim.2 _ x).2, hf', Subsingleton.elim x 0]
    rw [hi, hf']
    simp [zeroDim.1, cocompact_eq_bot]
    exact continuous_const
  obtain ⟨hc,hb,ht⟩ := AN06.Fourier.riemann_lebesgue h f hf
  let e : E n ≃L[ℝ] E n := dil aπ⁻¹ (inv_ne_zero pos.ne')
  have he : fourier f = integralFourier f ∘ e := by funext x; exact forward f x
  refine ⟨he.symm ▸ hc.comp e.continuous, fun x => (forward f x) ▸ hb _, ?_, ?_⟩
  · rw [he]
    exact ht.comp (show Tendsto e _ _ from e.toHomeomorph.map_cocompact.le)
  · intro hF
    rw [invScale, undo]
    exact AN06.Fourier.l1_inversion h f hf (undo f ▸ hF.comp_smul pos.ne')

theorem realCoordinates : Expected.realCoordinates := by
  intro f ξ
  let e : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  have hd (x y : E 1) : dot x y = x 0 * y 0 := by
    simpa [dot, AN06.Fourier.dot, Specs.AN06.Fourier.dot] using AN06.Fourier.dot_eq_sum x y
  unfold fourier inverseFourier euclideanVolume
  simp only [hd, pow_one, mul_comm (ξ 0)]
  constructor
  · exact he.integral_comp' (fun x => exp (-I * ↑(x * ξ 0)) * f x)
  · congr 1
    exact he.integral_comp' (fun x => exp (I * ↑(x * ξ 0)) * f x)

theorem productCoordinates : Expected.productCoordinates := by
  intro m n
  let u : E (m+n) ≃ₗᵢ[ℝ] WithLp 2 (E m × E n) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))
  let e := u.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E m × E n)).symm
  have he : MeasurePreserving e := (WithLp.volume_preserving_ofLp _ _).comp u.measurePreserving
  have hd (x y) : dot x y = dot (e x).1 (e y).1 + dot (e x).2 (e y).2 :=
    (u.inner_map_map x y).symm.trans (WithLp.prod_inner_apply _ _)
  refine ⟨e,he,hd,?_⟩
  intro f ξ
  have hs (x : E (m+n)) : dot ξ x = dot x ξ := real_inner_comm _ _
  unfold fourier inverseFourier euclideanVolume
  simp only [hs, hd, Function.comp_apply]
  constructor
  · exact he.integral_comp' (fun x => exp (-I * ↑(dot x.1 (e ξ).1 + dot x.2 (e ξ).2)) * f x)
  · congr 1
    exact he.integral_comp' (fun x => exp (I * ↑(dot x.1 (e ξ).1 + dot x.2 (e ξ).2)) * f x)

private lemma fourier_mul (c : ℂ) (f : E n → ℂ) (ξ : E n) :
    fourier (fun x => c * f x) ξ = c * fourier f ξ := by
  unfold fourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem schwartz : Expected.schwartz := by
  intro n f
  let e : E n ≃L[ℝ] E n := dil aπ⁻¹ (inv_ne_zero pos.ne')
  let g : Schwartz n := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dil aπ pos.ne') f
  have hg : inverseFourier f = integralFourierInv g := invScale f
  have he : fourier f = integralFourier f ∘ e := by funext x; exact forward f x
  obtain ⟨hF,hI⟩ := AN06.Fourier.schwartz_fourier_automorphism n
  have hFF : ⇑(schwartzFourier n f) = integralFourier f := hF f
  refine ⟨⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (schwartzFourier n f), ?_⟩,
    ⟨(schwartzFourier n).symm g, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he, ← hFF]
    rfl
  · rw [hg]
    exact hI g
  · rw [invScale, undo]
    exact funext fun x => (AN06.Fourier.schwartz_fourier_inversion f x).1
  · funext x
    rw [hg, forward]
    refine (AN06.Fourier.schwartz_fourier_inversion g (aπ⁻¹ • x)).2.trans ?_
    change f (aπ • aπ⁻¹ • x) = f x
    rw [smul_inv_smul₀ pos.ne']
  · intro j ξ
    unfold D
    rw [fourier_mul, forward, forward]
    have hp := AN06.Fourier.schwartz_fourier_partial j f (aπ⁻¹ • ξ)
    rw [AN06.Fourier.coordinateBasis_apply] at hp
    unfold integralFourier
    rw [hp, PiLp.smul_apply, smul_eq_mul]
    push_cast
    have h := nz
    field_simp
    <;> ring_nf
    <;> simp [I_sq]
  · intro j ξ
    have hd : Differentiable ℝ (integralFourier f) := by
      rw [← hFF]
      exact (schwartzFourier n f).differentiable
    have hc := AN06.Fourier.schwartz_fourier_coordinate j f (e ξ)
    rw [AN06.Fourier.coordinateBasis_apply] at hc
    unfold D
    rw [he, fderiv_comp ξ (hd _) (e.differentiableAt), ContinuousLinearEquiv.fderiv,
      ContinuousLinearMap.comp_apply, forward]
    refine hc.trans ?_
    change _ = -(-I * fderiv ℝ (integralFourier f) (e ξ)
      (aπ⁻¹ • EuclideanSpace.single j 1))
    rw [map_smul, Complex.real_smul]
    push_cast
    have h := nz
    field_simp
    <;> ring_nf
    <;> simp [I_sq]
  · intro k ξ
    rw [forward, forward, forward]
    exact AN06.Fourier.schwartz_fourier_convolution f k _

private lemma scaleMem {r : ℝ} (hr : r ≠ 0) {f : E n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x => f (r • x)) 2 volume := by
  have hm : MemLp f 2 (Measure.map (fun x : E n => r • x) volume) := by
    rw [Measure.map_addHaar_smul volume hr]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (Measure.quasiMeasurePreserving_smul volume hr).aemeasurable

private def pull {r : ℝ} (hr : r ≠ 0) (f : L2 n) : L2 n :=
  (scaleMem hr (Lp.memLp f)).toLp

private lemma pull_ae {r : ℝ} (hr : r ≠ 0) (f : L2 n) :
    ⇑(pull hr f) =ᵐ[volume] fun x => f (r • x) :=
  (scaleMem hr (Lp.memLp f)).coeFn_toLp

private lemma pull_comp {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : s * r = 1)
    (f : L2 n) : pull hr (pull hs f) = f := by
  apply Lp.ext
  filter_upwards [pull_ae hr (pull hs f),
    (Measure.quasiMeasurePreserving_smul volume hr).ae (pull_ae hs f)] with x hx hy
  exact hx.trans (hy.trans (by rw [smul_smul, h, one_smul]))

private lemma pull_inner {r : ℝ} (hr : r ≠ 0) (f g : L2 n) :
    inner ℂ (pull hr f) (pull hr g) = |(r ^ n)⁻¹| • inner ℂ f g := by
  rw [L2.inner_def, L2.inner_def]
  have h := Measure.integral_comp_smul volume (fun x => inner ℂ (f x) (g x)) r
  rw [finrank_euclideanSpace_fin] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [pull_ae hr f, pull_ae hr g] with x hx hy
  rw [hx,hy]

private lemma pull_bound {r : ℝ} (hr : r ≠ 0) (f : L2 n) :
    ‖pull hr f‖ ≤ Real.sqrt |(r ^ n)⁻¹| * ‖f‖ := by
  have h := pull_inner hr f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Complex.real_smul] at h
  have he : ‖pull hr f‖ ^ 2 = |(r ^ n)⁻¹| * ‖f‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), he]

private def pullEquiv (n : ℕ) : L2 n ≃ₗ[ℂ] L2 n where
  toFun := pull (inv_ne_zero pos.ne')
  invFun := pull pos.ne'
  left_inv := pull_comp pos.ne' (inv_ne_zero pos.ne') (inv_mul_cancel₀ pos.ne')
  right_inv := pull_comp (inv_ne_zero pos.ne') pos.ne' (mul_inv_cancel₀ pos.ne')
  map_add' f g := by
    let hr := inv_ne_zero pos.ne'
    apply Lp.ext
    filter_upwards [pull_ae hr (f+g), pull_ae hr f, pull_ae hr g,
      Lp.coeFn_add (pull hr f) (pull hr g),
      (Measure.quasiMeasurePreserving_smul volume hr).ae (Lp.coeFn_add f g)]
      with x h h₁ h₂ h₃ h₄
    exact h.trans (h₄.trans ((congrArg₂ (· + ·) h₁ h₂).symm.trans h₃.symm))
  map_smul' c f := by
    let hr := inv_ne_zero pos.ne'
    apply Lp.ext
    filter_upwards [pull_ae hr (c • f), pull_ae hr f, Lp.coeFn_smul c (pull hr f),
      (Measure.quasiMeasurePreserving_smul volume hr).ae (Lp.coeFn_smul c f)]
      with x h h₁ h₂ h₃
    exact h.trans (h₃.trans ((congrArg (c • ·) h₁).symm.trans h₂.symm))

private def pullCLE (n : ℕ) : L2 n ≃L[ℂ] L2 n :=
  (pullEquiv n).toContinuousLinearEquivOfBounds _ _
    (pull_bound (inv_ne_zero pos.ne')) (pull_bound pos.ne')

theorem plancherel : Expected.plancherel := by
  intro n
  rcases n.eq_zero_or_pos with hn | hn
  · subst n
    refine ⟨ContinuousLinearEquiv.refl ℂ _, ?_, ?_⟩
    · intro f hf _
      constructor
      · refine hf.coeFn_toLp.trans (Eventually.of_forall fun x => ?_)
        rw [(zeroDim.2 f x).1, Subsingleton.elim x 0]
      · refine hf.coeFn_toLp.trans (Eventually.of_forall fun x => ?_)
        rw [(zeroDim.2 f x).2, Subsingleton.elim x 0]
    · intro f g
      simp
  let U := l2Fourier n
  refine ⟨U.toContinuousLinearEquiv.trans (pullCLE n), ?_, ?_⟩
  · intro f hf hi
    constructor
    · have h : ⇑(U (hf.toLp f)) =ᵐ[volume] integralFourier f :=
        AN06.Fourier.Plancherel.integral_compatibility hn f hf hi
      refine (pull_ae (inv_ne_zero pos.ne') (U (hf.toLp f))).trans ?_
      filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero pos.ne')).ae h]
        with x hx
      exact hx.trans (forward f x).symm
    · have h : pull pos.ne' (hf.toLp f) = (scaleMem pos.ne' hf).toLp _ := by
        apply Lp.ext
        refine (pull_ae pos.ne' (hf.toLp f)).trans (EventuallyEq.trans ?_
          (scaleMem pos.ne' hf).coeFn_toLp.symm)
        exact (Measure.quasiMeasurePreserving_smul volume pos.ne').ae hf.coeFn_toLp
      change ⇑(U.symm (pull pos.ne' (hf.toLp f))) =ᵐ[volume] inverseFourier f
      rw [h, invScale]
      exact AN06.Fourier.Plancherel.inverse_integral_compatibility hn _
        (scaleMem pos.ne' hf) (hi.comp_smul pos.ne')
  · intro f g
    change inner ℂ g f = (cπ ^ n)⁻¹ *
      inner ℂ (pull (inv_ne_zero pos.ne') (U g)) (pull (inv_ne_zero pos.ne') (U f))
    rw [pull_inner, U.inner_map_map, inv_pow, inv_inv, abs_of_pos (pow_pos pos _),
      Complex.real_smul]
    push_cast
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ nz)]

end JointExpansions.AN19.FourierScale
