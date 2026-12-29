import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarVolume
import Mathlib.MeasureTheory.Function.Jacobian
noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ENNReal Pointwise
namespace JointExpansions.AN16.PolarVolume

theorem polar : Expected.PolarVolume.polar := by
  intro k hk
  simpa [surfaceMeasure, euclideanVolume, E] using
    (volume : Measure (E k)).measurePreserving_homeomorphUnitSphereProd

theorem sphere : Expected.PolarVolume.sphere := by
  intro k hk
  unfold surfaceMeasure euclideanVolume
  exact ⟨inferInstance, inferInstance, Measure.measure_univ_pos.mpr
    (Measure.toSphere_ne_zero _)⟩

theorem invariant : Expected.PolarVolume.invariant := by
  intro k hk A
  let B : Direction k → Direction k := fun w => ⟨A w.val, by simp⟩
  have hm : Measurable B := (A.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, surfaceMeasure, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs, euclideanVolume]
  congr 1
  rw [← A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨B w, hw, rfl⟩, (map_smul A r w.val).symm⟩
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, h⟩
    let v : Direction k := ⟨A.symm w.val, by simp⟩
    have hv : B v = w := Subtype.ext (A.apply_symm_apply _)
    exact ⟨r, hr, _, ⟨v, show B v ∈ s by rwa [hv], rfl⟩,
      A.injective (by rw [map_smul]; simpa [v] using h)⟩

private lemma splitLine (m : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r : ℝ, ENNReal.ofReal (|r| ^ m) * f r) =
    (∫⁻ r, f r.val ∂Measure.volumeIoiPow m) +
    (∫⁻ r, f (-r.val) ∂Measure.volumeIoiPow m) := by
  let F := fun r : ℝ => ENNReal.ofReal (|r| ^ m) * f r
  have hF : Measurable F := by unfold F; fun_prop
  have hn := ((volume : Measure ℝ).measurePreserving_neg.restrict_preimage
    (measurableSet_Iio (a := (0 : ℝ)))).lintegral_comp hF
  have he : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext; simp
  rw [he] at hn
  change (∫⁻ r, F r) = _
  rw [← lintegral_add_compl F (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm, ← hn,
    ← lintegral_subtype_comap measurableSet_Ioi F,
    ← lintegral_subtype_comap measurableSet_Ioi (fun x => F (-x))]
  unfold Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  congr 1 <;> apply lintegral_congr <;> intro r <;> simp only [F, Pi.mul_apply, abs_neg, abs_of_pos (show 0 < r.val from r.property)]

theorem signedPolar : Expected.PolarVolume.signedPolar := by
  intro k hk g hg
  let N : Direction k → Direction k := fun w => ⟨-w.val, by simp⟩
  have hN : MeasurePreserving N (surfaceMeasure k) (surfaceMeasure k) :=
    invariant k (LinearIsometryEquiv.neg ℝ)
  let μ := Measure.volumeIoiPow (k-1)
  let a := fun (w : Direction k) (r : Ioi (0 : ℝ)) => g w r.val
  let b := fun (w : Direction k) (r : Ioi (0 : ℝ)) => g w (-r.val)
  have ha : Measurable (Function.uncurry a) :=
    hg.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hb : Measurable (Function.uncurry b) :=
    hg.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd).neg)
  have hc : Measurable (fun z : Direction k × Ioi (0 : ℝ) => b (N z.1) z.2) :=
    hb.comp ((hN.measurable.comp measurable_fst).prodMk measurable_snd)
  refine Eq.trans ?_ (((polar k).lintegral_comp (ha.add hc)).symm.trans ?_)
  · simp only [Pi.add_apply]
    rw [lintegral_add_left ha,
    lintegral_prod _ ha.aemeasurable, lintegral_prod _ hc.aemeasurable, hN.lintegral_comp (hb.lintegral_prod_right (ν := μ))]
    simp only [Function.uncurry]
    rw [
    ← lintegral_add_left (ha.lintegral_prod_right (ν := μ))]
    exact lintegral_congr fun w => splitLine (k-1) (g w) (hg.comp (measurable_const.prodMk measurable_id))
  · simp only [Pi.add_apply, Function.uncurry, a, b, N, homeomorphUnitSphereProd_apply_snd_coe]

private def lineIso (w : Direction 1) : ℝ ≃ₗᵢ[ℝ] E 1 :=
  LinearIsometryEquiv.ofSurjective
    (show ℝ →ₗᵢ[ℝ] E 1 from
      { toLinearMap := LinearMap.toSpanSingleton ℝ _ w.val
        norm_map' := by intro t; simp [norm_smul] })
    (by
      change Function.Surjective (LinearMap.toSpanSingleton ℝ (E 1) w.val)
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [E])).mp
      exact smul_left_injective ℝ (by intro h; have ht := mem_sphere_zero_iff_norm.mp w.property; simp [h] at ht : w.val ≠ 0))

private lemma pointMass (w : Direction 1) : surfaceMeasure 1 {w} = 1 := by
  rw [surfaceMeasure, euclideanVolume, Measure.toSphere_apply' _ (measurableSet_singleton _),
    image_singleton]
  have he : Ioo (0 : ℝ) 1 • ({w.val} : Set (E 1)) = lineIso w '' Ioo 0 1 := by
    rw [← image2_smul, image2_singleton_right]
    rfl
  rw [he, ← (lineIso w).measurePreserving.measure_preimage_emb
    (lineIso w).toHomeomorph.measurableEmbedding, preimage_image_eq _ (lineIso w).injective]
  simp [E, Real.volume_Ioo]

theorem zeroSphere : Expected.PolarVolume.zeroSphere := by
  let e : ℝ ≃ₗᵢ[ℝ] E 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  let a : Direction 1 := ⟨e 1, by rw [mem_sphere_zero_iff_norm, e.norm_map]; simp⟩
  let b : Direction 1 := ⟨e (-1), by rw [mem_sphere_zero_iff_norm, e.norm_map]; simp⟩
  have hab : a ≠ b := fun h => (by norm_num : (1:ℝ) ≠ -1)
    (e.injective (congrArg Subtype.val h))
  have hu : (univ : Set (Direction 1)) = {a,b} := by
    ext w
    have hw : |e.symm w.val| = 1 := by rw [← Real.norm_eq_abs, e.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp w.property
    rcases eq_or_eq_neg_of_abs_eq hw with h | h
    · have : w = a := Subtype.ext ((e.symm_apply_eq).mp h)
      simp [this]
    · have : w = b := Subtype.ext ((e.symm_apply_eq).mp h)
      simp [this]
  have : Finite (Direction 1) := finite_univ_iff.mp (hu ▸ (by simp : ({a,b} : Set (Direction 1)).Finite))
  refine ⟨Measure.ext_of_singleton fun w => by rw [pointMass, Measure.count_singleton], ?_⟩
  rw [hu, ← singleton_union, measure_union (by simpa using hab) (measurableSet_singleton _), pointMass, pointMass]
  norm_num

private abbrev P (n : ℕ) := WithLp 2 (E n × ℝ)

private def iso (n : ℕ) : P n ≃ₗᵢ[ℝ] E (n+1) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).prod (OrthonormalBasis.singleton Unit ℝ)).equiv
    (EuclideanSpace.basisFun (Fin (n+1)) ℝ) (Fintype.equivOfCardEq (by simp))

private def coords (n : ℕ) : E (n+1) ≃L[ℝ] (E n × ℝ) :=
  (iso n).symm.toContinuousLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (E n × ℝ)).toContinuousLinearEquiv

private lemma gram {n : ℕ} (L : E (n+1) →L[ℝ] E (n+1))
    (D : E n →ₗ[ℝ] E (n+1)) (v : E (n+1)) (hv : ‖v‖ = 1)
    (ho : ∀ y, inner ℝ v (D y) = 0)
    (hL : ∀ z, L z = D (coords n z).1 + (coords n z).2 • v) :
    |L.det| = D.normDet := by
  let b : OrthonormalBasis (Fin n) ℝ (E n) := EuclideanSpace.basisFun _ _
  let c := (b.prod (OrthonormalBasis.singleton Unit ℝ)).map (iso n)
  have hc : ∀ i, coords n (c i) = Sum.elim (fun j => (b j, (0:ℝ))) (fun _ => (0,1)) i := by
    intro i
    change WithLp.ofLp ((iso n).symm (iso n _)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    cases i <;> simp
  have he : Matrix.gram ℝ (fun i => L (c i)) =
      Matrix.fromBlocks (Matrix.gram ℝ (fun i => D (b i))) (0 : Matrix (Fin n) Unit ℝ)
        0 (1 : Matrix Unit Unit ℝ) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.gram_apply, hL, hc, ho,
      hv]
    all_goals rw [real_inner_comm, ho]
  have h₁ := L.toLinearMap.normDet_sq_eq_det_gram c
  have h₂ := D.normDet_sq_eq_det_gram b
  change L.toLinearMap.normDet ^ 2 = (Matrix.gram ℝ (fun i => L (c i))).det at h₁
  rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, ← h₂] at h₁
  change |L.toLinearMap.det| = _
  rw [← LinearMap.normDet_eq_abs_det]
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (LinearMap.normDet_nonneg _)).mp h₁

private lemma tangent {n : ℕ} {p : E n → E (n+1)} {x : E n}
    (hd : DifferentiableAt ℝ p x) (hu : ∀ᶠ y in nhds x, ‖p y‖ = 1) (w : E n) :
    inner ℝ (p x) (fderiv ℝ p x w) = 0 := by
  have hh := hd.hasFDerivAt.inner ℝ hd.hasFDerivAt
  have he : (fun _ => (1 : ℝ)) =ᶠ[nhds x] fun y => inner ℝ (p y) (p y) := by
    filter_upwards [hu] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h := DFunLike.congr_fun ((hh.congr_of_eventuallyEq he).unique
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x)) w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at h
  rw [real_inner_comm (p x)] at h
  linarith

private def cone {n : ℕ} (p : E n → E (n+1)) (z : E (n+1)) :=
  (coords n z).2 • p (coords n z).1

private lemma coneDeriv {n : ℕ} {p : E n → E (n+1)} (z : E (n+1))
    (hd : DifferentiableAt ℝ p (coords n z).1)
    (hu : ∀ᶠ y in nhds (coords n z).1, ‖p y‖ = 1)
    (hr : 0 < (coords n z).2) :
    DifferentiableAt ℝ (cone p) z ∧
    |(fderiv ℝ (cone p) z).det| =
      (coords n z).2 ^ n * (fderiv ℝ p (coords n z).1).toLinearMap.normDet := by
  have hc := (coords n).toContinuousLinearMap.hasFDerivAt (x := z)
  have h := hc.snd.smul (hd.hasFDerivAt.comp z hc.fst)
  refine ⟨h.differentiableAt, ?_⟩
  let D := (coords n z).2 • (fderiv ℝ p (coords n z).1).toLinearMap
  have hD : D.normDet = _ := LinearMap.normDet_smul _ _
  rw [Real.norm_eq_abs, abs_of_pos hr, show Module.finrank ℝ (E n) = n by simp [E]] at hD
  rw [← hD]
  apply gram _ D (p (coords n z).1) hu.self_of_nhds
  · intro w
    simp [D, real_inner_smul_right, tangent hd hu w]
  · intro w
    rw [show fderiv ℝ (cone p) z = _ from h.fderiv]
    rfl

private lemma measArea {n : ℕ} (p : E n → E (n+1)) :
    Measurable fun x => ENNReal.ofReal (fderiv ℝ p x).toLinearMap.normDet := by
  have hm : Continuous fun L : E n →L[ℝ] E (n+1) => L.toLinearMap.normDet := by
    have he : (fun L : E n →L[ℝ] E (n+1) => L.toLinearMap.normDet) =
        fun L => Real.sqrt ((ContinuousLinearMap.adjoint L).comp L).det := by
      funext L
      rw [← L.normDet_sq]
      exact (Real.sqrt_sq (LinearMap.normDet_nonneg _)).symm
    rw [he]
    apply Continuous.sqrt
    apply ContinuousLinearMap.continuous_det.comp
    fun_prop
  exact (hm.measurable.comp (measurable_fderiv ℝ p)).ennreal_ofReal

private lemma coordsMeasure (n : ℕ) : MeasurePreserving (coords n) volume volume :=
  (WithLp.volume_preserving_ofLp _ _).comp (iso n).symm.measurePreserving

private lemma radial (n : ℕ) :
    (∫⁻ r : ℝ in Ioo 0 1, ENNReal.ofReal (r ^ n)) = (↑n + 1 : ℝ≥0∞)⁻¹ := by
  have h := Measure.volumeIoiPow_apply_Iio n ⟨1, mem_Ioi.mpr one_pos⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun a : ℝ => ENNReal.ofReal (a ^ n)),
    image_subtype_val_Ioi_Iio] at h
  simpa [one_div, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (n : ℝ) + 1),
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one] using h

private lemma integrateCone {n : ℕ} (s : Set (E n)) (p : E n → E (n+1)) :
    (∫⁻ z in coords n ⁻¹' (s ×ˢ Ioo 0 1),
      ENNReal.ofReal (fderiv ℝ p (coords n z).1).toLinearMap.normDet *
      ENNReal.ofReal ((coords n z).2 ^ n)) =
    (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ p x).toLinearMap.normDet) * (↑n + 1 : ℝ≥0∞)⁻¹ := by
  rw [(coordsMeasure n).setLIntegral_comp_emb (coords n).toHomeomorph.measurableEmbedding
    (fun z => ENNReal.ofReal (fderiv ℝ p z.1).toLinearMap.normDet * ENNReal.ofReal (z.2 ^ n)),
    image_preimage_eq _ (coords n).surjective, ← radial]
  change (∫⁻ z, _ ∂((volume : Measure (E n)).prod (volume : Measure ℝ)).restrict
    (s ×ˢ Ioo 0 1)) = _
  rw [← Measure.prod_restrict]
  exact lintegral_prod_mul (measArea p).aemeasurable
    (g := fun r : ℝ => ENNReal.ofReal (r ^ n)) (by fun_prop)

private lemma coneImage {n : ℕ} {s : Set (E n)} {p : E n → E (n+1)}
    (hp : ∀ x ∈ s, ‖p x‖ = 1) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' ((Subtype.val : Direction (n+1) → E (n+1)) ⁻¹' (p '' s))) =
    cone p '' (coords n ⁻¹' (s ×ˢ Ioo 0 1)) := by
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨w, ⟨x,hx,h⟩, rfl⟩, rfl⟩
    refine ⟨(coords n).symm (x,r), ?_, ?_⟩
    · rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hx,hr⟩
    · simp [cone, h]
  · rintro ⟨y, ⟨hx,hr⟩, rfl⟩
    exact ⟨_, hr, _, ⟨⟨_, mem_sphere_zero_iff_norm.mpr (hp _ hx)⟩, ⟨_,hx,rfl⟩, rfl⟩, rfl⟩

private lemma coneInj {n : ℕ} {s : Set (E n)} {p : E n → E (n+1)}
    (hp : ∀ x ∈ s, ‖p x‖ = 1) (hi : InjOn p s) :
    InjOn (cone p) (coords n ⁻¹' (s ×ˢ Ioo 0 1)) := by
  rintro x ⟨hx,hr⟩ y ⟨hy,ht⟩ h
  have he := congrArg norm h
  simp only [cone, norm_smul, hp _ hx, hp _ hy, mul_one, Real.norm_eq_abs,
    abs_of_pos hr.1, abs_of_pos ht.1] at he
  apply (coords n).injective
  refine Prod.ext (hi hx hy ?_) he
  unfold cone at h
  rw [he] at h
  exact smul_right_injective _ ht.1.ne' h

theorem chart : Expected.PolarVolume.chart := by
  intro n u p hu hd hi hp s hs hms
  have hm := hms.image_of_continuousOn_injOn (hd.continuousOn.mono hs) (hi.mono hs)
  rw [surfaceMeasure, euclideanVolume, Measure.toSphere_apply' _ (measurable_subtype_coe hm),
    coneImage (fun x hx => hp x (hs hx))]
  let t := coords n ⁻¹' (s ×ˢ Ioo 0 1)
  have ht : MeasurableSet t := (coordsMeasure n).measurable (hms.prod measurableSet_Ioo)
  have hc := fun (z : E (n+1)) (hz : z ∈ t) =>
    coneDeriv (p := p) z ((hd _ (hs hz.1)).differentiableAt (hu.mem_nhds (hs hz.1)))
      (Filter.eventually_of_mem (hu.mem_nhds (hs hz.1)) hp) hz.2.1
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume ht
    (fun z hz => (hc z hz).1.hasFDerivAt.hasFDerivWithinAt)
    (coneInj (fun x hx => hp x (hs hx)) (hi.mono hs))]
  have he : (∫⁻ z in t, ENNReal.ofReal |(fderiv ℝ (cone p) z).det|) =
      (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ p x).toLinearMap.normDet) *
        (↑n + 1 : ℝ≥0∞)⁻¹ := by
    refine Eq.trans ?_ (integrateCone s p)
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ht] with z hz
    rw [(hc z hz).2, ENNReal.ofReal_mul (pow_nonneg hz.2.1.le _), mul_comm]
  rw [he, show Module.finrank ℝ (E (n+1)) = n+1 by simp [E], Nat.cast_add, Nat.cast_one,
    mul_left_comm, ENNReal.mul_inv_cancel (by positivity) (by finiteness), mul_one]
  rfl

end JointExpansions.AN16.PolarVolume
