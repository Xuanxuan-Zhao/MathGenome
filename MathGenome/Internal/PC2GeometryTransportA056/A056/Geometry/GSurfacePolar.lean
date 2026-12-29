import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSurfacePolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HaarGeometry
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes

noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace A056.Geometry

private theorem meas_rot {n : ℕ} (g : O n) :
    Measurable (fun x => rotateSphere x g) :=
  (g.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

theorem surface_invariant {n : ℕ} (g : O n) :
    (σ n).map (fun x => rotateSphere x g) = σ n := by
  ext s hs
  rw [Measure.map_apply (meas_rot g) hs, σ, Measure.toSphere_apply' _ ((meas_rot g) hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  rw [← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨rotateSphere y g, hy, rfl⟩, (map_smul g r y.val).symm⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, he⟩
    refine ⟨r, hr, _, ⟨rotateSphere y g.symm, ?_, rfl⟩, ?_⟩
    · change rotateSphere (rotateSphere y g.symm) g ∈ s
      simpa [rotateSphere] using hy
    · apply g.injective
      simpa [rotateSphere] using he

theorem surface_eq (n : ℕ) [NeZero n] :
    σ n = ((n : ℝ≥0∞) * κ n) • σ₀ n := by
  have hmass : σ n univ = n * κ n := by
    change (euclideanVolume n).toSphere univ =
      n * euclideanVolume n (Metric.closedBall 0 1)
    rw [Measure.toSphere_apply_univ, Measure.addHaar_closedBall_eq_addHaar_ball,
      finrank_euclideanSpace_fin]
  have : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
  have h0 : σ n univ ≠ 0 := by
    exact fun h => (euclideanVolume n).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  have ht := measure_ne_top (σ n) univ
  have h : (σ n univ)⁻¹ • σ n = σ₀ n := by
    apply (sphere_geometry _).2.2
    · constructor
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 ht]
    · intro g
      rw [Measure.map_smul _ (meas_rot g).aemeasurable, surface_invariant]
  rw [← hmass, ← h, smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]

private def axis (u : UnitSphere 1) : ℝ ≃ₗᵢ[ℝ] E 1 :=
  let a : ℝ →ₗᵢ[ℝ] E 1 :=
    { toLinearMap := LinearMap.toSpanSingleton ℝ (E 1) u.val
      norm_map' := fun t => by
        change ‖t • u.val‖ = ‖t‖
        rw [norm_smul, mem_sphere_zero_iff_norm.mp u.property, mul_one] }
  LinearIsometryEquiv.ofSurjective a
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := a.toLinearMap) (by simp [E])).mp a.injective)

theorem surface_one : σ 1 = Measure.count := by
  let e := (axis ⟨EuclideanSpace.single 0 1, by simp⟩).symm
  have hc : (UnitSphere 1).Countable := by
    have hr : (Metric.sphere (0 : ℝ) 1).Countable := by
      rw [Real.sphere_eq_pair _ zero_le_one]
      simp
    apply (hr.preimage e.injective).mono
    intro x hx
    change e x ∈ Metric.sphere (0 : ℝ) 1
    rw [mem_sphere_zero_iff_norm, e.norm_map]
    exact mem_sphere_zero_iff_norm.mp hx
  have := hc.to_subtype
  apply Measure.ext_of_singleton
  intro u
  rw [σ, Measure.toSphere_apply' _ (measurableSet_singleton _), finrank_euclideanSpace_fin,
    Nat.cast_one, one_mul, Measure.count_singleton, image_singleton]
  have he : Ioo (0 : ℝ) 1 • ({u.val} : Set (E 1)) = axis u '' Ioo (0 : ℝ) 1 := by
    rw [← image2_smul, image2_singleton_right]
    rfl
  rw [he, ← (axis u).measurePreserving.measure_preimage_emb
    (axis u).toHomeomorph.measurableEmbedding, preimage_image_eq _ (axis u).injective]
  simp

theorem polar_measure (n : ℕ) [NeZero n] :
    MeasurePreserving (homeomorphUnitSphereProd (E n))
      ((euclideanVolume n).comap Subtype.val)
      ((σ n).prod (Measure.volumeIoiPow (n - 1))) := by
  simpa only [σ, finrank_euclideanSpace_fin] using
    (euclideanVolume n).measurePreserving_homeomorphUnitSphereProd

theorem polar_integral {n : ℕ} [NeZero n] (f : E n → ℝ)
    (hf : Integrable f (euclideanVolume n)) :
    (∫ x, f x ∂euclideanVolume n) =
      ∫ u, ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f (r • u.val) ∂volume ∂σ n := by
  have : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
  let e := homeomorphUnitSphereProd (E n)
  let F := fun p : UnitSphere n × Ioi (0 : ℝ) => f (e.symm p).val
  have hF : Integrable F ((σ n).prod (Measure.volumeIoiPow (n-1))) := by
    apply ((polar_measure n).integrable_comp_emb e.measurableEmbedding).mp
    have h := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E n)).compl).mp
      hf.integrableOn
    simpa only [F, e, Function.comp_def, Homeomorph.symm_apply_apply] using h
  calc
    _ = ∫ x : ({0}ᶜ : Set (E n)), f x.val ∂((euclideanVolume n).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ p, F p ∂((σ n).prod (Measure.volumeIoiPow (n-1))) := by
      simpa only [F, e, Homeomorph.symm_apply_apply] using
        (polar_measure n).integral_comp e.measurableEmbedding F
    _ = _ := by
      rw [integral_prod F hF]
      congr 1
      funext u
      change (∫ r : Ioi (0 : ℝ), f (r.val • u.val) ∂Measure.volumeIoiPow (n-1)) = _
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun r => Real.toNNReal (r ^ (n-1)) • f (r • u.val),
        setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
      · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end A056.Geometry
