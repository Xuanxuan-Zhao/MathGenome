import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VarifoldRescaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace A056.Rescaling
variable {N m : ℕ} {U W : Set (E N)}

theorem support_pull {j : W → U} (hj : IsOpenEmbedding j) (μ : Measure U)
    {d : ℝ} (hd : 0 < d) :
    (ENNReal.ofReal d • μ.comap j).support = j ⁻¹' μ.support := by
  ext x
  rw [mem_preimage, Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  simp only [Measure.smul_apply, smul_eq_mul, hj.measurableEmbedding.comap_apply,
    ENNReal.mul_pos_iff, ENNReal.ofReal_pos.mpr hd, true_and]
  constructor
  · intro h s hs
    exact lt_of_lt_of_le (h _ (hj.continuous.continuousAt.preimage_mem_nhds hs))
      (measure_mono (image_preimage_subset j s))
  · intro h s hs
    exact h _ (hj.isOpenMap.image_mem_nhds hs)

theorem map_cut {j : W → U} (hj : MeasurableEmbedding j) (μ : Measure U)
    {s : Set W} (hs : MeasurableSet s) :
    ((μ.comap j).restrict s).map j = μ.restrict (j '' s) := by
  ext t ht
  rw [Measure.map_apply hj.measurable ht, Measure.restrict_apply (hj.measurable ht),
    hj.comap_apply, Measure.restrict_apply ht, image_preimage_inter]

theorem norm_rotate (Q : E N ≃ₗᵢ[ℝ] E N) (H : W → E N) (p : ℝ≥0∞) (μ : Measure W) :
    eLpNorm (fun y => Q (H y)) p μ = eLpNorm H p μ := by
  by_cases h : AEStronglyMeasurable H μ
  · exact eLpNorm_congr_enorm_ae (Q.continuous.comp_aestronglyMeasurable h) h
      (Eventually.of_forall fun x => by simp)
  have hh : ¬ AEStronglyMeasurable (fun y => Q (H y)) μ := by
    intro h'
    apply h
    simpa [Function.comp_def] using Q.symm.continuous.comp_aestronglyMeasurable h'
  simp [eLpNorm, h, hh]

theorem norm_pull {j : W → U} (hj : MeasurableEmbedding j) (μ : Measure U)
    (r : ℝ) (hr : 0 < r) (Q : E N ≃ₗᵢ[ℝ] E N) (H : U → E N)
    (s : Set W) (p : ℝ≥0∞) (hs : MeasurableSet s) :
    eLpNorm (fun y => r • Q (H (j y))) p
      ((ENNReal.ofReal (r⁻¹ ^ m) • μ.comap j).restrict s) =
      ENNReal.ofReal (r ^ (1 - (m : ℝ) / p.toReal)) * eLpNorm H p (μ.restrict (j '' s)) := by
  have hd := pow_pos (inv_pos.mpr hr) m
  rw [Measure.restrict_smul, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hd).ne',
    ← map_cut hj μ hs, hj.eLpNorm_map_measure]
  change _ * eLpNorm (r • (fun y => Q ((H ∘ j) y))) p _ = _
  rw [eLpNorm_const_smul, norm_rotate, ← mul_assoc, Real.enorm_eq_ofReal hr.le,
    ENNReal.ofReal_rpow_of_pos hd, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ← Real.rpow_natCast_mul (by positivity),
    Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  rw [← Real.rpow_add_one hr.ne', add_comm]
  congr 1
  ring

theorem mul_right_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => r * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := r)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0)))
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hr ht

theorem theta_pull {j : W → U} (hj : IsOpenEmbedding j)
    (V : Varifold U m) (B : Varifold W m) (r : ℝ) (hr : 0 < r)
    (hd : ∀ x y, dist (j x) (j y) = r * dist x y)
    (hw : B.weight = ENNReal.ofReal (r⁻¹ ^ m) • V.weight.comap j)
    (y : W) (c : ℝ≥0∞) : B.HasTheta y c ↔ V.HasTheta (j y) c := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hj.isOpen_range (j y) (mem_range_self y)
  have heq : densityRatio m B.ambientWeight y =ᶠ[𝓝[>] (0 : ℝ)]
      (densityRatio m V.ambientWeight (j y) ∘ (fun t => r * t)) := by
    filter_upwards [self_mem_nhdsWithin, (mul_right_zero hr).eventually
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε))] with t ht htε
    have ht' : 0 < t := ht
    have him : j '' (Subtype.val ⁻¹' Metric.ball y.val t) =
        (Subtype.val : U → E N) ⁻¹' Metric.ball (j y).val (r * t) := by
      change j '' Metric.ball y t = Metric.ball (j y) (r * t)
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        rw [Metric.mem_ball, hd]
        exact mul_lt_mul_of_pos_left hz hr
      · intro hx
        obtain ⟨z,rfl⟩ := he (Metric.ball_subset_ball (le_of_lt htε) hx)
        rw [Metric.mem_ball, hd] at hx
        exact ⟨z,(mul_lt_mul_iff_right₀ hr).mp hx,rfl⟩
    rw [Function.comp_apply, B.densityRatio_massRatio _ _ ht',
      V.densityRatio_massRatio _ _ (mul_pos hr ht')]
    unfold Varifold.massRatio Varifold.ballMass Varifold.ambientWeight
    rw [Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet,
      Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet, hw,
      Measure.smul_apply, hj.measurableEmbedding.comap_apply, him, smul_eq_mul,
      ENNReal.ofReal_pow (inv_pos.mpr hr).le, ENNReal.ofReal_inv_of_pos hr, ← ENNReal.inv_pow,
      ENNReal.ofReal_mul hr.le, mul_pow, div_eq_mul_inv _ (_ ^ m), div_eq_mul_inv _ (_ * _),
      ENNReal.mul_inv (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'))
        (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  unfold Varifold.HasTheta hasDensity
  rw [tendsto_congr' heq]
  constructor
  · intro h
    simpa [Function.comp_def, ← mul_assoc, hr.ne'] using h.comp (mul_right_zero (inv_pos.mpr hr))
  · exact fun h => h.comp (mul_right_zero hr)

variable (a : E N) (r : ℝ) (Q : E N ≃ₗᵢ[ℝ] E N)

theorem left (hr : 0 < r) (x : E N) : back a r Q (forward a r Q x) = x := by
  simp [back, forward, η, smul_inv_smul₀ hr.ne']

theorem right (hr : 0 < r) (x : E N) : forward a r Q (back a r Q x) = x := by
  simp [back, forward, η, inv_smul_smul₀ hr.ne']

theorem smooth : ContDiff ℝ 1 (forward a r Q) :=
  Q.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

theorem smoothBack : ContDiff ℝ 1 (back a r Q) :=
  (Q.symm.contDiff.const_smul r).add contDiff_const

def simHomeo (hr : 0 < r) : E N ≃ₜ E N where
  toFun := forward a r Q
  invFun := back a r Q
  left_inv := left a r Q hr
  right_inv := right a r Q hr
  continuous_toFun := (smooth a r Q).continuous
  continuous_invFun := (smoothBack a r Q).continuous

def simDiff (hr : 0 < r) (hU : IsOpen U) :
    C1Diffeomorphism U (forward a r Q '' U) :=
  ⟨(forward a r Q, back a r Q), hU, (simHomeo a r Q hr).isOpenMap _ hU,
    mapsTo_image _ _, by
      rintro _ ⟨x,hx,rfl⟩
      change back a r Q (forward a r Q x) ∈ U
      rwa [left a r Q hr],
    ⟨fun x _ => left a r Q hr x, fun x _ => right a r Q hr x⟩,
    (smooth a r Q).contDiffOn, (smoothBack a r Q).contDiffOn⟩

theorem deriv (x : E N) :
    HasFDerivAt (forward a r Q) (r⁻¹ • Q.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  have h := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul r⁻¹)
  rw [show r⁻¹ • Q.toContinuousLinearEquiv.toContinuousLinearMap =
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (r⁻¹ • ContinuousLinearMap.id ℝ (E N)) by
      apply ContinuousLinearMap.ext; intro v; simp]
  exact h

theorem jac (hr : 0 < r) (x : E N) (S : G N m) :
    planeJacobian (fderiv ℝ (forward a r Q) x) S = r⁻¹ ^ m := by
  rw [(deriv a r Q x).fderiv]
  let A := ((r⁻¹ • Q.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (planeSubspace S).subtypeL).toLinearMap
  have he : (LinearMap.adjoint A).comp A =
      (r⁻¹ ^ 2) • (LinearMap.id : planeSubspace S →ₗ[ℝ] planeSubspace S) := by
    apply LinearMap.ext
    intro y
    apply ext_inner_right ℝ
    intro z
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    change inner ℝ (r⁻¹ • Q y) (r⁻¹ • Q z) = inner ℝ (r⁻¹ ^ 2 • y) z
    rw [real_inner_smul_left, real_inner_smul_right, Q.inner_map_map,
      Submodule.coe_inner, Submodule.coe_smul_of_tower, real_inner_smul_left, sq, mul_assoc]
  change Real.sqrt (LinearMap.det ((LinearMap.adjoint A).comp A)) = _
  have hd : Module.finrank ℝ (planeSubspace S) = m := S.property.2
  rw [he, LinearMap.det_smul, LinearMap.det_id, mul_one, hd, ← pow_mul,
    Nat.mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr hr.le) _)]

theorem push_eq (hr : 0 < r) (V : Varifold U m) :
    V.push (simDiff a r Q hr V.property.1) =
    ENNReal.ofReal (r⁻¹ ^ m) • V.val.map (bundleMap (simDiff a r Q hr V.property.1)) := by
  let F := simDiff a r Q hr V.property.1
  have hj : (fun z : GrassmannBundle U m =>
      ENNReal.ofReal (planeJacobian (fderiv ℝ F.val.1 z.1) z.2)) =
      fun _ => ENNReal.ofReal (r⁻¹ ^ m) := by
    funext z
    exact congrArg _ (jac a r Q hr _ _)
  rw [Varifold.push, hj, withDensity_const,
    Measure.map_smul _ (GrassmannPush.bundle_continuous (m := m) F).1.measurable.aemeasurable]

theorem cut_radon {D : Set (E N)} (P : Measure (GrassmannBundle D m)) (hp : IsRadon P)
    (hW : IsOpen W) (k : GrassmannBundle W m → GrassmannBundle D m)
    (hk : IsOpenEmbedding k) : IsRadon (P.comap k) := by
  have := hW.locallyCompactSpace
  have := plane_compact N m
  have := hp.2.1
  have : IsFiniteMeasureOnCompacts (P.comap k) := by
    constructor
    intro K hK
    rw [hk.measurableEmbedding.comap_apply]
    exact (hK.image hk.continuous).measure_lt_top
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem weight_cut (hr : 0 < r) (V : Varifold U m)
    (i : W ⊆ forward a r Q '' U) {j : W → U} (hj : IsOpenEmbedding j)
    (hjv : ∀ y, (j y).val = back a r Q y.val) (B : Varifold W m)
    (hb : B.val = (V.push (simDiff a r Q hr V.property.1)).comap
      (fun z : GrassmannBundle W m => (inclusion i z.1, z.2))) :
    B.weight = ENNReal.ofReal (r⁻¹ ^ m) • V.weight.comap j := by
  let F := simDiff a r Q hr V.property.1
  let k := fun z : GrassmannBundle W m => (inclusion i z.1, z.2)
  have hi := IsOpenEmbedding.of_comp (inclusion i)
    F.property.2.1.isOpenEmbedding_subtypeVal B.property.1.isOpenEmbedding_subtypeVal
  have hk : MeasurableEmbedding k := (hi.prodMap IsOpenEmbedding.id).measurableEmbedding
  ext s hs
  have he : bundleMap (m := m) F ⁻¹' (k '' (Prod.fst ⁻¹' s)) =
      Prod.fst ⁻¹' (j '' s) := by
    ext z
    constructor
    · rintro ⟨w,hw,he⟩
      refine ⟨w.1,hw,Subtype.ext ?_⟩
      have h : w.1.val = forward a r Q z.1 := congrArg (fun t => t.1.val) he
      rw [hjv, h, left a r Q hr]
    · rintro ⟨y,hy,he⟩
      refine ⟨(y,(bundleMap F z).2),hy,Prod.ext (Subtype.ext ?_) rfl⟩
      change y.val = forward a r Q z.1
      rw [← he, hjv, right a r Q hr]
  unfold Varifold.weight
  rw [Measure.map_apply measurable_fst hs, hb, hk.comap_apply, push_eq,
    Measure.smul_apply, Measure.map_apply (GrassmannPush.bundle_continuous F).1.measurable
      (hk.measurableSet_image.mpr (measurable_fst hs)), he, Measure.smul_apply,
    hj.measurableEmbedding.comap_apply, Measure.map_apply measurable_fst
      (hj.measurableEmbedding.measurableSet_image.mpr hs)]

theorem proj (hr : 0 < r) (x : E N) (S : G N m) (v : E N) :
    (planeImage (fderiv ℝ (forward a r Q) x) S).val v = Q (S.val (Q.symm v)) := by
  rw [(deriv a r Q x).fderiv]
  let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hi : Function.Injective (r⁻¹ • L) := by
    intro u v h
    change r⁻¹ • Q u = r⁻¹ • Q v at h
    simpa [smul_inv_smul₀ hr.ne'] using congrArg (fun w => r • w) h
  have he : (planeSubspace S).map (r⁻¹ • L).toLinearMap =
      (planeSubspace S).map Q.toLinearEquiv.toLinearMap := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨r⁻¹ • z, (planeSubspace S).smul_mem _ hz, Q.map_smul _ _⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨r • z, (planeSubspace S).smul_mem _ hz, ?_⟩
      change r⁻¹ • Q (r • z) = Q z
      rw [map_smul, inv_smul_smul₀ hr.ne']
  rw [plane_projection, GrassmannPush.image_space _ _ hi, he, plane_projection S,
    Submodule.starProjection_map_apply]

theorem div_pull (hr : 0 < r) (X : VariationTest W) (S : G N m) (x : E N) :
    tangentialDiv (planeImage (fderiv ℝ (forward a r Q) x) S) X.val (forward a r Q x) =
      r * tangentialDiv S (fun y => Q.symm (X.val (forward a r Q y))) x := by
  let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
  let R := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fderiv ℝ X.val (forward a r Q x)
  let T := S.val.comp (R.comp D)
  have hx := (X.property.1.differentiable one_ne_zero (forward a r Q x)).hasFDerivAt
  have hy := R.hasFDerivAt.comp x (hx.comp x (deriv a r Q x))
  have he : S.val.comp (fderiv ℝ (fun y => Q.symm (X.val (forward a r Q y))) x) =
      r⁻¹ • (T.comp L) := by
    change S.val.comp (fderiv ℝ (R ∘ X.val ∘ forward a r Q) x) = _
    rw [hy.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp [T, D, L]
  have ht : (planeImage (fderiv ℝ (forward a r Q) x) S).val.comp D = L.comp T :=
    ContinuousLinearMap.ext fun v => proj a r Q hr x S (D v)
  unfold tangentialDiv
  rw [he, ht]
  change LinearMap.trace ℝ (E N) (L.toLinearMap * T.toLinearMap) =
    r * LinearMap.trace ℝ (E N) (r⁻¹ • (T.toLinearMap * L.toLinearMap))
  rw [LinearMap.trace_mul_comm, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']

theorem pull_test (hr : 0 < r) (i : W ⊆ forward a r Q '' U) (X : VariationTest W) :
    ∃ Y : VariationTest U, Y.val = (fun x => Q.symm (X.val (forward a r Q x))) ∧
      tsupport Y.val ⊆ forward a r Q ⁻¹' tsupport X.val := by
  let Y := Q.symm ∘ X.val ∘ forward a r Q
  have ht : tsupport Y ⊆ forward a r Q ⁻¹' tsupport X.val := by
    have h := tsupport_comp_subset (Q.symm.map_zero) (X.val ∘ simHomeo a r Q hr)
    rw [tsupport_comp_eq_preimage] at h
    exact h
  have hc : HasCompactSupport Y := by
    apply IsCompact.of_isClosed_subset (X.property.2.1.comp_homeomorph (simHomeo a r Q hr))
      (isClosed_tsupport _)
    rw [tsupport_comp_eq_preimage]
    exact ht
  refine ⟨⟨Y, Q.symm.contDiff.comp (X.property.1.comp (smooth a r Q)), hc, ?_⟩, rfl, ht⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := i (X.property.2.2 (ht hx))
  exact (simHomeo a r Q hr).injective he ▸ hz

theorem div_cont (X : VariationTest W) {D : Set (E N)} :
    Continuous (fun z : GrassmannBundle D m => tangentialDiv z.2 X.val z.1.val) := by
  let tr : (E N →L[ℝ] E N) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (E N) A.toLinearMap
      map_add' := fun A B => (LinearMap.trace ℝ (E N)).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun c A => (LinearMap.trace ℝ (E N)).map_smul c A.toLinearMap }
  exact tr.continuous_of_finiteDimensional.comp
    ((continuous_subtype_val.comp continuous_snd).clm_comp
      ((X.property.1.continuous_fderiv one_ne_zero).comp (continuous_subtype_val.comp continuous_fst)))

theorem first_pull (hr : 0 < r) (V : Varifold U m) (i : W ⊆ forward a r Q '' U)
    (B : Varifold W m)
    (hb : B.val = (V.push (simDiff a r Q hr V.property.1)).comap
      (fun z : GrassmannBundle W m => (inclusion i z.1, z.2)))
    (X : VariationTest W) (Y : VariationTest U)
    (hy : Y.val = (fun x => Q.symm (X.val (forward a r Q x)))) :
    B.firstVariation X = (r⁻¹ ^ m * r) * V.firstVariation Y := by
  let F := simDiff a r Q hr V.property.1
  let k := fun z : GrassmannBundle W m => (inclusion i z.1, z.2)
  have hi := IsOpenEmbedding.of_comp (inclusion i)
    F.property.2.1.isOpenEmbedding_subtypeVal B.property.1.isOpenEmbedding_subtypeVal
  have hk : MeasurableEmbedding k := (hi.prodMap IsOpenEmbedding.id).measurableEmbedding
  let φ := fun z : GrassmannBundle (forward a r Q '' U) m => tangentialDiv z.2 X.val z.1.val
  have hs : ∀ z ∉ range k, φ z = 0 := by
    intro z hz
    have ht : z.1.val ∉ tsupport X.val := fun h =>
      hz ⟨(⟨z.1.val,X.property.2.2 h⟩,z.2),rfl⟩
    simp [φ,tangentialDiv,fderiv_of_notMem_tsupport ℝ ht]
  have he : (fun z => φ (bundleMap F z)) =
      fun z : GrassmannBundle U m => r * tangentialDiv z.2 Y.val z.1.val := by
    funext z
    rw [hy]
    exact div_pull a r Q hr X z.2 z.1
  change (∫ z, φ (k z) ∂B.val) = _
  rw [hb, ← hk.integral_map, hk.map_comap, setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    push_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_map (GrassmannPush.bundle_continuous (m := m) F).1.measurable.aemeasurable
      (show Continuous φ from div_cont X).aestronglyMeasurable, he, integral_const_mul,
    smul_eq_mul, mul_assoc]
  rfl

section Vector
variable {A D : Type} [MeasurableSpace A] [MeasurableSpace D]

def rotatePull {j : D → A} (hj : MeasurableEmbedding j) (ν : VectorMeasure A (E N)) :
    VectorMeasure D (E N) where
  measureOf' s := Q (ν (j '' s))
  empty' := by simp
  not_measurable' := by
    intro s hs
    rw [ν.not_measurable (mt hj.measurableSet_image.mp hs), map_zero]
  m_iUnion' := by
    intro f hf hd
    rw [image_iUnion]
    apply Q.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    exact ν.m_iUnion (fun n => hj.measurableSet_image.mpr (hf n))
      (fun _ _ h => Set.disjoint_image_of_injective hj.injective (hd h))

theorem rotation_var (ρ ν : VectorMeasure A (E N))
    (h : ∀ s, MeasurableSet s → ρ s = Q (ν s)) : ρ.variation = ν.variation := by
  apply le_antisymm
  · apply VectorMeasure.variation_le_of_forall_enorm_le
    intro s hs
    rw [h s hs,Q.enorm_map]
    exact ν.enorm_measure_le_variation s
  · apply VectorMeasure.variation_le_of_forall_enorm_le
    intro s hs
    simpa [h s hs] using ρ.enorm_measure_le_variation s

theorem rotation_int (ρ ν : VectorMeasure A (E N))
    (h : ∀ s, MeasurableSet s → ρ s = Q (ν s)) (f : A → E N)
    (hf : Integrable f ν.variation) :
    (∫ᵛ x, f x ∂[innerSL ℝ; ρ]) = ∫ᵛ x, Q.symm (f x) ∂[innerSL ℝ; ν] := by
  have hv := rotation_var Q ρ ν h
  let L := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine Integrable.induction (fun g => (∫ᵛ x, g x ∂[innerSL ℝ; ρ]) =
    ∫ᵛ x, L (g x) ∂[innerSL ℝ; ν]) ?_ ?_ ?_ ?_ hf
  · intro c s hs hc
    have he : (fun x => L (s.indicator (fun _ => c) x)) = s.indicator (fun _ => L c) := by
      ext x
      simp [indicator]
      split <;> simp
    rw [he, VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun,
      setToFun_indicator_const _ hs (by rw [hv]; exact hc.ne),
      setToFun_indicator_const _ hs hc.ne]
    change inner ℝ c (ρ s) = inner ℝ (Q.symm c) (ν s)
    rw [h s hs, ← Q.inner_map_map (Q.symm c), Q.apply_symm_apply]
  · intro g k _ hg hk eg ek
    have hg' : ρ.Integrable g := by rw [VectorMeasure.Integrable,hv]; exact hg
    have hk' : ρ.Integrable k := by rw [VectorMeasure.Integrable,hv]; exact hk
    simp only [Pi.add_apply, map_add]
    rw [VectorMeasure.integral_fun_add hg' hk', VectorMeasure.integral_fun_add
      (show ν.Integrable (fun x => L (g x)) from L.integrable_comp hg)
      (show ν.Integrable (fun x => L (k x)) from L.integrable_comp hk), eg, ek]
  · have hc (μ : Measure A) (he : μ = ρ.variation) :
        Continuous (fun g : A →₁[μ] E N => ∫ᵛ x, g x ∂[innerSL ℝ; ρ]) := by
      subst μ
      exact VectorMeasure.continuous_integral
    apply isClosed_eq (hc _ hv.symm)
    apply (VectorMeasure.continuous_integral (μ := ν) (B := innerSL ℝ) |>.comp
      (L.compLpL 1 ν.variation).continuous).congr
    intro g
    exact VectorMeasure.integral_congr_ae (L.coeFn_compLp g)
  · intro g k he _ eg
    rw [← VectorMeasure.integral_congr_ae (μ := ρ) (show g =ᵐ[ρ.variation] k by rwa [hv]), eg]
    exact VectorMeasure.integral_congr_ae (he.fun_comp L)
end Vector

variable {j : W → U} (hj : IsOpenEmbedding j)

def liftOpen (hj : IsOpenEmbedding j) (O : RCOpen W) : RCOpen U :=
  ⟨j '' O.val, hj.isOpenMap _ O.property.1,
    (O.property.2.image hj.continuous).closure_of_subset (image_mono subset_closure)⟩

variable (ν : LocalVectorMeasure U (E N))

def localPull (hj : IsOpenEmbedding j) (O : RCOpen W) :=
  rotatePull Q hj.measurableEmbedding (ν.val (liftOpen hj O))

theorem pushed (O : RCOpen W) (s : Set U) (hs : MeasurableSet s) :
    (localPull Q ν hj O).map j s = Q (ν.val (liftOpen hj O) s) := by
  let P := liftOpen hj O
  have ha (t : Set U) (ht : MeasurableSet t) :
      ν.val P t = ν.val P (t ∩ P.val) := by
    exact (congrArg (fun v : VectorMeasure U (E N) => v t)
      (ν.property.2 P P Subset.rfl)).symm.trans
      (VectorMeasure.restrict_apply _ P.property.1.measurableSet ht)
  rw [VectorMeasure.map_apply _ hj.continuous.measurable hs]
  change Q (ν.val P (j '' (j ⁻¹' s))) = Q (ν.val P s)
  rw [ha _ (hj.measurableEmbedding.measurableSet_image.mpr (hj.continuous.measurable hs)),
    ha s hs, image_preimage_eq_inter_range, inter_assoc, inter_eq_self_of_subset_right
      (show P.val ⊆ range j from image_subset_range _ _)]

theorem pull_var (O : RCOpen W) :
    (localPull Q ν hj O).variation = (ν.variation.comap j).restrict O.val := by
  have h := rotation_var Q _ _ (pushed Q hj ν O)
  rw [hj.measurableEmbedding.variation_map, ← ν.variation_restrict] at h
  ext s hs
  have hm := hj.measurableEmbedding
  have he := congrArg (fun μ : Measure U => μ (j '' s)) h
  rw [Measure.map_apply hm.measurable (hm.measurableSet_image.mpr hs),
    preimage_image_eq _ hm.injective, Measure.restrict_apply (hm.measurableSet_image.mpr hs)] at he
  rw [he, Measure.restrict_apply hs, hm.comap_apply, image_inter hm.injective]
  rfl

def scaledPull (hj : IsOpenEmbedding j) (c : ℝ) : LocalVectorMeasure W (E N) := by
  refine ⟨fun O => c • localPull Q ν hj O, ?_, ?_⟩
  · intro O
    have : IsFiniteMeasure (localPull Q ν hj O).variation := by
      constructor
      rw [pull_var, Measure.restrict_apply_univ, hj.measurableEmbedding.comap_apply]
      change ν.variation (liftOpen hj O).val < ∞
      rw [← Measure.restrict_apply_univ, ν.variation_restrict]
      have := ν.property.1 (liftOpen hj O)
      exact measure_lt_top _ _
    rw [VectorMeasure.variation_smul]
    infer_instance
  · intro P O h
    ext1 s hs
    rw [VectorMeasure.restrict_apply _ P.property.1.measurableSet hs]
    change c • Q (ν.val (liftOpen hj O) (j '' (s ∩ P.val))) =
      c • Q (ν.val (liftOpen hj P) (j '' s))
    rw [ν.property.2 (liftOpen hj P) (liftOpen hj O) (image_mono h) |>.symm,
      VectorMeasure.restrict_apply _ (liftOpen hj P).property.1.measurableSet
        (hj.measurableEmbedding.measurableSet_image.mpr hs), image_inter hj.injective]
    rfl

theorem scaled_var (hW : IsOpen W) {c : ℝ} (hc : 0 < c) :
    (scaledPull Q ν hj c).variation = ENNReal.ofReal c • ν.variation.comap j := by
  have := hW.locallyCompactSpace
  choose s ho hx hk using (fun x : W => exists_isOpen_mem_isCompact_closure x)
  obtain ⟨t,ht,he⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (ho x).mem_nhds (hx x))
  apply_fun (fun μ : Measure W => μ.restrict univ) using
    (by intro μ μ' h; simpa using h)
  dsimp only
  rw [← he, Measure.restrict_biUnion_congr ht]
  intro x _
  let O : RCOpen W := ⟨s x, ho x, hk x⟩
  change (scaledPull Q ν hj c).variation.restrict O.val = _
  rw [LocalVectorMeasure.variation_restrict, Measure.restrict_smul]
  change (c • localPull Q ν hj O).variation = _
  rw [VectorMeasure.variation_smul, pull_var]
  ext z hz
  change ‖c‖ₑ * ((ν.variation.comap j).restrict O.val) z = ENNReal.ofReal c * ((ν.variation.comap j).restrict O.val) z
  rw [Real.enorm_eq_ofReal hc.le]

theorem transport_first (hr : 0 < r) (V : Varifold U m) (i : W ⊆ forward a r Q '' U)
    (B : Varifold W m)
    (hb : B.val = (V.push (simDiff a r Q hr V.property.1)).comap
      (fun z : GrassmannBundle W m => (inclusion i z.1, z.2)))
    (hjv : ∀ y, (j y).val = back a r Q y.val) (hν : V.HasFirstVariation ν) :
    B.HasFirstVariation (scaledPull Q ν hj (r⁻¹ ^ m * r)) := by
  intro X O hO
  obtain ⟨Y,hy,ht⟩ := pull_test a r Q hr i X
  have hsub : Subtype.val ⁻¹' tsupport Y.val ⊆ (liftOpen hj O).val := by
    intro x hx
    have hm : forward a r Q x.val ∈ tsupport X.val := ht hx
    let y : W := ⟨_,X.property.2.2 hm⟩
    refine ⟨y,hO (show y.val ∈ tsupport X.val from hm),Subtype.ext ?_⟩
    rw [hjv]
    exact left a r Q hr _
  let f := fun x : U => X.val (forward a r Q x.val)
  have hi : Integrable f (ν.val (liftOpen hj O)).variation := by
    have := ν.property.1 (liftOpen hj O)
    obtain ⟨C,hC⟩ := X.property.2.1.exists_bound_of_continuous X.property.1.continuous
    exact Integrable.of_bound (X.property.1.continuous.comp
      ((smooth a r Q).continuous.comp continuous_subtype_val)).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC _)
  have he : (fun x : W => X.val x.val) = fun x => f (j x) := by
    funext x
    simp only [f,hjv,right a r Q hr]
  rw [first_pull a r Q hr V i B hb X Y hy, hν Y _ hsub, hy, he]
  change _ = ∫ᵛ x, f (j x) ∂[innerSL ℝ; (r⁻¹ ^ m * r) • localPull Q ν hj O]
  rw [VectorMeasure.integral_smul_vectorMeasure,
    ← hj.measurableEmbedding.integral_map_vectorMeasure (f := f),
    rotation_int Q _ _ (pushed Q hj ν O) f hi, smul_eq_mul]

theorem transport_curvature (hr : 0 < r) (V : Varifold U m) (B : Varifold W m)
    (hw : B.weight = ENNReal.ofReal (r⁻¹ ^ m) • V.weight.comap j)
    (hf : B.HasFirstVariation (scaledPull Q ν hj (r⁻¹ ^ m * r)))
    (H : U → E N) (hi : LocallyIntegrable H V.weight)
    (hh : ∀ (O : RCOpen U) (s : Set U), MeasurableSet s →
      ν.val O s = -(∫ x in s ∩ O.val, H x ∂V.weight)) :
    B.HasGeneralizedMeanCurvature (fun y => r • Q (H (j y))) := by
  have := B.property.1.locallyCompactSpace
  have hm := hj.measurableEmbedding
  refine ⟨locallyIntegrable_iff.mpr ?_, _, hf, ?_⟩
  · intro K hK
    have h : Integrable (H ∘ j) ((V.weight.comap j).restrict K) := by
      rw [← hm.integrable_map_iff, map_cut hm _ hK.measurableSet]
      exact hi.integrableOn_isCompact (hK.image hj.continuous)
    rw [IntegrableOn, hw, Measure.restrict_smul]
    exact ((Q.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h).smul r).smul_measure
      ENNReal.ofReal_ne_top
  · intro O s hs
    change (r⁻¹ ^ m * r) • Q (ν.val (liftOpen hj O) (j '' s)) = _
    rw [hh _ _ (hm.measurableSet_image.mpr hs)]
    change (r⁻¹ ^ m * r) • Q (-(∫ x in (j '' s) ∩ (j '' O.val), H x ∂V.weight)) = _
    rw [← image_inter hj.injective, ← map_cut hm _ (hs.inter O.property.1.measurableSet),
      hm.integral_map, map_neg, smul_neg, hw, Measure.restrict_smul,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity), integral_smul,
      mul_smul]
    exact congrArg (fun v : E N => -(r⁻¹ ^ m • r • v))
      (Q.toLinearIsometry.integral_comp_comm (μ := (V.weight.comap j).restrict (s ∩ O.val))
        (fun x => H (j x))).symm

theorem transform : laws := by
  intro N m U V a r hr Q f g d
  let F := simDiff a r Q hr V.property.1
  refine ⟨F,rfl,?_⟩
  intro W hW i
  let j := fun y : W => (⟨g y.val, F.property.2.2.2.1 (i y.property)⟩ : U)
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp j
    V.property.1.isOpenEmbedding_subtypeVal
    ((simHomeo a r Q hr).symm.isOpenEmbedding.comp hW.isOpenEmbedding_subtypeVal)
  have hjv : ∀ y, (j y).val = back a r Q y.val := fun _ => rfl
  let k := fun z : GrassmannBundle W m => (inclusion i z.1, z.2)
  have hi := IsOpenEmbedding.of_comp (inclusion i)
    F.property.2.1.isOpenEmbedding_subtypeVal hW.isOpenEmbedding_subtypeVal
  have hk : IsOpenEmbedding k := hi.prodMap IsOpenEmbedding.id
  let B : Varifold W m := ⟨(V.push F).comap k, hW, V.property.2.1,
    cut_radon _ (GrassmannPush.push_radon V F) hW k hk⟩
  have hw := weight_cut a r Q hr V i hj hjv B rfl
  have hd : 0 < d := pow_pos (inv_pos.mpr hr) _
  refine ⟨B,j,rfl,hjv,hw,?_,?_,?_,?_,?_,?_⟩
  · rw [Varifold.M,hw,support_pull hj _ hd]
    rfl
  · apply theta_pull hj V B r hr _ hw
    intro x y
    change dist (r • Q.symm x.val + a) (r • Q.symm y.val + a) = r * dist x.val y.val
    rw [dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      ← map_sub, Q.symm.norm_map, dist_eq_norm]
  · intro X
    obtain ⟨Y,hy,_⟩ := pull_test a r Q hr i X
    exact ⟨Y,hy,first_pull a r Q hr V i B rfl X Y hy⟩
  · intro ν hν
    exact ⟨_,transport_first a r Q hj ν hr V i B rfl hjv hν,
      scaled_var Q hj ν hW (mul_pos hd hr)⟩
  · rintro H ⟨hH,ν,hν,hh⟩
    exact transport_curvature r Q hj ν hr V B hw
      (transport_first a r Q hj ν hr V i B rfl hjv hν) H hH hh
  · intro H s p hs _
    rw [hw]
    exact norm_pull hj.measurableEmbedding _ r hr Q H s p hs

end A056.Rescaling
