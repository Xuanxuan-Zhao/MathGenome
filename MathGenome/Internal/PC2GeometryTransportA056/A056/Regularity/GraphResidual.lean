import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PlaneLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceArea
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GraphResidual
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GraphTrace
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskSobolevData

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_LIPSCHITZ_APPROX
noncomputable section
open MeasureTheory Metric Filter
open scoped ENNReal NNReal InnerProductSpace ContDiff Topology
namespace A056.Varifold.GraphResidual

variable {m q N : ℕ}

lemma jacobian_meas (g : E m → E q) : Measurable (Disk.jacobian g) := by
  let F : (E m →L[ℝ] E q) → Disk.Jacobian m q :=
    fun D => WithLp.toLp 2 (fun i => D (EuclideanSpace.single i 1))
  have hc : Continuous F := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m => E q)).comp (f := fun D : E m →L[ℝ] E q => fun i : Fin m => D (EuclideanSpace.single i 1)) ?_
    exact continuous_pi fun i => continuous_id.clm_apply continuous_const
  exact hc.measurable.comp (measurable_fderiv ℝ g)

lemma jacobian_le {g : E m → E q} {L : ℝ≥0} (hg : LipschitzWith L g) (x : E m) :
    ‖Disk.jacobian g x‖ ^ 2 ≤ m * (L : ℝ)^2 := by
  have hd := (rademacherPart isOpen_univ
    (show LocallyLipschitzOn Set.univ g from fun _ _ =>
      ⟨L, Set.univ, univ_mem, hg.lipschitzOnWith⟩)).2.2 x Set.univ L univ_mem hg.lipschitzOnWith
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin m, (L : ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h := (fderiv ℝ g x).le_of_opNorm_le hd (EuclideanSpace.basisFun (Fin m) ℝ i)
      rw [OrthonormalBasis.norm_eq_one, mul_one, EuclideanSpace.basisFun_apply] at h
      exact h
    _ = _ := by simp

lemma weak_graph (D : Disk m) {g : E m → E q} {L : ℝ≥0} {β : ℝ}
    (hg : LipschitzWith L g) (hb : ∀ x, ‖g x‖ ≤ β) :
    ∃ u : D.Pair q, u ∈ D.W12 q ∧ u.fst =ᵐ[D.measure] g ∧
      u.snd =ᵐ[D.measure] Disk.jacobian g := by
  have : IsFiniteMeasure D.measure := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf : MemLp g 2 D.measure :=
    MemLp.of_bound hg.continuous.aestronglyMeasurable β (Eventually.of_forall hb)
  have hj : MemLp (Disk.jacobian g) 2 D.measure :=
    MemLp.of_bound (jacobian_meas g).aestronglyMeasurable (Real.sqrt (m * (L : ℝ)^2))
      (Eventually.of_forall fun x => Real.le_sqrt_of_sq_le (jacobian_le hg x))
  refine ⟨WithLp.toLp 2 (hf.toLp g, hj.toLp _), ?_, hf.coeFn_toLp, hj.coeFn_toLp⟩
  intro i j φ hφ
  have ho : IsOpen D.domain := isOpen_ball
  let ψ : TestFunction ⟨D.domain, ho⟩ ℝ ⊤ := ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
  have hw := ((rademacherPart ho (show LocallyLipschitzOn D.domain g from
    fun _ _ => ⟨L, Set.univ, univ_mem, hg.lipschitzOnWith⟩)).2.1 j i).2.2 ψ
  simp only [EuclideanSpace.basisFun_apply] at hw
  calc
    _ = ∫ x, g x j * Disk.partialD φ i x ∂D.measure := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      exact congrArg (fun v : E q => v j * Disk.partialD φ i x) hx
    _ = -(∫ x, Disk.jacobian g x i j * φ x ∂D.measure) := neg_eq_iff_eq_neg.mp hw.symm
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hj.coeFn_toLp] with x hx
      exact congrArg (fun v : Disk.Jacobian m q => v i j * φ x) hx.symm

open GraphTrace

lemma pair_coord {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (I : E m ≃ₗᵢ[ℝ] U) (J : W ≃ₗᵢ[ℝ] E q)
    (f φ : U → W) (x : E m) (hf : DifferentiableAt ℝ f (I x))
    (hφ : DifferentiableAt ℝ φ (I x)) :
    pair (fderiv ℝ f (I x)).toLinearMap (fderiv ℝ φ (I x)).toLinearMap =
      ⟪Disk.jacobian (fun y => J (f (I y))) x, Disk.jacobian (fun y => J (φ (I y))) x⟫_ℝ := by
  have chain (u : U → W) (hu : DifferentiableAt ℝ u (I x)) :
      fderiv ℝ (fun y => J (u (I y))) x =
        J.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ u (I x)).comp I.toContinuousLinearEquiv.toContinuousLinearMap) :=
    (J.toContinuousLinearEquiv.hasFDerivAt.comp x
      (hu.hasFDerivAt.comp x I.toContinuousLinearEquiv.hasFDerivAt)).fderiv
  rw [pair_sum ((EuclideanSpace.basisFun (Fin m) ℝ).map I), PiLp.inner_apply]
  simp [Disk.jacobian, Disk.partialD, chain f hf, chain φ hφ]


lemma pair_le {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (A B : U →ₗ[ℝ] W) : |pair A B| ≤ hs A * hs B := by
  let b := stdOrthonormalBasis ℝ U
  rw [pair_sum b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => abs_real_inner_le_norm (A (b i)) (B (b i)))).trans ?_)
  refine le_of_sq_le_sq ?_ (show 0 ≤ hs A * hs B from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, hs_sq b, hs_sq b]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma linearization (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (P S : G N m)
      (f φ : planeSubspace P → ↥(planeSubspace P)ᗮ)
      (X : E N → E N) (x : planeSubspace P),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ φ x →
      DifferentiableAt ℝ X (graph (planeSubspace P) f x) →
      (X ∘ graph (planeSubspace P) f) =ᶠ[𝓝 x] (fun y => (φ y).val) →
      let A := (fderiv ℝ f x).toLinearMap
      let B := (fderiv ℝ φ x).toLinearMap
      planeSubspace S = LinearMap.range (lift (planeSubspace P) A) →
      ‖fderiv ℝ f x‖ ≤ 1 →
      hs A ^ 2 ≤ C * projectionGapSq S P ∧
      |columnJacobianAt (graph (planeSubspace P) f) x *
        tangentialDiv S X (graph (planeSubspace P) f x) - pair A B| ≤
        C * hs A ^ 3 * hs B := by
  obtain ⟨C,hC,h⟩ := prove_estimates m 1
  refine ⟨C,hC,?_⟩
  intro N P S f φ X x hf hφ hX he A B hS hL
  obtain ⟨R,hR,_,hgap,herr⟩ := h P A
  refine ⟨(hgap S hS).2 hL, ?_⟩
  rw [(prove_variation P S f φ X x hf hφ hX he hS R hR).2]
  have sub (D : planeSubspace P →ₗ[ℝ] (planeSubspace P)ᗮ) :
      pair D B - pair A B = pair (D - A) B := by
    simp only [pair, map_sub, LinearMap.sub_comp]
  rw [sub]
  exact (pair_le _ _).trans (mul_le_mul_of_nonneg_right (herr hL) (Real.sqrt_nonneg _))

/-- Integrate the cubic error using the Lipschitz bound on one factor. -/
lemma residual_of_comparison (D : Disk m) {g φ : E m → E q}
    (hg : LipschitzWith 1 g)
    {C e K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hK : ∀ x ∈ D.domain, ‖Disk.jacobian φ x‖ ≤ K)
    (hen : (∫ x, ‖Disk.jacobian g x‖ ^ 2 ∂D.measure) ≤ C * e)
    {R : E m → ℝ} (hi : Integrable R D.measure)
    (hr : |∫ x, R x ∂D.measure| ≤ C * e * K)
    (he : ∀ᵐ x ∂D.measure,
      |R x - ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ| ≤
        C * (‖Disk.jacobian g x‖ ^ 2 + ‖Disk.jacobian g x‖ ^ 3) * K) :
    |∫ x, ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ ∂D.measure| ≤
      (C + C * (1 + Real.sqrt m) * C) * e * K := by
  have : IsFiniteMeasure D.measure := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hbound (x : E m) : ‖Disk.jacobian g x‖ ^ 2 ≤ m := by
    simpa using jacobian_le hg x
  have hb (x : E m) := Real.le_sqrt_of_sq_le (hbound x)
  have hd : Integrable (fun x => ‖Disk.jacobian g x‖ ^ 2) D.measure :=
    Integrable.of_bound ((jacobian_meas g).norm.pow_const 2).aestronglyMeasurable m
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound x)
  let p := fun x => ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ
  have hp : Integrable p D.measure := by
    apply Integrable.of_bound ((jacobian_meas g).aestronglyMeasurable.inner
      (𝕜 := ℝ) (jacobian_meas φ).aestronglyMeasurable) (Real.sqrt m * K)
    filter_upwards [show ∀ᵐ x ∂D.measure, x ∈ D.domain from
      ae_restrict_mem measurableSet_ball] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb x) (hK x hx)
      (norm_nonneg _) (Real.sqrt_nonneg _))
  let c := C * (1 + Real.sqrt m) * K
  have hcn : 0 ≤ c := by unfold c; positivity
  have herr : |∫ x, R x - p x ∂D.measure| ≤ c * (C * e) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hi.sub hp).norm (hd.const_mul c) ?_).trans ?_
    · filter_upwards [he] with x hx
      rw [Real.norm_eq_abs]
      refine hx.trans ?_
      unfold c
      calc
        _ ≤ C * (‖Disk.jacobian g x‖ ^ 2 + ‖Disk.jacobian g x‖ ^ 2 * Real.sqrt m) * K := by
          rw [pow_succ _ 2]
          gcongr
          exact hb x
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hen hcn
  rw [integral_sub hi hp] at herr
  change |∫ x, p x ∂D.measure| ≤ _
  unfold c at herr
  rw [abs_le] at hr herr ⊢
  constructor <;> linarith

/-- Geometric comparison on the disk. R can be taken as the
Jacobian-weighted first variation on the good part and the linear pairing
on the remaining part. -/
def Comparison (N m : ℕ) (B C : ℝ) : Prop :=
  ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
    (F : ↥(ball (0 : E N) 1) → E N) (e t β : ℝ),
    e ≤ 1 → V.UnitScale P F e → V.curvatureBound F ≤ V.tilt P 0 1 →
    β < (1/128)/8 →
    V.ambientWeight.restrict (ball 0 (1/128)) =
      (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)) →
    (∀ x ∈ V.relativeSupport ∩ ball 0 (1/128), ‖x - P.val x‖ ≤ β) →
    MeasurableSet (V.goodTiltSet P t) →
    ∀ f : planeSubspace P → ↥(planeSubspace P)ᗮ,
      LipschitzWith 1 f → (∀ z, ‖f z‖ ≤ β) →
      V.goodTiltSet P t ⊆ graph (planeSubspace P) f '' planeDisk P (1/128) →
      H m ((V.relativeSupport ∩ ball 0 (1/128)) \ V.goodTiltSet P t) +
        H m ((graph (planeSubspace P) f '' planeDisk P (1/128)) \ V.goodTiltSet P t)
          ≤ ENNReal.ofReal B * (V.tilt P 0 1 + V.curvatureBound F) →
      ∀ (hm : 0 < m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
        (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)),
        let D : Disk m := ⟨hm, 0, (1/128)/4, by norm_num⟩
        let g := fun x => J (f (I x))
        (∫ x, ‖Disk.jacobian g x‖ ^ 2 ∂D.measure) ≤ C * (V.tilt P 0 1).toReal ∧
        ∀ φ : E m → E (N-m), D.IsTest φ → ∀ K : ℝ, 0 ≤ K →
          (∀ x ∈ D.domain, ‖Disk.jacobian φ x‖ ≤ K) →
          ∃ R : E m → ℝ, Integrable R D.measure ∧
            |∫ x, R x ∂D.measure| ≤ C * (V.tilt P 0 1).toReal * K ∧
            ∀ᵐ x ∂D.measure,
              |R x - ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ| ≤
                C * (‖Disk.jacobian g x‖ ^ 2 + ‖Disk.jacobian g x‖ ^ 3) * K

lemma finish_of_comparison (approx : LipschitzApproxSpec.lipschitzApprox)
    (comp : ∀ N m B, 0 < B → ∃ C, 0 < C ∧ Comparison N m B C) :
    GraphResidualSpec.graphResidual := by
  intro N m l hl hl'
  obtain ⟨t,B,ht,hB,h⟩ := approx (N := N) (m := m) l hl hl'
  obtain ⟨C,hC,hcomp⟩ := comp N m B hB
  let A := C + C * (1 + Real.sqrt m) * C
  have hCA : C ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨t,max B A,ht,hB.trans_le (le_max_left _ _),?_⟩
  intro β hβ hβ'
  obtain ⟨e,he,he'⟩ := h β hβ hβ'
  refine ⟨min e 1,lt_min he one_pos,?_⟩
  intro P V F hu hcurv
  have hu' : V.UnitScale P F e := by
    have hle := ENNReal.ofReal_le_ofReal (min_le_left e 1)
    exact ⟨hu.1,hu.2.1,he.le,hu.2.2.2.1,hu.2.2.2.2.1,hu.2.2.2.2.2.1,
      hu.2.2.2.2.2.2.1.trans (add_le_add le_rfl hle),
      hu.2.2.2.2.2.2.2.1.trans hle,hu.2.2.2.2.2.2.2.2.trans hle⟩
  obtain ⟨hμ,hθ,hs,hmG,f,hf,hb,hz,hG,hbad⟩ := he' P V F hu'
  refine ⟨hμ,hθ,hs,hmG,f,hf,hb,hz,hG,hbad.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left B A)) _),?_⟩
  intro hm I J D g
  have hf1 : LipschitzWith 1 f :=
    hf.weaken (by simpa using Real.toNNReal_le_toNNReal hl'.le)
  have hg : LipschitzWith 1 g := by
    have hh := J.lipschitzWith.comp (hf1.comp I.lipschitzWith)
    rw [one_mul,one_mul] at hh
    exact hh
  obtain ⟨u,hw,hu₁,hu₂⟩ := weak_graph D hg (β := β) (fun x => by
    change ‖J (f (I x))‖ ≤ β
    rw [J.norm_map]
    exact hb _)
  obtain ⟨hen,hr⟩ := hcomp P V F _ t β (min_le_right _ _) hu hcurv hβ'
    hμ hs hmG f hf1 hb hG hbad hm I J
  refine ⟨u,hw,hu₁,hu₂,?_,?_⟩
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) (hen.trans
      (mul_le_mul_of_nonneg_right (hCA.trans (le_max_right _ _)) ENNReal.toReal_nonneg))
    filter_upwards [hu₂] with x hx
    rw [hx]
  · intro φ hφ K hk hK
    obtain ⟨R,hi,hr',herr⟩ := hr φ hφ K hk hK
    have hh := residual_of_comparison D hg hC.le hk hK hen hi hr' herr
    refine le_trans (le_of_eq (congrArg abs (integral_congr_ae ?_)))
      (hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right B A) ENNReal.toReal_nonneg) hk))
    filter_upwards [hu₂] with x hx
    rw [hx]


lemma proj_graph (U : Submodule ℝ (E N)) (f : U → Uᗮ) (x : U) :
    U.orthogonalProjectionOnto (graph U f x) = x := by
  rw [graph, map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    (f x).property, add_zero]
  simp

/-- The radial cutoff does not affect the field anywhere in the thin slab,
since the horizontal test already vanishes away from the smaller disk. -/
lemma cutoff (U : Submodule ℝ (E N)) (φ : U → Uᗮ)
    (hd : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ ball 0 ((1/128)/4)) :
    ∃ X : VariationTest (ball (0 : E N) 1),
      tsupport X.val ⊆ ball 0 (1/128) ∧
      (∀ x, ‖X.val x‖ ≤ ‖φ (U.orthogonalProjectionOnto x)‖) ∧
      (∀ x, ‖x - (U.orthogonalProjectionOnto x : E N)‖ < (1/128)/8 →
        X.val =ᶠ[𝓝 x] fun y => (φ (U.orthogonalProjectionOnto y)).val) ∧
      ∀ f : U → Uᗮ, (∀ z, ‖f z‖ < (1/128)/8) →
        X.val ∘ graph U f = fun z => (φ z).val := by
  let χ : ContDiffBump (0 : E N) := ⟨(1/128)/2, 3/512, by norm_num, by norm_num⟩
  let Y := fun x => (φ (U.orthogonalProjectionOnto x)).val
  let X := fun x => χ x • Y x
  have ht : tsupport X ⊆ closedBall 0 (3/512) :=
    (tsupport_smul_subset_left (⇑χ) Y).trans χ.tsupport_eq.subset
  have ht' : tsupport X ⊆ ball 0 (1/128) :=
    ht.trans (closedBall_subset_ball (by norm_num))
  have hx : ContDiff ℝ 1 X :=
    (χ.contDiff (n := 1)).smul
      (Uᗮ.subtypeL.contDiff.comp (hd.comp U.orthogonalProjectionOnto.contDiff))
  have he (x : E N) (h : ‖x - (U.orthogonalProjectionOnto x : E N)‖ < (1/128)/8) :
      X x = Y x := by
    by_cases hp : U.orthogonalProjectionOnto x ∈ tsupport φ
    · have hb := mem_ball_zero_iff.mp (hs hp)
      have hχ : x ∈ closedBall 0 χ.rIn := by
        rw [mem_closedBall_zero_iff]
        change ‖x‖ ≤ (1/128)/2
        change ‖(U.orthogonalProjectionOnto x : E N)‖ < _ at hb
        linarith [norm_sub_norm_le x (U.orthogonalProjectionOnto x : E N)]
      simp only [X, χ.one_of_mem_closedBall hχ, one_smul]
    · simp [X,Y,image_eq_zero_of_notMem_tsupport hp]
  refine ⟨⟨X,hx,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ht,
    ht'.trans (ball_subset_ball (by norm_num))⟩,ht',?_,?_,?_⟩
  · intro x
    change ‖χ x • Y x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  · intro x h
    have hc : Continuous (fun y => ‖y - (U.orthogonalProjectionOnto y : E N)‖) :=
      (continuous_id.sub (continuous_subtype_val.comp U.orthogonalProjectionOnto.continuous)).norm
    exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun y hy => he y hy
  · intro f hf
    funext z
    change X (graph U f z) = _
    rw [he _ (by rw [proj_graph]; simpa [graph] using hf z)]
    simp [Y,proj_graph]

/-- Pull back the actual tangent field on the overlap with a finite
bi-Lipschitz chart. No regularity of the overlap itself is required. -/
lemma tangent_on_chart (hm : 1 ≤ m) (hn : m ≤ N)
    {S : Set (E N)} {T : E N → G N m} (hs : CountablyRectifiable m S)
    (ht : HasChartTangents S T) {p : E m → E N} {A : Set (E m)} {L M : ℝ≥0}
    (hp : LipschitzWith L p) (ha : MeasurableSet (p '' A)) (hf : H m (p '' A) < ⊤)
    (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y)) :
    ∀ᵐ x ∂volume, x ∈ A → p x ∈ S → DifferentiableAt ℝ p x →
      planeSubspace (T (p x)) = (fderiv ℝ p x).range := by
  have hr : CountablyRectifiable m (p '' A) := by
    refine ⟨fun _ => A,fun _ => p,fun _ => ⟨L,hp.lipschitzOnWith⟩,?_⟩
    rw [Set.iUnion_const,Set.sdiff_self,measure_empty]
  have hfin : IsFiniteMeasure ((H m).restrict (p '' A)) :=
    isFiniteMeasure_restrict.mpr hf.ne
  obtain ⟨V,D,_,_,hv,hd⟩ := ChartDifferential.chartDifferential hm hn
    (f := fun _ : E N => (0 : E N)) ha.nullMeasurableSet hr inferInstance
    isOpen_univ (Set.subset_univ _) (fun _ _ =>
      ⟨0,Set.univ,univ_mem,(LipschitzWith.const _).lipschitzOnWith⟩)
  have hV : HasChartTangents (p '' A) V := by
    refine ⟨fun _ => p '' A,by rw [Set.iUnion_const,Set.sdiff_self,measure_empty],fun _ => ⟨Set.Subset.rfl,hf,?_⟩⟩
    have h := (ae_restrict_iff' ha).mp hv
    refine measure_mono_null ?_ (ae_iff.mp h)
    exact fun x hx hh => hx.2 (hh hx.1).1
  have he := ChartDifferential.pull hb (chartTangentCompatibility hm hn hs hr ht hV)
  have hc := hd (A := A) (p := p) (fun _ hx => Set.mem_image_of_mem p hx)
    hp.lipschitzOnWith hb
  filter_upwards [he,hc] with x hx hy hA hS hdiff
  rw [hx hA ⟨hS,Set.mem_image_of_mem p hA⟩]
  exact ((hy hA).2.2 _ _ hdiff.hasFDerivAt.hasFDerivWithinAt
    (hasFDerivAt_const (0 : E N) x).hasFDerivWithinAt).2.1.symm

lemma chart_measure (hm : 1 ≤ m) (hn : m ≤ N)
    {p : E m → E N} {A : Set (E m)} {L : ℝ≥0}
    (hp : LipschitzWith L p) (ha : MeasurableSet A) (hi : Set.InjOn p A)
    (hr : MeasurableSet (p '' A)) :
    ((volume.restrict A).withDensity (columnJacobianAtENNReal p)).map p =
      (H m).restrict (p '' A) := by
  ext s hs
  rw [Measure.map_apply hp.continuous.measurable hs,
    withDensity_apply _ (hp.continuous.measurable hs)]
  have h := (SurfaceArea.chartArea hm hn hp ha hi hr
    (g := s.indicator (fun _ => (1 : ℝ≥0∞)))
    (((measurable_const.indicator hs).comp hp.continuous.measurable).aemeasurable)).2
  rw [lintegral_indicator hs, setLIntegral_one] at h
  rw [← h, ← lintegral_indicator (hp.continuous.measurable hs)]
  refine lintegral_congr fun x => ?_
  by_cases hx : p x ∈ s <;> simp [Set.indicator, hx]

lemma graph_chart_deriv (U : Submodule ℝ (E N)) (I : E m ≃ₗᵢ[ℝ] U)
    (f : U → Uᗮ) (x : E m) (hf : DifferentiableAt ℝ f (I x)) :
    DifferentiableAt ℝ (graph U f ∘ I) x ∧
    (fderiv ℝ (graph U f ∘ I) x).range =
      LinearMap.range (lift U (fderiv ℝ f (I x)).toLinearMap) ∧
    columnJacobianAt (graph U f ∘ I) x = columnJacobianAt (graph U f) (I x) := by
  let A := U.subtypeL + Uᗮ.subtypeL.comp (fderiv ℝ f (I x))
  have hg : HasFDerivAt (graph U f) A (I x) :=
    U.subtypeL.hasFDerivAt.add (Uᗮ.subtypeL.hasFDerivAt.comp _ hf.hasFDerivAt)
  have hc := hg.comp x I.toContinuousLinearEquiv.hasFDerivAt
  refine ⟨hc.differentiableAt,?_,?_⟩
  · rw [hc.fderiv]
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨I z,rfl⟩
    · rintro ⟨z,rfl⟩
      refine ⟨I.symm z,?_⟩
      change A (I (I.symm z)) = A z
      rw [I.apply_symm_apply]
  · rw [columnJacobianAt, columnJacobianAt, ite_eq_left hc.differentiableAt,
      ite_eq_left hg.differentiableAt, hc.fderiv, hg.fderiv]
    exact (GramVolumes.coordinates A I (LinearIsometryEquiv.refl ℝ (E N))).1

lemma graph_chart_bounds (U : Submodule ℝ (E N)) (I : E m ≃ₗᵢ[ℝ] U)
    {f : U → Uᗮ} (hf : LipschitzWith 1 f) :
    LipschitzWith 2 (graph U f ∘ I) ∧
    (∀ x y, dist x y ≤ dist ((graph U f ∘ I) x) ((graph U f ∘ I) y)) ∧
    (∀ A : Set (E m), volume A ≤ H m ((graph U f ∘ I) '' A)) := by
  let p := graph U f ∘ I
  let r := I.symm ∘ U.orthogonalProjectionOnto
  have hr : LipschitzWith 1 r := by
    have h := I.symm.lipschitzWith.comp U.lipschitzWith_orthogonalProjectionOnto
    rw [one_mul] at h
    exact h
  have hleft : Function.LeftInverse r p := fun x => by simp [r,p,proj_graph]
  refine ⟨LipschitzWith.of_dist_le_mul ?_,?_,?_⟩
  · intro x y
    have h := hf.dist_le_mul (I x) (I y)
    simp only [NNReal.coe_one,one_mul,I.isometry.dist_eq] at h
    change dist ((I x : E N) + (f (I x) : E N)) ((I y : E N) + (f (I y) : E N)) ≤ _
    rw [NNReal.coe_ofNat, two_mul]
    exact dist_add_add_le_of_le (show dist (I x : E N) (I y : E N) ≤ dist x y from (I.isometry.dist_eq x y).le) h
  · intro x y
    have h := hr.dist_le_mul (p x) (p y)
    rw [hleft x,hleft y,NNReal.coe_one,one_mul] at h
    exact h
  · intro A
    have h := H_image_le_lipschitz (hr.lipschitzOnWith (s := p '' A)) (Nat.cast_nonneg m)
    rw [Set.image_image, show (fun x => r (p x)) = id from funext hleft,
      Set.image_id,H_eq_euclideanVolume,ENNReal.coe_one,ENNReal.one_rpow,one_mul] at h
    exact h

lemma bad_projection (P : G N m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    {f : planeSubspace P → ↥(planeSubspace P)ᗮ} (hf : LipschitzWith 1 f)
    (hm : 0 < m) (G₀ : Set (E N)) :
    let D : Disk m := ⟨hm,0,(1/128)/4, by norm_num⟩
    let p := graph (planeSubspace P) f ∘ I
    D.measure (p ⁻¹' G₀ᶜ) ≤
      H m (graph (planeSubspace P) f '' planeDisk P (1/128) \ G₀) := by
  intro D p
  rw [Disk.measure,Disk.domain,Measure.restrict_apply' measurableSet_ball]
  refine ((graph_chart_bounds _ I hf).2.2 _).trans (measure_mono ?_)
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  refine ⟨⟨I x,?_,rfl⟩,hx⟩
  rw [planeDisk,mem_ball_zero_iff,I.norm_map]
  exact lt_trans (mem_ball_zero_iff.mp hx') (by norm_num [D])

lemma transport_tilt {p : E m → E N} {A : Set (E m)}
    (_ha : MeasurableSet A) (hp : Measurable p)
    (hv : ∀ B, volume B ≤ H m (p '' B)) {μ : Measure (E N)}
    (hμ : (H m).restrict (p '' A) ≤ μ) :
    (volume.restrict A).map p ≤ μ := by
  refine le_trans ?_ hμ
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hp hs,Measure.restrict_apply (hp hs),Measure.restrict_apply hs]
  refine (hv _).trans (measure_mono ?_)
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  exact ⟨hx,x,hx',rfl⟩

open private A056.Area.jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA

lemma chart_integral (hm : 1 ≤ m) (hn : m ≤ N)
    {p : E m → E N} {A : Set (E m)} {L : ℝ≥0}
    (hp : LipschitzWith L p) (ha : MeasurableSet A) (hi : Set.InjOn p A)
    (hr : MeasurableSet (p '' A)) {w : E N → ℝ}
    (hw : IntegrableOn w (p '' A) (H m)) :
    IntegrableOn (fun x => columnJacobianAt p x * w (p x)) A volume ∧
    (∫ x in A, columnJacobianAt p x * w (p x)) = ∫ y in p '' A, w y ∂H m := by
  have hj := A056.Area.jac_meas isOpen_univ (show LocallyLipschitzOn Set.univ p from
    fun _ _ => ⟨L,Set.univ,univ_mem,hp.lipschitzOnWith⟩)
  rw [Measure.restrict_univ] at hj
  have hj' : AEMeasurable (columnJacobianAtENNReal p) (volume.restrict A) :=
    hj.ennreal_ofReal.restrict
  have ht : ∀ᵐ x ∂volume.restrict A, columnJacobianAtENNReal p x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold IntegrableOn at hw ⊢
  rw [← chart_measure hm hn hp ha hi hr] at hw ⊢
  rw [integral_map hp.continuous.measurable.aemeasurable hw.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hj' ht]
  have hg := (integrable_withDensity_iff_integrable_smul₀' hj' ht).mp
    (hw.comp_measurable hp.continuous.measurable)
  simpa only [Function.comp_def,columnJacobianAtENNReal,
    ENNReal.toReal_ofReal (columnJacobianAt_nonneg _ _),smul_eq_mul, and_true] using hg

lemma energy_split {μ : Measure (E m)} {ν : Measure (E N)} {p : E m → E N}
    {A : Set (E m)} (ha : MeasurableSet A) (hp : MeasurableEmbedding p)
    (hle : (μ.restrict A).map p ≤ ν)
    (w : E N → ℝ) (g : E m → E q) (hg : LipschitzWith 1 g)
    {C : ℝ} (hc : 0 ≤ C)
    (hgood : ∀ᵐ x ∂μ.restrict A, ‖Disk.jacobian g x‖ ^ 2 ≤ C * w (p x)) :
    (∫⁻ x, ENNReal.ofReal (‖Disk.jacobian g x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal C * (∫⁻ y, ENNReal.ofReal (w y) ∂ν) + m * μ Aᶜ := by
  rw [← lintegral_add_compl _ ha]
  apply add_le_add
  · refine (lintegral_mono_ae (g := fun x => ENNReal.ofReal C *
      ENNReal.ofReal (w (p x))) ?_).trans ?_
    · filter_upwards [hgood] with x hx
      rw [← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal hx
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul_right
    rw [← hp.lintegral_map (f := fun y => ENNReal.ofReal (w y))]
    exact lintegral_mono' hle le_rfl
  · refine (lintegral_mono (g := fun _ => (m : ℝ≥0∞)) ?_).trans ?_
    · intro x
      simpa using ENNReal.ofReal_le_ofReal (jacobian_le hg x)
    rw [lintegral_const,Measure.restrict_apply_univ]

lemma hs_coord (U : Submodule ℝ (E N)) (I : E m ≃ₗᵢ[ℝ] U)
    (J : ↥Uᗮ ≃ₗᵢ[ℝ] E q) (f : U → Uᗮ) (x : E m) (hf : DifferentiableAt ℝ f (I x)) :
    hs (fderiv ℝ f (I x)).toLinearMap =
      ‖Disk.jacobian (fun y => J (f (I y))) x‖ := by
  rw [hs,pair_coord I J f f x hf hf,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

lemma ae_diff_plane (U : Submodule ℝ (E N)) (I : E m ≃ₗᵢ[ℝ] U)
    (J : ↥Uᗮ ≃ₗᵢ[ℝ] E q) {f : U → Uᗮ} (hf : LipschitzWith 1 f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f (I x) := by
  let g := fun x => J (f (I x))
  have hg : LipschitzWith 1 g := by
    have h := J.lipschitzWith.comp (hf.comp I.lipschitzWith)
    rw [one_mul,one_mul] at h
    exact h
  have hd := (rademacherPart isOpen_univ (show LocallyLipschitzOn Set.univ g from
    fun _ _ => ⟨1,Set.univ,univ_mem,hg.lipschitzOnWith⟩)).1
  rw [Measure.restrict_univ] at hd
  filter_upwards [hd] with x hx
  have eq : f = J.symm ∘ g ∘ I.symm := by ext y; simp [g]
  rw [eq]
  exact J.symm.differentiableAt.comp _ (DifferentiableAt.comp _ (by simpa)
    I.symm.differentiableAt)

lemma chart_good (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
    {t : ℝ} (hμ : V.ambientWeight.restrict (ball 0 (1/128)) =
      (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)))
    (hG : MeasurableSet (V.goodTiltSet P t)) (hm : 0 < m)
    (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    {f : planeSubspace P → ↥(planeSubspace P)ᗮ} (hf : LipschitzWith 1 f) :
    let D : Disk m := ⟨hm,0,(1/128)/4,by norm_num⟩
    let p := graph (planeSubspace P) f ∘ I
    let A := D.domain ∩ p ⁻¹' V.goodTiltSet P t
    MeasurableEmbedding p ∧ MeasurableSet A ∧
      (D.measure.restrict (p ⁻¹' V.goodTiltSet P t)).map p ≤ V.ambientWeight ∧
      V.ambientWeight.restrict (p '' A) = (H m).restrict (p '' A) := by
  intro D p A
  obtain ⟨hl,hi,hv⟩ := graph_chart_bounds _ I hf
  have emb : MeasurableEmbedding p := hl.continuous.measurableEmbedding (by
    intro x y h
    exact dist_le_zero.mp ((hi x y).trans (dist_eq_zero.mpr h).le))
  have ha : MeasurableSet A := measurableSet_ball.inter (emb.measurable hG)
  have hs : p '' A ⊆ V.relativeSupport ∩ ball 0 (1/128) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (show p x ∈ V.goodTiltSet P t from hx.2).1
  have he : V.ambientWeight.restrict (p '' A) = (H m).restrict (p '' A) := by
    have e := congrArg (fun μ : Measure (E N) => μ.restrict (p '' A)) hμ
    simp only [Measure.restrict_restrict (emb.measurableSet_image' ha),
      Set.inter_eq_self_of_subset_left hs,
      Set.inter_eq_self_of_subset_left (hs.trans Set.inter_subset_right)] at e
    exact e
  refine ⟨emb,ha,?_,he⟩
  rw [Disk.measure,Measure.restrict_restrict (emb.measurable hG),Set.inter_comm]
  exact transport_tilt ha emb.measurable hv (he.ge.trans Measure.restrict_le_self)

lemma tilt_weight (P : G N m) {V : Varifold (ball (0 : E N) 1) m}
    {S : Set (E N)} {θ : ↥(ball (0 : E N) 1) → ℝ} {T : E N → G N m}
    (h : V.Represents S θ T) :
    (∫⁻ y, ENNReal.ofReal (projectionGapSq (T y) P) ∂V.ambientWeight) = V.tilt P 0 1 := by
  rw [h.tilt_eq_tangent,ambientWeight,
    (MeasurableEmbedding.subtype_coe measurableSet_ball).lintegral_map,
    show {x : ↥(ball (0 : E N) 1) | x.val ∈ ball 0 1} = Set.univ from
      Set.eq_univ_of_forall fun x => x.property]
  simp

lemma good_data (P : G N m) {V : Varifold (ball (0 : E N) 1) m}
    {S : Set (E N)} {θ : ↥(ball (0 : E N) 1) → ℝ} {T : E N → G N m}
    (h : V.Represents S θ T) (hm : 0 < m) (hn : m ≤ N)
    (I : E m ≃ₗᵢ[ℝ] planeSubspace P) (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E q)
    {f : planeSubspace P → ↥(planeSubspace P)ᗮ} (hf : LipschitzWith 1 f)
    {A : Set (E m)} (ha : MeasurableSet A)
    (hA : volume A < ⊤)
    (hs : (volume.restrict A).map (graph (planeSubspace P) f ∘ I) ≤ V.ambientWeight) :
    ∀ᵐ x ∂volume.restrict A, DifferentiableAt ℝ f (I x) ∧
      planeSubspace (T (graph (planeSubspace P) f (I x))) =
        LinearMap.range (lift (planeSubspace P) (fderiv ℝ f (I x)).toLinearMap) := by
  let p := graph (planeSubspace P) f ∘ I
  obtain ⟨hl,hi,_⟩ := graph_chart_bounds _ I hf
  have emb : MeasurableEmbedding p := hl.continuous.measurableEmbedding (by
    intro x y e
    exact dist_le_zero.mp ((hi x y).trans (dist_eq_zero.mpr e).le))
  have hmem : ∀ᵐ x ∂volume.restrict A, p x ∈ S :=
    ae_of_ae_map emb.measurable.aemeasurable ((Measure.absolutelyContinuous_of_le hs).ae_le
      ((VarifoldTheory.ambient_ac h).ae_le (ae_restrict_mem₀ h.1.2.1)))
  have hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ (↑(1 : ℝ≥0) : ℝ) * dist (p x) (p y) :=
    fun x _ y _ => by rw [NNReal.coe_one,one_mul]; exact hi x y
  have hfin : H m (p '' A) < ⊤ := by
    refine (H_image_le_lipschitz hl.lipschitzOnWith (Nat.cast_nonneg m)).trans_lt ?_
    rw [H_eq_euclideanVolume, ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hA
  have ht := tangent_on_chart hm hn h.1.2.2.1 h.1.2.2.2.1 hl
    (emb.measurableSet_image' ha) hfin hb
  filter_upwards [ae_restrict_mem ha,hmem,ae_restrict_of_ae ht,
    ae_restrict_of_ae (ae_diff_plane _ I J hf)] with x hx hs' ht' hd
  obtain ⟨h1,h2,_⟩ := graph_chart_deriv _ I f x hd
  exact ⟨hd,(ht' hx hs' h1).trans h2⟩

lemma energy_bound (N m : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N) (e t : ℝ),
      V.UnitScale P F e → V.curvatureBound F ≤ V.tilt P 0 1 →
      V.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)) →
      MeasurableSet (V.goodTiltSet P t) →
      ∀ f : planeSubspace P → ↥(planeSubspace P)ᗮ, LipschitzWith 1 f →
        H m ((graph (planeSubspace P) f '' planeDisk P (1/128)) \ V.goodTiltSet P t)
          ≤ ENNReal.ofReal B * (V.tilt P 0 1 + V.curvatureBound F) →
        ∀ (hm : 0 < m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
          (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)),
          let D : Disk m := ⟨hm, 0, (1/128)/4, by norm_num⟩
          let g := fun x => J (f (I x))
          (∫ x, ‖Disk.jacobian g x‖ ^ 2 ∂D.measure) ≤ C * (V.tilt P 0 1).toReal := by
  obtain ⟨C,hC,h⟩ := prove_estimates m 1
  refine ⟨C + m * (B * 2),by positivity,?_⟩
  intro P V F e t hu hc hμ hG f hf hbad hm I J D g
  let p := graph (planeSubspace P) f ∘ I
  let A := D.domain ∩ p ⁻¹' V.goodTiltSet P t
  obtain ⟨emb,ha,hle,_⟩ := chart_good P V hμ hG hm I hf
  obtain ⟨S,θ,T,hrep,_⟩ := hu.2.2.2.1
  have hg : LipschitzWith 1 g := by
    have h' := J.lipschitzWith.comp (hf.comp I.lipschitzWith)
    rw [one_mul,one_mul] at h'
    exact h'
  have heq : D.measure.restrict (p ⁻¹' V.goodTiltSet P t) = volume.restrict A := by
    rw [Disk.measure,Measure.restrict_restrict (emb.measurable hG),Set.inter_comm]
  have he : ∀ᵐ x ∂D.measure.restrict (p ⁻¹' V.goodTiltSet P t),
      ‖Disk.jacobian g x‖ ^ 2 ≤ C * projectionGapSq (T (p x)) P := by
    change (D.measure.restrict (p ⁻¹' V.goodTiltSet P t)).map p ≤ V.ambientWeight at hle
    rw [heq] at hle ⊢
    have hA : volume A < ⊤ := (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top
    filter_upwards [good_data P hrep hm hu.2.1.le I J hf ha hA hle] with x hx
    obtain ⟨_,_,_,hgap,_⟩ := h P (fderiv ℝ f (I x)).toLinearMap
    rw [← hs_coord _ I J f x hx.1]
    exact (hgap _ hx.2).2 (by change ‖fderiv ℝ f (I x)‖ ≤ 1; simpa using
      norm_fderiv_le_of_lipschitz ℝ (x₀ := I x) hf)
  have hsplit := energy_split (emb.measurable hG) emb hle
    (fun y => projectionGapSq (T y) P) g hg hC.le he
  rw [tilt_weight P hrep] at hsplit
  have hbad' : D.measure (p ⁻¹' V.goodTiltSet P t)ᶜ ≤
      ENNReal.ofReal B * (V.tilt P 0 1 + V.tilt P 0 1) :=
    (bad_projection P I hf hm _).trans (hbad.trans
      (mul_le_mul_right (add_le_add le_rfl hc) _))
  have htop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.2.2.2.2.2.2.2.2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    ((jacobian_meas g).norm.pow_const 2).aestronglyMeasurable]
  refine (ENNReal.toReal_mono (by finiteness)
    (hsplit.trans (add_le_add le_rfl (mul_le_mul_right hbad' _)))).trans ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add htop htop,
    ENNReal.toReal_ofReal hC.le,ENNReal.toReal_ofReal hB.le,ENNReal.toReal_natCast]
  exact le_of_eq (by ring)

lemma test_bounds {hm : 0 < m} {φ : E m → E q}
    (hφ : (⟨hm,0,(1/128)/4,by norm_num⟩ : Disk m).IsTest φ)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ x ∈ ball (0 : E m) ((1/128)/4), ‖Disk.jacobian φ x‖ ≤ K) :
    (∀ x, ‖fderiv ℝ φ x‖ ≤ m * K) ∧ (∀ x, ‖φ x‖ ≤ 2 * (m * K)) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hd (x : E m) : ‖fderiv ℝ φ x‖ ≤ m * K := by
    by_cases hx : x ∈ tsupport φ
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      calc
        _ = ‖∑ i, b.repr y i • fderiv ℝ φ x (b i)‖ := by
          simp only [← map_smul,← map_sum,b.sum_repr]
        _ ≤ ∑ _i : Fin m, ‖y‖ * K := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul]
          apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
          · exact (PiLp.norm_apply_le _ _).trans (b.repr.norm_map y).le
          · rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ _]
            exact (PiLp.norm_apply_le (Disk.jacobian φ x) i).trans (hK x (hφ.2.2 hx))
        _ = _ := by simp; ring
    · rw [fderiv_of_notMem_tsupport ℝ hx,norm_zero]
      positivity
  refine ⟨hd,?_⟩
  intro x
  by_cases hx : x ∈ tsupport φ
  · let y := b ⟨0,hm⟩
    have hy : ‖y‖ = 1 := b.norm_eq_one _
    have hy' : y ∉ tsupport φ := fun h => by
      have := mem_ball_zero_iff.mp (hφ.2.2 h)
      linarith
    have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ.1.differentiable (by simp) z) (fun z _ => hd z)
      (Set.mem_univ y) (Set.mem_univ x)
    rw [image_eq_zero_of_notMem_tsupport hy', sub_zero] at he
    rw [mul_comm 2]
    exact he.trans (mul_le_mul_of_nonneg_left (by
      linarith [norm_sub_le x y,mem_ball_zero_iff.mp (hφ.2.2 hx)]) (by positivity))
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    positivity

open private compactField from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_WEAK

lemma curvature_variation {P : G N m} {V : Varifold (ball (0 : E N) 1) m}
    {F : ↥(ball (0 : E N) 1) → E N} {e : ℝ} (he : e ≤ 1)
    (hu : V.UnitScale P F e) (hc : V.curvatureBound F ≤ V.tilt P 0 1)
    (X : VariationTest (ball (0 : E N) 1)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖X.val x‖ ≤ C) :
    |V.firstVariation X| ≤ C * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ *
      ((V.tilt P 0 1).toReal * ((A056.ω m).toReal + 1)) := by
  have := V.property.1.locallyCompactSpace
  obtain ⟨s,hs,hsub,hk⟩ := exists_isOpen_superset_and_isCompact_closure (compactField X)
  let W : RCOpen (ball (0 : E N) 1) := ⟨s,hs,hk⟩
  obtain ⟨hi,ν,hν,hF⟩ := hu.2.2.2.2.2.1.1
  have hbound : ∀ᵐ x ∂V.weight, ‖F x‖ₑ ≤ V.tilt P 0 1 := by
    rw [curvatureBound,eLpNorm_exponent_top hi.aestronglyMeasurable] at hc
    filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := V.weight)] with x hx using hx.trans hc
  have hv : (ν.val W).variation ≤ V.tilt P 0 1 • V.weight := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro t ht
    rw [hF W t ht,enorm_neg,Measure.smul_apply,smul_eq_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono_ae (g := fun _ => V.tilt P 0 1)
      (ae_restrict_of_ae hbound)).trans ?_
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact mul_le_mul_right (measure_mono Set.inter_subset_left) _
  have hw : A056.ω m ≠ ⊤ := measure_ball_lt_top.ne
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.2.2.2.2.2.2.2.2
  have ht' : (ν.val W).variation Set.univ ≤ V.tilt P 0 1 * (A056.ω m + 1) := by
    refine (hv Set.univ).trans (mul_le_mul_right ((PlaneLimit.wt hu).trans ?_) _)
    exact add_le_add le_rfl (by simpa using ENNReal.ofReal_le_ofReal he)
  rw [hν X W hsub,← Real.norm_eq_abs,← toReal_enorm]
  have h := VectorMeasure.enorm_integral_le_of_enorm_le_const
    (μ := ν.val W) (B := innerSL ℝ) (f := fun x => X.val x.val) (C := ENNReal.ofReal C)
    (ae_of_all _ fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x.val))
  have h' := h.trans (mul_le_mul_right ht' _)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_add hw ENNReal.one_ne_top,
    ENNReal.toReal_one,ENNReal.toReal_ofReal hC,toReal_enorm] using
    ENNReal.toReal_mono (by finiteness) h'

lemma div_bound (S : G N m) (X : E N → E N) (x : E N) :
    |tangentialDiv S X x| ≤ N * ‖fderiv ℝ X x‖ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [tangentialDiv, LinearMap.trace_eq_sum_inner _ b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, ‖fderiv ℝ X x‖ := by
      refine Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans ?_
      rw [b.norm_eq_one,one_mul]
      change ‖S.val (fderiv ℝ X x (b i))‖ ≤ _
      rw [plane_projection S]
      refine ((planeSubspace S).norm_starProjection_apply_le _).trans ?_
      simpa only [b.norm_eq_one,mul_one] using (fderiv ℝ X x).le_opNorm (b i)
    _ = _ := by simp

lemma vertical_field (P : G N m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E q)
    {hm : 0 < m} {φ : E m → E q}
    (hφ : (⟨hm,0,(1/128)/4,by norm_num⟩ : Disk m).IsTest φ)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ x ∈ ball (0 : E m) ((1/128)/4), ‖Disk.jacobian φ x‖ ≤ K) :
    let ψ := fun z => J.symm (φ (I.symm z))
    ContDiff ℝ 1 ψ ∧ ∃ X : VariationTest (ball (0 : E N) 1),
      (∀ x, ‖X.val x‖ ≤ 2 * (m * K)) ∧
      (∀ x, x ∉ ball 0 (1/128) → ∀ S : G N m, tangentialDiv S X.val x = 0) ∧
      (∀ x, ‖x - P.val x‖ < (1/128)/8 → ∀ S : G N m,
        |tangentialDiv S X.val x| ≤ N * (m * K) ∧
        (I.symm ((planeSubspace P).orthogonalProjectionOnto x) ∉ ball 0 ((1/128)/4) →
          tangentialDiv S X.val x = 0)) ∧
      ∀ f : planeSubspace P → ↥(planeSubspace P)ᗮ, (∀ z, ‖f z‖ < (1/128)/8) →
        X.val ∘ graph (planeSubspace P) f = fun z => (ψ z).val := by
  intro ψ
  let U := planeSubspace P
  let r := I.symm ∘ U.orthogonalProjectionOnto
  have hr : LipschitzWith 1 r := by
    have h := I.symm.lipschitzWith.comp U.lipschitzWith_orthogonalProjectionOnto
    rw [one_mul] at h
    exact h
  have hd : ContDiff ℝ 1 ψ :=
    J.symm.contDiff.comp ((hφ.1.of_le (by simp : (1 : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).comp I.symm.contDiff)
  have hs : tsupport ψ ⊆ ball 0 ((1/128)/4) := by
    have h : tsupport ψ ⊆ I.symm ⁻¹' tsupport φ := by
      refine closure_minimal ?_ ((isClosed_tsupport φ).preimage I.symm.continuous)
      intro x hx
      apply subset_tsupport φ
      intro he
      exact hx (by simp [ψ,he])
    intro x hx
    simpa only [mem_ball_zero_iff,I.symm.norm_map] using
      (show I.symm x ∈ ball 0 ((1/128)/4) from hφ.2.2 (h hx))
  obtain ⟨X,ht,hb,he,hg⟩ := cutoff U ψ hd hs
  obtain ⟨h1,h2⟩ := test_bounds hφ hk hK
  refine ⟨hd,X,fun x => (hb x).trans (by rw [show ψ (U.orthogonalProjectionOnto x) = J.symm (φ (r x)) from rfl,J.symm.norm_map]; exact h2 (r x)),
    ?_,?_,hg⟩
  · intro x hx S
    rw [tangentialDiv,fderiv_of_notMem_tsupport ℝ (fun h => hx (ht h))]
    simp
  · intro x hx S
    rw [plane_projection P] at hx
    have eq := he x hx
    let j := Uᗮ.subtypeL.comp (J.symm : E q →L[ℝ] Uᗮ)
    let R := (I.symm : U →L[ℝ] E m).comp U.orthogonalProjectionOnto
    have hd' : fderiv ℝ X.val x = j.comp ((fderiv ℝ φ (r x)).comp R) :=
      (j.hasFDerivAt.comp x (((hφ.1.differentiable (by simp)) (r x)).hasFDerivAt.comp x
        R.hasFDerivAt)).congr_of_eventuallyEq eq |>.fderiv
    constructor
    · refine (div_bound S _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hd']
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      change ‖(J.symm (fderiv ℝ φ (r x) (r y)) : E N)‖ ≤ _
      change ‖J.symm (fderiv ℝ φ (r x) (r y))‖ ≤ _
      rw [J.symm.norm_map]
      refine ((fderiv ℝ φ (r x)).le_of_opNorm_le (h1 _) _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [r] using U.norm_orthogonalProjectionOnto_apply_le y
    · intro h
      have hn : r x ∉ tsupport φ := fun h' => h (hφ.2.2 h')
      rw [tangentialDiv,hd',fderiv_of_notMem_tsupport ℝ hn]
      simp

def curvCoeff (N m : ℕ) : ℝ :=
  2 * m * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ * ((A056.ω m).toReal + 1)

lemma actual_trace {P : G N m} {V : Varifold (ball (0 : E N) 1) m}
    {S : Set (E N)} {θ : ↥(ball (0 : E N) 1) → ℝ} {T : E N → G N m}
    (h : V.Represents S θ T)
    {F : ↥(ball (0 : E N) 1) → E N} {e t K : ℝ} (he : e ≤ 1)
    (hu : V.UnitScale P F e) (hc : V.curvatureBound F ≤ V.tilt P 0 1)
    (hμ : V.ambientWeight.restrict (ball 0 (1/128)) =
      (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)))
    (hG : MeasurableSet (V.goodTiltSet P t)) (hk : 0 ≤ K)
    (X : VariationTest (ball (0 : E N) 1)) (hb : ∀ x, ‖X.val x‖ ≤ 2 * (m * K))
    (hz : ∀ x, x ∉ ball 0 (1/128) → ∀ Q : G N m, tangentialDiv Q X.val x = 0)
    (hd : ∀ x ∈ V.relativeSupport ∩ ball 0 (1/128), |tangentialDiv (T x) X.val x| ≤ N * (m * K))
    {A : Set (E N)} (ha : MeasurableSet A) (hs : A ⊆ V.goodTiltSet P t)
    (hout : ∀ x ∈ V.goodTiltSet P t, x ∉ A → tangentialDiv (T x) X.val x = 0) :
    let w := fun x => tangentialDiv (T x) X.val x
    IntegrableOn w A (H m) ∧
    |∫ x in A, w x ∂H m| ≤ curvCoeff N m * (V.tilt P 0 1).toReal * K +
      N * (m * K) * (H m).real ((V.relativeSupport ∩ ball 0 (1/128)) \ V.goodTiltSet P t) := by
  intro w
  let Y := V.relativeSupport ∩ ball 0 (1/128)
  have hY : MeasurableSet Y := ((MeasurableEmbedding.subtype_coe measurableSet_ball).measurableSet_image'
    V.weight.isClosed_support.measurableSet).inter measurableSet_ball
  have hsub : V.goodTiltSet P t ⊆ Y := fun _ hx => hx.1
  have hf : H m Y < ⊤ := by
    rw [← Measure.restrict_apply_univ,← hμ,Measure.restrict_apply_univ]
    refine (measure_mono (ball_subset_ball (show (1:ℝ)/128 ≤ 1 by norm_num))).trans_lt ?_
    exact hu.2.2.2.2.2.2.1.trans_lt (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,ENNReal.ofReal_lt_top⟩)
  let L : (E N →L[ℝ] E N) →ₗ[ℝ] ℝ :=
    { toFun := fun B => LinearMap.trace ℝ (E N) B.toLinearMap
      map_add' := fun B C => map_add (LinearMap.trace ℝ (E N)) B.toLinearMap C.toLinearMap
      map_smul' := fun a B => map_smul (LinearMap.trace ℝ (E N)) a B.toLinearMap }
  have hw : Continuous (fun z : E N × G N m => tangentialDiv z.2 X.val z.1) :=
    L.continuous_of_finiteDimensional.comp
      ((continuous_subtype_val.comp continuous_snd).clm_comp
        ((X.property.1.continuous_fderiv one_ne_zero).comp continuous_fst))
  obtain ⟨_,_,_,_,_,hT⟩ := VarifoldTheory.ambient_data h
  have hmeas : AEMeasurable w V.ambientWeight :=
    hw.measurable.comp_aemeasurable (aemeasurable_id.prodMk hT)
  have hi : IntegrableOn w Y (H m) := by
    have : IsFiniteMeasure ((H m).restrict Y) := isFiniteMeasure_restrict.mpr hf.ne
    apply Integrable.of_bound _ (N * (m * K))
    · filter_upwards [ae_restrict_mem hY] with x hx
      exact hd x hx
    · rw [← hμ]
      exact hmeas.restrict.aestronglyMeasurable
  have heq : V.firstVariation X = ∫ y in Y, w y ∂H m := by
    rw [firstVariation,VarifoldTheory.graph_integral h (fun x Q => tangentialDiv Q X.val x)
      hw.measurable,← hμ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz x hx (T x)).symm
  have hsplit := integral_inter_add_sdiff hG hi
  rw [Set.inter_eq_self_of_subset_right hsub,← heq] at hsplit
  have heA : (∫ x in A, w x ∂H m) = ∫ x in V.goodTiltSet P t, w x ∂H m := by
    have e := integral_inter_add_sdiff ha (hi.mono_set hsub)
    rw [Set.inter_eq_self_of_subset_right hs] at e
    have hz' : (∫ x in V.goodTiltSet P t \ A, w x ∂H m) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => hout x hx.1 hx.2
    rwa [hz',add_zero] at e
  refine ⟨hi.mono_set (hs.trans hsub),?_⟩
  rw [heA,eq_sub_of_add_eq hsplit]
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (curvature_variation he hu hc X (by positivity) hb).trans (le_of_eq (by
      unfold curvCoeff
      ring))
  · exact norm_setIntegral_le_of_norm_le_const (f := w) (C := N * (m * K))
      ((measure_mono Set.sdiff_subset).trans_lt hf) (fun x hx => hd x hx.1)

lemma glue (D : Disk m) {g φ : E m → E q} (hg : LipschitzWith 1 g)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ x ∈ D.domain, ‖Disk.jacobian φ x‖ ≤ K)
    {A : Set (E m)} (ha : MeasurableSet A) {w : E m → ℝ}
    (hi : IntegrableOn w A D.measure) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᵐ x ∂D.measure.restrict A,
      |w x - ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ| ≤ C * ‖Disk.jacobian g x‖ ^ 3 * K) :
    ∃ R : E m → ℝ, Integrable R D.measure ∧
      |∫ x, R x ∂D.measure| ≤ |∫ x in A, w x ∂D.measure| +
        Real.sqrt m * K * D.measure.real Aᶜ ∧
      ∀ᵐ x ∂D.measure, |R x - ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ| ≤
        C * (‖Disk.jacobian g x‖ ^ 2 + ‖Disk.jacobian g x‖ ^ 3) * K := by
  let u := fun x => ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ
  have : IsFiniteMeasure D.measure := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hb : ∀ᵐ x ∂D.measure, ‖u x‖ ≤ Real.sqrt m * K := by
    filter_upwards [show ∀ᵐ x ∂D.measure, x ∈ D.domain from
      ae_restrict_mem measurableSet_ball] with x hx
    have h : ‖Disk.jacobian g x‖ ^ 2 ≤ m := by simpa using jacobian_le hg x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (Real.le_sqrt_of_sq_le h)
      (hK x hx) (norm_nonneg _) (Real.sqrt_nonneg _))
  have hu : Integrable u D.measure := Integrable.of_bound
    ((jacobian_meas g).aestronglyMeasurable.inner (𝕜 := ℝ)
      (jacobian_meas φ).aestronglyMeasurable) _ hb
  refine ⟨fun x => A.indicator w x + Aᶜ.indicator u x,
    (hi.integrable_indicator ha).add (hu.indicator ha.compl),?_,?_⟩
  · rw [integral_add (hi.integrable_indicator ha) (hu.indicator ha.compl),
      integral_indicator ha,integral_indicator ha.compl]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) (ae_restrict_of_ae hb)))
  · filter_upwards [(ae_restrict_iff' ha).mp he] with x hx
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),add_zero]
      refine (hx h).trans ?_
      gcongr
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [Set.indicator_of_notMem h,Set.indicator_of_mem (Set.mem_compl h),zero_add]
      simp only [u,sub_self,abs_zero]
      positivity

lemma bad_real {B : ℝ} {s z : ℝ≥0∞}
    (hB : 0 < B) (hz : z ≠ ⊤) (hs : s ≤ ENNReal.ofReal B * (z + z)) :
    s.toReal ≤ 2 * B * z.toReal := by
  refine (ENNReal.toReal_mono (by finiteness) hs).trans ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hz hz,ENNReal.toReal_ofReal hB.le]
  exact le_of_eq (by ring)

lemma comparison (N m : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ C, 0 < C ∧ Comparison N m B C := by
  obtain ⟨C₁,h₁,hen⟩ := energy_bound N m B hB
  obtain ⟨C₂,h₂,hlin⟩ := linearization m
  let C₃ := curvCoeff N m + N * (m * (2 * B)) + Real.sqrt m * (2 * B)
  let C := max C₁ (max C₂ C₃)
  have hc₁ : C₁ ≤ C := le_max_left _ _
  have hc₂ : C₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc₃ : C₃ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C,h₁.trans_le hc₁,?_⟩
  intro P V F e t β he hu hcurv hβ hμ hheight hG f hf hb hsub hbad hm I J D g
  have hright := le_add_self.trans hbad
  refine ⟨(hen P V F e t hu hcurv hμ hG f hf hright hm I J).trans
    (mul_le_mul_of_nonneg_right hc₁ ENNReal.toReal_nonneg),?_⟩
  intro φ hφ K hk hK
  obtain ⟨S,θ,T,hrep,_⟩ := hu.2.2.2.1
  let U := planeSubspace P
  let p := graph U f ∘ I
  let A := p ⁻¹' V.goodTiltSet P t
  let L := D.domain ∩ A
  let ψ := fun z => J.symm (φ (I.symm z))
  obtain ⟨hd,X,hX,hz,hv,hgraph⟩ := vertical_field P I J (hm := hm) hφ hk hK
  let w := fun x => tangentialDiv (T x) X.val x
  have hg : LipschitzWith 1 g := by
    have h := J.lipschitzWith.comp (hf.comp I.lipschitzWith)
    rw [one_mul,one_mul] at h
    exact h
  obtain ⟨emb,hL,hle,_⟩ := chart_good P V hμ hG hm I hf
  have ha : MeasurableSet A := emb.measurable hG
  have heq : D.measure.restrict A = volume.restrict L := by
    rw [Disk.measure,Measure.restrict_restrict ha,Set.inter_comm]
  have hinc : p '' L ⊆ V.goodTiltSet P t := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have hdv (x) (hx : x ∈ V.relativeSupport ∩ ball 0 (1/128)) :=
    hv x ((hheight x hx).trans_lt hβ) (T x)
  have hout : ∀ x ∈ V.goodTiltSet P t, x ∉ p '' L → w x = 0 := by
    intro x hx hx'
    apply (hdv _ hx.1).2
    intro h
    obtain ⟨z,_,rfl⟩ := hsub hx
    rw [proj_graph] at h
    have hp : p (I.symm z) = graph U f z := by simp [p]
    apply hx'
    exact ⟨I.symm z,⟨h,show p (I.symm z) ∈ V.goodTiltSet P t by rw [hp]; exact hx⟩,hp⟩
  obtain ⟨hi,hint⟩ := actual_trace hrep he hu hcurv hμ hG hk X hX hz
    (fun x hx => (hdv _ hx).1) (emb.measurableSet_image' hL) hinc hout
  obtain ⟨hi',harea⟩ := chart_integral hm hu.2.1.le
    (graph_chart_bounds U I hf).1 hL emb.injective.injOn (emb.measurableSet_image' hL) hi
  let W := fun x => columnJacobianAt p x * w (p x)
  have hw : IntegrableOn W A D.measure := by
    rw [IntegrableOn,heq]
    exact hi'
  have herr : ∀ᵐ x ∂D.measure.restrict A,
      |W x - ⟪Disk.jacobian g x, Disk.jacobian φ x⟫_ℝ| ≤ C * ‖Disk.jacobian g x‖ ^ 3 * K := by
    change (D.measure.restrict A).map p ≤ V.ambientWeight at hle
    rw [heq] at hle ⊢
    have hfin : volume L < ⊤ := (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top
    filter_upwards [good_data P hrep hm hu.2.1.le I J hf hL hfin hle,
      ae_restrict_mem hL] with x hx hx'
    have hdψ : DifferentiableAt ℝ ψ (I x) := hd.differentiable one_ne_zero _
    have ht := (hlin P (T (p x)) f ψ X.val (I x) hx.1 hdψ
      (X.property.1.differentiable one_ne_zero _) (EventuallyEq.of_eq
        (hgraph f (fun z => (hb z).trans_lt hβ))) hx.2
      (by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := I x) hf)).2
    have hψ : (fun y => J (ψ (I y))) = φ := by funext y; simp [ψ]
    rw [pair_coord I J f ψ x hx.1 hdψ, hs_coord U I J f x hx.1,
      hs_coord U I J ψ x hdψ,hψ,← (graph_chart_deriv U I f x hx.1).2.2] at ht
    exact ht.trans (mul_le_mul (mul_le_mul_of_nonneg_right hc₂ (by positivity))
      (hK x hx'.1) (norm_nonneg _) (mul_nonneg (h₂.le.trans hc₂) (by positivity)))
  obtain ⟨R,hR,hr,hr'⟩ := glue D hg hk hK ha hw (h₂.le.trans hc₂) herr
  refine ⟨R,hR,hr.trans ?_,hr'⟩
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.2.2.2.2.2.2.2.2
  have hb' := hbad.trans (mul_le_mul_right (add_le_add le_rfl hcurv) _)
  have hactual := bad_real hB ht (le_self_add.trans hb')
  have hproj : D.measure.real Aᶜ ≤ 2 * B * (V.tilt P 0 1).toReal :=
    bad_real hB ht ((bad_projection P I hf hm _).trans (le_add_self.trans hb'))
  have hiW : (∫ x in A, W x ∂D.measure) = ∫ x in p '' L, w x ∂H m := by
    rw [heq]
    exact harea
  rw [hiW]
  refine (add_le_add (hint.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hactual (by positivity))))
    (mul_le_mul_of_nonneg_left hproj (by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc₃ ENNReal.toReal_nonneg) hk)
  unfold C₃
  ring

end A056.Varifold.GraphResidual

namespace A056.Varifold

theorem graphResidual_conditional (approx : LipschitzApproxSpec.lipschitzApprox) :
    GraphResidualSpec.graphResidual :=
  GraphResidual.finish_of_comparison approx GraphResidual.comparison

end A056.Varifold

theorem _root_.«A056».«Varifold».«graphResidual» : _root_.«A056».«Varifold».«GraphResidualSpec».«graphResidual» :=
  @_root_.«A056».«Varifold».«graphResidual_conditional» (@_root_.«A056».«Varifold».«lipschitzApprox»)
