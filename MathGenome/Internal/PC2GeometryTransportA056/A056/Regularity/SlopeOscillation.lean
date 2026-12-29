import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SlopeOscillation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SupportGraphDisk
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GraphResidual

noncomputable section
open MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal NNReal
namespace A056.Varifold
open GraphTrace GraphResidual
namespace Slope
variable {N m : ℕ}

lemma gap_bound (S P : G N m) (v : E N) :
    ‖S.val v - P.val v‖ ≤ Real.sqrt (projectionGapSq S P) * ‖v‖ := by
  let D := S.val.toLinearMap - P.val.toLinearMap
  have hd : D.adjoint = D := by
    unfold D
    rw [map_sub,(plane_props S).1,(plane_props P).1]
  have hp : 0 ≤ projectionGapSq S P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  change ‖D v‖ ^ 2 ≤ _
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [mul_pow, Real.sq_sqrt hp, ← b.sum_sq_norm_inner_right, projectionGapSq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← LinearMap.adjoint_inner_left, hd, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma fixed (P : G N m) {v : E N} (hv : v ∈ planeSubspace P) : P.val v = v := by
  rw [plane_projection P]
  exact Submodule.starProjection_eq_self_iff.mpr hv

lemma vertical (U : Submodule ℝ (E N)) (f : U → Uᗮ) (x : U) :
    Uᗮ.orthogonalProjectionOnto (graph U f x) = f x := by
  rw [graph,map_add,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    (U.le_orthogonal_orthogonal x.property),zero_add]
  simp

lemma compare (P S Q : G N m)
    (A B : planeSubspace P →L[ℝ] ↥(planeSubspace P)ᗮ)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hs : planeSubspace S = LinearMap.range (lift (planeSubspace P) A.toLinearMap))
    (hq : planeSubspace Q = LinearMap.range (lift (planeSubspace P) B.toLinearMap)) :
    ‖A - B‖ ≤ 4 * Real.sqrt (projectionGapSq S Q) := by
  let U := planeSubspace P
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let v := graph U A x
  have hv : v ∈ planeSubspace S := hs.symm ▸ (show v ∈ LinearMap.range
    (lift U A.toLinearMap) from ⟨x,rfl⟩)
  have hw : Q.val v ∈ planeSubspace Q := ⟨v,rfl⟩
  rw [hq] at hw
  obtain ⟨y,hy⟩ := hw
  change graph U B y = Q.val v at hy
  have h := gap_bound S Q v
  rw [fixed S hv, ← hy] at h
  have hx := U.norm_orthogonalProjectionOnto_apply_le (graph U A x - graph U B y)
  have hz := Uᗮ.norm_orthogonalProjectionOnto_apply_le (graph U A x - graph U B y)
  rw [map_sub,proj_graph,proj_graph] at hx
  rw [map_sub,vertical,vertical] at hz
  have hxy := B.le_of_opNorm_le hb (x-y)
  rw [map_sub,one_mul,norm_sub_rev (B x)] at hxy
  have hv' : ‖v‖ ≤ 2 * ‖x‖ := by
    have t := A.le_of_opNorm_le ha x
    rw [one_mul] at t
    exact (norm_add_le (x : E N) (A x : E N)).trans
      ((add_le_add le_rfl t).trans_eq (two_mul _).symm)
  change ‖A x - B x‖ ≤ _
  calc
    _ ≤ ‖A x - B y‖ + ‖B y - B x‖ := by simpa only [dist_eq_norm] using dist_triangle (A x) (B y) (B x)
    _ ≤ _ := by
      have t := h.trans (mul_le_mul_of_nonneg_left hv' (Real.sqrt_nonneg _))
      linarith [hz.trans t,hxy.trans (hx.trans t)]

lemma chart (P Q : G N m) (hc : Real.sqrt (projectionGapSq Q P) ≤ 1/4) :
    let U := planeSubspace P
    let D := U.orthogonalProjectionOnto.comp (Q.val.comp U.subtypeL)
    ∃ A : U →L[ℝ] ↥Uᗮ,
      (∃ B : U →L[ℝ] U, D.comp B = 1 ∧ B.comp D = 1 ∧ ‖B‖ ≤ 2 ∧
        A = (Uᗮ.orthogonalProjectionOnto.comp (Q.val.comp U.subtypeL)).comp B) ∧
      planeSubspace Q = LinearMap.range (lift U A.toLinearMap) ∧
      ‖A‖ ≤ 2 * Real.sqrt (projectionGapSq Q P) := by
  intro U D
  let R := Uᗮ.orthogonalProjectionOnto.comp (Q.val.comp U.subtypeL)
  have h (x : U) : ‖Q.val x - x.val‖ ≤ Real.sqrt (projectionGapSq Q P) * ‖x‖ := by
    have t := gap_bound Q P x.val
    rw [fixed P x.property] at t
    exact t
  have hd (x : U) : ‖x‖ ≤ 2 * ‖D x‖ := by
    have a := (U.norm_orthogonalProjectionOnto_apply_le _).trans (h x)
    rw [map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at a
    change ‖D x - x‖ ≤ _ at a
    linarith [a.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg x)),
      norm_sub_norm_le x (D x), norm_sub_rev x (D x),norm_nonneg x]
  have hi : Function.Injective D.toLinearMap := by
    intro x y e
    have t := hd (x-y)
    change D x = D y at e
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at t
    exact sub_eq_zero.mp (norm_le_zero_iff.mp t)
  let e := LinearEquiv.ofBijective D.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let B := e.symm.toLinearMap.toContinuousLinearMap
  have he (x : U) : D (B x) = x := e.apply_symm_apply x
  have hb (x : U) : ‖B x‖ ≤ 2 * ‖x‖ := by simpa only [he] using hd (B x)
  let A := R.comp B
  refine ⟨A,⟨B,ContinuousLinearMap.ext he,ContinuousLinearMap.ext e.symm_apply_apply,
    B.opNorm_le_bound (by norm_num) hb,rfl⟩,?_,?_⟩
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      have heq : graph U A x = Q.val (B x) := by
        have a := U.starProjection_add_starProjection_orthogonal (Q.val (B x))
        change (D (B x) : E N) + (A x : E N) = _ at a
        rw [he] at a
        exact a
      exact ⟨B x,heq.symm⟩
    · have inj : Function.Injective (lift U A.toLinearMap) := by
        intro x y eq
        change graph U A x = graph U A y at eq
        simpa only [proj_graph] using congrArg U.orthogonalProjectionOnto eq
      rw [LinearMap.finrank_range_of_inj inj]
      exact P.property.2.trans Q.property.2.symm
  · apply A.opNorm_le_bound (by positivity)
    intro x
    have a := (Uᗮ.norm_orthogonalProjectionOnto_apply_le _).trans (h (B x))
    rw [map_sub,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (U.le_orthogonal_orthogonal (B x).property),sub_zero] at a
    exact (a.trans (mul_le_mul_of_nonneg_left (hb x) (Real.sqrt_nonneg _))).trans_eq (by ring)

end Slope

theorem slopeChart : SlopeOscillationSpec.slopeChart := by
  classical
  intro N m P U
  let A := fun Q : G N m => if h : Real.sqrt (projectionGapSq Q P) ≤ 1/4 then
    (Slope.chart P Q h).choose else 0
  refine ⟨A,?_⟩
  intro Q hQ D
  have eq (S : G N m) (h : Real.sqrt (projectionGapSq S P) ≤ 1/4) :
      A S = (Slope.chart P S h).choose := dite_eq_left h
  rw [eq Q hQ]
  obtain ⟨b,g,n⟩ := (Slope.chart P Q hQ).choose_spec
  refine ⟨b,g,n,?_⟩
  intro S hS
  rw [eq S hS]
  obtain ⟨_,g',n'⟩ := (Slope.chart P S hS).choose_spec
  exact Slope.compare P S Q _ _ (by linarith) (by linarith) g' g

namespace Slope
variable {N m q : ℕ}

lemma mean_min {μ : Measure (E m)} [IsFiniteMeasure μ]
    {D : E m → Disk.Jacobian m q} (hD : MemLp D 2 μ) (b : Disk.Jacobian m q) :
    (∫ x, ‖D x - (⨍ w, D w ∂μ)‖ ^ 2 ∂μ) ≤ ∫ x, ‖D x - b‖ ^ 2 ∂μ := by
  let a := ⨍ w, D w ∂μ
  let f := fun x => D x - a
  have hf : MemLp f 2 μ := hD.sub (memLp_const a)
  have hi := hf.integrable (by norm_num)
  have hzero : (∫ x, f x ∂μ) = 0 := integral_sub_average μ D
  have h2 : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    hf.integrable_norm_pow' (p := 2)
  have h3 : Integrable (fun x => 2 * ⟪b-a, f x⟫_ℝ) μ :=
    (hi.const_inner (𝕜 := ℝ) (b-a)).const_mul _
  have he (x : E m) : ‖D x - b‖ ^ 2 =
      ‖f x‖ ^ 2 - 2 * ⟪b-a, f x⟫_ℝ + ‖b-a‖ ^ 2 := by
    rw [real_inner_comm,← norm_sub_sq_real]
    simp [f]
  simp_rw [he]
  rw [integral_add (f := fun x => ‖f x‖ ^ 2 - 2 * ⟪b-a, f x⟫_ℝ) (h2.sub h3) (integrable_const _), integral_sub h2 h3,
    integral_const_mul, integral_inner hi, hzero,inner_zero_right,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

def columns (U : Submodule ℝ (E N)) (I : E m ≃ₗᵢ[ℝ] U)
    (J : ↥Uᗮ ≃ₗᵢ[ℝ] E q) (B : U →L[ℝ] ↥Uᗮ) : Disk.Jacobian m q :=
  WithLp.toLp 2 (fun i => J (B (I (EuclideanSpace.single i 1))))

lemma columns_bound (P S Q : G N m)
    (I : E m ≃ₗᵢ[ℝ] planeSubspace P) (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E q)
    (f : planeSubspace P → ↥(planeSubspace P)ᗮ) (hf : LipschitzWith 1 f)
    (x : E m) (hd : DifferentiableAt ℝ f (I x))
    (B : planeSubspace P →L[ℝ] ↥(planeSubspace P)ᗮ) (hb : ‖B‖ ≤ 1)
    (hs : planeSubspace S = LinearMap.range
      (lift (planeSubspace P) (fderiv ℝ f (I x)).toLinearMap))
    (hq : planeSubspace Q = LinearMap.range (lift (planeSubspace P) B.toLinearMap)) :
    ‖Disk.jacobian (fun y => J (f (I y))) x - columns _ I J B‖ ^ 2 ≤
      (m * 16 : ℝ) * projectionGapSq S Q := by
  let A := fderiv ℝ f (I x)
  have ha : ‖A‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := I x) hf
  have h := compare P S Q A B ha hb hs hq
  have chain : fderiv ℝ (fun y => J (f (I y))) x =
      J.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp I.toContinuousLinearEquiv.toContinuousLinearMap) :=
    (J.toContinuousLinearEquiv.hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x I.toContinuousLinearEquiv.hasFDerivAt)).fderiv
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin m, (4 * Real.sqrt (projectionGapSq S Q))^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      simp only [Disk.jacobian,Disk.partialD,chain,columns,PiLp.sub_apply]
      let v := EuclideanSpace.basisFun (Fin m) ℝ i
      have t := (A-B).le_of_opNorm_le h (I v)
      unfold v at t
      rw [I.norm_map,OrthonormalBasis.norm_eq_one,mul_one,EuclideanSpace.basisFun_apply] at t
      change ‖J (A (I (EuclideanSpace.single i 1))) - J (B (I (EuclideanSpace.single i 1)))‖ ≤ _
      rw [← map_sub,J.norm_map]
      exact t
    _ = _ := by
      have hp : 0 ≤ projectionGapSq S Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,
        Real.sq_sqrt hp]
      ring

lemma ball_estimate (P Q : G N m) (V : Varifold (ball (0 : E N) 1) m)
    (hm : 1 ≤ m) (hn : m < N) (hv : V.IsIntegral)
    (hμ : V.ambientWeight.restrict (ball 0 (1/128)) =
      (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)))
    (f : planeSubspace P → ↥(planeSubspace P)ᗮ) (hf : LipschitzWith 1 f)
    (I : E m ≃ₗᵢ[ℝ] planeSubspace P) (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E q)
    (z : E m) (s : ℝ) (hs : 0 < s)
    (hsub : (graph (planeSubspace P) f ∘ I) '' ball z (s/2) ⊆
      V.relativeSupport ∩ ball 0 (1/128))
    (hc : Real.sqrt (projectionGapSq Q P) ≤ 1/4)
    (K : ℝ) (hk : 0 ≤ K) (ht : V.tilt Q (graph (planeSubspace P) f (I z)) s ≤
      ENNReal.ofReal K) :
    let D := Disk.jacobian (fun y => J (f (I y)))
    (∫ y in ball z (s/2), ‖D y - (⨍ w in ball z (s/2), D w)‖ ^ 2) ≤
      (m * 16 : ℝ) * (K * s ^ m) := by
  intro D
  let p := graph (planeSubspace P) f ∘ I
  let A := ball z (s/2)
  let W := ball (p z) s
  have ha : MeasurableSet A := measurableSet_ball
  obtain ⟨hl,hi,ha'⟩ := graph_chart_bounds _ I hf
  have emb : MeasurableEmbedding p := hl.continuous.measurableEmbedding (by
    intro x y e
    exact dist_le_zero.mp ((hi x y).trans (dist_eq_zero.mpr e).le))
  have hw : p '' A ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    have t := hl.dist_le_mul x z
    rw [NNReal.coe_ofNat] at t
    exact mem_ball.mpr (t.trans_lt (by linarith [mem_ball.mp hx]))
  have hle : (volume.restrict A).map p ≤ V.ambientWeight.restrict W := by
    apply transport_tilt ha emb.measurable ha'
    change p '' A ⊆ V.relativeSupport ∩ ball 0 (1/128) at hsub
    have he := congrArg (fun μ : Measure (E N) => μ.restrict (p '' A)) hμ
    simp only [Measure.restrict_restrict (emb.measurableSet_image' ha),
      Set.inter_eq_self_of_subset_left hsub,
      Set.inter_eq_self_of_subset_left (hsub.trans Set.inter_subset_right)] at he
    exact he.ge.trans (Measure.restrict_mono_set _ hw)
  obtain ⟨M,θ,T,hr,_⟩ := hv
  obtain ⟨B,_,hQ,hB⟩ := chart P Q hc
  let b := columns _ I J B
  have hd := good_data P hr hm hn.le I J hf ha measure_ball_lt_top
    (hle.trans Measure.restrict_le_self)
  have hp : 0 ≤ (m * 16 : ℝ) := by positivity
  have hk' : (∫⁻ y in W, ENNReal.ofReal (projectionGapSq (T y) Q) ∂V.ambientWeight)
      ≤ ENNReal.ofReal K * ENNReal.ofReal s ^ m := by
    rw [hr.tilt_eq_tangent] at ht
    rw [ambientWeight,Measure.restrict_map measurable_subtype_coe measurableSet_ball,
      (MeasurableEmbedding.subtype_coe measurableSet_ball).lintegral_map]
    exact (ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne')
      (by finiteness)).mp ht
  have he : (∫⁻ x in A, ENNReal.ofReal (‖D x - b‖ ^ 2)) ≤
      ENNReal.ofReal (m * 16) * (ENNReal.ofReal K * ENNReal.ofReal s ^ m) := by
    refine (lintegral_mono_ae (g := fun x => ENNReal.ofReal (m * 16) *
      ENNReal.ofReal (projectionGapSq (T (p x)) Q)) ?_).trans ?_
    · filter_upwards [hd] with x hx
      rw [← ENNReal.ofReal_mul hp]
      exact ENNReal.ofReal_le_ofReal (columns_bound P _ Q I J f hf x hx.1 B
        (by linarith) hx.2 hQ)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul_right
    rw [← emb.lintegral_map (f := fun y => ENNReal.ofReal (projectionGapSq (T y) Q))]
    exact (lintegral_mono' hle le_rfl).trans hk'
  let g := fun y => J (f (I y))
  have hg : LipschitzWith 1 g := by
    have t := J.lipschitzWith.comp (hf.comp I.lipschitzWith)
    rwa [one_mul,one_mul] at t
  have hfin : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hD : MemLp D 2 (volume.restrict A) :=
    MemLp.of_bound (jacobian_meas g).aestronglyMeasurable (Real.sqrt (m * (↑(1 : ℝ≥0) : ℝ)^2))
      (Eventually.of_forall fun x => Real.le_sqrt_of_sq_le (jacobian_le hg x))
  refine (mean_min hD b).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => ‖D x - b‖ ^ 2) (Eventually.of_forall fun _ => sq_nonneg _)
    (((jacobian_meas g).sub (measurable_const (a := b))).norm.pow_const 2).aestronglyMeasurable]
  refine (ENNReal.toReal_mono (by finiteness) he).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hk,ENNReal.toReal_ofReal hs.le]

end Slope

/-- Composition with the two quantitative tilt estimates and the full graph theorem. -/
theorem Slope.of_tilt_estimates (decay : LeastTiltSpec.leastTiltDecay)
    (control : PlaneControlSpec.minimizingPlaneControl)
    (disk : SupportGraphDiskSpec.supportGraphDisk) :
    SlopeOscillationSpec.slopeOscillation := by
  intro N m hm hn
  obtain ⟨d,η,α,C,hd,_,_,ha,ha',_,hC,hdecay⟩ := decay hm hn
  obtain ⟨d',L,hd',hL,hcontrol⟩ := control hm hn
  obtain ⟨l,hl,hl',hg⟩ := disk hm hn
  obtain ⟨e,he,hgraph⟩ := hg l hl le_rfl
  have hm' : 0 < m := hm
  refine ⟨min (min d d') (min e ((1/4/L)^2)),α,m * 16 * C,by positivity,
    ha,ha',by positivity,?_⟩
  intro ε hε P V F hu
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (and_congr le_min_iff le_min_iff).mp (le_min_iff.mp hε)
  obtain ⟨hμ,hθ,f,hf,h0,hsup,hfull⟩ := hgraph ε h₃ P V F hu
  have hf' : LipschitzWith 1 f := hf.weaken (by
    exact_mod_cast (show (↑l.toNNReal : ℝ) ≤ (↑(1 : ℝ≥0) : ℝ) by
      rw [Real.coe_toNNReal _ hl.le,NNReal.coe_one]; exact hl'.le))
  refine ⟨hμ,hθ,f,hf',h0,hsup,hfull,?_⟩
  intro I J D z hz s hs hs'
  let p := graph (planeSubspace P) f ∘ I
  have full (y : E m) (hy : dist y 0 < (1/128)/8) :
      p y ∈ V.relativeSupport ∩ ball 0 (1/128) := by
    apply hfull
    refine ⟨I y,?_,rfl⟩
    simpa [planeDisk,mem_ball] using hy
  have hz' := mem_ball.mp hz
  have hx : p z ∈ V.relativeSupport ∩ ball 0 (1/4) := by
    have t := full z (by linarith)
    exact ⟨t.1,ball_subset_ball (by norm_num : (1:ℝ)/128 ≤ 1/4) t.2⟩
  have hsub : p '' ball z (s/2) ⊆ V.relativeSupport ∩ ball 0 (1/128) := by
    rintro _ ⟨y,hy,rfl⟩
    exact full y (by linarith [dist_triangle y z 0,mem_ball.mp hy])
  have hhalf : s ≤ 1/2 := by linarith
  obtain ⟨⟨Q,hQ⟩,_,ht⟩ := hdecay ε h₁ P V F hu _ hx s hs hhalf
  have hc := (hcontrol ε h₂ P V F hu _ hx s hs hhalf).1 Q hQ
  have heps : 0 ≤ ε := hu.2.2.1
  have hsmall : Real.sqrt (projectionGapSq Q P) ≤ 1/4 := by
    apply hc.trans
    rw [mul_comm,← le_div_iff₀ hL]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,h₄⟩
  have bound := Slope.ball_estimate P Q V hm hn hu.2.2.2.1 hμ f hf' I J z s hs hsub
    hsmall (C * ε * s ^ (2 * α)) (by positivity) (hQ.le.trans ht)
  refine bound.trans_eq ?_
  rw [Real.rpow_add hs, Real.rpow_natCast]
  ring

theorem slopeOscillation : SlopeOscillationSpec.slopeOscillation :=
  Slope.of_tilt_estimates leastTiltDecay minimizingPlaneControl supportGraphDisk

end A056.Varifold
