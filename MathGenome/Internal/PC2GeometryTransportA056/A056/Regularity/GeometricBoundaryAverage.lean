import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GeometricBoundaryAverage
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatPushEvaluation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridExpectations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridSweep
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CURRENTS
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
open MeasureTheory Filter Topology Set UniformSpace
open scoped NNReal ENNReal ContDiff
namespace A056.Flat
open GridExpectations TangentialPush
namespace BoundaryAverage
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {N k : ℕ} {m : ℤ} {δ η : ℝ}

lemma stable {μ : Measure (E N)} {T : Chain N m →+ AmbientCurrent N m}
    (hc : ∀ α : AmbientTest N m, Continuous (fun A => T A α))
    {F : ℝ → E N → Chain N m} {G : E N → Chain N m}
    (ht : TendstoInMeasure μ F (𝓝[>] (0 : ℝ)) G) {c : ℝ≥0∞}
    (hb : ∀ η, gridWidthOK η →
      Measurable (fun v => currentMass (currentBoundary (T (F η v)))) ∧
      (∫⁻ v, currentMass (currentBoundary (T (F η v))) ∂μ) ≤ c) :
    (∫⁻ v, currentMass (currentBoundary (T (G v))) ∂μ) ≤ c := by
  obtain ⟨u,hu,ha⟩ := ht.exists_seq_tendsto_ae'
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hu.eventually
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, gridWidthOK t from
      Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num)))))
  let f := fun (j : ℕ) (v : E N) => currentMass (currentBoundary (T (F (u (j+n)) v)))
  have h (j : ℕ) := hb (u (j+n)) (hn _ (Nat.le_add_left n j))
  refine le_trans ?_ ((lintegral_liminf_le (μ := μ) (u := atTop) (f := f)
    (fun j => (h j).1)).trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j => (h j).2))))
  apply lintegral_mono_ae
  filter_upwards [ha] with v hv
  apply Currents.lowerSemicontinuity (S := fun j => currentBoundary (T (F (u (j+n)) v))) _ ⊤
  intro α
  exact ((hc (boundaryD ⊤ m α)).tendsto _).comp (hv.comp (tendsto_add_atTop_nat n))

lemma meas {T : Chain N m →+ AmbientCurrent N m}
    (hc : ∀ α : AmbientTest N m, Continuous (fun A => T A α))
    {G : E N → Chain N m} (hg : @Measurable _ _ _ (borel (Chain N m)) G) :
    Measurable (fun v => currentMass (currentBoundary (T (G v)))) := by
  let := borel (Chain N m)
  let : BorelSpace (Chain N m) := ⟨rfl⟩
  suffices LowerSemicontinuous (fun B => currentMass (currentBoundary (T B))) from
    this.measurable.comp hg
  exact lowerSemicontinuous_iSup fun α => lowerSemicontinuous_iSup fun _ =>
    lowerSemicontinuous_iSup fun _ =>
      (ENNReal.continuous_ofReal.comp (hc (boundaryD ⊤ m α))).lowerSemicontinuous

lemma realize {T : Chain N m →+ AmbientCurrent N m}
    (he : ∀ D : PolyhedralChain N m, T (embed D) = D.val)
    (hc : ∀ α : AmbientTest N m, Continuous (fun A => T A α))
    {K : Set (E N)} (hk : IsChainBox K) {A : Chain N m} (ha : A ∈ inSet K m)
    (ht : CompactNormal (T A)) {f : E N → E N} {L J : ℝ≥0} {P F}
    (hl : LipschitzWith L f) (hw : PolyhedralPush.PiecewiseAffine f)
    (hp : ExtendsPush f J P F) :
    IsPushLimit (currentBoundary (T A)) f (currentBoundary (T (F m A))) := by
  obtain ⟨_,_,h⟩ := pushforward
  obtain ⟨Q,U,hu⟩ := h hl hw
  have e : F m A = U m A := by
    refine Completion.induction_on A (isClosed_eq (hp m).1.continuous (hu m).1.continuous) ?_
    intro D
    change F m (embed D) = U m (embed D)
    rw [((hp m).2.1 D).2, ((hu m).2.1 D).2]
    exact congrArg embed (Subtype.ext (NormalPush.unique ((hp m).2.1 D).1 ((hu m).2.1 D).1))
  obtain ⟨_,_,ev⟩ := pushEvaluation
  obtain ⟨S,hs,_⟩ := NormalPush.push ht hl
  rw [e, NormalPush.unique ((ev hk hl hw hu T he hc A ha).2.1 ht.2) hs.1]
  exact hs.2.2.2

open exteriorPower in
lemma frameExpansion (a : Covector N k) (w : Fin k → E N) :
    a w = ∑ s : Rows N k, a (EuclideanSpace.basisFun (Fin N) ℝ ∘ rows s) *
      (Matrix.of fun i j : Fin k => w j (rows s i)).det := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let l := alternatingMapLinearEquiv a.toAlternatingMap
  have eq : l (ιMulti ℝ k w) = a w := alternatingMapLinearEquiv_apply_ιMulti _ _
  rw [← eq, ← (b.exteriorPower k).sum_repr (ιMulti ℝ k w), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, basis_apply, basis_repr_apply,
    ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  exact alternatingMapLinearEquiv_apply_ιMulti _ _

lemma frameEstimate (a : Covector N k) (ha : ‖a‖ ≤ 1) (w : Fin k → E N)
    (hw : Orthonormal ℝ w) (D : E N →L[ℝ] E N) {v x : E N}
    (he : gridWidthOK η)
    (hd : ∀ y i, D y i = diag δ η v x N i * y i) :
    ‖a (D ∘ w)‖ₑ ≤ minorConstant N * weight δ η v x := by
  rw [frameExpansion]
  refine (enorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Rows N k, weight δ η v x * (N.factorial : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun s _ => ?_
      let M := Matrix.of fun i j : Fin k => w j (rows s i)
      have e : (Matrix.of fun i j : Fin k => (D ∘ w) j (rows s i)) =
          Matrix.of fun i j => diag δ η v x N (rows s i) * M i j := by
        ext i j
        exact hd _ _
      have h : ‖a (EuclideanSpace.basisFun (Fin N) ℝ ∘ rows s)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        refine (a.le_opNorm _).trans ?_
        simpa only [Function.comp_apply,(EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.1,
          Finset.prod_const_one,mul_one] using (show ‖a‖ *
            ∏ j, ‖EuclideanSpace.basisFun (Fin N) ℝ (rows s j)‖ ≤ 1 by
            simpa only [(EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.1,
              Finset.prod_const_one,mul_one] using ha)
      rw [e, Matrix.det_mul_column (fun i => diag δ η v x N (rows s i)) M,
        enorm_mul,enorm_mul]
      refine (mul_le_mul' h (mul_le_mul' (diag_prod _ _ _ _ he) ?_)).trans_eq (one_mul _)
      have hk : k ≤ N := by simpa using Fintype.card_le_of_injective _ (rows s).injective
      rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ((det_bound M ?_).trans (by exact_mod_cast Nat.factorial_le hk))
      intro i j
      exact (PiLp.norm_apply_le (w j) (rows s i)).trans_eq (hw.1 j)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : Fintype.card (Rows N k) ≤ 2^N := by
        simpa [Fintype.card_finset] using Fintype.card_le_of_injective
          (fun s : Rows N k => (s.val : Finset (Fin N))) Subtype.val_injective
      refine (mul_le_mul_left (show (Fintype.card (Rows N k) : ℝ≥0∞) ≤ 2^N by
        exact_mod_cast hc) _).trans_eq ?_
      unfold minorConstant
      ac_rfl

lemma diagonal (a : Covector N m) (ha : comass a ≤ 1)
    (D : E N →L[ℝ] E N) {v x : E N} (he : gridWidthOK η)
    (hd : ∀ y i, D y i = diag δ η v x N i * y i) :
    ENNReal.ofReal ‖exteriorPullback D m a‖ ≤ minorConstant N * weight δ η v x := by
  rw [comass_eq_norm] at ha
  let C := minorConstant N * weight δ η v x
  by_cases h : C = ⊤
  · exact le_top.trans_eq h.symm
  apply (ENNReal.ofReal_le_iff_le_toReal h).mpr
  cases m with
  | negSucc n => simp [exteriorPullback]
  | ofNat k =>
    let b : E N [⋀^Fin k]→L[ℝ] ℝ := exteriorPullback D k a
    change ‖b‖ ≤ C.toReal
    apply b.opNorm_le_bound ENNReal.toReal_nonneg
    intro u
    change Fin k → E N at u
    by_cases hi : LinearIndependent ℝ u
    · obtain ⟨w,s,hw,e,hs⟩ := frame_decomp u hi
      have hw' : |frameVector w b| ≤ C.toReal := by
        apply (ENNReal.ofReal_le_iff_le_toReal h).mp
        rw [← Real.norm_eq_abs, ofReal_norm]
        exact frameEstimate a ha w hw D he hd
      change ‖frameVector u b‖ ≤ _
      rw [Real.norm_eq_abs,e]
      change |s * frameVector w b| ≤ _
      rw [abs_mul,mul_comm]
      exact mul_le_mul hw' hs (abs_nonneg _) ENNReal.toReal_nonneg
    change ‖b.toAlternatingMap u‖ ≤ _
    rw [AlternatingMap.map_linearDependent _ _ hi,norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)

lemma affineCoordinate (hd : 0 < δ) (he : gridWidthOK η) {t v : ℝ}
    (hr : regular δ η t v) :
    ∀ᶠ y in 𝓝 t, gridCoordinate δ η v y - gridCoordinate δ η v t =
      (ramp δ η t).indicator (fun _ => (2*η)⁻¹) v * (y-t) := by
  by_cases h : v ∈ ramp δ η t
  · rw [indicator_of_mem h]
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨l,u⟩ := mem_Ioo.mp hj
    have ht : t ∈ Ioo (v+j*δ-η*δ) (v+j*δ+η*δ) := ⟨by linarith,by linarith⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [gridCoordinate_ramp hd he v y j (Ioo_subset_Icc_self hy),
      gridCoordinate_ramp hd he v t j (Ioo_subset_Icc_self ht)]
    ring
  rw [indicator_of_notMem h]
  let j := ⌊(t-v+η*δ)/δ⌋
  have hl := (le_div_iff₀ hd).mp (Int.floor_le ((t-v+η*δ)/δ))
  have hu := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((t-v+η*δ)/δ))
  have lo : v+j*δ-η*δ < t := lt_of_le_of_ne (by unfold j; linarith) (hr j).1.symm
  have hi : t < v+(j+1:ℝ)*δ-η*δ := by unfold j; linarith
  have gl : v+j*δ+η*δ < t := by
    apply lt_of_le_of_ne _ (hr j).2.symm
    by_contra! hh
    exact h (mem_iUnion.mpr ⟨j,mem_Ioo.mpr ⟨by linarith,by linarith⟩⟩)
  filter_upwards [Ioo_mem_nhds gl hi] with y hy
  rw [gridCoordinate_gap hd he v y j (Ioo_subset_Icc_self hy),
    gridCoordinate_gap hd he v t j ⟨gl.le,hi.le⟩,sub_self,zero_mul]

lemma affineGrid (hd : 0 < δ) (he : gridWidthOK η) {x v : E N}
    (hr : ∀ i, regular δ η (x i) (v i)) :
    ∃ D : E N →L[ℝ] E N, (∀ y i, D y i = diag δ η v x N i * y i) ∧
      ∀ᶠ y in 𝓝 x, gridCompression δ η v y - gridCompression δ η v x = D (y-x) := by
  let D : E N →ₗ[ℝ] E N :=
    { toFun := fun y => WithLp.toLp 2 fun i => diag δ η v x N i * y i
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  refine ⟨D.toContinuousLinearMap,fun _ _ => rfl,?_⟩
  have h (i : Fin N) := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto x).eventually
    (affineCoordinate hd he (hr i))
  filter_upwards [eventually_all.mpr h] with y hy
  ext i
  change (gridCompression δ η v y i - gridCompression δ η v x i) =
    diag δ η v x N i * (y i - x i)
  simp only [gridCompression, partialCompression, WithLp.ofLp_toLp, diag, ite_eq_left i.isLt]
  exact hy i

open Smoothing ContinuousLinearMap Metric in
lemma localDerivative {f : E N → E N} (hf : Continuous f) {D : E N →L[ℝ] E N}
    {x : E N} (h : ∀ᶠ y in 𝓝 x, f y - f x = D (y-x))
    {t : ℕ → ℝ} (hp : ∀ j, 0 < t j) (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ j in atTop, fderiv ℝ (smooth (byFunction univ f) (t j)) x = D := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hr))] with j hj
  let g := smooth (byFunction univ f) (t j)
  suffices HasFDerivAt g D x from this.fderiv
  apply ((D.hasFDerivAt.sub_const (D x)).add_const (g x)).congr_of_eventuallyEq
  obtain ⟨hs,_,_,_,hb,hc,_,hi⟩ := scaledMollifier_properties N (t j) (hp j)
  have hex := hc.convolutionExists_left (lsmul ℝ ℝ) hs.continuous
    (hf.locallyIntegrable (μ := (volume : Measure (E N))))
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  change g y = D y - D x + g x
  rw [← sub_eq_iff_eq_add]
  simp only [g,smooth,byFunction,Measure.restrict_univ,← convolution_lsmul_swap,convolution_def]
  rw [← integral_sub (hex y) (hex x)]
  calc
    _ = ∫ z, scaledMollifier N (t j) z • (D y - D x) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [lsmul_apply,← smul_sub]
      by_cases hz : scaledMollifier N (t j) z = 0
      · simp [hz]
      have hz' : z ∈ tsupport (scaledMollifier N (t j)) := subset_tsupport _ hz
      rw [hb,mem_closedBall,dist_zero_right] at hz'
      have aux (w : E N) (hw : dist w x < r/2) : dist (w-z) x < r := by
        have e : dist (w-z) w = ‖z‖ := by rw [dist_eq_norm]; simp
        linarith [dist_triangle (w-z) w x]
      have a := ha (aux y (mem_ball.mp hy))
      have b := ha (aux x (by simpa using half_pos hr))
      congr 1
      rw [← sub_sub_sub_cancel_right (f (y-z)) (f (x-z)) (f x), a,b,← map_sub,← map_sub]
      congr 1
      abel
    _ = _ := by rw [integral_smul_const,hi,one_smul]

abbrev X (N : ℕ) := ↥(⊤ : TopologicalSpace.Opens (E N))

/-- Polar representation gives a single controlling measure for every test. -/
lemma control {T : AmbientCurrent N m} (ht : currentMass T < ⊤) :
    ∃ μ : Measure (X N), IsFiniteMeasure μ ∧ μ univ = currentMass T ∧
      (∀ᵐ x ∂μ, x.val ∈ currentSupport T) ∧
      ∀ α : AmbientTest N m, ENNReal.ofReal (T α) ≤
        ∫⁻ x : X N, ENNReal.ofReal ‖α x‖ ∂μ := by
  have hl : HasLocallyFiniteMass T := by
    intro V _ _
    refine lt_of_le_of_lt ?_ ht
    exact iSup_le fun β => iSup_le fun _ => iSup_le fun hb =>
      le_iSup_of_le β (le_iSup_of_le (Set.subset_univ _) (le_iSup_of_le hb le_rfl))
  obtain ⟨⟨ν,hν,_⟩,he,hm⟩ := CurrentMeasure.representation T hl
  have hs := CurrentMeasure.support T hl
  have hu : currentMass T = ν.variation univ := by
    rw [currentMass,hm,he ν hν]
    rfl
  rw [he ν hν] at hs
  let : IsFiniteMeasure ν.variation := ⟨hu ▸ ht⟩
  refine ⟨ν.variation,inferInstance,hu.symm,?_,?_⟩
  · filter_upwards [ν.variation.support_mem_ae] with x hx
    exact hs.symm ▸ mem_image_of_mem _ hx
  obtain ⟨_,τ,_,hτ,_,ha⟩ := hν
  intro α
  rw [ha]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.norm_eq_abs,ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hτ] with x hx
  rw [← ofReal_norm]
  rw [massNorm_eq_norm] at hx
  exact ENNReal.ofReal_le_ofReal (((τ x).le_opNorm _).trans_eq (by rw [hx,one_mul]))

lemma pushEstimate {T S : AmbientCurrent N m} (ht : CompactNormal T)
    {μ : Measure (X N)} [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, x.val ∈ currentSupport T)
    (hb : ∀ α : AmbientTest N m, ENNReal.ofReal (T α) ≤
        ∫⁻ x : X N, ENNReal.ofReal ‖α x‖ ∂μ)
    (hd : 0 < δ) (he : gridWidthOK η) {v : E N}
    (hr : ∀ᵐ x ∂μ, ∀ i, regular δ η (x.val i) (v i))
    (hp : IsPushLimit T (gridCompression δ η v) S) :
    currentMass S ≤ ∫⁻ x : X N, minorConstant N * weight δ η v x.val ∂μ := by
  let f := gridCompression δ η v
  obtain ⟨L,hl⟩ := partial_lip hd he v N
  obtain ⟨t,hpos,htend,hsmooth,huniform⟩ := NormalPush.mollify hl
  let F := fun j => Smoothing.smooth (Smoothing.byFunction univ f) (t j)
  obtain ⟨χ,hχ,hc,h1⟩ := PolyhedralPush.bump ht.1
  obtain ⟨D,hD,hi,_⟩ := exists_compact_between ht.1 isOpen_univ (subset_univ _)
  have ap : IsPushApproximation T f F (fun _ => χ) :=
    ⟨⟨D,⟨hD,hi⟩,huniform D hD,L,L.coe_nonneg,fun j _ _ =>
      ⟨(hsmooth j).1.contDiffAt,norm_fderiv_le_of_lipschitz ℝ (hsmooth j).2⟩⟩,fun j =>
      ⟨hχ,hc,h1,fun _ _ => (hsmooth j).1.contDiffAt⟩⟩
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ?_
  let β := fun j => cutoffPullback (F j) χ α
  let b := fun (j : ℕ) (x : X N) => ENNReal.ofReal ‖β j x‖
  have conv : Tendsto (fun j => ENNReal.ofReal (T (β j))) atTop (𝓝 (ENNReal.ofReal (S α))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hp α).2 _ _ ap)
  have hm (j) : Measurable (b j) :=
    ((β j).continuous.comp continuous_subtype_val).norm.measurable.ennreal_ofReal
  have bd (j) : b j ≤ᵐ[μ] fun _ => ENNReal.ofReal ((L : ℝ)^m.toNat) := by
    filter_upwards [hs] with x hx
    apply ENNReal.ofReal_le_ofReal
    change ‖cutoffPullback (F j) χ α x‖ ≤ _
    rw [(SmoothPush.near (ap.2 j) α hx).eq_of_nhds,formPullback,← comass_eq_norm]
    refine (pullback_bound _ _).trans ?_
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_le_of_lipschitz ℝ (hsmooth j).2) _) (ha _)
      (by rw [comass_eq_norm]; exact norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have fin : (∫⁻ _ : X N, ENNReal.ofReal ((L : ℝ)^m.toNat) ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [← conv.limsup_eq]
  refine (limsup_le_limsup (Eventually.of_forall fun j => hb (β j))).trans
    ((limsup_lintegral_le _ hm bd fin).trans (lintegral_mono_ae ?_))
  filter_upwards [hs,hr] with x hx hreg
  obtain ⟨A,hA,haff⟩ := affineGrid hd he hreg
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [localDerivative hl.continuous haff hpos htend] with j hj
  change ENNReal.ofReal ‖cutoffPullback (F j) χ α x‖ ≤ _
  rw [(SmoothPush.near (ap.2 j) α hx).eq_of_nhds,formPullback]
  change fderiv ℝ (F j) x.val = A at hj
  rw [hj]
  exact diagonal _ (ha _) _ he hA

lemma meanWeight (hd : 0 < δ) (he : gridWidthOK η) (x : E N) :
    (∫⁻ v, weight δ η v x ∂gridLaw N δ) = 2^N := by
  rw [← shift_preserving.lintegral_comp_emb (MeasurableEmbedding.subtype_coe shift_meas)
    (fun v => weight δ η v x)]
  exact weight_mean hd he x

lemma average {T : AmbientCurrent N m} (ht : CompactNormal T)
    (hd : 0 < δ) (he : gridWidthOK η)
    {S : E N → AmbientCurrent N m}
    (hp : ∀ᵐ v ∂gridLaw N δ, IsPushLimit T (gridCompression δ η v) (S v)) :
    (∫⁻ v, currentMass (S v) ∂gridLaw N δ) ≤
      minorConstant N * 2^N * currentMass T := by
  have := gridLaw_probability N hd
  obtain ⟨μ,hμ,hm,hs,hb⟩ := control ht.2.1
  have hr : ∀ᵐ v ∂gridLaw N δ, ∀ᵐ x ∂μ, ∀ i, regular δ η (x.val i) (v i) := by
    apply (Measure.ae_ae_comm _).mpr
    · exact Eventually.of_forall fun x => grid_regular δ η x.val
    simp only [regular,ofPred_forall, ofPred_and, ne_eq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.compl.inter
      (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.compl
  have hw : Measurable (fun z : E N × X N => minorConstant N * weight δ η z.1 z.2.val) :=
    measurable_const.mul (weight_meas (measurable_subtype_coe.comp measurable_snd) measurable_fst)
  refine (lintegral_mono_ae (hr.and hp |>.mono fun v h =>
    pushEstimate ht hs hb hd he h.1 h.2)).trans ?_
  rw [lintegral_lintegral_swap hw.aemeasurable]
  have e (x : X N) : (∫⁻ v, minorConstant N * weight δ η v x.val ∂gridLaw N δ) =
      minorConstant N * 2^N := by
    rw [lintegral_const_mul _ (f := fun v => weight δ η v x.val) (weight_meas measurable_const measurable_id),meanWeight hd he]
  simp_rw [e]
  rw [lintegral_const,hm]

end BoundaryAverage

open BoundaryAverage in
theorem geometricBoundaryAverage_conditional : Spec.geometricBoundaryAverage := by
  refine ⟨metricLaws,boundaryClosed,fun N =>
    ⟨minorConstant N * 2^N,?_,?_,?_⟩⟩
  · unfold minorConstant
    have := Nat.factorial_pos N
    positivity
  · unfold minorConstant
    finiteness
  intro δ hd m K hk T he hc A ha ht F G μ b hF hG hlim
  have bounds (η : ℝ) (hw : gridWidthOK η) :
      Measurable (fun v => b (F η v)) ∧
      (∫⁻ v, b (F η v) ∂μ) ≤ minorConstant N * 2^N * b A := by
    refine ⟨meas hc (hF η hw).1,average (SmoothPush.bdNormal ht) hd hw
      (S := fun v => currentBoundary (T (F η v))) ?_⟩
    filter_upwards [(hF η hw).2] with v hv
    obtain ⟨J,P,U,hu,e⟩ := hv
    rw [e]
    obtain ⟨L,hl⟩ := partial_lip hd hw v N
    exact realize he hc hk ha ht hl
      (GridSweep.compress_piecewise hd hw v (fun i => i.val < N)) hu
  exact ⟨bounds,meas hc hG,stable hc hlim bounds⟩

end A056.Flat

theorem _root_.«A056».«Flat».«geometricBoundaryAverage» : _root_.«A056».«Flat».«Spec».«geometricBoundaryAverage» :=
  @_root_.«A056».«Flat».«geometricBoundaryAverage_conditional»
