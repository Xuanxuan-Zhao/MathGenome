import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ProjectedDerivative
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PolynomialGalerkin
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ReactionBasis
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GradientNorm

noncomputable section
namespace FourVolumes.EQ01.ProjectedDerivative
open Spec P201 PolynomialGalerkin.Spec ReactionBasis.Spec MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
variable {n m p : ℕ} {Ω : Domain n} (e : ℕ → Test ℝ Ω) (r : ℝ≥0∞) [Fact (1 ≤ r)]

lemma size_nn (j : ℕ) : 0 ≤ size e r j := add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma squares (v : D) : HasSum (fun j => |v j|^2) (‖v‖^2) := by
  simpa [Real.norm_eq_abs] using lp.hasSum_norm (p := 2) (by norm_num) v

lemma weighted (v : D) :
    HasSum (fun j => (2:ℝ)^(j+1) * (1 + size e r j)^2 * |coeff e r v j|^2) (‖v‖^2) := by
  refine (squares v).congr_fun fun j => ?_
  have hn := size_nn e r j
  have h : 0 < 1 + size e r j := by positivity
  rw [sq_abs, sq_abs, coeff, div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow]
  field_simp

lemma absolute (v : D) :
    Summable (fun j => |coeff e r v j| * size e r j) ∧
    ∑' j, |coeff e r v j| * size e r j ≤ ‖v‖ := by
  have hg : HasSum (fun j : ℕ => Real.sqrt ((1/2:ℝ)^(j+1)) ^ (2:ℝ)) ((1:ℝ)^(2:ℝ)) := by
    simp_rw [Real.rpow_two, show ∀ j : ℕ, Real.sqrt ((1/2:ℝ)^(j+1)) ^ 2 = (1/2:ℝ)^(j+1) from fun _ => Real.sq_sqrt (by positivity)]
    norm_num [pow_succ] at *
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2) using 1
    norm_num
  obtain ⟨C,_,hC,hs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg
    Real.HolderConjugate.two_two (norm_nonneg v) zero_le_one (fun j => abs_nonneg (v j))
    (fun j => Real.sqrt_nonneg ((1/2:ℝ)^(j+1))) (by simpa [Real.rpow_two] using squares v) hg
  rw [mul_one] at hC
  have hl (j : ℕ) : |coeff e r v j| * size e r j ≤ |v j| * Real.sqrt ((1/2:ℝ)^(j+1)) := by
    have hn := size_nn e r j
    rw [coeff, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by positivity : 0 < 1 + size e r j), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (v j)) (Real.sqrt_nonneg ((1/2:ℝ)^(j+1)))]
  have ht := Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (size_nn e r j)) hl hs.summable
  exact ⟨ht,(hasSum_le hl ht.hasSum hs).trans hC⟩

lemma finiteBound (v : D) (m : ℕ) :
    ∑ j : Fin m, |coeff e r v j| * size e r j ≤ ‖v‖ := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |coeff e r v j| * size e r j)]
  exact ((absolute e r v).1.sum_le_tsum _ (fun j _ =>
    mul_nonneg (abs_nonneg _) (size_nn e r j))).trans (absolute e r v).2

def G (Ω : Domain n) :=
  (P102.U4.SlabPoincareProof.sobolevGradientCLM (𝕜 := ℝ) (Ω := Ω) (p := 2)).comp
    (hToW ℝ Ω 1).toContinuousLinearMap

lemma sum_eq (w : Pair Ω r) : sumNorm Ω r w = ‖G Ω w.1‖ + ‖w.2‖ := by
  unfold sumNorm
  rw [show G Ω w.1 = hGradient w.1 from
    P102.U4.SlabPoincareProof.sobolevGradientCLM_apply (hToW ℝ Ω 1 w.1)]

lemma projection (v : D) (m : ℕ) :
    sumNorm Ω r (∑ j : Fin m, coeff e r v j • testPair Ω r (e j)) ≤ ‖v‖ := by
  refine le_trans ?_ (finiteBound e r v m)
  simp only [size, sum_eq, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    map_sum, map_smul, mul_add, Finset.sum_add_distrib]
  exact add_le_add (by simpa [norm_smul] using norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => coeff e r v j • G Ω (testPair Ω r (e j)).1))
    (by simpa [norm_smul] using norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => coeff e r v j • (testPair Ω r (e j)).2))

lemma series (hn : 1 ≤ n) (hb : Bornology.IsBounded (Ω : Set (Space n))) :
    ∃ i : D →L[ℝ] Pair Ω r, ∀ v, HasSum (fun j => coeff e r v j • testPair Ω r (e j)) (i v) := by
  obtain ⟨C,hC,h⟩ := GradientNorm.poincare hn ℝ Ω hb
  have hm (j : ℕ) : ‖testPair Ω r (e j)‖ ≤ (C+1) * size e r j := by
    have hz := ReactionBasis.span_inZ Ω r e (Submodule.subset_span
      (mem_range_self (f := testPair Ω r ∘ e) j))
    let w := testPair Ω r (e j)
    have he : ‖w.1‖ ≤ C * ‖hGradient w.1‖ := (h ⟨w.1,hz.1⟩).2
    change ‖w‖ ≤ (C+1) * (‖hGradient w.1‖ + ‖w.2‖)
    rw [Prod.norm_def]
    apply max_le <;> nlinarith [norm_nonneg (hGradient w.1), norm_nonneg w.2]
  let f := fun (v : D) (j : ℕ) => coeff e r v j • testPair Ω r (e j)
  have bound (v : D) (j : ℕ) : ‖f v j‖ ≤ (C+1) * (|coeff e r v j| * size e r j) := by
    unfold f
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm (C+1)]
    exact mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _)
  have hs (v : D) := Summable.of_norm_bounded ((absolute e r v).1.mul_left (C+1)) (bound v)
  let L : D →ₗ[ℝ] Pair Ω r := {
    toFun := fun v => ∑' j, f v j
    map_add' := by
      intro v w
      rw [← (hs v).tsum_add (hs w)]
      apply tsum_congr
      intro j
      simp [f,coeff,add_mul,add_div,add_smul]
    map_smul' := by
      intro c v
      simp only [RingHom.id_apply, ← (hs v).tsum_const_smul]
      apply tsum_congr
      intro j
      simp [f, coeff, mul_assoc, mul_div_assoc, smul_smul] }
  refine ⟨L.mkContinuous (C+1) ?_,fun v => (hs v).hasSum⟩
  intro v
  change ‖∑' j, f v j‖ ≤ _
  have ht := ((absolute e r v).1.mul_left (C+1))
  have hu := Summable.of_nonneg_of_le (fun j => norm_nonneg _) (bound v) ht
  refine (norm_tsum_le_tsum_norm hu).trans ((hu.tsum_le_tsum (bound v) ht).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (absolute e r v).2 (by positivity)

lemma limitZ (v : D) (w : Pair Ω r)
    (hs : HasSum (fun j => coeff e r v j • testPair Ω r (e j)) w) :
    InZ Ω r w ∧ sumNorm Ω r w ≤ ‖v‖ := by
  let u := fun m : ℕ => ∑ j ∈ Finset.range m, coeff e r v j • testPair Ω r (e j)
  have ht : Tendsto u atTop (𝓝 w) := hs.tendsto_sum_nat
  have hu (m : ℕ) : InZ Ω r (u m) := by
    apply ReactionBasis.span_inZ Ω r e
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self (f := testPair Ω r ∘ e) j))
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hc : IsClosed (P201Specs.hZeroSubmodule ℝ Ω : Set (H ℝ Ω 1)) := by
      rw [Truncation.hZero_eq_closure_test]
      exact isClosed_closure
    exact hc.mem_of_tendsto ((continuous_fst.tendsto w).comp ht) (Eventually.of_forall fun j => (hu j).1)
  · have h1 := tendstoInMeasure_of_tendsto_Lp
      (((hUnderlying (𝕜 := ℝ) Ω 1).continuous.tendsto w.1).comp ((continuous_fst.tendsto w).comp ht))
    exact tendstoInMeasure_ae_unique (h1.congr_left fun j => (hu j).2)
      (tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto w).comp ht))
  · rw [sum_eq]
    refine le_of_tendsto (((((G Ω).continuous.tendsto w.1).comp ((continuous_fst.tendsto w).comp ht)).norm).add ((continuous_snd.tendsto w).comp ht).norm)
      (Eventually.of_forall fun m => ?_)
    have h := projection e r v m
    rw [Fin.sum_univ_eq_sum_range (fun j => coeff e r v j • testPair Ω r (e j)), sum_eq] at h
    exact h

def P (Ω : Domain n) (r : ℝ≥0∞) [Fact (1 ≤ r)] : Pair Ω r →L[ℝ] P201.Lp ℝ Ω 2 :=
  (hUnderlying Ω 1).comp (ContinuousLinearMap.fst ℝ _ _)

lemma coordinates (he : Orthonormal ℝ (mode e)) (v : D) (w : Pair Ω r)
    (hs : HasSum (fun j => coeff e r v j • testPair Ω r (e j)) w) (j : ℕ) :
    ⟪pivot Ω r w, mode e j⟫ = coeff e r v j := by
  have ha := (hs.mapL (P Ω r)).mapL (innerSL ℝ (mode e j))
  rw [real_inner_comm]
  change ⟪mode e j, P Ω r w⟫ = _
  rw [← innerSL_apply_apply, ← ha.tsum_eq]
  simp only [map_smul, innerSL_apply_apply, show ∀ k, P Ω r (testPair Ω r (e k)) = mode e k
    from fun _ => rfl, orthonormal_iff_ite.mp he, smul_eq_mul]
  simp

lemma construct (hn : 1 ≤ n) (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (he : Orthonormal ℝ (mode e))
    (hd : Dense (Submodule.span ℝ (range (mode e)) : Set (P201.Lp ℝ Ω 2))) :
    ∃ (i : D →L[ℝ] Pair Ω r) (J : P201.Lp ℝ Ω 2 →L[ℝ] Dstar), Construction e r i J := by
  obtain ⟨i,hi⟩ := series e r hn hb
  let L := (P Ω r).comp i
  let J : P201.Lp ℝ Ω 2 →L[ℝ] Dstar := (L.precomp ℝ).comp (innerSL ℝ)
  have hc (v : D) := coordinates e r he v (i v) (hi v)
  refine ⟨i,J,?_,?_,fun _ _ => rfl, fun v =>
    ⟨(limitZ e r v _ (hi v)).1, hi v, (absolute e r v).1, (limitZ e r v _ (hi v)).2,
      hc v, weighted e r v, projection e r v⟩⟩
  · intro v w hv
    apply lp.ext
    funext j
    have h := (hc v j).symm.trans (by rw [hv,hc])
    have hn' := size_nn e r j
    exact mul_right_cancel₀ (by positivity : Real.sqrt ((1/2:ℝ)^(j+1)) ≠ 0)
      ((div_left_inj' (by positivity : 1 + size e r j ≠ 0)).mp h)
  · intro x y hxy
    have eq : innerSL ℝ x = innerSL ℝ y := by
      apply ContinuousLinearMap.ext_on hd
      rintro _ ⟨j,rfl⟩
      let v : D := lp.single 2 j (1 : ℝ)
      have hv : coeff e r v j ≠ 0 := by
        have hn' := size_nn e r j
        unfold coeff v
        rw [lp.single_apply_self]
        positivity
      have heq : L v = coeff e r v j • mode e j := by
        change P Ω r (i v) = _
        rw [← ((hi v).mapL (P Ω r)).tsum_eq, tsum_eq_single j, map_smul]
        · rfl
        intro k hk
        simp [coeff, v, Pi.single_eq_of_ne hk]
      have ht : ⟪x,L v⟫ = ⟪y,L v⟫ := DFunLike.congr_fun hxy v
      rw [heq, real_inner_smul_right, real_inner_smul_right] at ht
      exact mul_left_cancel₀ hv ht
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sub_left, ← innerSL_apply_apply, eq, innerSL_apply_apply, sub_self]

lemma holder (hb : Bornology.IsBounded (Ω : Set (Space n))) (hp : 1 ≤ p) (hr : r = 2*p)
    (F : Polynomial ℝ) (a : Fin m → ℝ) (j : ℕ) :
    |∫ x, F.eval (field e a x) * e j x ∂domainMeasure Ω| ≤
      reactionNorm e p F a * ‖(testPair Ω r (e j)).2‖ := by
  let μ := domainMeasure Ω
  let f := fun x => F.eval (field e a x)
  have hf : Continuous f := F.continuous.comp (PolynomialGalerkin.field_cont e a)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hm : MemLp f (ENNReal.ofReal (dual p)) μ := by
    obtain ⟨M,hM⟩ := (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      hb.closure).exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with x hx
    exact hM x (subset_closure hx)
  have hr' : r.toReal = 2*(p:ℝ) := by simp [hr]
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hx : 1 < r.toReal := by rw [hr']; linarith
  have hq : (dual p).HolderConjugate r.toReal := by
    apply Real.HolderConjugate.symm
    rw [Real.holderConjugate_iff_eq_conjExponent hx, hr']
    rfl
  have ht : r ≠ ⊤ := by intro h; norm_num [h] at hx
  have hz : r ≠ 0 := by intro h; norm_num [h] at hx
  have hg : MemLp (⇑(e j)) r μ := (e j).continuous.memLp_of_hasCompactSupport (e j).hasCompactSupport
  have hg' : MemLp (⇑(e j)) (ENNReal.ofReal r.toReal) μ := by
    rw [ENNReal.ofReal_toReal ht]; exact hg
  have he : ‖(testPair Ω r (e j)).2‖ = (∫ x, ‖e j x‖ ^ r.toReal ∂μ) ^ r.toReal⁻¹ := by
    change ‖hg.toLp _‖ = _
    rw [Lp.norm_toLp, hg.eLpNorm_eq_integral_rpow_norm hz ht, ENNReal.toReal_ofReal]
    positivity
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  simpa only [one_div, Real.norm_eq_abs, reactionNorm, f, μ] using integral_mul_norm_le_Lp_mul_Lq hq hm hg'

variable {i : D →L[ℝ] Pair Ω r} {J : P201.Lp ℝ Ω 2 →L[ℝ] Dstar}

lemma pointwise (hb : Bornology.IsBounded (Ω : Set (Space n))) (hp : 1 ≤ p) (hr : r = 2*p)
    (hc : Construction e r i J) (F : Polynomial ℝ) (a : Fin m → ℝ) :
    ‖J (synth e (rhs e F a))‖ ≤ ‖grad e a‖ + reactionNorm e p F a := by
  have hn : 0 ≤ reactionNorm e p F a := by unfold reactionNorm; positivity
  let A := ‖grad e a‖ + reactionNorm e p F a
  have hA : 0 ≤ A := add_nonneg (norm_nonneg _) hn
  have hj (j : Fin m) : |rhs e F a j| ≤ A * size e r j := by
    unfold rhs
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add (abs_real_inner_le_norm _ _) (holder e r hb hp hr F a j)).trans ?_
    change ‖grad e a‖ * ‖gradMode e j‖ + reactionNorm e p F a * ‖(testPair Ω r (e j)).2‖ ≤
      A * (‖gradMode e j‖ + ‖(testPair Ω r (e j)).2‖)
    unfold A
    nlinarith [mul_nonneg hn (norm_nonneg (gradMode e j)),
      mul_nonneg (norm_nonneg (grad e a)) (norm_nonneg (testPair Ω r (e j)).2)]
  apply ContinuousLinearMap.opNorm_le_bound _ hA
  intro v
  rw [hc.2.2.1, real_inner_comm, synth, inner_sum, Real.norm_eq_abs]
  simp_rw [real_inner_smul_right, (hc.2.2.2 v).2.2.2.2.1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (finiteBound e r v m) hA))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, mul_left_comm A, mul_comm |rhs e F a j|]
  exact mul_le_mul_of_nonneg_left (hj j) (abs_nonneg _)

lemma power_bound {x y z q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ y + z) (hq : 0 < q) (hq2 : q ≤ 2) :
    x ^ q ≤ 2 ^ q * (1 + y^2 + z ^ q) := by
  have hu : y ^ q ≤ 1 + y^2 := by
    rcases le_total y 1 with h1|h1
    · have ht := Real.rpow_le_rpow hy h1 hq.le
      rw [Real.one_rpow] at ht
      nlinarith
    · have ht := Real.rpow_le_rpow_of_exponent_le h1 hq2
      rw [Real.rpow_two] at ht
      linarith
  have hm : x ≤ 2 * max y z := by linarith [le_max_left y z, le_max_right y z]
  refine (Real.rpow_le_rpow hx hm hq.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total y z with h1|h1
  · rw [max_eq_right h1]; nlinarith
  · rw [max_eq_left h1]; linarith [Real.rpow_nonneg hz q]

lemma uniform (hb : Bornology.IsBounded (Ω : Set (Space n))) (hp : 1 ≤ p) (hr : r = 2*p)
    (hc : Construction e r i J) : Bounds e p J := by
  intro F g T c C B _hT
  let ν := volume.restrict (Icc 0 T)
  let μ := domainMeasure Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hq := PolynomialGalerkin.dual_pos hp
  have hq2 : dual p ≤ 2 := by
    have h : (1:ℝ) ≤ p := by exact_mod_cast hp
    unfold dual
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨2 ^ dual p * (ν.real univ + B + B), ?_⟩
  intro m a ha
  let d := fun t => J (synth e (rhs e F (a t)))
  have hpt (t : ℝ) : ‖d t‖ ≤ ‖grad e (a t)‖ + reactionNorm e p F (a t) :=
    pointwise e r hb hp hr hc F _
  obtain ⟨_,hder,_,_,hg,_,hf⟩ := ha
  constructor
  · intro t ht
    refine ⟨?_,hpt t⟩
    have hs : HasDerivWithinAt (fun s => synth e (a s)) (synth e (rhs e F (a t))) (Icc 0 T) t :=
      HasDerivWithinAt.fun_sum (A := fun j s => a s j • mode e j)
        fun j _ => ((hasDerivWithinAt_pi.mp (hder t ht)) j).smul_const _
    exact J.hasFDerivAt.comp_hasDerivWithinAt t hs
  have ha' : ContinuousOn a (Icc 0 T) := fun t ht => (hder t ht).continuousWithinAt
  have hs : Continuous (synth (m := m) e) := by unfold synth; fun_prop
  have hd : ContinuousOn d (Icc 0 T) :=
    (J.continuous.comp (hs.comp (PolynomialGalerkin.smooth_rhs hb e F).continuous)).comp_continuousOn ha'
  have hi : Integrable (fun t => ‖d t‖ ^ dual p) ν :=
    ((Real.continuous_rpow_const hq.le).comp_continuousOn hd.norm).integrableOn_compact isCompact_Icc
  refine ⟨hi,?_⟩
  let R := fun t => ∫ x, |F.eval (field e (a t) x)| ^ dual p ∂μ
  have hR : Integrable R ν := hf.1.integral_prod_left
  have hRB : (∫ t, R t ∂ν) ≤ B := by
    have h := hf.2
    rw [integral_prod _ hf.1] at h
    exact h
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) ν := integrable_const _
  have h2 := h1.add hg.1
  refine (integral_mono hi ((h2.add hR).const_mul ((2:ℝ)^dual p)) ?_).trans ?_
  · intro t
    have ht : 0 ≤ R t := by unfold R; positivity
    have hn : 0 ≤ reactionNorm e p F (a t) := Real.rpow_nonneg ht _
    have h := power_bound (norm_nonneg _) (norm_nonneg _) hn (hpt t) hq hq2
    rw [show reactionNorm e p F (a t) = R t ^ (dual p)⁻¹ from rfl,
      Real.rpow_inv_rpow ht hq.ne'] at h
    exact h
  · rw [integral_const_mul,integral_add' h2 hR,integral_add' h1 hg.1,integral_const,smul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hg.2) hRB) (by positivity)

theorem projected : Projected := by
  intro n hn Ω hb p hp r inst hr e he hd
  obtain ⟨i,J,hc⟩ := construct e r hn hb he hd
  exact ⟨i,J,hc,uniform e r hb hp hr hc⟩

end FourVolumes.EQ01.ProjectedDerivative
