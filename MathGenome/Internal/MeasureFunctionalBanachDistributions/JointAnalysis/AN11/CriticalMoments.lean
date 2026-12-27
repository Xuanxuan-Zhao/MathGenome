import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RieszControl
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CriticalMoments
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young

noncomputable section
open Set TopologicalSpace MeasureTheory Filter Metric P102.U4 P102.Sobolev.Extension
open scoped ENNReal NNReal Topology ContDiff
namespace JointAnalysis.AN11
namespace Moments
variable {d m : ℕ}

def kernel (d : ℕ) (a R : ℝ) : Space d → ℝ :=
  (ball 0 R).indicator (fun z => ‖z‖ ^ a)

lemma radial (hd : 0 < d) {a R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (ha : 0 < d + a*r) :
    MemLp (kernel d a R) (ENNReal.ofReal r) volume ∧
    eLpNorm (kernel d a R) (ENNReal.ofReal r) volume =
      ENNReal.ofReal (((d : ℝ) * volume.real (ball (0 : Space d) 1) *
        (R ^ ((d : ℝ) + a*r) / (d + a*r))) ^ r⁻¹) := by
  have : NeZero d := ⟨hd.ne'⟩
  have dim : Module.finrank ℝ (Space d) = d := by simp [Space]
  let b : ℝ := d + a*r - 1
  have hb : -1 < b := by unfold b; linarith
  have e (y : ℝ) (hy : 0 < y) : y ^ (d-1) • y ^ (a*r) = y ^ b := by
    rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy, Nat.cast_sub hd]
    congr 1
    unfold b
    push_cast
    ring
  have hi : IntegrableOn (fun z : Space d => ‖z‖ ^ (a*r)) (ball 0 R) volume := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun t => t ^ (a*r)), dim]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr hb).congr_fun
      (fun y hy => (e y hy.1).symm) measurableSet_Ioo
  have eq : (fun z : Space d => ‖‖z‖ ^ a‖ ^ (ENNReal.ofReal r).toReal) =
      fun z => ‖z‖ ^ (a*r) := by
    funext z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal hr.le, Real.rpow_mul (norm_nonneg _)]
  have nr := (ENNReal.ofReal_pos.mpr hr).ne'
  have hmem : MemLp (fun z : Space d => ‖z‖ ^ a) (ENNReal.ofReal r)
      (volume.restrict (ball 0 R)) := by
    apply (memLp_norm_rpow_iff (measurable_norm.pow_const a).aestronglyMeasurable nr
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.div_self nr ENNReal.ofReal_ne_top, memLp_one_iff_integrable, eq]
    exact hi
  refine ⟨(memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hmem, ?_⟩
  rw [kernel, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
    hmem.eLpNorm_eq_integral_rpow_norm nr ENNReal.ofReal_ne_top, eq, ENNReal.toReal_ofReal hr.le]
  let f := (Iio R).indicator (fun t : ℝ => t ^ (a*r))
  have hf : (ball (0 : Space d) R).indicator (fun z => ‖z‖ ^ (a*r)) =
      fun z => f ‖z‖ := by
    ext z
    simp [f, indicator]
  rw [← integral_indicator measurableSet_ball, hf, integral_fun_norm_addHaar volume f, dim,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  have h : ∫ y in Ioi (0 : ℝ), y ^ (d-1) • f y = R ^ ((d : ℝ)+a*r) / (d+a*r) := by
    have he : EqOn (fun y => y ^ (d-1) • f y)
        ((Iio R).indicator fun y => y ^ b) (Ioi 0) := by
      intro y hy
      by_cases h : y ∈ Iio R
      · simp only [f, indicator_of_mem h, e y hy]
      · simp [f, indicator_of_notMem h]
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (.inl hb), show b+1 = d+a*r by unfold b; ring,
      Real.zero_rpow ha.ne', sub_zero]
  rw [h]

/-- The radial denominator is dr/q. The extra factor q^(1/q) is bounded by exp 1. -/
lemma kernelBound (hm : 1 ≤ m) (hmd : m < d) {p R : ℝ}
    (hp : p = d / (m : ℝ)) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, p ≤ q →
    ∃ r : ℝ≥0∞, 1 ≤ r ∧ 1 + (ENNReal.ofReal q)⁻¹ = (ENNReal.ofReal p)⁻¹ + r⁻¹ ∧
      MemLp (kernel d (m-d : ℝ) R) r volume ∧
      eLpNorm (kernel d (m-d : ℝ) R) r volume ≤ ENNReal.ofReal (B * q ^ (1 - 1/p)) := by
  have hd : 0 < d := by omega
  have hm' : 0 < (m : ℝ) := by positivity
  have hd' : 0 < (d : ℝ) := by positivity
  have hmd' : (m : ℝ) < d := by exact_mod_cast hmd
  have hp1 : 1 < p := hp ▸ (one_lt_div hm').mpr hmd'
  have hp0 : 0 < p := by linarith
  let A := (d : ℝ) * volume.real (ball (0 : Space d) 1)
  have hA : 0 ≤ A := by unfold A; positivity
  let D := A * R ^ (d : ℝ) + 1
  have hR0 : 0 < R := by linarith
  have hD : 1 ≤ D := by unfold D; exact le_add_of_nonneg_left (by positivity)
  have hD0 : 0 < D := by linarith
  refine ⟨D * Real.exp 1, by positivity, fun q hq => ?_⟩
  have hq0 : 0 < q := hp0.trans_le hq
  let r := (1 - 1/p + 1/q)⁻¹
  have hi : 0 < 1 - 1/p + 1/q := add_pos (sub_pos.mpr
    ((div_lt_one hp0).mpr hp1)) (by positivity)
  have hr : 0 < r := inv_pos.mpr hi
  have hr1 : 1 ≤ r := (one_le_inv₀ hi).mpr (by linarith [one_div_le_one_div_of_le hp0 hq])
  have he : r⁻¹ = 1 - 1/p + 1/q := inv_inv _
  have hrel : 1 + (ENNReal.ofReal q)⁻¹ = (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal r)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), he]
    congr 1
    simp only [one_div]
    ring
  have id : (d : ℝ) + (m-d : ℝ)*r = d*r/q := by
    have h : 1/p = (m : ℝ)/d := by rw [hp]; field_simp
    rw [h] at he
    field_simp at he ⊢
    linarith
  have hs : 0 < (d : ℝ) + (m-d : ℝ)*r := by rw [id]; positivity
  obtain ⟨hmem, hnorm⟩ := radial hd hR0 hr hs
  refine ⟨_, ENNReal.one_le_ofReal.mpr hr1, hrel, hmem, ?_⟩
  rw [hnorm]
  apply ENNReal.ofReal_le_ofReal
  have hdiv : R ^ ((d : ℝ) + (m-d : ℝ)*r) / (d + (m-d : ℝ)*r) ≤ R ^ (d : ℝ) * q := by
    rw [div_le_iff₀ hs]
    apply (Real.rpow_le_rpow_of_exponent_le hR
      (show (d : ℝ) + (m-d : ℝ)*r ≤ d by nlinarith)).trans
    rw [id, mul_assoc, mul_div_cancel₀ _ hq0.ne']
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hd) hr1)
  have hqpow : q ^ (1/q) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hq0, Real.exp_le_exp, ← mul_div_assoc, mul_one]
    exact (div_le_one hq0).mpr (by linarith [Real.log_le_sub_one_of_pos hq0])
  calc
    _ ≤ (D*q) ^ r⁻¹ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      apply (mul_le_mul_of_nonneg_left hdiv hA).trans
      unfold D
      rw [← mul_assoc]
      gcongr
      linarith
    _ = D ^ r⁻¹ * (q ^ (1-1/p) * q ^ (1/q)) := by
      rw [Real.mul_rpow hD0.le hq0.le, ← Real.rpow_add hq0, he]
    _ ≤ D * (q ^ (1-1/p) * Real.exp 1) := by
      gcongr
      exact Real.rpow_le_self_of_one_le hD ((inv_le_one₀ hr).mpr hr1)
    _ = _ := by ring

variable {𝕜 : Type} [RCLike 𝕜]
local notation "W" => (⊤ : Opens (Space d))

lemma zeroRep {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : Space d → 𝕜}
    {u : Sobolev 𝕜 W m p} (hu : RepresentsSobolev v u) :
    sobolevUnderlying u =ᵐ[volume] v := by
  simpa [sobolevUnderlying,zeroSobolevIndex,multiPartial,partialWord] using!
    hu (zeroSobolevIndex _ _)

lemma sumBound {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {v : Space d → 𝕜}
    {u : Sobolev 𝕜 W m p} (hu : RepresentsSobolev v u) :
    eLpNorm (orderSum m v) p volume ≤
    ENNReal.ofReal (((Fintype.card (Sym (Fin d) m) : ℝ) + 1) * ‖u‖) := by
  let f := fun α : Sym (Fin d) m => fun y => ‖multiPartial v α.toMultiset y‖
  have he : orderSum m v = ∑ α, f α := by ext; simp [orderSum, f]
  rw [he]
  apply (eLpNorm_sum_le hp.out).trans
  calc
    _ ≤ ∑ _α : Sym (Fin d) m, ENNReal.ofReal ‖u‖ := by
      apply Finset.sum_le_sum
      intro α _
      let i : SobolevIndex d m := ⟨α.toMultiset, α.property.le⟩
      have e : f α =ᵐ[volume] fun x => ‖sobolevDerivative u i x‖ :=
        (hu i).symm.mono fun _ h => congrArg norm h
      have h := Lp.aestronglyMeasurable (sobolevDerivative u i)
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      rw [eLpNorm_congr_ae e, eLpNorm_norm _ h]
      have hn : eLpNorm (sobolevDerivative u i) p volume = ENNReal.ofReal ‖sobolevDerivative u i‖ := by
        rw [ofReal_norm, Lp.enorm_def]
        simp
      rw [hn, sobolev_norm W m p u]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun j _ =>
        norm_nonneg (sobolevDerivative u j)) (Finset.mem_univ i))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast]
      gcongr
      exact le_self_add

lemma sumZero {v : Space d → 𝕜} {y : Space d} (hy : y ∉ tsupport v) :
    orderSum m v y = 0 := by
  have h (l : List (Fin d)) : tsupport (partialWord v l) ⊆ tsupport v := by
    induction l with
    | nil => exact Subset.rfl
    | cons i l ih =>
      exact (tsupport_fderiv_apply_subset ℝ (coordinateVector d i)).trans ih
  exact Finset.sum_eq_zero fun α _ =>
    norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (fun H => hy (h _ H)))

open scoped Pointwise

/-- Only differences of two points of K contribute where the test is nonzero. -/
lemma smoothBound (𝕜 : Type) [RCLike 𝕜] (hm : 1 ≤ m) (hmd : m < d) {p : ℝ}
    (hp : p = d / (m : ℝ)) [hp1 : Fact (1 ≤ ENNReal.ofReal p)]
    {K : Set (Space d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, p ≤ q → ∀ v : WholeTests d 𝕜, tsupport v ⊆ K →
      ∀ u : Sobolev 𝕜 W m (ENNReal.ofReal p), RepresentsSobolev v u →
        eLpNorm v (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * q ^ (1 - 1/p) * ‖u‖) := by
  obtain ⟨S,hS⟩ := (hK.isBounded.sub hK.isBounded).subset_ball 0
  let R := max 1 S
  obtain ⟨B,hB,hk⟩ := kernelBound hm hmd hp (show 1 ≤ R from le_max_left _ _)
  obtain ⟨A,hA,hv⟩ := rieszControl d m hm hmd
  let N := (Fintype.card (Sym (Fin d) m) : ℝ) + 1
  have hN : 0 < N := by unfold N; positivity
  refine ⟨A*N*B, by positivity, fun q hq v hsub u hu => ?_⟩
  have hq1 : 1 ≤ ENNReal.ofReal q := hp1.out.trans (ENNReal.ofReal_le_ofReal hq)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one (ENNReal.one_le_ofReal.mp hq1)
  obtain ⟨r,hr,he,hmem,hbound⟩ := hk q hq
  let g := orderSum m (⇑v)
  let k := kernel d (m-d : ℝ) R
  have hg : MemLp g (ENNReal.ofReal p) volume :=
    (orderSum_cont m v.contDiff).memLp_of_hasCompactSupport (orderSum_compact m v.hasCompactSupport)
  have hy := (AN06.Convolution.young (d := d) (by omega) _ _ _ hp1.out hr hq1 he g k hg hmem).2.2
  have hpt (x : Space d) : ‖v x‖ ≤ ‖(A • AN06.Convolution.convolution g k) x‖ := by
    by_cases hx : x ∈ tsupport v
    · apply (hv 𝕜 v v.contDiff v.hasCompactSupport x).trans
      apply le_trans _ (Real.le_norm_self _)
      apply le_of_eq
      change A * _ = A * ∫ y, g y * k (x-y)
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ tsupport v
      · have hz : x-y ∈ ball (0 : Space d) R :=
          ball_subset_ball (le_max_right _ _) (hS (Set.sub_mem_sub (hsub hx) (hsub hy)))
        rw [mul_comm]
        simp only [g,k,kernel,indicator_of_mem hz]
      · simp only [g,sumZero hy,mul_zero,zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact norm_nonneg _
  apply (eLpNorm_mono_ae v.continuous.aestronglyMeasurable (ae_of_all _ hpt)).trans
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hA.le]
  apply (mul_le_mul_right (hy.trans (mul_le_mul' (sumBound hu) hbound)) (ENNReal.ofReal A)).trans
  rw [← ENNReal.ofReal_mul (show 0 ≤ N * ‖u‖ by positivity), ← ENNReal.ofReal_mul hA.le]
  apply le_of_eq
  congr 1
  unfold N
  ring

/-- Multiplication by a single cutoff fixes the limit and bounds all supports. -/
lemma approximate {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {K : Set (Space d)} (hK : IsCompact K) :
    ∃ L : Set (Space d), IsCompact L ∧
    ∀ u : Sobolev 𝕜 W m p, (∀ᵐ x ∂volume, x ∉ K → sobolevUnderlying u x = 0) →
      ∃ (φ : ℕ → WholeTests d 𝕜) (w : ℕ → Sobolev 𝕜 W m p),
        (∀ j, tsupport (φ j) ⊆ L ∧ RepresentsSobolev (φ j) (w j)) ∧
        Tendsto w atTop (𝓝 u) := by
  obtain ⟨b,_,Y,hY,_,hb⟩ := cutoff d ⊤ ⟨K,hK⟩ (subset_univ _)
  let a := scalarTest 𝕜 b
  have ha (x) (hx : x ∈ K) : a x = 1 := by
    change (b x : 𝕜) = 1
    rw [hb x (hY hx), RCLike.ofReal_one]
  obtain ⟨M,hM⟩ := LocalExtension.relative W W m p a (fun _ _ => trivial)
  have hMa (v) : sobolevUnderlying (M v) =ᵐ[volume] fun x => a x * sobolevUnderlying v x := by
    simpa using hM v
  refine ⟨tsupport a,a.hasCompactSupport,fun u hu => ?_⟩
  have fix : M u = u := by
    apply sobolevUnderlying_injective W m p
    apply Lp.ext
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hMa u,hu] with x hx hz
    by_cases h : x ∈ K
    · rw [hx,ha x h,one_mul]
    · rw [hx,hz h,mul_zero]
  obtain ⟨φ,v,hv,ht,_⟩ := sobolev_wholeSpaceDensity m p hp u
  let ψ : ℕ → WholeTests d 𝕜 := fun j =>
    ⟨fun x => a x * φ j x,a.contDiff.mul (φ j).contDiff,
      a.hasCompactSupport.mul_right,subset_univ _⟩
  refine ⟨ψ,fun j => M (v j),fun j => ⟨tsupport_mul_subset_left,?_⟩,?_⟩
  · obtain ⟨z,hz⟩ := smoothTest_hasSobolevRepresentative m p (ψ j)
    have e : M (v j) = z := by
      apply sobolevUnderlying_injective W m p
      apply Lp.ext
      simp only [Opens.coe_top, Measure.restrict_univ]
      apply EventuallyEq.trans _ (zeroRep hz).symm
      filter_upwards [hMa (v j),zeroRep (hv j)] with x hx he
      rw [hx,he]
      rfl
    change RepresentsSobolev (ψ j) (M (v j))
    rw [e]
    exact hz
  · simpa only [fix] using! (M.continuous.tendsto u).comp ht

/-- Pass the moment estimate through convergence in measure of the zeroth coordinate. -/
lemma compactBound (𝕜 : Type) [RCLike 𝕜] (hm : 1 ≤ m) (hmd : m < d) {p : ℝ}
    (hp : p = d / (m : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {K : Set (Space d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, p ≤ q →
      ∀ u : Sobolev 𝕜 W m (ENNReal.ofReal p),
        (∀ᵐ x ∂volume, x ∉ K → sobolevUnderlying u x = 0) →
        eLpNorm (sobolevUnderlying u) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal (C * q ^ (1 - 1/p) * ‖u‖) := by
  obtain ⟨L,hL,happrox⟩ := approximate (𝕜 := 𝕜) (m := m) (p := ENNReal.ofReal p)
    ENNReal.ofReal_ne_top hK
  obtain ⟨C,hC,hB⟩ := smoothBound 𝕜 hm hmd hp hL
  refine ⟨C,hC,fun q hq u hu => ?_⟩
  obtain ⟨φ,w,hw,ht⟩ := happrox u hu
  have ht' : TendstoInMeasure volume (fun i => ⇑(sobolevUnderlying (w i))) atTop
      (sobolevUnderlying u) := by
    have h := tendstoInMeasure_of_tendsto_Lp
      (((sobolevUnderlyingCLM (𝕜 := 𝕜) W m (ENNReal.ofReal p)).continuous.tendsto u).comp ht)
    simpa using! h
  have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (ht.norm.const_mul (C * q ^ (1 - 1/p)))
  apply le_of_forall_gt
  intro t hlt
  obtain ⟨s,htgt,hst⟩ := exists_between hlt
  apply lt_of_le_of_lt _ hst
  apply eLpNorm_le_of_tendstoInMeasure _ ht' (fun i => by
    simpa using (Lp.aestronglyMeasurable (sobolevUnderlying (w i))))
  filter_upwards [hc.eventually (gt_mem_nhds htgt)] with i hi
  rw [eLpNorm_congr_ae (zeroRep (hw i).2)]
  exact (hB q hq _ (hw i).1 _ (hw i).2).trans (le_of_lt hi)

end Moments

/-- AN11-C04-09, uniform finite moments at the critical index p = d/m. -/
theorem criticalMoments : Expected.criticalMoments := by
  intro n 𝕜 _ Ω hΩ m hm hmd p hp hp1
  obtain ⟨K,hK,E,hE⟩ := integerExtension 𝕜 Ω hΩ m hm (ENNReal.ofReal p)
  obtain ⟨C,hC,hB⟩ := Moments.compactBound 𝕜 hm hmd hp hK
  refine ⟨C * (‖E‖ + 1),by positivity,fun q hq u => ?_⟩
  rw [← eLpNorm_congr_ae (hE u).1]
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  apply (hB q hq (E u) (hE u).2).trans
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one ((ENNReal.one_le_ofReal.mp hp1.out).trans hq)
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * q ^ (1 - 1/p) * ((‖E‖ + 1) * ‖u‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (E.le_opNorm u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = _ := by ring

end JointAnalysis.AN11
