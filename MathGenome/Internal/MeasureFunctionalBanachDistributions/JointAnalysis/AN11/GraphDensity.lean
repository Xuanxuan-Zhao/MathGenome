import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.GraphDensity
import MathGenome.Internal.FourierSobolev.P102.U4.WholeSpaceDensity
import MathGenome.Internal.FourierSobolev.P102.U4.ZeroExtension

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4 Metric
open scoped Topology ENNReal NNReal ContDiff Pointwise
namespace JointAnalysis.AN11

theorem flatGraph : Expected.flatGraph := by
  intro n
  exact ⟨fun _ => 0, 0, LipschitzWith.const _, fun _ => Iff.rfl⟩

namespace Graph
variable {n d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Opens (Space d)}

/-- A ball around the downward unit vector lies in the cone of displacements
that can be subtracted from every point of the epigraph. Scale the ball about zero. -/
theorem cone {U : Opens (Space (n+1))} (h : IsGlobalEpigraph U) :
    ∃ (v : Space (n+1)) (r : ℝ), 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ∀ z ∈ closedBall (ε • v) (ε*r), ∀ x ∈ U, x-z ∈ U := by
  obtain ⟨a,L,ha,hU⟩ := h
  let v : Space (n+1) := WithLp.toLp 2 (fun i => if i = Fin.last n then (-1 : ℝ) else 0)
  have hc : Continuous (@horizontal n) := by
    unfold horizontal
    fun_prop
  have ho : IsOpen {w : Space (n+1) | (L : ℝ) * ‖horizontal w‖ < -w (Fin.last n)} :=
    isOpen_lt (continuous_const.mul hc.norm) (by fun_prop)
  have hv : horizontal v = 0 := by
    ext i
    simp [horizontal, v]
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho v (by
    change (L : ℝ) * ‖horizontal v‖ < -v (Fin.last n)
    simp [hv,v])
  refine ⟨v,r/2,by positivity,?_⟩
  intro ε he z hz x hx
  have hz' : ε⁻¹ • z ∈ ball v r := by
    rw [mem_ball, dist_eq_norm, show ε⁻¹ • z - v = ε⁻¹ • (z - ε • v) by
      rw [smul_sub, inv_smul_smul₀ he.ne'], norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr he), inv_mul_lt_iff₀ he]
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hz.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hr) he)
  have hk : (L : ℝ) * ‖horizontal (ε⁻¹ • z)‖ < -(ε⁻¹ • z) (Fin.last n) := hs hz'
  rw [show horizontal (ε⁻¹ • z) = ε⁻¹ • horizontal z by rfl, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he), PiLp.smul_apply, smul_eq_mul,
    mul_left_comm, ← mul_neg] at hk
  have hk' := lt_of_mul_lt_mul_left hk (inv_pos.mpr he).le
  rw [hU] at hx ⊢
  have hb := ha.dist_le_mul (horizontal (x-z)) (horizontal x)
  rw [Real.dist_eq, dist_eq_norm, show horizontal (x-z) = horizontal x - horizontal z by rfl,
    sub_right_comm, sub_self, zero_sub, norm_neg] at hb
  rw [PiLp.sub_apply]
  linarith [le_abs_self (a (horizontal (x-z)) - a (horizontal x)),
    show a (horizontal (x-z)) - a (horizontal x) ≤ L * ‖horizontal z‖ from
      (le_abs_self _).trans hb]

/-- Center the normalized bump below zero. Convolution then samples above the graph. -/
theorem kernels (𝕜 : Type) [RCLike 𝕜] {U : Opens (Space (n+1))} (h : IsGlobalEpigraph U) :
    ∃ (k : ℝ → WholeTests (n+1) 𝕜) (C : ℝ), 0 < C ∧
      P102.U2.ApproximateIdentitiesExpected.Conditions volume (fun ε => ⇑(k ε)) ∧
      ∀ ε > 0, tsupport (k ε) ⊆ closedBall 0 (ε*C) ∧
        (U : Set _) ⊆ convolutionDomain U (k ε) ∧ eLpNorm (k ε) 1 volume = 1 := by
  obtain ⟨v,r,hr,hv⟩ := cone h
  let B (ε : ℝ) : ContDiffBump (ε • v) :=
    if he : 0 < ε then ⟨ε*r/2, ε*r, by positivity, half_lt_self (by positivity)⟩
    else ⟨1,2,by norm_num,by norm_num⟩
  let k (ε : ℝ) : WholeTests (n+1) 𝕜 :=
    TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜)
      ⟨(B ε).normed volume, (B ε).contDiff_normed, (B ε).hasCompactSupport_normed, subset_univ _⟩
  have hi (ε : ℝ) : Integrable (k ε) volume :=
    (k ε).continuous.integrable_of_hasCompactSupport (k ε).hasCompactSupport
  have hn (ε : ℝ) : (∫ x, ‖k ε x‖) = 1 := by
    have heq (x : Space (n+1)) : ‖k ε x‖ = (B ε).normed volume x := by
      change ‖((B ε).normed volume x : 𝕜)‖ = _
      rw [RCLike.norm_ofReal, abs_of_nonneg (ContDiffBump.nonneg_normed _ _)]
    simp_rw [heq]
    exact ContDiffBump.integral_normed _
  have hs (ε : ℝ) (he : 0 < ε) : tsupport (k ε) ⊆ closedBall (ε • v) (ε*r) := by
    change tsupport (fun x => ((B ε).normed volume x : 𝕜)) ⊆ _
    apply (tsupport_comp_subset (g := fun t : ℝ => (t : 𝕜)) (by simp) _).trans
    rw [(B ε).tsupport_normed_eq]
    simp [B,he]
  let C := r + ‖v‖
  have hC : 0 < C := by unfold C; positivity
  have hb (ε : ℝ) (he : 0 < ε) : tsupport (k ε) ⊆ closedBall 0 (ε*C) := by
    intro z hz
    apply (dist_triangle z (ε • v) 0).trans
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos he, show C = r + ‖v‖ from rfl, mul_add]
    exact add_le_add (hs ε he hz) le_rfl
  refine ⟨k,C,hC,⟨fun ε _ => hi ε,?_,⟨1,zero_le_one,fun ε _ => (hn ε).le⟩,?_⟩,?_⟩
  · intro ε _
    change (∫ x, ((B ε).normed volume x : 𝕜)) = 1
    rw [integral_ofReal, ContDiffBump.integral_normed, RCLike.ofReal_one]
  · intro δ hd
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (div_pos hd hC))] with ε he hed
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (k ε) from
      fun hx' => (not_lt_of_ge (hb ε he hx')) (((lt_div_iff₀ hC).mp hed).trans hx)),norm_zero]
  · intro ε he
    refine ⟨hb ε he,fun x hx z hz => hv ε he z (hs ε he hz) x hx,?_⟩
    have ht := hn ε
    rw [integral_norm_eq_lintegral_enorm (hi ε).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm (hi ε).aestronglyMeasurable] at ht
    simpa [ENNReal.ofReal_toReal (memLp_one_iff_integrable.mpr (hi ε)).eLpNorm_ne_top] using
      congrArg ENNReal.ofReal ht

def data (f : DomainLp 𝕜 G p) := (G : Set _).indicator (⇑f)
omit [Fact (1 ≤ p)] in
lemma data_mem (f : DomainLp 𝕜 G p) : MemLp (data f) p volume :=
  (memLp_indicator_iff_restrict G.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp f)

def smooth (f : DomainLp 𝕜 G p) (k : WholeTests d 𝕜) :=
  localConvolution (regularDistribution ⊤ (data f)) k

lemma formula (f : DomainLp 𝕜 G p) (k : WholeTests d 𝕜) (x : Space d) :
    smooth f k x = ∫ y in G, f y * k (x-y) := by
  rw [smooth,localConvolution_regular_whole ((data_mem f).locallyIntegrable Fact.out),
    ← integral_indicator G.isOpen.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [data,indicator,mul_comm]

/-- Use the reflected kernel as a domain test. Its reflection sign cancels the weak
derivative sign, so no derivative of the zero extension across the boundary is needed. -/
lemma commute (u : Sobolev 𝕜 G m p) (k : WholeTests d 𝕜)
    (hk : (G : Set _) ⊆ convolutionDomain G k) (α : SobolevIndex d m)
    (x : Space d) (hx : x ∈ G) :
    multiPartial (smooth (sobolevUnderlying u) k) α.val x =
      smooth (sobolevDerivative u α) k x := by
  let φ := convolutionTest k x (hk hx)
  have hw := (Set.ext_iff.mp (sobolev_tuple_image (𝕜 := 𝕜) G m p) u.val).mp ⟨u,rfl⟩ α φ
  change (∫ y in G, sobolevDerivative u α y * k (x-y)) = (-1 : 𝕜)^α.val.card *
    ∫ y in G, sobolevUnderlying u y * multiPartial (fun z => k (x-z)) α.val y at hw
  have heq : multiPartial (fun z => k (x-z)) α.val =
      fun y => (-1 : 𝕜)^α.val.card * kernelPartial α.val k (x-y) := by
    unfold multiPartial
    rw [partialWord_const_sub k.contDiff]
    simp only [Multiset.length_sort, kernelPartial, testPartialWord_coe]
  rw [heq] at hw
  simp_rw [mul_left_comm (sobolevUnderlying u _) ((-1 : 𝕜)^α.val.card)] at hw
  rw [integral_const_mul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hw
  rw [formula, hw]
  exact (localConvolution_derivative d 𝕜 ⊤ α.val _ k x
    (by rw [convolutionDomain_top]; trivial)).trans (formula _ _ _)


lemma recovery (u : Sobolev 𝕜 G m p) {q : ℝ≥0∞} (hq : 1 ≤ q) (ht : q ≠ ⊤)
    (k : ℝ → WholeTests d 𝕜)
    (hk : P102.U2.ApproximateIdentitiesExpected.Conditions volume (fun ε => ⇑(k ε)))
    (had : ∀ ε > 0, (G : Set _) ⊆ convolutionDomain G (k ε))
    (α : SobolevIndex d m) (hf : MemLp (data (sobolevDerivative u α)) q volume) :
    Tendsto (fun ε => eLpNorm (fun x =>
      multiPartial (smooth (sobolevUnderlying u) (k ε)) α.val x - sobolevDerivative u α x)
      q (volume.restrict G)) (𝓝[>] 0) (𝓝 0) := by
  let f := sobolevDerivative u α
  have h := (P102.U2.ApproximateIdentities.lp_recovery volume _ hk q hq ht (data f) hf).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin] with ε he
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem G.isOpen.measurableSet] with x hx
  rw [commute u _ (had ε he) α x hx, smooth,
    localConvolution_regular_whole ((data_mem f).locallyIntegrable Fact.out)]
  change _ - f x = _ - data f x
  rw [show data f x = f x from indicator_of_mem hx _]
  rfl

lemma scales : ∃ t : ℕ → ℝ, (∀ j, 0 < t j ∧ t j ≤ 1) ∧ Tendsto t atTop (𝓝[>] 0) := by
  refine ⟨fun j => ((j:ℝ)+1)⁻¹, fun j => ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩,?_⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop), Eventually.of_forall
      fun j => show 0 < ((j:ℝ)+1)⁻¹ by positivity⟩

lemma supported (f : DomainLp 𝕜 G p) (K : Set (Space d)) (hK : IsCompact K)
    (hf : ∀ᵐ x ∂volume.restrict G, x ∉ K → f x = 0)
    (k : WholeTests d 𝕜) {C : ℝ} (hk : tsupport k ⊆ closedBall 0 C) :
    tsupport (smooth f k) ⊆ K + closedBall 0 C := by
  apply closure_minimal _ (hK.add (isCompact_closedBall _ _)).isClosed
  intro x hx
  by_contra ho
  apply hx
  rw [formula]
  apply integral_eq_zero_of_ae
  filter_upwards [hf] with y hy
  by_cases h : y ∈ K
  · have hz : x-y ∉ tsupport k := fun hz => ho ⟨y,h,x-y,hk hz,by abel_nf⟩
    simp [image_eq_zero_of_notMem_tsupport hz]
  · simp [hy h]


lemma young (f : DomainLp 𝕜 G p) (k : WholeTests d 𝕜) :
    MemLp (smooth f k) p volume ∧
    eLpNorm (smooth f k) p volume ≤ eLpNorm k 1 volume * eLpNorm f p (volume.restrict G) := by
  rw [smooth,localConvolution_regular_whole ((data_mem f).locallyIntegrable Fact.out),
    ← eLpNorm_indicator_eq_eLpNorm_restrict G.isOpen.measurableSet.nullMeasurableSet]
  have h := P102.U2.Young.young volume (p := 1) (q := p) (r := p) le_rfl Fact.out
    Fact.out (by simp) (k.continuous.memLp_of_hasCompactSupport k.hasCompactSupport) (data_mem f)
  exact ⟨h.2.1,h.2.2.1⟩

lemma compact_mem_one (f : DomainLp 𝕜 G p) (K : Set (Space d)) (hK : IsCompact K)
    (hf : ∀ᵐ x ∂volume.restrict G, x ∉ K → f x = 0) : MemLp (data f) 1 volume := by
  apply memLp_one_iff_integrable.mpr
  apply (((data_mem f).locallyIntegrable Fact.out).integrableOn_isCompact hK).integrable_indicator
    hK.measurableSet |>.congr
  filter_upwards [(ae_restrict_iff' G.isOpen.measurableSet).mp hf] with x hx
  by_cases h : x ∈ K
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  by_cases hxG : x ∈ G
  · simp [data,hxG,hx hxG h]
  simp [data,hxG]

end Graph
open Graph

theorem graphDensityTop : Expected.graphDensityTop := by
  intro n 𝕜 _ G hG m _ K hK
  obtain ⟨k,C,_,hk,hs⟩ := kernels 𝕜 hG
  obtain ⟨t,ht,ht'⟩ := scales
  refine ⟨K + closedBall 0 C, hK.add (isCompact_closedBall _ _),?_⟩
  intro u hu
  have hsup (j : ℕ) : tsupport (smooth (sobolevUnderlying u) (k (t j))) ⊆
      K + closedBall 0 C :=
    supported _ K hK hu _ ((hs _ (ht j).1).1.trans (closedBall_subset_closedBall
      (mul_le_of_le_one_left (by positivity) (ht j).2)))
  let φ (j : ℕ) : WholeTests (n+1) 𝕜 :=
    ⟨smooth (sobolevUnderlying u) (k (t j)), localConvolution_contDiff _ _,
      (hK.add (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure (hsup j),
      subset_univ _⟩
  refine ⟨φ,?_,hsup,?_⟩
  · intro α
    exact (recovery u le_rfl ENNReal.one_ne_top k hk (fun ε he => (hs ε he).2.1) α
      (compact_mem_one _ K hK (sobolevDerivative_zero_off_compact G m ⊤ u ⟨K,hK⟩ hu α))).comp ht'
  · intro j α
    have hj := hs _ (ht j).1
    have hb := (young (sobolevDerivative u α) (k (t j))).2
    rw [hj.2.2,one_mul] at hb
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hb)
    filter_upwards [ae_restrict_mem G.isOpen.measurableSet] with x hx
    exact commute u _ hj.2.1 α x hx


namespace Graph
variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Opens (Space d)}

/-- For fixed smoothing scale, all ambient derivatives are in Lᵖ by Young applied
to the differentiated kernel. This allows whole-space approximation even near the graph. -/
lemma smooth_rep (f : DomainLp 𝕜 G p) (k : WholeTests d 𝕜) (m : ℕ) :
    ∃ v : Sobolev 𝕜 (⊤ : Opens (Space d)) m p, RepresentsSobolev (smooth f k) v := by
  let F := smooth f k
  let U : Opens (Space d) := ⊤
  have hc : ContDiff ℝ ∞ F := localConvolution_contDiff _ _
  have hm (α : MultiIndex d) : MemLp (multiPartial F α) p (volume.restrict U) := by
    have e : multiPartial F α = smooth f (kernelPartial α k) := by
      funext x
      exact localConvolution_derivative d 𝕜 ⊤ α _ k x (by rw [convolutionDomain_top]; trivial)
    rw [e]
    exact (young f _).1.mono_measure Measure.restrict_le_self
  have hf : MemLp F p (volume.restrict U) := (young f k).1.mono_measure Measure.restrict_le_self
  let a : DomainLp 𝕜 U p := hf.toLp F
  let b (α : MultiIndex d) : DomainLp 𝕜 U p := (hm α).toLp _
  have hr : regularDistribution U a = regularDistribution U F :=
    (regular_injectivity d 𝕜 U a F (domainLp_locallyIntegrable U p a)
      (hc.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)).mpr hf.coeFn_toLp
  have hd (α : MultiIndex d) :
      distributionPartial α (regularDistribution U a) = regularDistribution U (b α) := by
    rw [hr, derivative_classicalCompatibility d 𝕜 U α F (hc.of_le (by simp)).contDiffOn]
    exact (regular_injectivity d 𝕜 U (multiPartial F α) (b α)
      ((partialWord_contDiff hc _).continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
      (domainLp_locallyIntegrable U p _)).mpr (hm α).coeFn_toLp.symm
  have mem : HasSobolevDerivatives U m p a := fun α _ => ⟨b α,hd α⟩
  obtain ⟨v,hv⟩ := (Set.ext_iff.mp (sobolev_range (𝕜 := 𝕜) U m p) a).mpr mem
  refine ⟨v,fun α => ?_⟩
  have eq := sobolev_derivative_unique U m p v α (b α.val) (by rw [hv]; exact hd _)
  rw [← eq]
  simpa [U] using (hm α.val).coeFn_toLp

/-- Apply whole-space density at one scale with a common tolerance for all derivatives. -/
lemma test_close (hp : p ≠ ⊤) (f : DomainLp 𝕜 G p) (k : WholeTests d 𝕜) (m : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : WholeTests d 𝕜, ∀ α : SobolevIndex d m,
      eLpNorm (multiPartial φ α.val - multiPartial (smooth f k) α.val) p volume ≤
        ENNReal.ofReal δ := by
  obtain ⟨v,hv⟩ := smooth_rep f k m
  obtain ⟨φ,w,hw,_,ht⟩ := wholeSpace_density m p hp v
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨φ j,fun α => ?_⟩
  have hle : ‖sobolevDerivative (w j) α - sobolevDerivative v α‖ ≤ δ :=
    (Finset.single_le_sum (f := fun β => ‖sobolevDerivative (w j) β - sobolevDerivative v β‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ α)).trans hj.le
  have h := ENNReal.ofReal_le_ofReal hle
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top] at h
  apply le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (show eLpNorm
    (⇑(sobolevDerivative (w j) α - sobolevDerivative v α)) p volume ≤ ENNReal.ofReal δ
    from by simpa using h)
  have he := Lp.coeFn_sub (sobolevDerivative (w j) α) (sobolevDerivative v α)
  simp only [Opens.coe_top, Measure.restrict_univ] at he
  exact ((hw j α).symm.sub (hv α).symm).trans he.symm
end Graph

theorem graphDensity : Expected.graphDensity := by
  intro n 𝕜 _ G hG m _ p _ hp u
  obtain ⟨k,C,_,hk,hs⟩ := kernels 𝕜 hG
  obtain ⟨t,ht,ht'⟩ := scales
  let F (j : ℕ) := smooth (sobolevUnderlying u) (k (t j))
  choose φ hφ using fun j => test_close hp (sobolevUnderlying u) (k (t j)) m (ht j).1
  refine ⟨φ, fun α => ?_⟩
  have hrec := (recovery u Fact.out hp k hk (fun ε he => (hs ε he).2.1)
    α (data_mem _)).comp ht'
  have hδ := ENNReal.tendsto_ofReal (tendsto_nhds_of_tendsto_nhdsWithin ht')
  have hsum := hδ.add hrec
  rw [ENNReal.ofReal_zero, zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro j
  let A := multiPartial (φ j) α.val
  let B := multiPartial (F j) α.val
  let D := ⇑(sobolevDerivative u α)
  change eLpNorm (A - D) p (volume.restrict G) ≤ ENNReal.ofReal (t j) +
    eLpNorm (B - D) p (volume.restrict G)
  rw [← sub_add_sub_cancel A B D]
  exact (eLpNorm_add_le Fact.out).trans (add_le_add
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hφ j α)) le_rfl)

end JointAnalysis.AN11
