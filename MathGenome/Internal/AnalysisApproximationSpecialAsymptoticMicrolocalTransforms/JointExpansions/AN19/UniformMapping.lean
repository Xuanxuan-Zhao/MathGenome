import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.UniformMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ContDiff ENNReal Topology
namespace JointExpansions.AN19.UniformMapping
open SobolevCore KernelLimit
open private act young integralMap from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping
variable {n : ℕ}
private abbrev Tests (n : ℕ) := TestSpace (⊤ : Opens (E n))

private lemma phaseInt {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    (u : Tests n) (x : E n) : Integrable (fun ξ => phaseInput a u ξ x) := by
  obtain ⟨B,hB,h⟩ := absolute_zero (uniform_to_local (U := ⊤) ha) u
    (S := {x}) (Set.subset_univ _) isCompact_singleton
  have ca : Continuous a := (contDiffOn_univ.mp (by
    simpa only [Set.univ_prod_univ] using ha.2.1) : ContDiff ℝ ∞ a).continuous
  have cu := (FourierScale.l1 (n := n) u
    (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).1
  exact hB.mono' (((wave_cont.comp (continuous_const.prodMk continuous_id)).mul
    ((ca.comp (continuous_const.prodMk continuous_id)).mul cu)).aestronglyMeasurable)
    (.of_forall fun ξ => h ξ x rfl)

set_option maxHeartbeats 700000
private lemma cutAction {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    (u : Tests n) (x : E n) {χ : E n → ℂ} (hc : FrequencyCutoff χ) :
    Tendsto (fun ε => ∫ y, cutoffKernel (left a) χ ε (x,y) * u y)
      (𝓝[>] 0) (𝓝 (Op a u x)) := by
  apply ((remove_cutoff hc (phaseInt ha u x)).const_mul (coeff n)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hn : ε ≠ 0 := ne_of_gt he
  let f := fun (y ξ : E n) => wave (x-y) ξ * (a (x,ξ) * χ (ε • ξ)) * u y
  have ca : Continuous a := (contDiffOn_univ.mp (by
    simpa only [Set.univ_prod_univ] using ha.2.1) : ContDiff ℝ ∞ a).continuous
  have cf : Continuous f.uncurry := by
    have cc := hc.1.continuous
    have cu := u.contDiff.continuous
    exact ((wave_cont.comp (show Continuous (fun p : E n × E n => (x-p.1,p.2)) by
      fun_prop)).mul ((ca.comp ((continuous_const (y := x)).prodMk (continuous_snd (X := E n)))).mul
        (cc.comp ((continuous_const (y := ε)).smul (continuous_snd (X := E n)))))).mul (cu.comp continuous_fst)
  have hs : HasCompactSupport (fun ξ : E n => χ (ε • ξ)) :=
    hc.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hn)
  have hf : HasCompactSupport f.uncurry := by
    apply (IsCompact.prod u.hasCompactSupport hs).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro p hp
    change f p.1 p.2 ≠ 0 at hp
    exact ⟨subset_tsupport u (right_ne_zero_of_mul hp), subset_tsupport _
      (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hp)))⟩
  change coeff n * _ = _
  symm
  calc
    _ = coeff n * ∫ y, ∫ ξ, f y ξ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [cutoffKernel, inverseFourier, mul_assoc, ← integral_mul_const]
      rfl
    _ = _ := by
      rw [integral_integral_swap_of_hasCompactSupport cf hf]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      unfold phaseInput fourier euclideanVolume
      rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      unfold f wave dot
      rw [inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add, neg_mul]
      ring

theorem offSupport {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    (u : Tests n) {x : E n} (hx : x ∉ tsupport u) :
    Op a u x = ∫ y, limitK (left a) (x,y) * u y := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (cutAction ha u x hχ)
  have hg := (left_family (⊤ : Opens (E n)) 0).1 a ha
  let S := (fun y => (x,y)) '' tsupport u
  have hs : S ⊆ offDiag ⊤ := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨trivial,trivial⟩,fun e => hx ((show x = y from e).symm ▸ hy)⟩
  have hc : IsCompact S := IsCompact.image u.hasCompactSupport
    (continuous_const.prodMk continuous_id)
  have ht := hg.uniformK hχ hs hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    ((limit_rule.smooth hg).continuousOn.mono hs)
  refine tendsto_integral_filter_of_dominated_convergence (fun y => (C+1)*‖u y‖)
    (.of_forall fun ε => ?_) ?_
    ((u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport).norm.const_mul _)
    (.of_forall fun y => ?_)
  · have ca : Continuous a := (contDiffOn_univ.mp (by
      simpa only [Set.univ_prod_univ] using ha.2.1) : ContDiff ℝ ∞ a).continuous
    have cc := hχ.1.continuous
    have cw : Continuous (fun p : E n × E n =>
        wave (x-p.1) p.2 * (a (x,p.2) * χ (ε • p.2))) :=
      (wave_cont.comp (show Continuous (fun p : E n × E n => (x-p.1,p.2)) by
        fun_prop)).mul ((ca.comp ((continuous_const (y := x)).prodMk (continuous_snd (X := E n)))).mul
          (cc.comp ((continuous_const (y := ε)).smul (continuous_snd (X := E n)))))
    unfold cutoffKernel inverseFourier euclideanVolume
    exact ((stronglyMeasurable_const.mul cw.stronglyMeasurable.integral_prod_right).mul
      u.contDiff.continuous.stronglyMeasurable).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with ε hε
    exact .of_forall fun y => by
      by_cases hy : y ∈ tsupport u
      · have hm : (x,y) ∈ S := ⟨y,hy,rfl⟩
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h := hε _ hm
        rw [dist_eq_norm] at h
        exact le_trans (by simpa using norm_sub_le (limitK (left a) (x,y)) (limitK (left a) (x,y) - cutoffKernel (left a) χ ε (x,y)))
          (add_le_add (hC _ hm) h.le)
      · simp [image_eq_zero_of_notMem_tsupport hy]
  · by_cases hy : y ∈ tsupport u
    · exact (ht.tendsto_at (show (x,y) ∈ S from ⟨y,hy,rfl⟩)).mul tendsto_const_nhds
    · simp [image_eq_zero_of_notMem_tsupport hy]

def farKernel (a : Sym n) (x y : E n) : ℂ :=
  if 1 ≤ ‖x-y‖ then limitK (left a) (x,y) else 0

theorem farMapping (n : ℕ) :
    ∃ g, Major (⊤ : Opens (E n)) 0 g ∧ ∀ a, UniformSymbol Set.univ 0 a →
      ∃ L : Hilbert n →L[ℂ] Hilbert n, ‖L‖ ≤ g a ∧
        ∀ u : Hilbert n, ⇑(L u) =ᵐ[volume] fun x => ∫ y, farKernel a x y * u y := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Module.finrank ℝ (E n) : ℝ)
  let d := fun x : E n => (1 + ‖x‖) ^ (-(N:ℝ))
  have hd : Integrable d := integrable_one_add_norm hN
  obtain ⟨g,hg,h⟩ := (left_family (⊤ : Opens (E n)) 0).decay_zero N one_pos
  let D := (eLpNorm d 1 volume).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨_,(hg.scale (show 0 ≤ (2:ℝ)^N by positivity)).scale hD,?_⟩
  intro a ha
  have h0 := hg.nonneg (a := a) ha (x := 0) trivial
  let S := {z : E n × E n | 1 ≤ ‖z.1-z.2‖}
  have hs : S ⊆ offDiag ⊤ := by
    intro z hz
    refine ⟨⟨trivial,trivial⟩,fun e => ?_⟩
    change 1 ≤ ‖z.1-z.2‖ at hz
    norm_num [e] at hz
  have hm : Measurable (farKernel a).uncurry := by
    have hc := (limit_rule.smooth ((left_family (⊤ : Opens (E n)) 0).1 a ha)).continuousOn.mono hs
    have ms : MeasurableSet S := isClosed_le continuous_const
      (continuous_fst.sub continuous_snd).norm |>.measurableSet
    classical
    convert hc.measurable_piecewise (continuousOn_const (c := (0:ℂ))) ms using 1
    funext z
    simp [Function.uncurry, farKernel, Set.piecewise, S]
  have hA : 0 ≤ 2^N * g a := by positivity
  have hb (x y : E n) : ‖farKernel a x y‖ ≤ 2^N * g a * d (x-y) := by
    unfold farKernel d
    split_ifs with hx
    · rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      calc
        _ ≤ ‖limitK (left a) (x,y)‖ * (2 * ‖x-y‖)^N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N)
            (norm_nonneg _)
        _ = 2^N * (‖x-y‖^N * ‖limitK (left a) (x,y)‖) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h a ha (x,y) (hs hx) hx) (by positivity)
    · rw [norm_zero]
      positivity
  obtain ⟨L,hL⟩ := integralMap hm hd hA hb
  have b (u : Hilbert n) : ‖L u‖ ≤ D * (2^N * g a) * ‖u‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hL u), mul_comm D]
    exact (young hm hd hA hb u).2.2
  exact ⟨L.mkContinuous _ b,L.mkContinuous_norm_le (mul_nonneg hD hA) b,hL⟩

theorem farAgreement {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    (u : Tests n) {x : E n} (hx : ∀ y, ‖x-y‖ < 1 → u y = 0) :
    Op a u x = ∫ y, farKernel a x y * u y := by
  have h : x ∉ tsupport u := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    exact hx y (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x] using hy)
  rw [offSupport ha u h]
  apply integral_congr_ae
  filter_upwards with y
  unfold farKernel
  split_ifs with hy
  · rfl
  · simp [hx y (lt_of_not_ge hy)]


private lemma sqNorm {f : E n → ℂ} (hf : Measurable f) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
    (μ := volume) hf.aestronglyMeasurable

theorem windowIdentity {b f : E n → ℂ} (hb : Measurable b) (hf : Measurable f) :
    (∫⁻ t, eLpNorm (fun x => b (x+t) * f x) 2 volume ^ 2) =
      eLpNorm b 2 volume ^ 2 * eLpNorm f 2 volume ^ 2 := by
  have m (t : E n) : Measurable (fun x => b (x+t) * f x) := by fun_prop
  simp_rw [fun t => sqNorm (m t), enorm_mul, mul_pow]
  rw [lintegral_lintegral_swap, sqNorm hf, ← lintegral_const_mul _ (by fun_prop)]
  · apply lintegral_congr
    intro x
    rw [lintegral_mul_const _ (by fun_prop), sqNorm hb]
    congr 1
    exact (measurePreserving_add_left volume x).lintegral_comp_emb
      (Homeomorph.addLeft x).measurableEmbedding (fun y => ‖b y‖ₑ ^ 2)
  · unfold Function.uncurry
    fun_prop

theorem windowEstimate {b c f u : E n → ℂ} (hb : Measurable b) (hc : Measurable c)
    (hf : Measurable f) (hu : Measurable u) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ t : E n, eLpNorm (fun x => b (x+t) * f x) 2 volume ≤
        A * eLpNorm (fun x => c (x+t) * u x) 2 volume) :
    eLpNorm b 2 volume * eLpNorm f 2 volume ≤ A * (eLpNorm c 2 volume * eLpNorm u 2 volume) := by
  apply (ENNReal.rpow_le_rpow_iff (show (0:ℝ) < 2 by norm_num)).mp
  simp only [ENNReal.rpow_two, mul_pow]
  rw [← windowIdentity hb hf, ← windowIdentity hc hu,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hA)]
  apply lintegral_mono
  intro t
  simpa only [mul_pow] using ENNReal.pow_le_pow_left (n := 2) (h t)

open P102.U4 (testToSchwartz)

def embed (n : ℕ) : Tests n →ₗ[ℂ] Hilbert n :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap.comp (testToSchwartz n ℂ)

lemma embed_ae (u : Tests n) : ⇑(embed n u) =ᵐ[volume] u :=
  (testToSchwartz n ℂ u).coeFn_toLp 2 volume

lemma embed_dense (n : ℕ) : DenseRange (embed n) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  exact hd.comp (P102.U4.testToSchwartz_denseRange n ℂ)
    (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous

lemma op_add {a : Sym n} (ha : UniformSymbol Set.univ 0 a) (u v : Tests n) (x : E n) :
    Op a (u+v) x = Op a u x + Op a v x := by
  have h (w : Tests n) : fourier w = ⇑(fourierSchwartz n (testToSchwartz n ℂ w)) :=
    (TemperedTransform.forward_apply (testToSchwartz n ℂ w)).symm
  change coeff n * (∫ ξ, phaseInput a (u+v) ξ x) =
    coeff n * (∫ ξ, phaseInput a u ξ x) + coeff n * (∫ ξ, phaseInput a v ξ x)
  rw [← mul_add, ← integral_add (phaseInt ha u x) (phaseInt ha v x)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [phaseInput, h, map_add, add_apply, mul_add]

lemma op_smul (a : Sym n) (c : ℂ) (u : Tests n) (x : E n) :
    Op a (c • u) x = c * Op a u x := by
  have h (w : Tests n) : fourier w = ⇑(fourierSchwartz n (testToSchwartz n ℂ w)) :=
    (TemperedTransform.forward_apply (testToSchwartz n ℂ w)).symm
  unfold Op inverseFourier
  rw [mul_left_comm c, ← integral_const_mul c]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [h, map_smul, smul_apply, smul_eq_mul]
  ring

theorem extendTests {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ u : Tests n, MemLp (Op a u) 2 volume)
    (hb : ∀ u : Tests n, (eLpNorm (Op a u) 2 volume).toReal ≤ B * ‖embed n u‖) :
    ∃ T : Hilbert n →L[ℂ] Hilbert n, ‖T‖ ≤ B ∧
      ∀ (φ : Tests n) (u : Hilbert n), ⇑u =ᵐ[volume] φ → ⇑(T u) =ᵐ[volume] Op a φ := by
  let L := fun u => (hm u).toLp _
  have he (u) : ⇑(L u) =ᵐ[volume] Op a u := (hm u).coeFn_toLp
  let F : Tests n →ₗ[ℂ] Hilbert n :=
    { toFun := L
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [he (u+v), he u, he v, Lp.coeFn_add (L u) (L v)] with x hx hu hv h
        rw [hx, h, Pi.add_apply, hu, hv, op_add ha]
      map_smul' := by
        intro c u
        apply Lp.ext
        change ⇑(L (c • u)) =ᵐ[volume] ⇑(c • L u)
        filter_upwards [he (c • u), he u, Lp.coeFn_smul c (L u)] with x hx hu h
        rw [hx, h, Pi.smul_apply, hu, op_smul, smul_eq_mul] }
  have h (u : Tests n) : ‖F u‖ ≤ B * ‖embed n u‖ := by
    change ‖L u‖ ≤ _
    rw [Lp.norm_def, eLpNorm_congr_ae (he u)]
    exact hb u
  refine ⟨F.extendOfNorm (embed n), ContinuousLinearMap.opNorm_le_bound _ hB
    (LinearMap.norm_extendOfNorm_apply_le (embed_dense n) B h),?_⟩
  intro φ u hu
  rw [show u = embed n φ from Lp.ext (hu.trans (embed_ae φ).symm),
    LinearMap.extendOfNorm_eq (embed_dense n) ⟨B,h⟩]
  exact he φ

open Bookkeeping
open private w from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private kernel meas major majorInt scale constK kernelBound intTest ftTest from
  MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping

private theorem compactEstimate (n : ℕ) (V : ℝ) (hV : 0 ≤ V) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (S : Set (E n)), IsCompact S → volume.real S = V →
    ∀ a : Sym n, ContDiff ℝ ∞ a → (∀ x ξ, x ∉ S → a (x,ξ) = 0) →
    ∀ B : ℝ, 0 ≤ B → (∀ x ∈ S, ∀ ξ, Bound N B 0 a (x,ξ)) →
    ∀ u : Tests n, MemLp (Op a u) 2 volume →
    (eLpNorm (Op a u) 2 volume).toReal ≤ C * B * ‖embed n u‖ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((n:ℝ) + |(0:ℝ)-0|)
  obtain ⟨T,hT,_⟩ := FourierScale.plancherel n
  let D := (eLpNorm (@major n 0 0 N) 1 volume).toReal
  let C := constK n N 0 0 V
  have hC : 0 ≤ C := by unfold C constK; positivity
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨N,‖T.symm.toContinuousLinearMap‖ * C * D * ‖T.toContinuousLinearMap‖,by positivity,?_⟩
  intro S hS hv a ha hs B hB hb u hu
  have hi := intTest hS N a ha.continuous hs hb u
  have h1 : Integrable (Op a u) := hi.integral_prod_left.const_mul (scale n)
  have hu' : MemLp u 2 volume := u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport
  have he : embed n u = hu'.toLp _ := Lp.ext ((embed_ae u).trans hu'.coeFn_toLp.symm)
  have et : ⇑(T (embed n u)) =ᵐ[volume] fourier u := by
    rw [he]
    exact (hT u hu' (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).1
  have eq : ⇑(T (hu.toLp _)) =ᵐ[volume] act (kernel 0 0 a) (T (embed n u)) := by
    apply (hT _ hu h1).1.trans
    filter_upwards with η
    rw [ftTest a u hi, act, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [et] with ξ hξ
    simp [kernel, w, hξ, mul_assoc]
  have bk := kernelBound hS 0 N a ha hs hb
  rw [hv] at bk
  have hy := (young (meas 0 0 a ha.continuous) (majorInt 0 0 N hN)
    (mul_nonneg hC hB) bk (T (embed n u))).2.2
  have ht : ‖T (hu.toLp _)‖ ≤ C * B * D * ‖T (embed n u)‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae eq]
    exact hy
  rw [← Lp.norm_toLp _ hu]
  calc
    _ = ‖T.symm (T (hu.toLp _))‖ := by rw [T.symm_apply_apply]
    _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T (hu.toLp _)‖ := T.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖T.symm.toContinuousLinearMap‖ * (C * B * D * (‖T.toContinuousLinearMap‖ * ‖embed n u‖)) :=
      mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left
        (T.toContinuousLinearMap.le_opNorm _) (by positivity))) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 240000
private lemma indexSet (n N : ℕ) :
    ∃ F : Finset (MI n × MI n), ∀ α β, degree α + degree β ≤ N → (α,β) ∈ F := by
  classical
  let I := Fin n → Fin (N+1)
  let f (u : I) : MI n := fun i => u i
  obtain ⟨F,hF⟩ : ∃ F : Finset (MI n × MI n), ∀ p : I × I, (f p.1,f p.2) ∈ F := by
    exact ⟨Finset.univ.image (fun p : I × I => (f p.1,f p.2)),fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  refine ⟨F,?_⟩
  intro α β h
  have t (γ : MI n) (i : Fin n) : γ i ≤ degree γ :=
    Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hF
    (fun i => ⟨α i, Nat.lt_succ_of_le ((t α i).trans (by omega))⟩,
      fun i => ⟨β i, Nat.lt_succ_of_le ((t β i).trans (by omega))⟩)

private lemma costBound {U : Opens (E n)} {a : Sym n} (ha : UniformSymbol U 0 a)
    {x : E n} (hx : x ∈ U) {F : Finset (Indices n)} {α β : MI n} (hm : (α,β) ∈ F) :
    symbolSeminorm U 0 α β a ≤ cost U 0 a F :=
  Finset.single_le_sum (f := fun p : Indices n => symbolSeminorm U 0 p.1 p.2 a)
    (fun p _ => semi_nonneg ha hx p.1 p.2) hm

private lemma costMajor (U : Opens (E n)) (F : Finset (Indices n)) :
    Major U 0 (fun a => cost U 0 a F) := by
  refine ⟨F,1,zero_le_one,?_⟩
  intro a ha x hx
  rw [one_mul]
  exact ⟨Finset.sum_nonneg (fun i _ => semi_nonneg ha hx i.1 i.2),le_rfl⟩

private theorem finiteMajor (n N : ℕ) :
    ∃ g, Major (⊤ : Opens (E n)) 0 g ∧ ∀ a, UniformSymbol Set.univ 0 a →
      ∀ z, Bound N (g a) 0 a z := by
  obtain ⟨F,hF⟩ := indexSet n N
  refine ⟨_,costMajor ⊤ F,?_⟩
  intro a ha z α β h
  have hb := costBound (U := ⊤) (a := a) ha (x := z.1) trivial (hF α β h)
  exact (seminorm_bound ha (Set.mem_univ z.1) α β z.2).trans
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (rho_pos z.2).le _))

open private build firstBd baseBd mulVal smMix monoBd congrBd addBd oneWord from
  MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

private lemma linearProduct (N : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a b : Sym n} {z : E n × E n} {m l : ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : Bound N A m a z) (k : Bound N B l b z) :
    Bound N (2^N * A * B) (m+l) (a*b) z := by
  induction N generalizing a b m l with
  | zero => simpa using baseBd (mulVal hA h k)
  | succ N ih =>
    have hs := isOpen_univ (X := E n × E n)
    have hz := Set.mem_univ z
    apply build hs hz (ha.mul hb).contDiffOn
    · refine (mulVal hA h k).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (rho_pos _).le _))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA
        (one_le_pow₀ (by norm_num))) hB
    intro α β e
    have da := smMix hs ha.contDiffOn α β
    have db := smMix hs hb.contDiffOn α β
    have x := ih ha (contDiffOn_univ.mp db) (monoBd h (Nat.le_succ N) le_rfl)
      (firstBd hs hz hb.contDiffOn k e)
    have y := ih (contDiffOn_univ.mp da) hb (firstBd hs hz ha.contDiffOn h e)
      (monoBd k (Nat.le_succ N) le_rfl)
    rw [← add_sub_assoc] at x
    rw [show m - (degree β : ℝ) + l = m+l-degree β by ring] at y
    apply congrBd (monoBd (addBd hs hz (ha.contDiffOn.mul db)
      (da.mul hb.contDiffOn) x y) le_rfl (by rw [pow_succ]; exact le_of_eq (by ring)))
    obtain ⟨v,hv⟩ := oneWord α β e
    filter_upwards with w
    rw [hv,hv,hv]
    dsimp only
    rw [fderiv_fun_mul (ha.differentiable (by simp) w) (hb.differentiable (by simp) w)]
    simp [mul_comm]

private def liftWindow (b : E n → ℂ) (t : E n) : Sym n := fun z => b (z.1+t)

private lemma windowPartials {b : E n → ℂ} (hb : ContDiff ℝ ∞ b)
    (t : E n) (ds : List (E n × E n)) (z : E n × E n) :
    partials ds (liftWindow b t) z = partials (ds.map Prod.fst) b (z.1+t) := by
  induction ds generalizing z with
  | nil => rfl
  | cons v ds ih =>
    have eq : partials ds (liftWindow b t) =
        partials (ds.map Prod.fst) b ∘ (fun w : E n × E n => w.1+t) := funext ih
    have hd := (contDiffOn_univ.mp (smooth_partials isOpen_univ hb.contDiffOn
      (ds.map Prod.fst))).differentiable (by simp) (z.1+t)
    change fderiv ℝ (partials ds (liftWindow b t)) z v = _
    rw [eq]
    erw [(hd.hasFDerivAt.comp z (((ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt (x := z)).add_const t)).fderiv]
    rfl

private lemma windowBound {b : E n → ℂ} (hb : ContDiff ℝ ∞ b)
    {K : Set (E n)} (hK : IsCompact K) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x t : E n), x+t ∈ K → ∀ ξ,
      Bound N A 0 (liftWindow b t) (x,ξ) := by
  have hs : symbolBounds K 0 (liftWindow b 0) := by
    intro α β
    obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
      ((smooth_partials isOpen_univ hb.contDiffOn (coords α)).continuousOn.mono (Set.subset_univ _))
    refine ⟨max A 0,le_max_right _ _,?_⟩
    intro x hx ξ
    rw [mixed, windowPartials hb]
    simp only [List.map_append,List.map_map,Function.comp_def,add_zero]
    cases he : coords β with
    | nil =>
      have e : (∑ i, β i) = 0 := by
        have hl := congrArg List.length he
        simpa [coords, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)] using hl
      simpa [e] using (hA x hx).trans (le_max_left A 0)
    | cons v vs =>
      rw [partials_zero_dir _ _ (by simp), Pi.zero_apply, norm_zero]
      exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (rho_pos _).le _)
  obtain ⟨A,hA,h⟩ := C01_02.finite_bounds hs N
  refine ⟨A,hA,?_⟩
  intro x t hx ξ α β hβ
  have hh := h (x+t) hx ξ α β hβ
  simp only [mixed, windowPartials hb, add_zero] at hh ⊢
  exact hh

theorem opContinuous {a : Sym n} (ha : UniformSymbol Set.univ 0 a) (u : Tests n) :
    Continuous (Op a u) := by
  have ca : Continuous a := (contDiffOn_univ.mp (by
    simpa only [Set.univ_prod_univ] using ha.2.1) : ContDiff ℝ ∞ a).continuous
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨B,hB,h⟩ := absolute_zero (uniform_to_local (U := ⊤) ha) u
    (S := Metric.closedBall x 1) (Set.subset_univ _) (isCompact_closedBall _ _)
  change Tendsto (fun y => coeff n * ∫ ξ, phaseInput a u ξ y) (𝓝 x)
    (𝓝 (coeff n * ∫ ξ, phaseInput a u ξ x))
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun y => (phaseInt ha u y).aestronglyMeasurable) ?_ hB ?_
  · filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    exact .of_forall fun ξ => h ξ y hy
  · refine .of_forall fun ξ => Continuous.tendsto ?_ x
    exact (wave_cont.comp (continuous_id.prodMk continuous_const)).mul
      ((ca.comp (continuous_id.prodMk continuous_const)).mul continuous_const)

private lemma liftOp (b : E n → ℂ) (t : E n) (a : Sym n) (u : Tests n) :
    Op (liftWindow b t * a) u = fun x => b (x+t) * Op a u x := by
  funext x
  unfold Op inverseFourier
  rw [mul_left_comm (b _), ← integral_const_mul (b _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [Pi.mul_apply, liftWindow]
  ring

private theorem localized (b : Tests n) :
    ∃ g, Major (⊤ : Opens (E n)) 0 g ∧ ∀ a, UniformSymbol Set.univ 0 a →
      ∀ (t : E n) (u : Tests n),
      (eLpNorm (fun x => b (x+t) * Op a u x) 2 volume).toReal ≤ g a * ‖embed n u‖ := by
  let K := tsupport b
  have hK : IsCompact K := b.hasCompactSupport
  obtain ⟨N,C,hC,h⟩ := compactEstimate n (volume.real K) measureReal_nonneg
  obtain ⟨A,hA,hb⟩ := windowBound b.contDiff hK N
  obtain ⟨g,hg,hd⟩ := finiteMajor n N
  refine ⟨_,(hg.scale (show 0 ≤ 2^N*A by positivity)).scale hC,?_⟩
  intro a ha t u
  let S := (Homeomorph.addRight t) ⁻¹' K
  have hS : IsCompact S := (Homeomorph.addRight t).isCompact_preimage.mpr hK
  have hV : volume.real S = volume.real K := by
    exact congrArg ENNReal.toReal ((measurePreserving_add_right volume t).measure_preimage
      hK.measurableSet.nullMeasurableSet)
  have ca : ContDiff ℝ ∞ a := contDiffOn_univ.mp (by
    simpa only [Set.univ_prod_univ] using ha.2.1)
  have cb : ContDiff ℝ ∞ (liftWindow b t) :=
    b.contDiff.comp (contDiff_fst.add contDiff_const)
  have hg0 : 0 ≤ g a := hg.nonneg (a := a) ha (x := 0) trivial
  rw [← liftOp]
  apply h S hS hV (liftWindow b t * a) (cb.mul ca) _ _ (by positivity) _ u
  · rw [liftOp]
    exact ((b.contDiff.continuous.comp (continuous_id.add continuous_const)).mul
      (opContinuous ha u)).memLp_of_hasCompactSupport
        ((b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight t)).mul_right)
  · intro x ξ hx
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (f := ⇑b)
      (x := x+t) hx) _
  · intro x hx ξ
    simpa only [add_zero] using linearProduct N hA hg0 cb ca (hb x t hx ξ) (hd a ha (x,ξ))

private def inputCut (c : Tests n) (t : E n) (u : Tests n) : Tests n :=
  ⟨fun y => c (y+t) * u y, (c.contDiff.comp (contDiff_id.add contDiff_const)).mul u.contDiff,
    u.hasCompactSupport.mul_left, Set.subset_univ _⟩

private def rest (a : Sym n) (L : Hilbert n →L[ℂ] Hilbert n) (u : Tests n) (x : E n) :=
  Op a u x - L (embed n u) x

private lemma localRest {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    {L : Hilbert n →L[ℂ] Hilbert n}
    (he : ∀ u : Hilbert n, ⇑(L u) =ᵐ[volume] fun x => ∫ y, farKernel a x y * u y)
    (b c : Tests n) (hs : ∀ x y, b x ≠ 0 → ‖x-y‖ < 1 → c y = 1)
    (t : E n) (u : Tests n) :
    (fun x => b (x+t) * rest a L u x) =ᵐ[volume]
      fun x => b (x+t) * rest a L (inputCut c t u) x := by
  let v := inputCut c t u
  let w := u-v
  have hw : ⇑(L (embed n w)) =ᵐ[volume] ⇑(L (embed n u)) - ⇑(L (embed n v)) := by
    unfold w
    rw [map_sub,map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hw,he (embed n w)] with x h1 h2
  by_cases hx : b (x+t) = 0
  · simp [hx]
  have e : Op a w x = L (embed n w) x := by
    rw [h2, farAgreement ha w]
    · apply integral_congr_ae
      filter_upwards [embed_ae w] with y hy
      rw [hy]
    · intro y hy
      change u y - c (y+t) * u y = 0
      rw [hs (x+t) (y+t) hx (by simpa using hy), one_mul, sub_self]
  have eq := op_add ha w v x
  rw [show w+v=u from sub_add_cancel u v,e,h1,Pi.sub_apply] at eq
  change b (x+t) * (Op a u x - L (embed n u) x) = b (x+t) * (Op a v x - L (embed n v) x)
  rw [eq]
  ring

private lemma lpEstimate {v : Hilbert n} {B : ℝ} (h : ‖v‖ ≤ B) :
    eLpNorm v 2 volume ≤ ENNReal.ofReal B := by
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

private lemma restBound {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    (L : Hilbert n →L[ℂ] Hilbert n) (b : Tests n) (hb : ∀ x, ‖b x‖ ≤ 1)
    {G H : ℝ} (hg : 0 ≤ G) (hh : 0 ≤ H) (hl : ‖L‖ ≤ H)
    (t : E n) (v : Tests n)
    (h : (eLpNorm (fun x => b (x+t) * Op a v x) 2 volume).toReal ≤ G * ‖embed n v‖) :
    eLpNorm (fun x => b (x+t) * rest a L v x) 2 volume ≤
      ENNReal.ofReal (G+H) * eLpNorm v 2 volume := by
  let f := fun x => b (x+t) * Op a v x
  let g := fun x => b (x+t) * L (embed n v) x
  have cb : Continuous (fun x => b (x+t)) :=
    b.contDiff.continuous.comp (continuous_id.add continuous_const)
  have hm : MemLp f 2 volume := (cb.mul (opContinuous ha v)).memLp_of_hasCompactSupport
    (HasCompactSupport.mul_right (f' := Op a v)
      (show HasCompactSupport (fun x => b (x+t)) from
        b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight t)))
  have hf : eLpNorm f 2 volume ≤ ENNReal.ofReal (G * ‖embed n v‖) := by
    simpa only [ENNReal.ofReal_toReal hm.eLpNorm_ne_top] using
      ENNReal.ofReal_le_ofReal (show (eLpNorm f 2 volume).toReal ≤ _ from h)
  have hj : eLpNorm g 2 volume ≤ ENNReal.ofReal (H * ‖embed n v‖) := by
    refine le_trans (b := eLpNorm (L (embed n v)) 2 volume) ?_
      (lpEstimate ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))))
    apply eLpNorm_mono_ae (cb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  rw [show (fun x => b (x+t) * rest a L v x) = f - g from funext fun x => mul_sub _ _ _]
  refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add hf hj).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul,
    ENNReal.ofReal_mul (add_nonneg hg hh), ofReal_norm, Lp.enorm_def,
    eLpNorm_congr_ae (embed_ae v)]

private lemma testNorm (u : Tests n) :
    eLpNorm u 2 volume = ENNReal.ofReal ‖embed n u‖ := by
  rw [ofReal_norm,Lp.enorm_def,eLpNorm_congr_ae (embed_ae u)]

private lemma globalBound {a : Sym n} (ha : UniformSymbol Set.univ 0 a)
    {L : Hilbert n →L[ℂ] Hilbert n}
    (he : ∀ u : Hilbert n, ⇑(L u) =ᵐ[volume] fun x => ∫ y, farKernel a x y * u y)
    (b c : Tests n) (hb : ∀ x, ‖b x‖ ≤ 1) (h0 : 0 < ‖embed n b‖)
    (hs : ∀ x y, b x ≠ 0 → ‖x-y‖ < 1 → c y = 1)
    {G H : ℝ} (hg : 0 ≤ G) (hh : 0 ≤ H) (hl : ‖L‖ ≤ H)
    (h : ∀ (t : E n) (v : Tests n),
      (eLpNorm (fun x => b (x+t) * Op a v x) 2 volume).toReal ≤ G * ‖embed n v‖)
    (u : Tests n) :
    eLpNorm (Op a u) 2 volume ≤
      ENNReal.ofReal ((‖embed n c‖ / ‖embed n b‖ * (G+H) + H) * ‖embed n u‖) := by
  have mf : Measurable (rest a L u) :=
    (opContinuous ha u).measurable.sub (Lp.stronglyMeasurable _).measurable
  have hw := windowEstimate b.contDiff.continuous.measurable c.contDiff.continuous.measurable
    mf u.contDiff.continuous.measurable (A := ENNReal.ofReal (G+H)) ENNReal.ofReal_ne_top
    (fun t => by
      rw [eLpNorm_congr_ae (localRest ha he b c hs t u)]
      exact restBound ha L b hb hg hh hl t (inputCut c t u) (h t _))
  rw [testNorm b, testNorm c, testNorm u] at hw
  have hr : eLpNorm (rest a L u) 2 volume ≤
      ENNReal.ofReal (‖embed n c‖ / ‖embed n b‖ * (G+H) * ‖embed n u‖) := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h0).ne'
      ENNReal.ofReal_ne_top).mp
    refine hw.trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (add_nonneg hg hh),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    field_simp
  have hL := lpEstimate ((L.le_opNorm (embed n u)).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  have eq : Op a u = rest a L u + ⇑(L (embed n u)) := funext fun x =>
    (sub_add_cancel _ _).symm
  rw [eq]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hr hL)

private def bumpTest (b : ContDiffBump (0 : E n)) : Tests n :=
  ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp), Set.subset_univ _⟩

private lemma windows (n : ℕ) :
    ∃ b c : Tests n, (∀ x, ‖b x‖ ≤ 1) ∧ 0 < ‖embed n b‖ ∧
      ∀ x y, b x ≠ 0 → ‖x-y‖ < 1 → c y = 1 := by
  let B : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  let C : ContDiffBump (0 : E n) := ⟨3,4,by norm_num,by norm_num⟩
  refine ⟨bumpTest B,bumpTest C,?_,?_,?_⟩
  · intro x
    change ‖(B x : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg B.nonneg]
    exact B.le_one
  · apply norm_pos_iff.mpr
    intro h
    have he := embed_ae (bumpTest B)
    rw [h] at he
    have hz : ⇑(bumpTest B) = fun _ => 0 :=
      (Continuous.ae_eq_iff_eq volume (bumpTest B).contDiff.continuous continuous_const).mp
        (he.symm.trans (Lp.coeFn_zero ℂ 2 volume))
    have h0 : (B 0 : ℂ) = 0 := congrFun hz 0
    have h1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
    simp [h1] at h0
  · intro x y hx hy
    have h : x ∈ Function.support B := fun e => hx (by change (B x : ℂ) = 0; simp [e])
    rw [B.support_eq,Metric.mem_ball,dist_zero_right] at h
    change ‖x‖ < 2 at h
    change (C y : ℂ) = 1
    rw [C.one_of_mem_closedBall,Complex.ofReal_one]
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖y‖ ≤ 3
    have hle := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at hle
    linarith

/-- Average the localized estimates over translations. On each window the
difference between the operator and its far kernel only sees the enlarged
input window. The two window norms are fixed independently of the symbol. -/
theorem mapping : Expected.mapping := by
  intro n
  obtain ⟨b,c,hb,h0,hs⟩ := windows n
  obtain ⟨G,hG,hg⟩ := localized b
  obtain ⟨H,hH,hh⟩ := farMapping n
  let R := ‖embed n c‖ / ‖embed n b‖
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨F,C,hC,h⟩ := (((hG.add hH).scale hR).add hH)
  refine ⟨F,C,hC,?_⟩
  intro a ha
  obtain ⟨L,hl,he⟩ := hh a ha
  obtain ⟨hB,hbound⟩ := h a ha 0 trivial
  have hm := globalBound ha he b c hb h0 hs (hG.nonneg (a := a) ha (x := 0) trivial)
    (hH.nonneg (a := a) ha (x := 0) trivial) hl (hg a ha)
  have hu (u : Tests n) : MemLp (Op a u) 2 volume :=
    (hm u).trans_lt ENNReal.ofReal_lt_top
  have ht (u : Tests n) : (eLpNorm (Op a u) 2 volume).toReal ≤
      (R * (G a + H a) + H a) * ‖embed n u‖ := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm u)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hB (norm_nonneg _)))
  obtain ⟨T,hT,htest⟩ := extendTests ha hB hu ht
  exact ⟨T,hT.trans hbound,htest⟩

end JointExpansions.AN19.UniformMapping
