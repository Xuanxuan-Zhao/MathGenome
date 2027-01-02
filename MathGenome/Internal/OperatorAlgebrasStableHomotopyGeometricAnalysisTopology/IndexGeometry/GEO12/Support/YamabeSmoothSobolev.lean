import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeSmoothSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeMetricCalculus
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology NNReal ENNReal
namespace IndexGeometry.GEO12.YamabeSmoothSobolev
open Sobolev Geometry YamabeMetricCalculus
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} (g : RiemannianMetric M)
set_option maxHeartbeats 1000000

def energy (v : M → ℝ) (x : M) := g.g x (gradient g v x) (gradient g v x)

lemma energy_nn (v : M → ℝ) (x : M) : 0 ≤ energy g v x := by
  unfold energy
  by_cases h : gradient g v x = 0
  · simp [h]
  exact (g.positive x _ h).le

def critical (n : ℕ) : ℝ := 2 * n / (n - 2 : ℝ)
abbrev q (M : Manifold) := ENNReal.ofReal (critical M.dim / 2)

lemma critical_ge {n : ℕ} (hn : 3 ≤ n) : 2 ≤ critical n := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold critical
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma norm_sq {α V : Type} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} {f : α → V} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (fun x => ‖f x‖ ^ 2) p μ = eLpNorm f (p * 2) μ ^ 2 := by
  simpa using eLpNorm_norm_rpow (p := p) f hf (show (0:ℝ) < 2 by norm_num)

lemma euclidean (hn : 3 ≤ M.dim) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E M → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm (fun y => u y ^ 2) (q M) volume ≤
        C * eLpNorm (fun y => ‖fderiv ℝ u y‖ ^ 2) 1 volume := by
  have hp := critical_ge hn
  let p : ℝ≥0 := ⟨critical M.dim, by linarith⟩
  have hd : Module.finrank ℝ (E M) = M.dim := by simp [E]
  have he : (p : ℝ)⁻¹ = (↑(2:ℝ≥0) : ℝ)⁻¹ - (Module.finrank ℝ (E M) : ℝ)⁻¹ := by
    rw [hd]
    have : (3:ℝ) ≤ M.dim := by exact_mod_cast hn
    change (critical M.dim)⁻¹ = _
    simp only [critical, NNReal.coe_ofNat, inv_div]
    field_simp
  have hq : q M * 2 = (p : ℝ≥0∞) := by
    rw [q, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by linarith : 0 ≤ critical M.dim / 2),
      div_mul_cancel₀ _ (by norm_num)]
    exact ENNReal.ofReal_coe_nnreal (p := p)
  refine ⟨(↑(SNormLESNormFDerivOfEqConst ℝ (volume : Measure (E M)) 2) : ℝ≥0∞)^2,
    by finiteness, fun u hu hc => ?_⟩
  have H := eLpNorm_le_eLpNorm_fderiv_of_eq volume hu hc (by norm_num : (1:ℝ≥0) ≤ 2)
    (by omega) he
  rw [norm_sq (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable, one_mul,
    show (fun y => u y ^ 2) = (fun y => ‖u y‖ ^ 2) by ext; simp,
    norm_sq hu.continuous.aestronglyMeasurable, hq, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by simpa using H) _

lemma deriv_bound (x : M) (v : M → ℝ) (y : E M) (l : ℝ)
    (hell : ∀ w : E M, l * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (chartInverse g x y).mulVec w.ofLp)
    (hp : energy g v (ψ x y) =
      ∑ i, ∑ j, chartInverse g x y i j * partialAt x v y i * partialAt x v y j) :
    l * ‖fderiv ℝ (v ∘ ψ x) y‖ ^ 2 ≤ energy g v (ψ x y) := by
  let w := (InnerProductSpace.toDual ℝ (E M)).symm (fderiv ℝ (v ∘ ψ x) y)
  have hw (i : Fin M.dim) : w.ofLp i = partialAt x v y i := by
    rw [partialAt, ← InnerProductSpace.toDual_symm_apply, real_inner_comm,
      EuclideanSpace.inner_single_left, map_one, one_mul]
  have h := hell w
  rw [show ‖w‖ = ‖fderiv ℝ (v ∘ ψ x) y‖ from LinearIsometryEquiv.norm_map _ _] at h
  refine h.trans_eq ?_
  rw [hp]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hw]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

abbrev coord (x z : M) : E M := WithLp.toLp 2 (chart x z)

lemma compare (x : M) (μ : Measure M) {B : Set (E M)} (ho : IsOpen B)
    (ht : ∀ y ∈ B, y.ofLp ∈ (chart x).target)
    {l L : ℝ} (hρ : ∀ y ∈ B, l ≤ chartDensity g x y ∧ chartDensity g x y ≤ L)
    (hm : (μ.restrict (chart x).source).map (chart x) =
      (volume.restrict (chart x).target).withDensity
        (fun z => ENNReal.ofReal (chartDensity g x (WithLp.toLp 2 z))))
    (F : E M → ℝ) (hc : Continuous F) (hs : Function.support F ⊆ B)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    ENNReal.ofReal l ^ (1/p).toReal * eLpNorm F p volume ≤
      eLpNorm (F ∘ coord x) p (μ.restrict (chart x).source) ∧
    eLpNorm (F ∘ coord x) p (μ.restrict (chart x).source) ≤
      ENNReal.ofReal L ^ (1/p).toReal * eLpNorm F p volume := by
  let t : X M → E M := WithLp.toLp 2
  let A := t ⁻¹' B
  have mt : MeasurePreserving t volume volume := PiLp.volume_preserving_toLp _
  have ha : MeasurableSet A := mt.measurable ho.measurableSet
  have hat : A ⊆ (chart x).target := fun z hz => ht (t z) hz
  have hs' : Function.support (F ∘ t) ⊆ A := fun z hz => hs hz
  have hc' : Measurable (F ∘ t) := hc.measurable.comp mt.measurable
  have he : eLpNorm F p volume = eLpNorm (F ∘ t) p (volume.restrict A) := by
    rw [eLpNorm_restrict_eq_of_support_subset hc'.aestronglyMeasurable hs',
      ← eLpNorm_map_measure hc.aestronglyMeasurable mt.measurable.aemeasurable, mt.map_eq]
  have hchart : AEMeasurable (chart x) (μ.restrict (chart x).source) :=
    (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
  change _ ≤ eLpNorm ((F ∘ t) ∘ chart x) _ _ ∧ eLpNorm ((F ∘ t) ∘ chart x) _ _ ≤ _
  rw [he, ← eLpNorm_map_measure hc'.aestronglyMeasurable hchart, hm,
    ← eLpNorm_restrict_eq_of_support_subset (μ := Measure.withDensity _ _) hc'.aestronglyMeasurable hs',
    restrict_withDensity ha, Measure.restrict_restrict ha, inter_eq_self_of_subset_left hat]
  constructor
  · rw [← smul_eq_mul, ← eLpNorm_smul_measure_of_ne_top hp _ _ hc'.aestronglyMeasurable,
      ← withDensity_const]
    apply eLpNorm_mono_measure
    apply withDensity_mono
    filter_upwards [ae_restrict_mem ha] with z hz using ENNReal.ofReal_le_ofReal (hρ (t z) hz).1
  · apply eLpNorm_le_of_measure_le_smul
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem ha] with z hz using ENNReal.ofReal_le_ofReal (hρ (t z) hz).2

lemma cutoff {c : E M} (b : ContDiffBump c) {B : Set (E M)} (ho : IsOpen B)
    (hs : tsupport b ⊆ B) {l : ℝ} (hl : 0 < l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f e : E M → ℝ, ContDiffOn ℝ ∞ f B → (∀ y, 0 ≤ e y) →
      (∀ y ∈ B, l * ‖fderiv ℝ f y‖ ^ 2 ≤ e y) →
      let u := (b : E M → ℝ) * f
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      Function.support (fun y => u y ^ 2) ⊆ B ∧
      Function.support (fun y => ‖fderiv ℝ u y‖ ^ 2) ⊆ B ∧
      ∀ y, ‖fderiv ℝ u y‖ ^ 2 ≤ K * (f y ^ 2 + e y) := by
  have hb : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨D,hD⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv one_ne_zero)
  let K := 2 * (D^2 + l⁻¹)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun f e hf he hdf => ?_⟩
  let u := (b : E M → ℝ) * f
  have hu : tsupport u ⊆ B := tsupport_mul_subset_left.trans hs
  have hz (y : E M) (hy : y ∉ B) : u =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (mt (@hu y) hy)
  have hd (y : E M) (hy : y ∉ B) : fderiv ℝ u y = 0 :=
    fderiv_of_notMem_tsupport ℝ (mt (@hu y) hy)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun y => ?_), b.hasCompactSupport.mul_right,
    fun y h => ?_, fun y h => ?_, fun y => ?_⟩
  · by_cases hy : y ∈ B
    · exact hb.contDiffAt.mul ((hf.contDiffAt (ho.mem_nhds hy)).of_le (by simp))
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hz y hy)
  · by_contra hy
    exact h (by change u y ^ 2 = 0; rw [(hz y hy).eq_of_nhds]; simp)
  · by_contra hy
    exact h (by change ‖fderiv ℝ u y‖ ^ 2 = 0; rw [hd y hy]; simp)
  · change ‖fderiv ℝ u y‖ ^ 2 ≤ _
    by_cases hy : y ∈ B
    · have hf' := (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
      have h1 : ‖fderiv ℝ u y‖ ≤ ‖fderiv ℝ f y‖ + ‖f y‖ * D := by
        unfold u
        rw [fderiv_mul (hb.differentiable one_ne_zero y) hf']
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg b.nonneg]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) b.le_one)
          (mul_le_mul_of_nonneg_left (hD y) (norm_nonneg _))
      have h2 : ‖fderiv ℝ f y‖ ^ 2 ≤ l⁻¹ * e y := (le_inv_mul_iff₀ hl).mpr (hdf y hy)
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      have h3 := sq_nonneg (‖fderiv ℝ f y‖ - ‖f y‖ * D)
      unfold K
      rw [Real.norm_eq_abs] at h3 ⊢
      nlinarith [mul_nonneg (sq_nonneg D) (he y), mul_nonneg (inv_pos.mpr hl).le (sq_nonneg (f y)),
        congrArg (fun a : ℝ => a * D^2) (sq_abs (f y))]
    · rw [hd y hy, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hK (add_nonneg (sq_nonneg _) (he y))

lemma cover {μ : Measure M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (U : M → Set M) (ho : ∀ x, IsOpen (U x)) (s : Finset M)
    (hs : univ ⊆ ⋃ x ∈ s, U x) (v : M → ℝ) (hv : Continuous v) :
    eLpNorm (fun x => v x ^ 2) p μ ≤ ∑ x ∈ s,
      eLpNorm (fun z => v z ^ 2) p (μ.restrict (U x)) := by
  let f := fun x => (U x).indicator (fun z => v z ^ 2)
  have hn (x z : M) : 0 ≤ f x z := indicator_nonneg (fun _ _ => sq_nonneg _) _
  refine le_trans (b := eLpNorm (∑ x ∈ s, f x) p μ) (eLpNorm_mono (hv.pow 2).aestronglyMeasurable ?_) ?_
  · intro z
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp (hs (mem_univ z))
    rw [Finset.sum_apply, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => hn i z))]
    exact le_trans (by exact (indicator_of_mem hz (fun t => v t ^ 2)).symm.le)
      (Finset.single_le_sum (f := fun i => f i z) (fun i _ => hn i z) hx)
  · refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun x _ => ?_)
    exact (eLpNorm_indicator_eq_eLpNorm_restrict (ho x).measurableSet.nullMeasurableSet).le

lemma local_bound (hM : Closed M) (hc : ConnectedSpace M) (hn : 3 ≤ M.dim)
    {d : PositiveDensity M} (hd : d.value = volumeDensity g) (ν : DensityMeasure d) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ v : M → ℝ, ScalarOn M univ v →
        eLpNorm (fun z => v z ^ 2) (q M) (ν.μ.restrict U) ≤
          A * eLpNorm (fun z => v z ^ 2 + energy g v z) 1 ν.μ := by
  obtain ⟨_,hm,r,l,L,hr,hl,hL,ht,_,_,_,hρ,hell,hpair⟩ :=
    metricCoordinates M hM hc hn g d hd ν x
  let c := coord x x
  let B := ball c r
  let b : ContDiffBump c := ⟨r/4,r/2,by linarith,by linarith⟩
  have hs : tsupport b ⊆ B := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r/2 < r by linarith)
  have hco : ContinuousOn (coord x) (chart x).source :=
    (EuclideanSpace.equiv (Fin M.dim) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_extChartAt x)
  let U := (chart x).source ∩ coord x ⁻¹' ball c b.rIn
  have ho : IsOpen U := hco.isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  obtain ⟨K,hK,hcut⟩ := cutoff b isOpen_ball hs hl
  obtain ⟨C,hC,hSob⟩ := euclidean hn
  let W := ENNReal.ofReal L ^ (1/q M).toReal
  have hw : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hl' : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
  refine ⟨U,ho,⟨mem_extChartAt_source x,mem_ball_self b.rIn_pos⟩,
    W * (C * ((ENNReal.ofReal l)⁻¹ * ‖K‖ₑ)), by finiteness, fun v hv => ?_⟩
  let f := v ∘ ψ x
  have hf : ContDiffOn ℝ ∞ f B := pull_smooth ht (hv.mono (subset_univ _))
  let u := (b : E M → ℝ) * f
  obtain ⟨hu,hu',hsu,hsd,hdu⟩ := hcut f (energy g v ∘ ψ x) hf
    (fun _ => energy_nn _ _ _) (fun y hy => deriv_bound g x v y l
      (fun w => ((hell y hy).2 w).1) (hpair v v hv hv y hy))
  let F := fun y => u y ^ 2
  let D := fun y => ‖fderiv ℝ u y‖ ^ 2
  have hD : Continuous D := (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hcmp := compare g x ν.μ isOpen_ball ht hρ hm
  have hF := (hcmp F (hu.continuous.pow 2) hsu (q M) ENNReal.ofReal_ne_top).2
  have hD' := (hcmp D hD hsd 1 ENNReal.one_ne_top).1
  rw [div_one, ENNReal.toReal_one, ENNReal.rpow_one] at hD'
  have hi (z : M) (hz : z ∈ (chart x).source) : ψ x (coord x z) = z := (chart x).left_inv hz
  have he : (fun z => v z ^ 2) =ᵐ[ν.μ.restrict U] F ∘ coord x := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    change v z ^ 2 = (b (coord x z) * v (ψ x (coord x z))) ^ 2
    rw [hi z hz.1, b.one_of_mem_closedBall (ball_subset_closedBall hz.2), one_mul]
  let a := fun z => v z ^ 2 + energy g v z
  have hda : eLpNorm (D ∘ coord x) 1 (ν.μ.restrict (chart x).source) ≤
      ‖K‖ₑ * eLpNorm a 1 ν.μ := by
    rw [← eLpNorm_const_smul]
    refine le_trans (b := eLpNorm (K • a) 1 (ν.μ.restrict (chart x).source)) ?_
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hm' := (isOpen_extChartAt_source (I := M.model) x).measurableSet
    apply eLpNorm_mono_ae_real ((hD.comp_continuousOn hco).aestronglyMeasurable hm')
    filter_upwards [ae_restrict_mem hm'] with z hz
    rw [Function.comp_apply, Real.norm_of_nonneg (show 0 ≤ D _ from sq_nonneg _)]
    have h := hdu (coord x z)
    simp only [f, Function.comp_apply, hi z hz] at h
    exact h
  rw [eLpNorm_congr_ae he, mul_assoc W, mul_assoc C, mul_assoc (ENNReal.ofReal l)⁻¹]
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
    (hF.trans (mul_le_mul_right ?_ W))
  refine (hSob u hu hu').trans (mul_le_mul_right ?_ C)
  exact (ENNReal.mul_le_iff_le_inv hl' ENNReal.ofReal_ne_top).mp (hD'.trans hda)

theorem smoothSobolev : smoothSobolevType := by
  intro M hM hc hn g d hd ν hfin
  letI : CompactSpace M := hM.1
  choose U ho hx h using local_bound g hM hc hn hd ν
  choose A hA hb using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun z _ => mem_iUnion.mpr ⟨z,hx z⟩)
  let C := ∑ x ∈ s, A x
  have ht : C ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun x _ => hA x)
  have hC : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    exact (ENNReal.ofReal_toReal ht).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  have hq : 1 ≤ q M := by
    rw [q, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [critical_ge hn])
  refine ⟨C.toReal + 1, by positivity, fun v hv => ?_⟩
  have hvc : Continuous v := continuousOn_univ.mp hv.continuousOn
  have he : Continuous (energy g v) :=
    continuousOn_univ.mp (gradientCalculus M hM hc hn g v v hv hv).1.continuousOn
  have hei : Integrable (energy g v) ν.μ :=
    he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvi : Integrable (fun x => v x ^ 2) ν.μ :=
    (hvc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hvc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), hei, ?_⟩
  let a := fun z => v z ^ 2 + energy g v z
  have ha (z) : 0 ≤ a z := add_nonneg (sq_nonneg _) (energy_nn _ _ _)
  have hi : eLpNorm a 1 ν.μ = ENNReal.ofReal
      ((∫ x, v x ^ 2 ∂ν.μ) + ∫ x, energy g v x ∂ν.μ) := by
    have hai : Integrable a ν.μ := hvi.add hei
    rw [← integral_add hvi hei, ofReal_integral_eq_lintegral_ofReal hai (Eventually.of_forall ha),
      eLpNorm_one_eq_lintegral_enorm hai.aestronglyMeasurable]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, Real.norm_of_nonneg (ha z)]
  refine (cover (μ := ν.μ) hq U ho s hs v hvc).trans
    ((Finset.sum_le_sum (fun i _ => hb i v hv)).trans ?_)
  rw [← Finset.sum_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal + 1)]
  exact mul_le_mul' hC hi.le

end IndexGeometry.GEO12.YamabeSmoothSobolev
