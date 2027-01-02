import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeChartEquation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticHolder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGraphApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeScalarSmooth

noncomputable section
open MeasureTheory Set Filter P201Specs P201Specs.Elliptic
open scoped ContDiff Topology ENNReal
namespace IndexGeometry.GEO12.YamabeChartEquation
open Sobolev EllipticHolder YamabeRegular YamabeMetricCalculus
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {n : ℕ} {Ω : Domain n}
set_option maxHeartbeats 900000

def drift (ρ : Space n → ℝ) (a : Principal n) (y : Space n) : Space n :=
  WithLp.toLp 2 fun j => (∑ i, firstPartial (fun z => ρ z * a z i j) i y) / ρ y

lemma drift_smooth {ρ : Space n → ℝ} {a : Principal n}
    (hr : ContDiffOn ℝ ∞ ρ Ω) (hp : ∀ y ∈ Ω, 0 < ρ y)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω) (j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => drift ρ a y j) Ω := by
  refine ContDiffOn.div (ContDiffOn.sum fun i _ => ?_) hr (fun y hy => (hp y hy).ne')
  exact ((hr.mul (ha i j)).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const

lemma elliptic_drift {a : Principal n} {b : Space n → Space n}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω)
    {l : ℝ} (hl : 0 < l) (he : ∀ y ∈ Ω, (a y).IsSymm ∧ ∀ v : Space n,
      l * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (a y).mulVec v.ofLp) :
    EllipticCoefficients Ω a b 0 := by
  refine ⟨?_, ?_, continuousOn_const, fun y hy i j => (he y hy).1.apply j i,
    l,hl,fun y hy v => ?_⟩
  · exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (ha i j).continuousOn
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => (hb i).continuousOn)
  · apply (he y hy).2 v |>.trans
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring)

/-- With φ = ρw, the terms differentiating ρa cancel the first-order part. -/
lemma flux_identity {ρ : Space n → ℝ} {a : Principal n}
    (hr : ContDiffOn ℝ ∞ ρ Ω) (hp : ∀ y ∈ Ω, 0 < ρ y)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (φ w : Test ℝ Ω) (hw : ∀ y ∈ Ω, φ y = ρ y * w y)
    (v : Space n → ℝ) (y : Space n) (hy : y ∈ Ω) :
    (∑ i, ∑ j, firstPartial v j y *
      firstPartial (fun z => a z i j * φ z) i y) +
    (∑ j, -drift ρ a y j * firstPartial v j y * φ y) =
    ρ y * ∑ i, ∑ j, a y i j * firstPartial v j y * firstPartial w i y := by
  have h (i j : Fin n) : firstPartial (fun z => a z i j * φ z) i y =
      ρ y * a y i j * firstPartial w i y + w y *
        firstPartial (fun z => ρ z * a z i j) i y := by
    have eq : (fun z => a z i j * φ z) =ᶠ[𝓝 y] fun z => ρ z * a z i j * w z := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      rw [hw z hz]; ring
    unfold firstPartial
    rw [eq.fderiv_eq, fderiv_fun_mul
      (((hr.mul (ha i j)).contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by simp))
      (w.contDiff.differentiable (by simp) y)]
    simp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j =>
    ρ y * (a y i j * firstPartial v j y * firstPartial w i y))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ + -((∑ i, firstPartial (fun z => ρ z * a z i j) i y) / ρ y) * _ * φ y = _
  rw [hw y hy]
  have hn := (hp y hy).ne'
  rw [show ∀ t s : ℝ, -(t / ρ y) * s * (ρ y * w y) = -(s * (w y * t)) from
    fun t s => by field_simp]
  simp only [h, mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_neg_cancel_right]
  exact Finset.sum_congr rfl fun i _ => by ring
open Support.EllipticHolder
variable {n : ℕ} {Ω : Domain n} {u f : Space n → ℝ}

private theorem deriv_pair (hu : ContinuousOn u Ω) (φ : Test ℝ Ω) (i : Fin n) :
    distributionDerivative {i} (regularDistribution Ω u) φ =
      -(∫ x, u x * firstPartial φ i x) := by
  rw [InteriorLp.Frame.derivativeTest,
    P201.Weyl.regular_apply Ω u (hu.locallyIntegrableOn Ω.isOpen.measurableSet)]
  simp only [P102.U4.testPartialWord_coe, P102.U4.partialWord]
  rfl

private theorem reg_first (hu : ContDiffOn ℝ 1 u Ω) (i : Fin n) :
    distributionDerivative {i} (regularDistribution Ω u) =
      regularDistribution Ω (firstPartial u i) := by
  ext φ
  rw [deriv_pair hu.continuousOn, ibp hu φ.contDiff φ.hasCompactSupport φ.tsupport_subset,
    neg_neg, P201.Weyl.regular_apply Ω _ ((partial_cont hu i).locallyIntegrableOn
      Ω.isOpen.measurableSet)]

private theorem second_pair (hu : ContDiffOn ℝ 1 u Ω) (φ : Test ℝ Ω)
    (a : SmoothCoefficient ℝ Ω) (i j : Fin n) :
    distributionMultiply a (distributionDerivative {i,j} (regularDistribution Ω u)) φ =
      -(∫ x, firstPartial u j x * firstPartial (fun y => a.val y * φ y) i x) := by
  have eq : distributionDerivative {i,j} (regularDistribution Ω u) =
      distributionDerivative {i} (distributionDerivative {j} (regularDistribution Ω u)) :=
    P102.U4.derivative_add n ℝ Ω {i} {j} _
  rw [eq, reg_first hu]
  change distributionDerivative {i} _ (P102.U4.testMultiplier a φ) = _
  rw [deriv_pair (partial_cont hu j)]
  have h : (P102.U4.testMultiplier a φ : Space n → ℝ) = fun y => a.val y * φ y :=
    funext (P102.U4.testMultiplier_apply a φ)
  rw [h]

private theorem drift_pair (hu : ContDiffOn ℝ 1 u Ω) (φ : Test ℝ Ω)
    (b : SmoothCoefficient ℝ Ω) (i : Fin n) :
    distributionMultiply b (distributionDerivative {i} (regularDistribution Ω u)) φ =
      ∫ x, b.val x * firstPartial u i x * φ x := by
  rw [reg_first hu]
  change regularDistribution Ω _ (P102.U4.testMultiplier b φ) = _
  rw [P201.Weyl.regular_apply Ω _ ((partial_cont hu i).locallyIntegrableOn
      Ω.isOpen.measurableSet)]
  simp only [P102.U4.testMultiplier_apply, mul_assoc, mul_left_comm]

lemma test_zero_outside (φ : Test ℝ Ω) {y : Space n} (hy : y ∉ Ω) :
    φ y = 0 ∧ ∀ i, firstPartial φ i y = 0 := by
  have ht : y ∉ tsupport φ := fun h => hy (φ.tsupport_subset h)
  exact ⟨image_eq_zero_of_notMem_tsupport ht, fun i =>
    image_eq_zero_of_notMem_tsupport (fun h => ht (tsupport_fderiv_apply_subset ℝ _ h))⟩

lemma smooth_action {ρ : Space n → ℝ} {a : Principal n}
    (hr : ContDiffOn ℝ ∞ ρ Ω) (hp : ∀ y ∈ Ω, 0 < ρ y)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (φ w : Test ℝ Ω) (hw : ∀ y ∈ Ω, φ y = ρ y * w y)
    {v : Space n → ℝ} (hv : ContDiffOn ℝ 1 v Ω) :
    (laplaceSystem a (drift ρ a) ha (drift_smooth hr hp ha)).derivativePart
      (fun _ => regularDistribution Ω v) 0 φ =
      ∫ y in (Ω : Set (Space n)), ρ y * ∑ i, ∑ j,
        a y i j * firstPartial v j y * firstPartial w i y := by
  let A (i j : Fin n) := fun y => firstPartial v j y *
      firstPartial (fun z => a z i j * φ z) i y
  let B (j : Fin n) := fun y => -drift ρ a y j * firstPartial v j y * φ y
  have hA (i j : Fin n) : Integrable (A i j) := by
    let t := P102.U4.testMultiplier (⟨_,ha i j⟩ : SmoothCoefficient ℝ Ω) φ
    have eq : (fun z => a z i j * φ z) = ⇑t := funext fun z =>
      (P102.U4.testMultiplier_apply (⟨_,ha i j⟩ : SmoothCoefficient ℝ Ω) φ z).symm
    unfold A
    rw [eq]
    exact integrable_partial_test (partial_cont hv j) t.contDiff t.hasCompactSupport
      t.tsupport_subset i
  have hB (j : Fin n) : Integrable (B j) :=
    integrable_test_product (((drift_smooth hr hp ha j).continuousOn.neg).mul
      (partial_cont hv j)) φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset
  simp only [InteriorLp.System.derivativePart, Fin.sum_univ_one, add_apply,
    neg_apply, sum_apply, second_pair hv, drift_pair hv, Finset.sum_neg_distrib, neg_neg]
  change (∑ i, ∑ j, ∫ y, A i j y) + (∑ j, ∫ y, B j y) = _
  have hsum (i : Fin n) := integrable_finsetSum Finset.univ fun j _ => hA i j
  simp_rw [← integral_finsetSum Finset.univ (fun j _ => hB j)]
  have eq (i : Fin n) : (∑ j, ∫ y, A i j y) = ∫ y, ∑ j, A i j y :=
    (integral_finsetSum Finset.univ fun j _ => hA i j).symm
  simp_rw [eq]
  rw [← integral_finsetSum Finset.univ (fun i _ => hsum i),
    ← integral_add (integrable_finsetSum Finset.univ fun i _ => hsum i)
      (integrable_finsetSum Finset.univ fun j _ => hB j)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Space n))) (by
    intro y hy
    have hz (i j : Fin n) : A i j y = 0 := by
      let t := P102.U4.testMultiplier (⟨_,ha i j⟩ : SmoothCoefficient ℝ Ω) φ
      have he : (fun z => a z i j * φ z) = ⇑t := funext fun z =>
        (P102.U4.testMultiplier_apply (⟨_,ha i j⟩ : SmoothCoefficient ℝ Ω) φ z).symm
      unfold A
      rw [he,(test_zero_outside t hy).2,mul_zero]
    simp [hz,B,(test_zero_outside φ hy).1])]
  exact setIntegral_congr_fun Ω.isOpen.measurableSet (flux_identity hr hp ha φ w hw v)

open YamabeSmoothSobolev
open scoped _root_.Manifold
variable {M : Manifold} {x : M} {D : Domain M.dim}

def patch (x : M) (D : Domain M.dim) := coord x ⁻¹' (D : Set _) ∩ (chart x).source

lemma inverse_cont (ht : ∀ y ∈ D, y.ofLp ∈ (chart x).target) :
    ContinuousOn (ψ x) D :=
  (continuousOn_extChartAt_symm x).comp
    (EuclideanSpace.equiv (Fin M.dim) ℝ).continuous.continuousOn ht

/-- The image of the test support is closed in M and contained in the patch. -/
lemma extend_test (ht : ∀ y ∈ D, y.ofLp ∈ (chart x).target) (w : Test ℝ D) :
    ∃ W : M → ℝ, ScalarOn M univ W ∧ EqOn (W ∘ ψ x) w D ∧
      ∀ z ∉ patch x D, W =ᶠ[𝓝 z] fun _ => 0 := by
  classical
  let W := (chart x).source.indicator (⇑w ∘ coord x)
  let K := ψ x '' tsupport w
  have hk : IsClosed K :=
    (w.hasCompactSupport.image_of_continuousOn
      ((inverse_cont ht).mono w.tsupport_subset)).isClosed
  have hs : K ⊆ patch x D := by
    rintro _ ⟨y,hy,rfl⟩
    have h := ht y (w.tsupport_subset hy)
    have e : coord x (ψ x y) = y := congrArg (WithLp.toLp 2) ((chart x).right_inv h)
    exact ⟨show coord x (ψ x y) ∈ D from e.symm ▸ w.tsupport_subset hy, (chart x).map_target h⟩
  have hz (z : M) (h : z ∉ patch x D) : W =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hk.isOpen_compl.mem_nhds (show z ∉ K from mt (@hs z) h)] with t ht'
    by_cases ht : t ∈ (chart x).source
    · rw [show W t = w (coord x t) from indicator_of_mem ht _]
      exact image_eq_zero_of_notMem_tsupport fun hh =>
        ht' ⟨coord x t,hh,(chart x).left_inv ht⟩
    · exact indicator_of_notMem ht _
  refine ⟨W,?_,?_,hz⟩
  · intro z _
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : z ∈ (chart x).source
    · have h1 : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (chart x) (chart x).source :=
        (contMDiffOn_extChartAt (I := M.model) (x := x) (n := ∞)).mono
          (by unfold chart; rw [extChartAt_source])
      have h2 : ContMDiffOn M.model 𝓘(ℝ, E M) ∞ (coord x) (chart x).source :=
        (EuclideanSpace.equiv (Fin M.dim) ℝ).symm.contDiff.contMDiff.comp_contMDiffOn h1
      have hn := (isOpen_extChartAt_source (I := M.model) x).mem_nhds h
      apply (w.contDiff.contMDiff.comp_contMDiffOn h2 |>.contMDiffAt hn).congr_of_eventuallyEq
      filter_upwards [hn] with t ht using indicator_of_mem ht _
    · exact contMDiffAt_const.congr_of_eventuallyEq (hz z (fun hh => h hh.2))
  · intro y hy
    have h := ht y hy
    change W (ψ x y) = _
    rw [show W (ψ x y) = w (coord x (ψ x y)) from indicator_of_mem ((chart x).map_target h) _]
    exact congrArg w (congrArg (WithLp.toLp 2) ((chart x).right_inv h))

def weighted (D : Domain n) (ρ : Space n → ℝ) :=
  (volume.restrict (D : Set (Space n))).withDensity (fun y => ENNReal.ofReal (ρ y))

/-- Change coordinates on the patch, including the Euclidean change of norm. -/
lemma patch_map {μ : Measure M} {g : RiemannianMetric M}
    (ht : ∀ y ∈ D, y.ofLp ∈ (chart x).target)
    (hr : ContinuousOn (chartDensity g x) D)
    (hm : (μ.restrict (chart x).source).map (chart x) =
      (volume.restrict (chart x).target).withDensity
        (fun z => ENNReal.ofReal (chartDensity g x (WithLp.toLp 2 z)))) :
    (weighted D (chartDensity g x)).map (ψ x) = μ.restrict (patch x D) := by
  let t : X M → E M := WithLp.toLp 2
  let A := t ⁻¹' (D : Set _)
  have mt : MeasurePreserving t volume volume := PiLp.volume_preserving_toLp _
  have ha : MeasurableSet A := mt.measurable D.isOpen.measurableSet
  have hat : A ⊆ (chart x).target := fun z hz => ht (t z) hz
  have hc : AEMeasurable (chart x) (μ.restrict (chart x).source) :=
    (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
  have hco : AEMeasurable (coord x) (μ.restrict (chart x).source) :=
    mt.measurable.comp_aemeasurable hc
  have hmap : (μ.restrict (patch x D)).map (coord x) = weighted D (chartDensity g x) := by
    have eq : μ.restrict (patch x D) = (μ.restrict (chart x).source).restrict ((chart x) ⁻¹' A) := by
      rw [Measure.restrict_restrict' (isOpen_extChartAt_source x).measurableSet]
      rfl
    rw [eq]
    change Measure.map (t ∘ chart x) _ = _
    rw [← AEMeasurable.map_map_of_aemeasurable mt.measurable.aemeasurable
      (hc.mono_measure Measure.restrict_le_self),
      ← Measure.restrict_map_of_aemeasurable hc ha, hm, restrict_withDensity ha,
      Measure.restrict_restrict ha, inter_eq_self_of_subset_left hat]
    ext s hs
    rw [Measure.map_apply mt.measurable hs, withDensity_apply _ (mt.measurable hs),
      weighted, withDensity_apply _ hs]
    have mp := (mt.restrict_preimage D.isOpen.measurableSet).restrict_preimage hs
    have hf := (hr.aemeasurable (μ := volume) D.isOpen.measurableSet).ennreal_ofReal
    exact (lintegral_map' (hf.mono_measure Measure.restrict_le_self |>.mono_ac
      (Measure.absolutelyContinuous_of_le mp.map_eq.le)) mt.measurable.aemeasurable).symm.trans
        (by rw [mp.map_eq])
  have hi : AEMeasurable (ψ x) (weighted D (chartDensity g x)) :=
    ((inverse_cont ht).aemeasurable D.isOpen.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← hmap] at hi ⊢
  have hle : μ.restrict (patch x D) ≤ μ.restrict (chart x).source :=
    Measure.restrict_mono inter_subset_right le_rfl
  rw [AEMeasurable.map_map_of_aemeasurable hi (hco.mono_measure hle)]
  refine Eq.trans ?_ Measure.map_id
  apply Measure.map_congr
  filter_upwards [(Measure.absolutelyContinuous_of_le hle).ae_le
    (ae_restrict_mem (isOpen_extChartAt_source (I := M.model) x).measurableSet)]
    with z hz using (chart x).left_inv hz

structure Transport (μ : Measure M) (x : M) (D : Domain M.dim) (ρ : E M → ℝ) : Prop where
  target : ∀ y ∈ D, y.ofLp ∈ (chart x).target
  cont : ContinuousOn ρ D
  lower : ∃ l : ℝ, 0 < l ∧ ∀ y ∈ D, l ≤ ρ y
  push : (weighted D ρ).map (ψ x) = μ.restrict (patch x D)

variable {μ : Measure M} {ρ : E M → ℝ}

namespace Transport
variable (h : Transport μ x D ρ)
include h

lemma meas : AEMeasurable (ψ x) (weighted D ρ) :=
  ((inverse_cont h.target).aemeasurable D.isOpen.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

lemma compare : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict (D : Set (Space M.dim)) ≤
    c • weighted D ρ := by
  obtain ⟨l,hl,hb⟩ := h.lower
  have h0 := (ENNReal.ofReal_pos.mpr hl).ne'
  have hh : ENNReal.ofReal l • volume.restrict (D : Set (Space M.dim)) ≤ weighted D ρ := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (hb y hy)
  refine ⟨_, ENNReal.inv_ne_top.mpr h0, fun s => ?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  have ht := mul_le_mul_right (hh s) (ENNReal.ofReal l)⁻¹
  rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,one_mul] at ht
  exact ht

lemma ae {P : M → Prop} (hP : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ y ∂volume.restrict (D : Set (Space M.dim)), P (ψ x y) := by
  obtain ⟨c,_,hc⟩ := h.compare
  have he : ∀ᵐ z ∂(weighted D ρ).map (ψ x), P z := by
    rw [h.push]
    exact ae_restrict_of_ae hP
  exact (Measure.absolutelyContinuous_of_le hc).ae_le
    (Measure.ae_smul_measure (ae_of_ae_map h.meas he) _)

lemma pull {F : M → ℝ} (hf : Integrable F μ) :
    IntegrableOn (F ∘ ψ x) (D : Set (Space M.dim)) := by
  have hi := hf.restrict (s := patch x D)
  rw [← h.push] at hi
  obtain ⟨c,hc,hle⟩ := h.compare
  exact (((integrable_map_measure hi.aestronglyMeasurable h.meas).mp hi).smul_measure hc).mono_measure hle

lemma integrate {F : M → ℝ} (hf : Integrable F μ) (hz : ∀ z ∉ patch x D, F z = 0) :
    (∫ z, F z ∂μ) = ∫ y in (D : Set (Space M.dim)), ρ y * F (ψ x y) := by
  have hi := hf.restrict (s := patch x D)
  rw [← h.push] at hi
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← h.push,
    integral_map h.meas hi.aestronglyMeasurable, weighted,
    integral_withDensity_eq_integral_toReal_smul₀
      (h.cont.aemeasurable D.isOpen.measurableSet).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨_,hl,hb⟩ := h.lower
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro y hy
  dsimp only
  rw [ENNReal.toReal_ofReal (hl.le.trans (hb y hy)), smul_eq_mul]

lemma converge {v : ℕ → M → ℝ} {u B : M → ℝ}
    (hu : Integrable u μ) (hv : ∀ i, Integrable (v i) μ) (hb : Integrable B μ)
    (ht : ∀ᵐ z ∂μ, (∀ i, ‖v i z‖ ≤ B z) ∧ Tendsto (fun i => v i z) atTop (𝓝 (u z)))
    (φ : Test ℝ D) :
    Tendsto (fun i => regularDistribution D (v i ∘ ψ x) φ) atTop
      (𝓝 (regularDistribution D (u ∘ ψ x) φ)) := by
  have eq {f : M → ℝ} (hf : Integrable f μ) :
      regularDistribution D (f ∘ ψ x) φ =
      ∫ y in (D : Set (Space M.dim)), f (ψ x y) * φ y := by
    rw [P201.Weyl.regular_apply D _ (h.pull hf).locallyIntegrableOn]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [(test_zero_outside φ hy).1,mul_zero]).symm
  simp_rw [eq hu,fun i => eq (hv i)]
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous
    φ.contDiff.continuous
  apply tendsto_integral_of_dominated_convergence (fun y => ‖B (ψ x y)‖ * C)
  · exact fun i => (h.pull (hv i)).aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable
  · exact (h.pull hb).norm.mul_const C
  · intro i
    filter_upwards [h.ae ht] with y hy
    rw [norm_mul]
    exact mul_le_mul ((hy.1 i).trans (le_abs_self _)) (hC y) (norm_nonneg _) (norm_nonneg _)
  · filter_upwards [h.ae ht] with y hy
    exact hy.2.mul tendsto_const_nhds
end Transport

lemma action_limit (L : InteriorLp.System Ω 1)
    {T : ℕ → Distribution ℝ Ω} {U : Distribution ℝ Ω}
    (h : ∀ φ : Test ℝ Ω, Tendsto (fun m => T m φ) atTop (𝓝 (U φ))) (φ : Test ℝ Ω) :
    Tendsto (fun m => L.derivativePart (fun _ => T m) 0 φ) atTop
      (𝓝 (L.derivativePart (fun _ => U) 0 φ)) := by
  have h1 (i : Fin n) (w : Test ℝ Ω) :
      Tendsto (fun m => distributionDerivative {i} (T m) w) atTop
        (𝓝 (distributionDerivative {i} U w)) := by
    simp_rw [InteriorLp.Frame.derivativeTest]
    exact (h _).neg
  simp only [InteriorLp.System.derivativePart, Fin.sum_univ_one, add_apply, neg_apply, sum_apply]
  apply Tendsto.add
  · apply Tendsto.neg
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have eq (S : Distribution ℝ Ω) :
        distributionMultiply (L.a i j) (distributionDerivative {i,j} S) φ =
          -distributionDerivative {j} S (P102.U4.testPartialWord Ω [i]
            (P102.U4.testMultiplier (L.a i j) φ)) := by
      rw [show distributionDerivative {i,j} S =
        distributionDerivative {i} (distributionDerivative {j} S) from
          P102.U4.derivative_add n ℝ Ω {i} {j} _]
      exact InteriorLp.Frame.derivativeTest _ _ _
    simp_rw [eq]
    exact (h1 _ _).neg
  · exact tendsto_finsetSum _ fun i _ => h1 i (P102.U4.testMultiplier (L.b 0 0 i) φ)

theorem summable_majorant {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : ∑' j, eLpNorm (f j) p μ ≠ ⊤) :
    ∃ B : X → ℝ, MemLp B p μ ∧ ∀ᵐ x ∂μ, (∀ j, ‖f j x‖ ≤ B x) ∧
      Tendsto (fun j => f j x) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hf (i : ℕ) : MemLp (f i) p μ :=
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun i => eLpNorm (f i) p μ) i) hs.lt_top
  let F (i : ℕ) := (hf i).norm.toLp (fun x => ‖f i x‖)
  have hF : ∑' j, ‖F j‖ₑ ≠ ⊤ := by
    have hnorm (j : ℕ) : ‖F j‖ₑ = eLpNorm (f j) p μ := by
      rw [show F j = (hf j).norm.toLp _ from rfl,Lp.enorm_toLp]
      exact eLpNorm_norm _ (hf j).aestronglyMeasurable
    simpa only [hnorm] using hs
  refine ⟨⇑(∑' j, F j), Lp.memLp _, ?_⟩
  have he : ∀ᵐ x ∂μ, ∀ j, F j x = ‖f j x‖ :=
    ae_all_iff.mpr fun j => (hf j).norm.coeFn_toLp
  filter_upwards [he,Lp.hasSum_coeFn_tsum hF] with x hx h
  simp only [hx] at h
  exact ⟨fun i => (h.summable.le_tsum i (fun j _ => norm_nonneg _)).trans_eq h.tsum_eq, tendsto_zero_iff_norm_tendsto_zero.mpr
    h.summable.tendsto_atTop_zero⟩

open Geometry YamabeGraphApproximation YamabeScalarSmooth

lemma metric_cs (g : RiemannianMetric M) (z : M) (a b : Tangent M z) :
    ‖g.g z a b‖ ≤ Real.sqrt (g.g z a a) * Real.sqrt (g.g z b b) := by
  have nn (v : Tangent M z) : 0 ≤ g.g z v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (g.positive z _ hv).le
  rw [← Real.sqrt_mul (nn a)]
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  by_cases ha : a = 0
  · simp [ha]
  have hp := g.positive z a ha
  have h := nn ((-(g.g z a b) / g.g z a a) • a + b)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    g.symm z b a] at h
  field_simp at h
  nlinarith

lemma compact_integrable [CompactSpace M] [IsFiniteMeasure μ] {f : M → ℝ}
    (hf : ScalarOn M univ f) : Integrable f μ :=
  (continuousOn_univ.mp hf.continuousOn).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma compact_mul [CompactSpace M] {f W : M → ℝ}
    (hf : Integrable f μ) (hW : ScalarOn M univ W) :
    Integrable (fun z => f z * W z) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hW.continuousOn
  exact hf.mul_bdd (continuousOn_univ.mp hW.continuousOn).aestronglyMeasurable
    (.of_forall fun z => hC z trivial)

def pairingWith (g : RiemannianMetric M) (G : TangentField M) (W : M → ℝ) (z : M) :=
  g.g z (G z) (gradient g W z)

/-- A single sequence controls both distributional testing of the values and
weak testing of the gradients. Measurability of the pairing follows by taking limits. -/
lemma graph_limit (hM : Closed M) (hc : ConnectedSpace M) (hn : 3 ≤ M.dim)
    (g : RiemannianMetric M) {d : PositiveDensity M} (hd : d.value = volumeDensity g)
    (ν : DensityMeasure d) [IsFiniteMeasure ν.μ] {u : M → ℝ} {G : TangentField M}
    (hu : HasH1Gradient g ν u G) {W : M → ℝ} (hW : ScalarOn M univ W) :
    Integrable (pairingWith g G W) ν.μ ∧
    ∃ (v : ℕ → M → ℝ) (B : M → ℝ), (∀ i, ScalarOn M univ (v i)) ∧ Integrable B ν.μ ∧
      (∀ᵐ z ∂ν.μ, (∀ i, ‖v i z‖ ≤ B z) ∧ Tendsto (fun i => v i z) atTop (𝓝 (u z))) ∧
      Tendsto (fun i => ∫ z, pairingWith g (gradient g (v i)) W z ∂ν.μ) atTop
        (𝓝 (∫ z, pairingWith g G W z ∂ν.μ)) := by
  let : CompactSpace M := hM.1
  obtain ⟨v,e,hv,he,_,_,_,h1,h2⟩ := fastApproximation M hM hc hn g d hd ν inferInstance u G hu
  have hp : 1 ≤ ENNReal.ofReal (critical M.dim) := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ critical M.dim by linarith [critical_ge hn])
  obtain ⟨A,hA,ha⟩ := summable_majorant hp h1
  obtain ⟨B,hB,hb⟩ := summable_majorant (by norm_num : (1:ℝ≥0∞) ≤ 2) h2
  let P := fun i => pairingWith g (gradient g (v i)) W
  let Q := pairingWith g G W
  let L := fun z => Real.sqrt (energy g W z)
  have hL : MemLp L 2 ν.μ :=
    (continuousOn_univ.mp (gradientCalculus M hM hc hn g W W hW hW).1.continuousOn).sqrt.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm (i) : AEStronglyMeasurable (P i) ν.μ :=
    (compact_integrable (μ := ν.μ) (gradientCalculus M hM hc hn g (v i) W (hv i) hW).1).aestronglyMeasurable
  have diff (i) (z : M) : ‖P i z - Q z‖ ≤
      Real.sqrt (g.g z (G z - gradient g (v i) z) (G z - gradient g (v i) z)) * L z := by
    rw [norm_sub_rev]
    simpa only [P,Q,L,energy,pairingWith,map_sub, LinearMap.sub_apply] using
      metric_cs g z (G z - gradient g (v i) z) (gradient g W z)
  have ht : ∀ᵐ z ∂ν.μ, Tendsto (fun i => P i z) atTop (𝓝 (Q z)) := by
    filter_upwards [hb] with z hz
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => diff i z)
      (by simpa using hz.2.mul_const (L z))
  have hi : Integrable Q ν.μ := by
    apply (hu.2.1.integrable_mul hL).mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht)
    exact .of_forall fun z => metric_cs g z _ _
  refine ⟨hi,v,fun z => ‖u z‖ + A z,hv,
    (hu.1.integrable (by norm_num)).norm.add (hA.integrable hp),?_,?_⟩
  · filter_upwards [ha] with z hz
    have eq (i) : (v i z - u z) / e i * e i = v i z - u z :=
      div_mul_cancel₀ _ (he i).1.ne'
    constructor
    · intro i
      apply (norm_le_norm_sub_add (v i z) (u z)).trans
      rw [add_comm, ← eq, norm_mul, Real.norm_of_nonneg (he i).1.le]
      exact add_le_add le_rfl ((mul_le_of_le_one_right (norm_nonneg _) (he i).2).trans (hz.1 i))
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (show Tendsto (fun i => ‖(v i z - u z) / e i‖) atTop (𝓝 0) by simpa using hz.2.norm)
      nth_rw 1 [← eq i]
      rw [norm_mul, Real.norm_of_nonneg (he i).1.le]
      exact mul_le_of_le_one_right (norm_nonneg _) (he i).2
  · refine tendsto_integral_of_dominated_convergence (fun z => ‖Q z‖ + B z * L z) hm
      (hi.norm.add (hB.integrable_mul hL)) ?_ ht
    intro i
    filter_upwards [hb] with z hz
    apply (norm_le_norm_sub_add (P i z) (Q z)).trans
    rw [add_comm]
    refine add_le_add le_rfl ((diff i z).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
    exact (le_abs_self _).trans (hz.1 i)

lemma pairing_outside (g : RiemannianMetric M) (G : TangentField M)
    {W : M → ℝ} {z : M} (hz : W =ᶠ[𝓝 z] fun _ => 0) : pairingWith g G W z = 0 := by
  unfold pairingWith
  rw [g.symm, gradient_dual]
  unfold Geometry.d
  rw [hz.mfderiv_eq, mfderiv_const]
  simp
  rfl

lemma action_pairing (hM : Closed M) (hc : ConnectedSpace M) (hn : 3 ≤ M.dim)
    (g : RiemannianMetric M) [IsFiniteMeasure μ]
    (ht : Transport μ x D (chartDensity g x))
    (hr : ContDiffOn ℝ ∞ (chartDensity g x) D) (hp : ∀ y ∈ D, 0 < chartDensity g x y)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => chartInverse g x y i j) D)
    (φ w : Test ℝ D) (hw : ∀ y ∈ D, φ y = chartDensity g x y * w y)
    {W : M → ℝ} (hW : ScalarOn M univ W) (he : EqOn (W ∘ ψ x) w D)
    (hz : ∀ z ∉ patch x D, W =ᶠ[𝓝 z] fun _ => 0)
    {v : M → ℝ} (hv : ScalarOn M univ v) :
    (laplaceSystem (chartInverse g x) _ ha (drift_smooth hr hp ha)).derivativePart
      (fun _ => regularDistribution D (v ∘ ψ x)) 0 φ =
      ∫ z, pairingWith g (gradient g v) W z ∂μ := by
  let : CompactSpace M := hM.1
  have hi : Integrable (pairingWith g (gradient g v) W) μ :=
    compact_integrable (gradientCalculus M hM hc hn g v W hv hW).1
  rw [smooth_action hr hp ha φ w hw
    ((pull_smooth ht.target (hv.mono (subset_univ _))).of_le (by simp)),
    ht.integrate hi (fun z h => pairing_outside _ _ (hz z h))]
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro y hy
  have eq : (W ∘ ψ x) =ᶠ[𝓝 y] ⇑w := he.eventuallyEq_of_mem (D.isOpen.mem_nhds hy)
  dsimp only [pairingWith]
  rw [g.symm, chart_pairing g D.isOpen ht.target W v hW hv y hy]
  simp only [YamabeMetricCalculus.partialAt,eq.fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm]
  simp only [firstPartial, P201Specs.coordinate, P102.U4.coordinateVector, EuclideanSpace.basisFun_apply]

lemma rhs_action (ht : Transport μ x D ρ) (φ w : Test ℝ D)
    (hw : ∀ y ∈ D, φ y = ρ y * w y)
    {W : M → ℝ} (he : EqOn (W ∘ ψ x) w D)
    (hz : ∀ z ∉ patch x D, W =ᶠ[𝓝 z] fun _ => 0)
    {f : M → ℝ} (hf : Integrable f μ) (hi : Integrable (fun z => f z * W z) μ) :
    regularDistribution D (f ∘ ψ x) φ = ∫ z, f z * W z ∂μ := by
  rw [P201.Weyl.regular_apply D _ (ht.pull hf).locallyIntegrableOn,
    ht.integrate hi (fun z h => by rw [(hz z h).eq_of_nhds,mul_zero])]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (D : Set (Space M.dim)))
    (fun y hy => by rw [(test_zero_outside φ hy).1,mul_zero])]
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro y hy
  dsimp only [Function.comp_apply]
  rw [hw y hy,show W (ψ x y) = w y from he hy]
  ring

lemma power_integrable [IsFiniteMeasure μ] (hn : 3 ≤ M.dim)
    {u : M → ℝ} (hu : MemLp u (ENNReal.ofReal (critical M.dim)) μ)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ u z) :
    Integrable (fun z => u z ^ exponent M.dim) μ := by
  have h : (3:ℝ) ≤ M.dim := by exact_mod_cast hn
  have hp : 0 < exponent M.dim := div_pos (by positivity) (by linarith)
  have hl : exponent M.dim ≤ critical M.dim :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hi := (hu.mono_exponent (ENNReal.ofReal_le_ofReal hl)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  apply hi.congr
  filter_upwards [hpos] with z hz
  simp [Real.norm_of_nonneg hz]

lemma weak_integral [CompactSpace M] {P R F W : M → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hp : Integrable P μ) (hr : Integrable R μ) (hf : Integrable F μ)
    (hw : ScalarOn M univ W)
    (he : (∫ z, a * P z + R z * W z ∂μ) = ∫ z, F z * W z ∂μ) :
    (∫ z, P z ∂μ) = ∫ z, (F z - R z) / a * W z ∂μ := by
  rw [integral_add (hp.const_mul a) (compact_mul hr hw), integral_const_mul] at he
  simp_rw [div_mul_eq_mul_div,sub_mul]
  rw [integral_div,integral_sub (compact_mul hf hw) (compact_mul hr hw),
    ← he,add_sub_cancel_right,mul_div_cancel_left₀ _ ha]

/-- The negative Laplacian in local nondivergence form for an H¹ solution. -/
theorem chartEquation : chartEquationType := by
  intro M hM hc hn g d hd ν hf Y u hpos _ hu x
  let : CompactSpace M := hM.1
  obtain ⟨G,hG,hweak⟩ := hu
  have hR := scalarSmooth M hM hc hn g d hd ν
  have hi := hG.1.integrable (by norm_num)
  have hr : Integrable (fun z => scalar g z * u z) ν.μ := by
    simpa only [mul_comm] using compact_mul hi hR
  have hy := (power_integrable hn (criticalSobolev M hM hc hn g d hd ν hf u G hG) hpos).const_mul Y
  let f := fun z => (Y * u z ^ exponent M.dim - scalar g z * u z) / coefficient M.dim
  have hfi : Integrable f ν.μ := (hy.sub hr).div_const _
  obtain ⟨_,hm,r,l,L,hr0,hl,_,ht,_,ha,hρ,hb,hell,_⟩ :=
    metricCoordinates M hM hc hn g d hd ν x
  let D : Domain M.dim := ⟨Metric.ball (coord x x) r, Metric.isOpen_ball⟩
  have htr : Transport ν.μ x D (chartDensity g x) :=
    ⟨ht,hρ.continuousOn,⟨l,hl,fun y h => (hb y h).1⟩,patch_map ht hρ.continuousOn hm⟩
  have hp : ∀ y ∈ D, 0 < chartDensity g x y := fun y h => hl.trans_le (hb y h).1
  let a := chartInverse g x
  let b := drift (chartDensity g x) a
  have hbs : ∀ j, ContDiffOn ℝ ∞ (fun y => b y j) D := drift_smooth hρ hp ha
  refine ⟨D,a,b,ha,hbs,Metric.mem_ball_self hr0,ht,
    elliptic_drift ha hbs hl (fun y h => ⟨(hell y h).1, fun v => ((hell y h).2 v).1⟩),
    pull_smooth ht (hR.mono (subset_univ _)),?_⟩
  let S := laplaceSystem a b ha hbs
  change S.derivativePart (fun _ => regularDistribution D (u ∘ ψ x)) 0 =
    regularDistribution D (f ∘ ψ x)
  ext φ
  let invρ : SmoothCoefficient ℝ D := ⟨_,hρ.inv (fun y h => (hp y h).ne')⟩
  let w := P102.U4.testMultiplier invρ φ
  have hw : ∀ y ∈ D, φ y = chartDensity g x y * w y := by
    intro y h
    change _ = _ * P102.U4.testMultiplier invρ φ y
    rw [P102.U4.testMultiplier_apply]
    change _ = chartDensity g x y * ((chartDensity g x y)⁻¹ * φ y)
    rw [mul_inv_cancel_left₀ (hp y h).ne']
  obtain ⟨W,hW,he,hz⟩ := extend_test htr.target w
  obtain ⟨hP,v,B,hv,hB,hlim,hpair⟩ := graph_limit hM hc hn g hd ν hG hW
  have hdist := action_limit S (htr.converge hi (fun i => compact_integrable (hv i)) hB hlim) φ
  have eq (i : ℕ) : S.derivativePart (fun _ => regularDistribution D (v i ∘ ψ x)) 0 φ =
      ∫ z, pairingWith g (gradient g (v i)) W z ∂ν.μ :=
    action_pairing hM hc hn g htr hρ hp ha φ w hw hW he hz (hv i)
  simp_rw [eq] at hdist
  rw [tendsto_nhds_unique hdist hpair,rhs_action htr φ w hw he hz hfi (compact_mul hfi hW)]
  have hcoef : coefficient M.dim ≠ 0 := by
    have hn' : (3:ℝ) ≤ M.dim := by exact_mod_cast hn
    exact (div_pos (by linarith) (by linarith) : 0 < 4 * ((M.dim:ℝ) - 1) / (M.dim - 2:ℝ)).ne'
  exact weak_integral hcoef hP hr hy hW (hweak W hW)

end IndexGeometry.GEO12.YamabeChartEquation
