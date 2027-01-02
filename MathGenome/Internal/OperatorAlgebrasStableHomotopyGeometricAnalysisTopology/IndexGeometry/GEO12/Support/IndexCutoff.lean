import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.IndexCutoff
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MyersDiameterCompact

noncomputable section
namespace IndexGeometry.GEO12.IndexCutoff
open Set MeasureTheory Filter
open scoped Topology ContDiff
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurveData P202.ConnectionData P202.CurveConnectionData
open P202.LeviCivitaData P202.CurvatureData P202.RicciData P202.SecondVariationData
open P202.MinimizingIndexData P202.ParallelData P202.CriticalityData P202.Geometry
set_option maxHeartbeats 1600000

def cut (b t : ℝ) := min 1 (min (t/b) ((1-t)/b))

lemma cut_cont (b : ℝ) : Continuous (cut b) := by unfold cut; fun_prop

lemma left {b t : ℝ} (hb : 0 < b) (hs : 2*b < 1) (ht : t ≤ b) :
    cut b t = t/b := by
  unfold cut
  rw [min_eq_left (div_le_div_of_nonneg_right (show t ≤ 1-t by linarith) hb.le),
    min_eq_right ((div_le_one hb).mpr ht)]

lemma right {b t : ℝ} (hb : 0 < b) (hs : 2*b < 1) (ht : 1-b ≤ t) :
    cut b t = (1-t)/b := by
  unfold cut
  rw [min_eq_right (div_le_div_of_nonneg_right (show 1-t ≤ t by linarith) hb.le),
    min_eq_right ((div_le_one hb).mpr (by linarith))]

lemma middle {b t : ℝ} (hb : 0 < b) (ht : b ≤ t) (hu : t ≤ 1-b) :
    cut b t = 1 :=
  min_eq_left (le_min ((one_le_div hb).mpr ht) ((one_le_div hb).mpr (by linarith)))

def cost (b t : ℝ) :=
  (Icc 0 b).indicator (fun _ => (1/b)^2) t +
  (Icc (1-b) 1).indicator (fun _ => (1/b)^2) t

lemma cost_int {b : ℝ} (hb : 0 < b) (hs : 2*b < 1) :
    IntegrableOn (cost b) (Icc 0 1) ∧ (∫ t in Icc (0:ℝ) 1, cost b t) = 2/b := by
  have h (x y : ℝ) : IntegrableOn (fun _ => (1/b)^2) (Icc x y) :=
    continuousOn_const.integrableOn_Icc
  have l := ((h 0 b).integrable_indicator measurableSet_Icc).integrableOn (s := Icc 0 1)
  have r := ((h (1-b) 1).integrable_indicator measurableSet_Icc).integrableOn (s := Icc 0 1)
  refine ⟨l.add r, ?_⟩
  unfold cost
  rw [integral_add l r, setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc le_rfl (show b ≤ 1 by linarith)),
    inter_eq_self_of_subset_right (Icc_subset_Icc (show 0 ≤ 1-b by linarith) le_rfl)]
  simp [Real.volume_real_Icc, hb.le, smul_eq_mul]
  field_simp
  ring

lemma cut_deriv {b : ℝ} (hb : 0 < b) (hs : 2*b < 1) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), t ∈ Icc (0:ℝ) 1 ∧
      ∃ d, HasDerivAt (cut b) d t ∧ cost b t = d^2 := by
  have ne (x : ℝ) : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), t ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, ne b, ne (1-b)] with t ht h k
  refine ⟨ht, ?_⟩
  rcases lt_or_gt_of_ne h with hl|hl
  · refine ⟨1/b, ((hasDerivAt_id' t).div_const b).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [gt_mem_nhds hl] with x hx using left hb hs hx.le
    · simp [cost, ht.1, hl.le, show ¬ 1-b ≤ t by linarith]
  rcases lt_or_gt_of_ne k with hr|hr
  · refine ⟨0, (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [lt_mem_nhds hl, gt_mem_nhds hr] with x hx hy using middle hb hx.le hy.le
    · simp [cost, hl.not_ge, hr.not_ge]
  · refine ⟨-1/b, (((hasDerivAt_id' t).const_sub 1).div_const b).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [lt_mem_nhds hr] with x hx using right hb hs hx.le
    · simp [cost, hl.not_ge, hr.le, ht.2, neg_div]

variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
local notation "J" => Icc (0:ℝ) 1

lemma piece {γ : ℝ → X} {E : (t : ℝ) → TangentSpace S (γ t)}
    (hE : SmoothFieldAlongOn S γ E J) {b : ℝ} {K : Set ℝ} (hK : K ⊆ J)
    (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (he : EqOn (cut b) f K) :
    SmoothFieldOn γ (fun t => cut b t • E t) K := by
  intro t ht
  obtain ⟨e,he',hp,x,hx,hxt,heq⟩ :=
    (GeodesicCriticalityCorners.smooth_field_smul hE hf).2 t (hK ht)
  refine ⟨e,he',hp,x,hx,?_,?_⟩
  · simp only [he ht]
    exact hxt.symm
  · filter_upwards [self_mem_nhdsWithin, heq.filter_mono (nhdsWithin_mono t hK)] with r hr h
    simp only [he hr]
    exact h

lemma test_nonneg (g : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R)
    (γ : PiecewiseC1Curve S 0 1) (hg : IsAffineGeodesicSegment C γ 0 1)
    (hm : IsLengthMinimizing g γ) {E : (t : ℝ) → TangentSpace S (γ t)}
    (hE : SmoothFieldAlongOn S γ E J) {b : ℝ} (hb : 0 < b) (hs : 2*b < 1) :
    0 ≤ indexForm g C R γ 0 1 (fun t => cut b t • E t) (fun t => cut b t • E t) := by
  let node : Fin 4 → ℝ := ![0,b,1-b,1]
  have hn : StrictMono node := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> norm_num [node] <;> linarith
  apply MinimizingIndexForm.indexForm_nonneg g C hC R hR γ zero_lt_one hg hm node hn
    rfl rfl _ _ (by simp [left hb hs hb.le]) (by simp [right hb hs (show 1-b ≤ 1 by linarith)])
  refine ⟨(GeodesicCriticalityCorners.scaled_field_continuous hE).comp
    ((cut_cont b).continuousOn.prodMk continuousOn_id) (fun t ht => ⟨mem_univ _, ht⟩), ?_⟩
  intro i
  fin_cases i
  · exact piece hE (K := Icc 0 b) (Icc_subset_Icc le_rfl (by linarith))
      (fun t => t/b) (by fun_prop) (fun _ ht => left hb hs ht.2)
  · exact piece hE (K := Icc b (1-b)) (Icc_subset_Icc hb.le (by linarith))
      (fun _ => 1) contDiff_const (fun _ ht => middle hb ht.1 ht.2)
  · exact piece hE (K := Icc (1-b) 1) (Icc_subset_Icc (by linarith) le_rfl)
      (fun t => (1-t)/b) (by fun_prop) (fun _ ht => right hb hs ht.1)

def term (g : P202.MetricData.RiemannianMetric S) (R : CurvatureTensor S)
    (γ : ℝ → X) (b : ℝ) (E : (t : ℝ) → TangentSpace S (γ t)) (t : ℝ) :=
  cut b t ^ 2 * curvatureForm g R (γ t) (E t) (segmentTangent S γ 0 1 t)
    (segmentTangent S γ 0 1 t) (E t)

lemma single (g : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R)
    (γ : PiecewiseC1Curve S 0 1) (hg : IsAffineGeodesicSegment C γ 0 1)
    (hm : IsLengthMinimizing g γ) (E : (t : ℝ) → TangentSpace S (γ t))
    (hd : ∀ t ∈ J, HasCovariantDerivativeWithinAt C γ E J t 0)
    (hn : ∀ t ∈ J, P202.MetricData.pairing g (γ t) (E t) (E t) = 1)
    {b : ℝ} (hb : 0 < b) (hs : 2*b < 1) :
    IntegrableOn (term g R γ b E) J ∧ (∫ t in J, term g R γ b E t) ≤ 2/b := by
  have hE := MyersRegularity.parallel_field_smooth C zero_lt_one
    (GeodesicCriticalityCorners.smooth_field_base_smooth
      (GeodesicCriticalityCorners.smooth_segmentVelocity hg.1 zero_lt_one zero_lt_one)) hd
  have hc := GeodesicCriticalityCorners.smooth_field_c1 hE
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (SecondVariation.indexIntegrand_intervalIntegrable g C R zero_lt_one hg.1 hc hc)
  have ht : IntegrableOn (term g R γ b E) J := by
    apply (IntegrableOn.continuousOn_mul ((cut_cont b).pow 2).continuousOn hi.neg
      isCompact_Icc).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    have he := CurveCovariantDerivative.covariantDerivativeWithin_eq C h
      (uniqueDiffOn_Icc zero_lt_one t h) (hd t h)
    simp [term, indexIntegrand, he, curvatureForm]
  refine ⟨ht, ?_⟩
  have h := test_nonneg g C R hC hR γ hg hm hE hb hs
  rw [indexForm, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
  obtain ⟨hi', hv⟩ := cost_int hb hs
  rw [← hv, ← sub_nonneg, ← integral_sub hi' ht]
  refine le_of_le_of_eq h (integral_congr_ae ?_)
  filter_upwards [cut_deriv hb hs] with t h'
  obtain ⟨hmem,d,hd',he⟩ := h'
  have hv' := CurveCovariantDerivative.derivative_smul C (hd t hmem) hd'.hasDerivWithinAt
  simp only [smul_zero, add_zero] at hv'
  have hv'' := CurveCovariantDerivative.covariantDerivativeWithin_eq C hmem
    (uniqueDiffOn_Icc zero_lt_one t hmem) hv'
  have hu := hn t hmem
  simp only [indexIntegrand, hv'', term, curvatureForm, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hu, he]
  ring

/-- The full frame avoids any choice of unit tangent, even for constant curves. -/
theorem weighted : Specs.IndexGeometry.GEO12.IndexCutoff.weighted := by
  classical
  intro n X inst S g C R hC hR γ hg hm b hb hs
  obtain ⟨B,hB⟩ := RicciScalarBianchi.exists_orthonormal_basis g (γ 0)
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  let c : PiecewiseC1Curve S 0 1 :=
    FirstVariation.variationSlice hg.1 hz zero_le_one
  let z : J := ⟨0, le_rfl, zero_le_one⟩
  let E (i : Fin n) : (t : ℝ) → TangentSpace S (γ t) := selectedField C c z (B i)
  have hd (i : Fin n) (t : ℝ) (ht : t ∈ J) :
      HasCovariantDerivativeWithinAt C γ (E i) J t 0 := by
    have hp : ParallelField C c (E i) :=
      (ParallelTransport.selectedField_parallel C c z (B i)).1
    have h := hp.2.2 ⟨0, by change 0 < 1; norm_num⟩
    dsimp only [c, FirstVariation.variationSlice] at h
    exact h zero_lt_one t ht
  have ho (t : ℝ) (ht : t ∈ J) (i j : Fin n) :
      P202.MetricData.pairing g (γ t) (E i t) (E j t) = if i = j then 1 else 0 :=
    (ParallelTransport.transport_isometry C g hC.2 c z ⟨t, ht⟩ (B i) (B j)).trans (hB i j)
  have hi (i : Fin n) := single g C R hC hR γ hg hm (E i) (hd i)
    (fun t ht => by simpa using ho t ht i i) hb hs
  let T := segmentTangent S γ 0 1
  calc
    _ = ∫ t in J, ∑ i, term g R γ b (E i) t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      obtain ⟨e, he, _⟩ := ParallelTransport.transport_equiv C c z ⟨t, ht⟩
      let D : Module.Basis (Fin n) ℝ (TangentSpace S (γ t)) := B.map e
      have he' (i : Fin n) : D i = E i t := he (B i)
      have hD : IsOrthonormalBasis g (γ t) D := by
        intro i j
        rw [he', he']
        exact ho t ht i j
      have htrace := (RicciScalarBianchi.orthonormal_contractions g R (γ t) D hD).1 (T t) (T t)
      simp_rw [he'] at htrace
      change cut b t ^ 2 * P202.RicciData.ricci R (γ t) (T t) (T t) = _
      rw [htrace, Finset.mul_sum]
      rfl
    _ = ∑ i, ∫ t in J, term g R γ b (E i) t :=
      integral_finsetSum _ (fun i _ => (hi i).1)
    _ ≤ ∑ _i : Fin n, 2/b := Finset.sum_le_sum (fun i _ => (hi i).2)
    _ = 2*n/b := by simp; ring

end IndexGeometry.GEO12.IndexCutoff
