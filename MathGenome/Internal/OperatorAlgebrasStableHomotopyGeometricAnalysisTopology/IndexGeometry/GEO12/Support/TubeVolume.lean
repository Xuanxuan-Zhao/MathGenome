import MathGenome.Internal.RiemannianGeometry01.Geo0701.PeriodicNormal
import MathGenome.Internal.RiemannianGeometry01.Geo0701.DoubleMinimum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.BranchLength
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeDensity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PeriodicFlow
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HopfRinow
import Mathlib.Algebra.Field.Periodic
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LengthDistance
import Mathlib.Topology.Compactness.Lindelof
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakChartMeasure
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TubeVolume
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace IndexGeometry.GEO12.Tube

/-- Area inequality in one chart. Neither injectivity nor regular values
are needed, and the weight can be the target metric density. -/
theorem weighted_area {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {s : Set E} (hs : MeasurableSet s)
    {f : E → E} {A : E → E →L[ℝ] E} (h : ∀ x ∈ s, HasFDerivWithinAt f (A x) s x)
    (w : E → ℝ≥0∞) :
    ∫⁻ y in f '' s, w y ∂μ ≤ ∫⁻ x in s, ENNReal.ofReal |(A x).det| * w (f x) ∂μ := by
  let J := fun x => ENNReal.ofReal |(A x).det|
  have hc : ContinuousOn f s := fun x hx => (h x hx).continuousWithinAt
  have hf : AEMeasurable f (μ.restrict s) := hc.aemeasurable hs
  have hf' : AEMeasurable f ((μ.restrict s).withDensity J) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hm : μ.restrict (f '' s) ≤ ((μ.restrict s).withDensity J).map f := by
    apply Measure.le_iff.mpr
    intro t ht
    have ht' := hf.nullMeasurableSet_preimage ht
    rw [map_apply_of_aemeasurable hf' ht, withDensity_apply₀ _ ht',
      Measure.restrict_apply ht, restrict_restrict₀ ht', ← image_preimage_inter]
    classical
    have ht'' : MeasurableSet (f ⁻¹' t ∩ s) := by
      have hu : Measurable (s.piecewise f 0) :=
        hc.measurable_piecewise continuous_zero.continuousOn hs
      have he : f ⁻¹' t ∩ s = (s.piecewise f 0) ⁻¹' t ∩ s := by
        ext x
        by_cases hx : x ∈ s <;> simp [hx]
      rw [he]
      exact (hu ht).inter hs
    exact addHaar_image_le_lintegral_abs_det_fderiv μ ht'' 
      (fun x hx => (h x hx.2).mono inter_subset_right)
  refine (lintegral_mono' hm (le_refl w)).trans ((lintegral_map_le w hf').trans ?_)
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (aemeasurable_ofReal_abs_det_fderivWithin μ hs h)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact le_rfl

/-- Product volume over a half-open fundamental interval, including rank zero. -/
theorem cylinder_volume (m : ℕ) (L r : ℝ) (hr : 0 < r) :
    volume (Ico 0 L ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) =
      ENNReal.ofReal L * (ENNReal.ofReal (r ^ m) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
    Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin]

private theorem segment_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y v : ℝ → E} {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ B) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖y t‖ ≤ ‖y 0‖ + B := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hy
    (fun u hu => hv u (Ico_subset_Icc_self hu)) t ht
  rw [sub_zero] at h
  linarith [norm_sub_norm_le (y t) (y 0), mul_le_of_le_one_right hB ht.2]

/-- Jacobi estimate in parallel coordinates. Two mean value bounds suffice
with the slightly larger coefficient r² in the absorption step. -/
theorem jacobi_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y v a : ℝ → E} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (a t) (Icc 0 1) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ r^2 * ‖y t‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖y t‖ ≤ 4 / 3 * (‖y 0‖ + ‖v 0‖) := by
  have hc : ContinuousOn y (Icc (0 : ℝ) 1) := fun u hu => (hy u hu).continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hc.norm
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖a u‖ ≤ 1/4 * ‖y s‖ :=
    fun u hu => (ha u hu).trans (mul_le_mul (by nlinarith) (hmax hu) (norm_nonneg _) (by norm_num))
  have h := segment_bound (by positivity : 0 ≤ ‖v 0‖ + 1/4 * ‖y s‖) hy
    (segment_bound (by positivity) hv hb) s hs
  exact (hmax ht).trans (by linarith)


open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open Geo0701.WeakLaplacianSpec
open private Geo0701.WeakChartMeasure.map_full_chart from
  MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakChartMeasure

section
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

/-- The image can have multiple preimages even on this chart piece. -/
theorem chart_area (g : P202.MetricData.RiemannianMetric S) (c : TangentIndex S)
    {s : Set (P201Specs.Space n)} (hs : MeasurableSet s)
    (F : P201Specs.Space n → X) (hc : MapsTo F s (chart c).source)
    (A : P201Specs.Space n → P201Specs.Space n →L[ℝ] P201Specs.Space n)
    (hd : ∀ x ∈ s, HasFDerivWithinAt (chart c ∘ F) (A x) s x) :
    P202.CutNullData.volume g (F '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal |(A x).det| *
        ENNReal.ofReal (chartDensity g c (chart c (F x))) := by
  let μ := P202.CutNullData.volume g
  have he : AEMeasurable (chart c) (μ.restrict (chart c).source) :=
    (chart c).continuousOn.aemeasurable (chart c).open_source.measurableSet
  have h := Measure.le_map_apply_image he (F '' s)
  rw [Measure.restrict_apply' (chart c).open_source.measurableSet,
    inter_eq_self_of_subset_left hc.image_subset, image_image, Geo0701.WeakChartMeasure.map_full_chart,
    withDensity_apply'] at h
  refine h.trans (le_trans ?_ (weighted_area volume hs hd
    (fun y => ENNReal.ofReal (chartDensity g c y))))
  exact lintegral_mono' (Measure.restrict_mono (by rfl) Measure.restrict_le_self) le_rfl


/-- Local differential estimates suffice. Disjointize in the parameter
space, since chart images may overlap with arbitrary multiplicity. -/
theorem volume_image_le (g : P202.MetricData.RiemannianMetric S)
    {s : Set (P201Specs.Space n)} (hs : MeasurableSet s)
    (F : P201Specs.Space n → X) (B : ℝ≥0∞)
    (hloc : ∀ p : s, ∃ (U : Set (P201Specs.Space n)) (c : TangentIndex S)
        (A : P201Specs.Space n → P201Specs.Space n →L[ℝ] P201Specs.Space n),
      IsOpen U ∧ p.val ∈ U ∧ MapsTo F (s ∩ U) (chart c).source ∧
      ∀ x ∈ s ∩ U, HasFDerivWithinAt (chart c ∘ F) (A x) (s ∩ U) x ∧
        ENNReal.ofReal |(A x).det| * ENNReal.ofReal (chartDensity g c (chart c (F x))) ≤ B) :
    P202.CutNullData.volume g (F '' s) ≤ B * volume s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  let : Nonempty s := hn.to_subtype
  choose U c A ho hp hc hd using hloc
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hp ⟨x,hx⟩⟩)
  let v := fun i => s ∩ U (f i)
  have he : ⋃ i, disjointed v i = s := by
    rw [iUnion_disjointed]
    exact le_antisymm (iUnion_subset fun i => inter_subset_left)
      (fun x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hf hx)
        exact mem_iUnion.mpr ⟨i, hx, hi⟩)
  have hm : ∀ i, MeasurableSet (disjointed v i) :=
    MeasurableSet.disjointed fun i => hs.inter (ho (f i)).measurableSet
  rw [← he, image_iUnion, measure_iUnion (disjoint_disjointed _) hm, ← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
  have hi : disjointed v i ⊆ s ∩ U (f i) := disjointed_le v i
  refine (chart_area g (c (f i)) (hm i) F ((hc (f i)).mono_left hi) (A (f i))
    (fun x hx => (hd (f i) x (hi hx)).1.mono hi)).trans ?_
  simpa only [setLIntegral_const] using
    (setLIntegral_mono' (μ := volume) (hm i) (g := fun _ => B)
      (fun x hx => (hd (f i) x (hi hx)).2))

end

open P202.ConnectionData P202.GeodesicData P202.CompleteExponentialData
open Geo0701.Specs.ClosedGeodesics
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}

/-- A closest parameter exists in the half-open period. Minimality is over
the whole real line, so even a minimum at zero is two-sided. -/
theorem nearest (g : P202.MetricData.RiemannianMetric S)
    {D : Connection (tangentBundle S)} {P : ℝ} {q : ℝ → Phase S}
    (hq : isClosedGeodesic D P q) {r : ℝ} {x : X} (hx : x ∈ neighborhood g q r) :
    ∃ t ∈ Ico 0 P, x ∈ connectedComponent (q t).1 ∧ lengthDistance g (q t).1 x < r ∧
      ∀ u : ℝ, lengthDistance g (q t).1 x ≤ lengthDistance g (q u).1 x := by
  obtain ⟨u, hu, hur⟩ := hx
  let γ := fun t : ℝ => (q t).1
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t =>
    (continuousWithinAt_univ _ _).mp (hq.2.1 t (mem_univ t)).1.1
  have hmem : ∀ t, γ t ∈ connectedComponent (γ u) := fun t =>
    (isPreconnected_range hc).subset_connectedComponent (mem_range_self u) (mem_range_self t)
  let z : connectedComponent (γ u) := ⟨x, hu⟩
  let f := fun t => lengthDistance g (γ t) x
  have hf : Continuous f := by
    obtain ⟨d, he, hd⟩ := P202.Geometry.LengthDistance.component_metric g (γ u)
    let := d.replaceTopology he.symm
    have hh := (hc.subtype_mk hmem).dist (continuous_const (y := z))
    exact (show (fun t => dist (⟨γ t, hmem t⟩ : connectedComponent (γ u)) z) = f from
      funext fun t => hd _ _ ) ▸ hh
  have hp : Function.Periodic f P := fun t => by simp only [f, γ, hq.2.2.1 t]
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hq.1.le) hf.continuousOn
  obtain ⟨t, ht, hst⟩ := hp.exists_mem_Ico₀ hq.1 s
  have hm : ∀ a, f t ≤ f a := by
    intro a
    obtain ⟨b, hb, hab⟩ := hp.exists_mem_Ico₀ hq.1 a
    rw [← hst, hab]
    exact hs (Ico_subset_Icc_self hb)
  refine ⟨t, ht, ?_, (hm u).trans_lt hur, hm⟩
  change x ∈ connectedComponent (γ t)
  rw [← connectedComponent_eq (hmem t)]
  exact hu


open SmoothManifolds.MaximalFlowData P202.LeviCivitaData P202.ExponentialData

theorem nearest_vector [ConnectedSpace X] [CompactSpace X]
    (g : P202.MetricData.RiemannianMetric S)
    {D : Connection (tangentBundle S)} (hD : IsLeviCivita g D)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S D F)
    {P : ℝ} {q : ℝ → Phase S} (hq : isClosedGeodesic D P q)
    {r : ℝ} {x : X} (hx : x ∈ neighborhood g q r) :
    ∃ t ∈ Ico 0 P, ∃ v : SmoothManifolds.TangentData.TangentSpace S (q t).1,
      fiberExponential F (q t).1 v = x ∧ P202.MetricData.tangentNorm g (q t).1 v < r ∧
      P202.MetricData.tangentNorm g (q t).1 v = lengthDistance g (q t).1 x ∧
      ∀ u : ℝ, lengthDistance g (q t).1 x ≤ lengthDistance g (q u).1 x := by
  obtain ⟨t, ht, _, hr, hm⟩ := nearest g hq hx
  have H := P202.Geometry.HopfRinow.hopf_rinow S g D hD
  have hc := H.2.1.mpr fun _ _ hK _ => hK.isCompact
  obtain ⟨v, _, _, _, he, _, _, _, h1, h2, _⟩ := H.2.2.1 hc F hF (q t).1 x
  exact ⟨t, ht, v, he, (h1.symm.trans h2).trans_lt hr, h1.symm.trans h2, hm⟩

/-- A coarse dimensional determinant estimate on the pullback metric.
It applies without a lower bound on the smallest singular value. -/
theorem density_bound (A G : Matrix (Fin n) (Fin n) ℝ) (B : ℝ)
    (h : ∀ i j, |(A.transpose * G * A) i j| ≤ B) :
    |A.det| * Real.sqrt G.det ≤ Real.sqrt ((n.factorial : ℝ) * B ^ n) := by
  have hd : |(A.transpose * G * A).det| ≤ (n.factorial : ℝ) * B ^ n := by
    have H := Matrix.det_le (abv := AbsoluteValue.abs) (A := A.transpose * G * A) (x := B) h
    rw [Fintype.card_fin, nsmul_eq_mul] at H
    exact H
  have he : (A.transpose * G * A).det = A.det ^ 2 * G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hh := Real.sqrt_le_sqrt ((le_abs_self _).trans hd)
  rwa [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at hh


def coordinateMatrix (A : P201Specs.Space n →L[ℝ] P201Specs.Space n) :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap

theorem chart_jacobian_bound (g : P202.MetricData.RiemannianMetric S)
    (c : TangentIndex S) (p : X) (hp : p ∈ (chart c).source)
    (A : P201Specs.Space n →L[ℝ] P201Specs.Space n) (B : ℝ)
    (h : ∀ i j, |((coordinateMatrix A).transpose * metricMatrix g c p *
      coordinateMatrix A) i j| ≤ B) :
    ENNReal.ofReal |A.det| * ENNReal.ofReal (chartDensity g c (chart c p)) ≤
      ENNReal.ofReal (Real.sqrt ((n.factorial : ℝ) * B ^ n)) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have H := density_bound _ _ _ h
  rw [coordinateMatrix, LinearMap.det_toMatrix] at H
  unfold chartDensity P202.ScalarData.rho
  rw [(chart c).left_inv hp]
  exact H


def splitCoordinates (m : ℕ) : P201Specs.Space (m+1) → ℝ × P201Specs.Space m :=
  Prod.map id (WithLp.toLp 2) ∘
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0) ∘ WithLp.ofLp

theorem split_preserving (m : ℕ) : MeasurePreserving (splitCoordinates m) :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin m))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (m+1))))

def diskDomain (m : ℕ) (L r : ℝ) :=
  splitCoordinates m ⁻¹' (Ico 0 L ×ˢ Metric.ball 0 r)

theorem diskDomain_measurable (m : ℕ) (L r : ℝ) : MeasurableSet (diskDomain m L r) :=
  (split_preserving m).measurable (measurableSet_Ico.prod measurableSet_ball)

def diskConstant (m : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal

theorem diskConstant_pos (m : ℕ) : 0 < diskConstant m :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne

theorem diskDomain_volume (m : ℕ) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    volume (diskDomain m L r) = ENNReal.ofReal (diskConstant m * L * r ^ m) := by
  unfold diskDomain
  rw [(split_preserving m).measure_preimage
    (measurableSet_Ico.prod measurableSet_ball).nullMeasurableSet, cylinder_volume m L r hr,
    show diskConstant m * L * r ^ m = L * (r ^ m * diskConstant m) by ring,
    ENNReal.ofReal_mul hL, ENNReal.ofReal_mul (pow_nonneg hr.le _), diskConstant,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

def tubeConstant (m : ℕ) : ℝ :=
  Real.sqrt ((((m+1).factorial : ℝ)) * 4 ^ (m+1)) * diskConstant m

theorem tubeConstant_pos (m : ℕ) : 0 < tubeConstant m :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)))
    (diskConstant_pos m)

/-- Reduction to a covering map with pullback metric entries bounded by four
in the Cartesian parameter coordinates. -/
theorem estimate_of_cover {m : ℕ} {T : SmoothManifold (m+1) .euclidean X}
    (g : P202.MetricData.RiemannianMetric T) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (q : ℝ → Phase T) (F : P201Specs.Space (m+1) → X)
    (cover : neighborhood g q r ⊆ F '' diskDomain m L r)
    (hloc : ∀ p : diskDomain m L r, ∃ (U : Set (P201Specs.Space (m+1))) (c : TangentIndex T)
        (A : P201Specs.Space (m+1) → P201Specs.Space (m+1) →L[ℝ] P201Specs.Space (m+1)),
      IsOpen U ∧ p.val ∈ U ∧ MapsTo F (diskDomain m L r ∩ U) (chart c).source ∧
      ∀ x ∈ diskDomain m L r ∩ U,
        HasFDerivWithinAt (chart c ∘ F) (A x) (diskDomain m L r ∩ U) x ∧
        ∀ i j, |((coordinateMatrix (A x)).transpose * metricMatrix g c (F x) *
          coordinateMatrix (A x)) i j| ≤ 4) :
    P202.CutNullData.volume g (neighborhood g q r) ≤
      ENNReal.ofReal (tubeConstant m * L * r ^ m) := by
  refine (measure_mono cover).trans ((volume_image_le g (diskDomain_measurable m L r) F
    (ENNReal.ofReal (Real.sqrt (((m+1).factorial : ℝ) * 4 ^ (m+1)))) ?_).trans ?_)
  · intro p
    obtain ⟨U,c,A,ho,hp,hc,hd⟩ := hloc p
    exact ⟨U,c,A,ho,hp,hc, fun x hx =>
      ⟨(hd x hx).1, chart_jacobian_bound g c _ (hc hx) _ _ (hd x hx).2⟩⟩
  · rw [diskDomain_volume m hL hr, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), tubeConstant,
      mul_assoc, mul_assoc, mul_assoc]


theorem unit_parameter (g : P202.MetricData.RiemannianMetric S)
    {D : Connection (tangentBundle S)} (hD : IsLeviCivita g D)
    {P : ℝ} {q : ℝ → Phase S} (hq : isClosedGeodesic D P q) :
    ∃ u : ℝ → Phase S, isUnitClosedGeodesic g D (closedGeodesicLength g P q) u ∧
      ∀ r, neighborhood g q r = neighborhood g u r := by
  let a := P202.MetricData.tangentNorm g (q 0).1 (q 0).2
  have ha : 0 < a := (Geo0701.PeriodicFlow.speed_pos g D hD q hq.2.1 hq.2.2.2).1
  obtain ⟨hu, he⟩ := Geo0701.PeriodicFlow.unit_reparametrization g D hD P q hq
  refine ⟨affineCurve S q a⁻¹ 0, he.symm ▸ hu, fun r => ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨a * t, ?_⟩
    simpa only [affineCurve, add_zero, inv_mul_cancel_left₀ ha.ne'] using ht
  · rintro ⟨t, ht⟩
    exact ⟨a⁻¹ * t + 0, ht⟩

theorem no_closed_zero {T : SmoothManifold 0 .euclidean X}
    {D : Connection (tangentBundle T)} {P : ℝ} {q : ℝ → Phase T}
    (hq : isClosedGeodesic D P q) : False := by
  obtain ⟨s,t,hst⟩ := hq.2.2.2
  have hc : Continuous (fun a => (q a).1) := continuous_iff_continuousAt.mpr fun a =>
    (continuousWithinAt_univ _ _).mp (hq.2.1 a (mem_univ a)).1.1
  have hm : (q s).1 ∈ connectedComponent (q t).1 :=
    (isPreconnected_range hc).subset_connectedComponent (mem_range_self t) (mem_range_self s)
  rw [P202.Geometry.LengthDistance.zero_dimension T] at hm
  exact hst hm


open P202.CurvatureData P202.JacobiMatrixData P202.PolarVolumeData
open P202.Geometry.PolarVolumeDensity
open P202.MetricData (tangentNorm)
open SmoothManifolds.ModelData (Euclidean)
set_option backward.isDefEq.respectTransparency false

/-- Change a parallel frame by one constant linear isomorphism, retaining
its image at every time. This works for both full and normal frames. -/
theorem orthonormalize_system {k : ℕ} {C : Connection (tangentBundle S)}
    {R : CurvatureTensor S} {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (g : P202.MetricData.RiemannianMetric S) (hC : IsLeviCivita g C)
    (h0 : 0 ∈ I.carrier) (D : JacobiSystem S C R I q k) :
    ∃ E : JacobiSystem S C R I q k,
      (∀ t ∈ I.carrier, ∀ x y,
        P202.MetricData.pairing g (q t).1 (E.frame t x) (E.frame t y) = ∑ i, x i * y i) ∧
      ∀ t, LinearMap.range (E.frame t) = LinearMap.range (D.frame t) := by
  let B := (P202.MetricData.pairing g (q 0).1).compl₁₂ (D.frame 0) (D.frame 0)
  have hp (x : Euclidean k) (hx : x ≠ 0) : 0 < B x x := by
    apply g.positive
    exact fun he => hx (D.frame_injective 0 h0 (he.trans (map_zero _).symm))
  obtain ⟨Q,hQ⟩ := orthonormal_coordinates k B (fun x y => g.symmetric _ _ _) hp
  refine ⟨reframeSystem D Q, ?_, ?_⟩
  · intro t ht x y
    exact (frame_pairing_constant g hC D h0 t ht (Q x) (Q y)).trans (hQ x y)
  · intro t
    change LinearMap.range ((D.frame t).comp Q.toLinearMap) = _
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

def realTime : D13Unified.OpenTimeInterval :=
  ⟨⟨univ, ⟨0, mem_univ _⟩, ordConnected_univ⟩, isOpen_univ⟩

theorem normal_frame (g : P202.MetricData.RiemannianMetric S)
    {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    {L : ℝ} {q : ℝ → Phase S} (hq : isUnitClosedGeodesic g C L q) :
    ∃ D : JacobiSystem S C R realTime q (n-1), IsOrthonormalNormalFrame g D := by
  have h0 : 0 ∈ realTime.carrier := mem_univ _
  obtain ⟨D,hD⟩ := P202.Geometry.JacobiMatrix.normal_construction S g C hC R hR realTime q
    hq.1.2.1 h0 (by
      intro t _
      rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq, hq.2 t, one_pow])
  obtain ⟨E,hE,he⟩ := orthonormalize_system g hC h0 D
  refine ⟨E,hE, fun t ht v => ?_⟩
  change v ∈ LinearMap.range (E.frame t) ↔ _
  rw [he]
  exact hD t ht v

theorem frame_norm {k : ℕ} {p : X} (g : P202.MetricData.RiemannianMetric S)
    (e : Euclidean k →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
    (he : ∀ x y, P202.MetricData.pairing g p (e x) (e y) = ∑ i, x i * y i)
    (x : Euclidean k) :
    tangentNorm g p (e x) = ‖WithLp.toLp 2 x‖ := by
  change Real.sqrt (P202.MetricData.pairing g p (e x) (e x)) = _
  rw [he, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, ← pow_two]

theorem split_surjective (m : ℕ) : Function.Surjective (splitCoordinates m) := by
  rintro ⟨t,z⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
  refine ⟨WithLp.toLp 2 (e.symm (t, WithLp.ofLp z)), ?_⟩
  change Prod.map id (WithLp.toLp 2) (e (e.symm (t, WithLp.ofLp z))) = _
  rw [e.apply_symm_apply]
  rfl

section Normal
variable {m : ℕ} {T : SmoothManifold (m+1) .euclidean X}
  {C : Connection (tangentBundle T)} {R : CurvatureTensor T} {q : ℝ → Phase T}

def normalExp (F : CurveFamily (Phase T)) (D : JacobiSystem T C R realTime q m)
    (x : P201Specs.Space (m+1)) : X :=
  let u := splitCoordinates m x
  fiberExponential F (q u.1).1 (D.frame u.1 (WithLp.ofLp u.2))

theorem mem_normal_image (g : P202.MetricData.RiemannianMetric T)
    (F : CurveFamily (Phase T)) (D : JacobiSystem T C R realTime q m)
    (hD : IsOrthonormalNormalFrame g D) (L r : ℝ) (y : X) :
    y ∈ normalExp F D '' diskDomain m L r ↔
      ∃ t ∈ Ico 0 L, ∃ v : SmoothManifolds.TangentData.TangentSpace T (q t).1,
        tangentNorm g (q t).1 v < r ∧ P202.MetricData.pairing g (q t).1 v (q t).2 = 0 ∧
        fiberExponential F (q t).1 v = y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    let u := splitCoordinates m x
    change u.1 ∈ Ico 0 L ∧ u.2 ∈ Metric.ball 0 r at hx
    refine ⟨u.1, hx.1, D.frame u.1 (WithLp.ofLp u.2), ?_,
      (hD.2 u.1 (mem_univ _) _).mp ⟨_, rfl⟩, rfl⟩
    rw [frame_norm g _ (hD.1 u.1 (mem_univ _))]
    exact mem_ball_zero_iff.mp hx.2
  · rintro ⟨t, ht, v, hv, hn, hy⟩
    obtain ⟨z,rfl⟩ := (hD.2 t (mem_univ _) v).mpr hn
    obtain ⟨x,hx⟩ := split_surjective m (t, WithLp.toLp 2 z)
    refine ⟨x, ?_, ?_⟩
    · rw [diskDomain, mem_preimage, hx]
      rw [frame_norm g _ (hD.1 t (mem_univ _))] at hv
      exact ⟨ht, mem_ball_zero_iff.mpr hv⟩
    · unfold normalExp
      rw [hx]
      exact hy
end Normal

open SmoothManifolds.TangentData (TangentSpace)
open P202.Geometry.SmoothMetrics (tangentNorm_sq tangentNorm_nonneg tangentNorm_neg)
open P202.Geometry.RicciScalarBianchi (orthonormal_repr exists_orthonormal_basis)
open P202.RicciData (IsOrthonormalBasis)
set_option maxHeartbeats 800000
section Curv
variable (g : P202.MetricData.RiemannianMetric S) (p : X)
  (b : Module.Basis (Fin n) ℝ (TangentSpace S p))

theorem parseval (hb : IsOrthonormalBasis g p b) (v : TangentSpace S p) :
    tangentNorm g p v ^ 2 = ∑ i, P202.MetricData.pairing g p v (b i) ^ 2 := by
  rw [tangentNorm_sq]
  conv_lhs => arg 2; rw [← b.sum_repr v]
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, orthonormal_repr g p b hb, P202.MetricData.pairing, g.symmetric p (b i) v, pow_two]

theorem linear_norm_sq_le (hb : IsOrthonormalBasis g p b)
    (A : TangentSpace S p →ₗ[ℝ] TangentSpace S p) (x : TangentSpace S p) :
    tangentNorm g p (A x) ^ 2 ≤
      tangentNorm g p x ^ 2 * ∑ i, tangentNorm g p (A (b i)) ^ 2 := by
  have he : (∑ i, (b.repr x i) ^ 2) = tangentNorm g p x ^ 2 := by
    rw [parseval g p b hb]
    exact Finset.sum_congr rfl fun i _ => by rw [orthonormal_repr g p b hb, P202.MetricData.pairing, g.symmetric p (b i) x]
  rw [parseval g p b hb (A x)]
  simp_rw [parseval g p b hb (A (b _))]
  rw [Finset.sum_comm (f := fun i j => P202.MetricData.pairing g p (A (b i)) (b j) ^ 2),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => b.repr x i)
    (fun i => P202.MetricData.pairing g p (A (b i)) (b j))
  rw [he] at h
  conv_lhs => rw [← b.sum_repr x]
  simpa only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h

theorem curvature_norm_le (R : CurvatureTensor S) (hR : curvatureBound g R)
    (x y z : TangentSpace S p) :
    tangentNorm g p (R.val p x y z) ≤
      tangentNorm g p x * tangentNorm g p y * tangentNorm g p z := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g p
  let N := tangentNorm g p
  have h1 : (∑ i, ∑ j, ∑ k, N (R.val p (e i) (e j) (e k)) ^ 2) ≤ 1 := by
    unfold N
    simp_rw [parseval g p e he]
    exact hR p e he
  have h2 (i j : Fin n) := linear_norm_sq_le g p e he (R.val p (e i) (e j)) z
  have h3 (i : Fin n) : N (R.val p (e i) y z) ^ 2 ≤
      N y ^ 2 * (N z ^ 2 * ∑ j, ∑ k, N (R.val p (e i) (e j) (e k)) ^ 2) := by
    refine (linear_norm_sq_le g p e he ((R.val p (e i)).flip z) y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h2 i j
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (tangentNorm_nonneg _ _ _)
    (tangentNorm_nonneg _ _ _)) (tangentNorm_nonneg _ _ _))
  refine (linear_norm_sq_le g p e he (((R.val p).flip y).flip z) x).trans ?_
  rw [mul_pow, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h3 i)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) h1) (sq_nonneg _)
end Curv

open P202.CurveConnectionData P202.JacobiData
open P202.Geometry.JacobiIVP (derivative_parallel_equiv intervalParallelEquiv)
section Jacobi
variable {C : Connection (tangentBundle S)} {R : CurvatureTensor S}
  {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}

theorem parallel_coordinates (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R)
    (hq : IsGeodesicOn S C I.carrier q) (h0 : 0 ∈ I.carrier) :
    ∃ P : ∀ t : ℝ, Euclidean n ≃ₗ[ℝ] TangentSpace S (q t).1,
      (∀ t ∈ I.carrier, ∀ x, tangentNorm g (q t).1 (P t x) = ‖WithLp.toLp 2 x‖) ∧
      ∀ t ∈ I.carrier, ∀ x,
        HasCovariantDerivativeAt C (fun s => (q s).1) (fun s => P s x) t 0 := by
  classical
  obtain ⟨D,hd⟩ := P202.Geometry.JacobiMatrix.construction S g C hC R hR I q hq h0
  obtain ⟨E,he,hr⟩ := orthonormalize_system g hC h0 D
  have hb (t) (ht : t ∈ I.carrier) : Function.Bijective (E.frame t) := by
    refine ⟨E.frame_injective t ht, ?_⟩
    rw [← LinearMap.range_eq_top, hr, LinearMap.range_eq_top]
    exact (hd t ht).2
  let P := fun t => if ht : t ∈ I.carrier then LinearEquiv.ofBijective (E.frame t) (hb t ht)
    else intervalParallelEquiv C I q hq 0 h0 t
  have hP (t) (ht : t ∈ I.carrier) (x : Euclidean n) : P t x = E.frame t x := by
    simp only [P, dite_eq_left ht]
    rfl
  refine ⟨P, fun t ht x => (congrArg _ (hP t ht x)).trans (frame_norm g _ (he t ht) x), ?_⟩
  intro t ht x
  exact P202.Geometry.ParallelTransport.derivative_field_congr C (mem_univ t)
    (Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds (I.isOpen.mem_nhds ht)) (fun s hs => (hP s hs x).symm))
    (E.frame_parallel x t ht)


/-- Lower bound at the other endpoint for a field vanishing at zero.
The error from its first-order approximation has derivative bounded by
one third of the initial speed. -/
theorem jacobi_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y v a : ℝ → E} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (a t) (Icc 0 1) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ r^2 * ‖y t‖)
    (h0 : y 0 = 0) : 2/3 * ‖v 0‖ ≤ ‖y 1‖ := by
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖a t‖ ≤ 1/3 * ‖v 0‖ := by
    have h := jacobi_bound hr hr' hy hv ha t ht
    rw [h0,norm_zero,zero_add] at h
    exact (ha t ht).trans ((mul_le_mul (show r^2 ≤ 1/4 by nlinarith)
      h (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t - v 0‖ ≤ 1/3 * ‖v 0‖ := by
    have h := segment_bound (y := fun s => v s - v 0) (by positivity : 0 ≤ 1/3 * ‖v 0‖)
      (fun s hs => (hv s hs).sub_const _) hb t ht
    simpa only [sub_self, norm_zero, zero_add] using h
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => y s - s • v 0) (v t - v 0) (Icc 0 1) t := by
    simpa only [id_eq, one_smul] using!
      (hy t ht).sub (((hasDerivAt_id t).smul_const (v 0)).hasDerivWithinAt)
  have h := segment_bound (by positivity : 0 ≤ 1/3 * ‖v 0‖) hd hc 1
    (right_mem_Icc.mpr zero_le_one)
  rw [h0,zero_smul,sub_self,norm_zero,zero_add,one_smul,norm_sub_rev] at h
  linarith [norm_sub_norm_le (v 0) (y 1)]

/-- The estimate applies to arbitrary initial position and initial derivative,
including the horizontal variations with nonzero initial field. -/
theorem intrinsic_jacobi_estimates (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (hq : IsGeodesicOn S C I.carrier q) (hI : Icc (0 : ℝ) 1 ⊆ I.carrier)
    (hs : tangentNorm g (q 0).1 (q 0).2 ≤ 1/2)
    {J : (t : ℝ) → TangentSpace S (q t).1} (hJ : IsJacobiField C R I.carrier q J)
    {v : TangentSpace S (q 0).1}
    (hv : HasCovariantDerivativeAt C (fun s => (q s).1) J 0 v)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    tangentNorm g (q t).1 (J t) ≤
      4/3 * (tangentNorm g (q 0).1 (J 0) + tangentNorm g (q 0).1 v) ∧
      (J 0 = 0 → 2/3 * tangentNorm g (q 0).1 v ≤ tangentNorm g (q 1).1 (J 1)) := by
  have h0 := hI (left_mem_Icc.mpr zero_le_one)
  obtain ⟨P,hP,hpar⟩ := parallel_coordinates g hC hR hq h0
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  let coord := fun (s : ℝ) (w : TangentSpace S (q s).1) => E ((P s).symm w)
  have hnorm (s : ℝ) (hs' : s ∈ I.carrier) (w : TangentSpace S (q s).1) :
      ‖coord s w‖ = tangentNorm g (q s).1 w := by
    exact (hP s hs' ((P s).symm w)).symm.trans (congrArg _ ((P s).apply_symm_apply w))
  have hd (f : (s : ℝ) → TangentSpace S (q s).1) (s : ℝ) (hs' : s ∈ I.carrier)
      (w : TangentSpace S (q s).1)
      (hw : HasCovariantDerivativeAt C (fun u => (q u).1) f s w) :
      HasDerivAt (fun u => coord u (f u)) (coord s w) s := by
    have h := (derivative_parallel_equiv C P (hq s hs').1 (fun i => hpar s hs' _)
      (fun u => (P u).symm (f u)) ((P s).symm w)).mpr (by
        simpa only [LinearEquiv.apply_symm_apply] using hw)
    exact E.hasFDerivAt.comp_hasDerivAt s h
  obtain ⟨V,hV⟩ := hJ
  have hv0 : V 0 = v := P202.Geometry.CurveCovariantDerivative.covariantDerivative_unique C
    (mem_univ 0) uniqueDiffWithinAt_univ (hV 0 h0).1 hv
  let W := fun s => -(R.val (q s).1 (J s) (q s).2 (q s).2)
  have ha (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
      ‖coord s (W s)‖ ≤ tangentNorm g (q 0).1 (q 0).2 ^ 2 * ‖coord s (J s)‖ := by
    rw [hnorm s (hI hs'), hnorm s (hI hs')]
    unfold W
    rw [tangentNorm_neg]
    refine (curvature_norm_le g _ R hRm _ _ _).trans_eq ?_
    rw [P202.Geometry.GeodesicIVP.speed_is_constant g C hC I q hq (hI hs') h0]
    ring
  constructor
  · have H := jacobi_bound (y := fun s => coord s (J s)) (v := fun s => coord s (V s))
      (a := fun s => coord s (W s)) (tangentNorm_nonneg _ _ _) hs
      (fun s h => (hd J s (hI h) _ (hV s (hI h)).1).hasDerivWithinAt)
      (fun s h => (hd V s (hI h) _ (hV s (hI h)).2).hasDerivWithinAt) ha t ht
    rwa [hnorm t (hI ht), hnorm 0 h0, hv0, hnorm 0 h0] at H
  · intro hzero
    have H := jacobi_lower (y := fun s => coord s (J s)) (v := fun s => coord s (V s))
      (a := fun s => coord s (W s)) (tangentNorm_nonneg _ _ _) hs
      (fun s h => (hd J s (hI h) _ (hV s (hI h)).1).hasDerivWithinAt)
      (fun s h => (hd V s (hI h) _ (hV s (hI h)).2).hasDerivWithinAt) ha (by simp [coord,hzero])
    rwa [hnorm 1 (hI (right_mem_Icc.mpr zero_le_one)), hv0, hnorm 0 h0] at H

theorem intrinsic_jacobi_bound (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (hq : IsGeodesicOn S C I.carrier q) (hI : Icc (0 : ℝ) 1 ⊆ I.carrier)
    (hs : tangentNorm g (q 0).1 (q 0).2 ≤ 1/2)
    {J : (t : ℝ) → TangentSpace S (q t).1} (hJ : IsJacobiField C R I.carrier q J)
    {v : TangentSpace S (q 0).1}
    (hv : HasCovariantDerivativeAt C (fun s => (q s).1) J 0 v)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    tangentNorm g (q t).1 (J t) ≤
      4/3 * (tangentNorm g (q 0).1 (J 0) + tangentNorm g (q 0).1 v) :=
  (intrinsic_jacobi_estimates g hC hR hRm hq hI hs hJ hv t ht).1

open P202.ExponentialJacobiData

theorem cast_norm (g : P202.MetricData.RiemannianMetric S)
    {p p' : X} (h : p = p') (v : TangentSpace S p) :
    tangentNorm g p' (castTangent S h v) = tangentNorm g p v := by
  subst p'
  rfl

theorem fiber_differential_estimates (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (p : X) (v w : TangentSpace S p) (hv : tangentNorm g p v ≤ 1/2)
    (hdom : (⟨p,v⟩ : Phase S) ∈ exponentialDomain F) :
    tangentNorm g (fiberExponential F p v) (fiberDifferential S F p v w) ≤
      4/3 * tangentNorm g p w ∧
    2/3 * tangentNorm g p w ≤ tangentNorm g (fiberExponential F p v) (fiberDifferential S F p v w) := by
  obtain ⟨J,hJ,h0,hd,he,_⟩ :=
    P202.Geometry.ExponentialJacobi.radial_field S g C hC R hR F hF p v w
  have hI : Icc (0 : ℝ) 1 ⊆ (F.interval ⟨p,v⟩).carrier :=
    (F.interval ⟨p,v⟩).ordConnected.out (hF ⟨p,v⟩).1 hdom
  have hs : tangentNorm g (F.curve ⟨p,v⟩ 0).1 (F.curve ⟨p,v⟩ 0).2 ≤ 1/2 := by
    rw [(hF ⟨p,v⟩).2.1]
    exact hv
  have H := intrinsic_jacobi_estimates g hC hR hRm (hF ⟨p,v⟩).2.2.1 hI hs hJ hd 1
    (right_mem_Icc.mpr zero_le_one)
  have h1 : J 1 = fiberDifferential S F p v w := by
    have h := he 1 hdom
    simp only [one_smul] at h
    have aux (u : TangentSpace S p) (hu : u = v) : HEq (fiberDifferential S F p u w) (fiberDifferential S F p v w) := by
      subst u
      rfl
    exact eq_of_heq (h.trans (aux _ (one_smul ℝ v)))
  replace H := And.intro H.1 (H.2 h0)
  rw [h1, h0, P202.Geometry.SmoothMetrics.tangentNorm_zero, zero_add,
    initialIdentification, cast_norm] at H
  exact H

theorem fiber_differential_bound (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (p : X) (v w : TangentSpace S p) (hv : tangentNorm g p v ≤ 1/2)
    (hdom : (⟨p,v⟩ : Phase S) ∈ exponentialDomain F) :
    tangentNorm g (fiberExponential F p v) (fiberDifferential S F p v w) ≤
      4/3 * tangentNorm g p w :=
  (fiber_differential_estimates g hC hR hRm F hF p v w hv hdom).1

open scoped Topology
open P202.Geometry.MetricGeodesicCompleteness (global_of_phase_clusters phase_cluster_of_position_limit)

/-- Compactness supplies a cluster point of positions. Passing to a finer
filter gives enough convergence to trap the bounded velocities in one chart.
This avoids any connectedness hypothesis on the base. -/
theorem compact_global [CompactSpace X] (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (F : CurveFamily (Phase S))
    (hF : P202.GeodesicData.IsMaximalFamily S C F) (w : Phase S) :
    (F.interval w).carrier = univ := by
  apply global_of_phase_clusters S C w _ _ (hF w)
  intro b hb
  let l := 𝓝[(F.interval w).carrier] b
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb
  obtain ⟨p,_,hp⟩ := (isCompact_univ (X := X)).exists_mapClusterPt
    (u := fun s => (F.curve w s).1) (f := l) (by simp)
  obtain ⟨U,hle,hU⟩ := mapClusterPt_iff_ultrafilter.mp hp
  have hs : ∀ᶠ t in (U : Filter ℝ), tangentNorm g (F.curve w t).1 (F.curve w t).2 ≤
      tangentNorm g (F.curve w 0).1 (F.curve w 0).2 := by
    have hm : (F.interval w).carrier ∈ (U : Filter ℝ) := hle self_mem_nhdsWithin
    filter_upwards [hm] with t ht
    exact (P202.Geometry.GeodesicIVP.speed_is_constant g C hC _ _ (hF w).2.2.1 ht (hF w).1).le
  obtain ⟨z,hz⟩ := phase_cluster_of_position_limit g (q := F.curve w) hU hs
  exact ⟨z,hz.mono hle⟩

theorem short_regular [CompactSpace X] (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (p : X) (v : TangentSpace S p) (hv : tangentNorm g p v ≤ 1/2) :
    Function.Bijective (fiberDifferential S F p v) := by
  have hdom : (⟨p,v⟩ : Phase S) ∈ exponentialDomain F := by
    change (1 : ℝ) ∈ (F.interval ⟨p,v⟩).carrier
    rw [compact_global g hC F hF]
    exact mem_univ _
  have hinj : Function.Injective (fiberDifferential S F p v) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have h := (fiber_differential_estimates g hC hR hRm F hF p v w hv hdom).2
    rw [hw, P202.Geometry.SmoothMetrics.tangentNorm_zero] at h
    exact (P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff g p w).mp
      (by linarith [tangentNorm_nonneg g p w])
  let E := selectedCoordinates S p
  let G := selectedCoordinates S (fiberExponential F p v)
  let B : Euclidean n →ₗ[ℝ] Euclidean n :=
    G.toLinearMap.comp ((fiberDifferential S F p v).comp E.symm.toLinearMap)
  have hi : Function.Injective B := G.injective.comp (hinj.comp E.symm.injective)
  refine ⟨hinj, fun y => ?_⟩
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective (f := B)).mp hi (G y)
  exact ⟨E.symm x,G.injective hx⟩

open P202.Geometry.CompleteExponentialMinimizers (distance_exponential_le_norm lengthDistance_comm)
open P202.Geometry.GeodesicIVP (maximal_unique maximal_affine speed_is_constant)
open private Geo0701.DoubleMinimum.radial_velocity from
  MathGenome.Internal.RiemannianGeometry01.Geo0701.DoubleMinimum

theorem full_at [CompactSpace X] (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (F : CurveFamily (Phase S))
    (hF : P202.GeodesicData.IsMaximalFamily S C F) (p : X) : FullExponentialAt F p := by
  intro v
  change (1 : ℝ) ∈ (F.interval ⟨p,v⟩).carrier
  rw [compact_global g hC F hF]
  exact mem_univ _

theorem reverse_endpoint (F : CurveFamily (Phase S))
    (hF : P202.GeodesicData.IsMaximalFamily S C F) (z : Phase S)
    (hz : z ∈ exponentialDomain F) :
    fiberExponential F (F.curve z 1).1 (-(F.curve z 1).2) = z.1 := by
  obtain ⟨K,hK,hm⟩ := maximal_affine S C z _ _ (hF z) (-1) 1 (by norm_num) hz
  have h1 : (1 : ℝ) ∈ K.carrier := by
    rw [hK]
    change -1 * (1 : ℝ) + 1 ∈ (F.interval z).carrier
    simpa using (hF z).1
  have he := (maximal_unique S C _ _ _ _ _ hm (hF _)).2 h1
  have hh := congrArg Sigma.fst he
  have hi : affineCurve S (F.curve z) (-1) 1 0 =
      (⟨(F.curve z 1).1, -(F.curve z 1).2⟩ : Phase S) := by
    let rev := fun a : Phase S => (⟨a.1, (-1 : ℝ) • a.2⟩ : Phase S)
    change rev (F.curve z (-1 * 0 + 1)) = _
    rw [mul_zero, zero_add]
    exact congrArg (fun v => (⟨(F.curve z 1).1,v⟩ : Phase S)) (neg_one_smul ℝ (F.curve z 1).2)
  rw [hi] at hh
  simpa only [affineCurve, neg_one_mul, neg_add_cancel, neg_zero, zero_add, neg_one_smul,
    (hF z).2.1] using! hh.symm

/-- A smooth length branch is an upper support for distance. This only
needs a regular exponential at the given vector, even on the cut locus. -/
theorem nearest_normal [CompactSpace X] (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hq : IsGeodesicOn S C univ q) (x : X) (t : ℝ) (v : TangentSpace S x)
    (he : fiberExponential F x v = (q t).1) (hv : tangentNorm g x v ≤ 1/2)
    (hm : ∀ s, tangentNorm g x v ≤ lengthDistance g x (q s).1) :
    ∃ w : TangentSpace S (q t).1, tangentNorm g (q t).1 w = tangentNorm g x v ∧
      P202.MetricData.pairing g (q t).1 w (q t).2 = 0 ∧ fiberExponential F (q t).1 w = x := by
  have hdom := full_at g hC F hF x v
  let y := fiberExponential F x v
  let w : TangentSpace S y := -(F.curve ⟨x,v⟩ 1).2
  have hw : tangentNorm g y w = tangentNorm g x v := by
    have h := speed_is_constant g C hC _ _ (hF ⟨x,v⟩).2.2.1 hdom (hF ⟨x,v⟩).1
    rw [(hF ⟨x,v⟩).2.1] at h
    exact (tangentNorm_neg _ _ _).trans h
  have hw' : fiberExponential F y w = x := reverse_endpoint F hF _ hdom
  by_cases hzero : v = 0
  · have hn : w = 0 := (P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff _ _ _).mp
      (hw.trans ((P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff _ _ _).mpr hzero))
    rw [hn] at hw hw'
    change y = (q t).1 at he
    rw [he] at hw hw'
    exact ⟨0,hw,by simp [P202.MetricData.pairing],hw'⟩
  obtain ⟨U,b,ho,hy,_,hb,_,hsm,hl,_,hf⟩ :=
    Geo0701.BranchLength.branch_length S g C F hC hF x v hzero hdom
      (short_regular g hC hR hRm F hF x v hv)
  let L := fun z => tangentNorm g x (b z)
  have hjet : ∃ u : TangentSpace S y, tangentNorm g y u = tangentNorm g x v ∧
      fiberExponential F y u = x ∧ ∀ Z, scalarDerivative S L y Z = 0 →
        P202.MetricData.pairing g y u Z = 0 := by
    refine ⟨w,hw,hw',fun Z hz => ?_⟩
    have hn : tangentNorm g x v ≠ 0 := mt
      (P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff _ _ _).mp hzero
    have h := (hf Z).symm.trans hz
    rw [Geo0701.DoubleMinimum.radial_velocity C F hF x v hdom] at h
    simp only [P202.MetricData.pairing, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have hneg : ∀ a b : TangentSpace S y, P202.MetricData.pairing g y a b = 0 →
        P202.MetricData.pairing g y (-a) b = 0 := by
      intro a b hab
      rw [← neg_one_smul ℝ a, map_smul, LinearMap.smul_apply, smul_eq_mul, hab, mul_zero]
    exact hneg _ Z ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hn))
  change y = (q t).1 at he
  rw [he] at hjet
  obtain ⟨u,hu,hu',horth⟩ := hjet
  refine ⟨u,hu,horth _ ?_,hu'⟩
  have hvel := (hq t (mem_univ _)).1
  have ht : (q t).1 ∈ U := he ▸ hy
  have hd := hasDerivWithinAt_univ.mp (P202.Geometry.CurveCovariantDerivative.scalar_chain
    hvel L ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hsm _ ht)))
  have hmin : IsLocalMin (L ∘ fun s => (q s).1) t := by
    have hc := (continuousWithinAt_univ _ _).mp hvel.1
    filter_upwards [hc (ho.mem_nhds ht)] with s hs
    change L (q t).1 ≤ L (q s).1
    rw [← he]
    refine hl.trans_le ((hm s).trans ?_)
    have H := distance_exponential_le_norm g C hC F hF x (full_at g hC F hF x) (b (q s).1)
    rwa [(hb _ hs).2.1] at H
  exact hmin.hasDerivAt_eq_zero hd


section Cover
variable {m : ℕ} {T : SmoothManifold (m+1) .euclidean X}
  {D : Connection (tangentBundle T)} {A : CurvatureTensor T} {u : ℝ → Phase T}

theorem normal_cover_of_attainment [CompactSpace X] (g : P202.MetricData.RiemannianMetric T)
    (hD : IsLeviCivita g D) (hA : RepresentsCurvature D A) (hRm : curvatureBound g A)
    (F : CurveFamily (Phase T)) (hF : P202.GeodesicData.IsMaximalFamily T D F)
    {L : ℝ} (hu : isClosedGeodesic D L u)
    (E : JacobiSystem T D A realTime u m) (hE : IsOrthonormalNormalFrame g E)
    (attain : ∀ x y : X, x ∈ connectedComponent y → lengthDistance g x y < 1/2 →
      ∃ v : TangentSpace T x, fiberExponential F x v = y ∧ tangentNorm g x v = lengthDistance g x y)
    {r : ℝ} (hr : r ≤ 1/2) :
    neighborhood g u r ⊆ normalExp F E '' diskDomain m L r := by
  intro x hx
  obtain ⟨t,ht,hcomp,hlt,hm⟩ := nearest g hu hx
  rw [lengthDistance_comm g] at hlt
  obtain ⟨v,he,hv⟩ := attain x _ hcomp (hlt.trans_le hr)
  have hmin (s : ℝ) : tangentNorm g x v ≤ lengthDistance g x (u s).1 := by
    rw [hv, lengthDistance_comm g x, lengthDistance_comm g x]
    exact hm s
  obtain ⟨w,hw,hn,hexp⟩ := nearest_normal g hD hA hRm F hF hu.2.1 x t v he
    (hv.trans_le (hlt.le.trans hr)) hmin
  exact (mem_normal_image g F E hE L r x).mpr ⟨t,ht,w,(hw.trans hv).trans_lt hlt,hn,hexp⟩

theorem normal_cover [ConnectedSpace X] [CompactSpace X] (g : P202.MetricData.RiemannianMetric T)
    (hD : IsLeviCivita g D) (hA : RepresentsCurvature D A) (hRm : curvatureBound g A)
    (F : CurveFamily (Phase T)) (hF : P202.GeodesicData.IsMaximalFamily T D F)
    {L : ℝ} (hu : isClosedGeodesic D L u)
    (E : JacobiSystem T D A realTime u m) (hE : IsOrthonormalNormalFrame g E)
    {r : ℝ} (hr : r ≤ 1/2) :
    neighborhood g u r ⊆ normalExp F E '' diskDomain m L r := by
  refine normal_cover_of_attainment g hD hA hRm F hF hu E hE ?_ hr
  intro x y _ _
  exact P202.Geometry.CompleteExponentialMinimizers.attaining_vectors g D hD F hF x
    (full_at g hD F hF x) y
end Cover


open P202.Geometry.NormalMinimality (abs_pairing_le normal_chart_inverse
  normal_chart_radius_displacement_le_length radius_displacement_le_integral)
open P202.Geometry.ExponentialNormalCoordinates (zero_section_at)
open P202.CurveData (PiecewiseC1Curve length speed breakpoints velocity)
open P202.Geometry.PiecewiseCurves (speed_integrable hasVelocityAt_off_breakpoints)
open P202.Geometry.CurveCovariantDerivative (scalar_chain)
open Filter

/-- The length of a local inverse branch changes by at most the length
of any curve contained in the branch neighborhood. -/
theorem branch_displacement [CompactSpace X] (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (p : X) (v : TangentSpace S p) (hv : tangentNorm g p v < 1/2) :
    ∃ (U : Set X) (b : X → TangentSpace S p),
      IsOpen U ∧ fiberExponential F p v ∈ U ∧ b (fiberExponential F p v) = v ∧
      (∀ y ∈ U, fiberExponential F p (b y) = y) ∧
      ∀ {a d : ℝ} (c : PiecewiseC1Curve S a d), (∀ t ∈ Icc a d, c t ∈ U) →
        |tangentNorm g p (b (c d)) - tangentNorm g p (b (c a))| ≤ length g c := by
  by_cases hz : v = 0
  · subst v
    obtain ⟨E,r,R',e,_,_,_,he⟩ :=
      P202.Geometry.NormalMinimality.normal_radius_exists S g C F hF p
    refine ⟨e.source, fun y => E.symm (e y).val, e.open_source, ?_, ?_,
      fun y hy => (normal_chart_inverse g F p E R' e he y hy).2,
      fun {_ _} c hc => normal_chart_radius_displacement_le_length g C hC F hF p E R' e he c hc⟩
    · rw [(zero_section_at C F hF p).2]
      exact he.2.2.1
    · simp only [(zero_section_at C F hF p).2, he.2.2.2.1, map_zero]
  obtain ⟨V,b,ho,hvV,hb,hi,_,hsm,_,_,_⟩ :=
    Geo0701.BranchLength.branch_length S g C F hC hF p v hz (full_at g hC F hF p v)
      (short_regular g hC hR hRm F hF p v hv.le)
  let L := fun y => tangentNorm g p (b y)
  have hcont (y) (hy : y ∈ V) : ContinuousAt L y :=
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hsm y hy)).1
  let U := V ∩ L ⁻¹' Ioo 0 (1/2)
  have hu : IsOpen U := (show ContinuousOn L V from
    fun y hy => (hcont y hy).continuousWithinAt).isOpen_inter_preimage ho isOpen_Ioo
  have hvU : fiberExponential F p v ∈ U := by
    refine ⟨hvV, ?_⟩
    change tangentNorm g p (b (fiberExponential F p v)) ∈ Ioo _ _
    rw [hb]
    exact ⟨lt_of_le_of_ne (tangentNorm_nonneg _ _ _)
      (Ne.symm (mt (P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff _ _ _).mp hz)),hv⟩
  refine ⟨U,b,hu,hvU,hb,fun y hy => (hi y hy.1).2.1,?_⟩
  intro a d c hc
  let f := L ∘ c
  have hfc : ContinuousOn f (Icc a d) := fun t ht =>
    (hcont _ (hc t ht).1).comp_continuousWithinAt (c.continuousOn t ht)
  apply radius_displacement_le_integral c.ordered f (fun t => f t * deriv f t)
    (speed g c) (breakpoints c) hfc (fun t _ => tangentNorm_nonneg _ _ _)
    (fun t _ => tangentNorm_nonneg _ _ _) (speed_integrable g c)
  intro t ht htK
  have hvel := hasVelocityAt_off_breakpoints c ht htK
  have hw : HasVelocityWithinAt S c univ t (velocity S c t) := by
    obtain ⟨hc',e,he,hp,hd⟩ := hvel
    exact ⟨hc'.continuousWithinAt,e,he,hp,hd.hasDerivWithinAt⟩
  have htU := hc t ht
  have hlt : tangentNorm g p (b (c t)) ∈ Ioo (0 : ℝ) (1/2) := htU.2
  have hn : b (c t) ≠ 0 := mt
    (P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff _ _ _).mpr hlt.1.ne'
  obtain ⟨W,k,_,hwW,_,_,hleft,hs,_,hunit,hgrad⟩ :=
    Geo0701.BranchLength.branch_length S g C F hC hF p _ hn (hi _ htU.1).1
      (short_regular g hC hR hRm F hF p _ hlt.2.le)
  let K := fun y => tangentNorm g p (k y)
  have hK : SmoothManifolds.PartitionData.ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val K (c t) ∧
      ∀ Z, |scalarDerivative S K (c t) Z| ≤ tangentNorm g (c t) Z := by
    rw [← (hi _ htU.1).2.1]
    refine ⟨hs _ hwW, fun Z => ?_⟩
    unfold K
    rw [hgrad]
    exact (abs_pairing_le g _ _ _).trans (by rw [hunit, one_mul])
  have heq : f =ᶠ[𝓝 t] K ∘ c := by
    have hbcont := (hi _ htU.1).2.2.1.comp hvel.1
    filter_upwards [hbcont.eventually hleft, hvel.1 (ho.mem_nhds htU.1)] with s hs' hsV
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply] at hs'
    rw [(hi (c s) hsV).2.1] at hs'
    exact congrArg (tangentNorm g p) hs'.symm
  have hd := (hasDerivWithinAt_univ.mp (scalar_chain hw K
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hK.1))).congr_of_eventuallyEq heq
  constructor
  · simpa only [hd.deriv, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using! hd.pow 2
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ f t from tangentNorm_nonneg _ _ _), hd.deriv]
    exact mul_le_mul_of_nonneg_left (hK.2 _) (tangentNorm_nonneg _ _ _)


open P202.Geometry.CompleteExponentialMinimizers (exponential_coordinates_continuous)
open P202.Geometry.CutCriterion (fiber_norm_compact_coordinates)
open P202.Geometry.LengthDistance (componentDistance_lt_iff)

/-- Follow a short competitor as far as possible, allowing any inverse
branch whose radial length fits the accumulated length budget. Compactness
attains the furthest time and a local branch continues from there. -/
theorem lift_short_curve [CompactSpace X] (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (p : X) {a d : ℝ} (c : PiecewiseC1Curve S a d) (ha : c a = p)
    (hlen : length g c < 1/2) :
    ∃ v : TangentSpace S p, fiberExponential F p v = c d ∧ tangentNorm g p v ≤ length g c := by
  let : T2Space X := S.topologicalManifold.hausdorff
  let E := selectedCoordinates S p
  let N := fun u => tangentNorm g p (E.symm u)
  let H := fun u => fiberExponential F p (E.symm u)
  let L := fun t => ∫ s in a..t, speed g c s
  obtain ⟨hN,hK⟩ := fiber_norm_compact_coordinates g p E
  have hH : Continuous H := exponential_coordinates_continuous C F hF p (full_at g hC F hF p) E
  have hi := speed_integrable g c
  have hL : ContinuousOn L (Icc a d) := by
    rw [← uIcc_of_le c.ordered]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hle (t : ℝ) (ht : t ∈ Icc a d) : L t ≤ length g c :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun s => tangentNorm_nonneg g (c s) _) hi
  let K := {u : Euclidean n | N u ≤ 1/2}
  let A : Set (Icc a d × Euclidean n) := (univ ×ˢ K) ∩
    ({z | H z.2 = c z.1.val} ∩ {z | N z.2 ≤ L z.1.val})
  have hA : IsCompact A := by
    apply (isCompact_univ.prod (hK (1/2))).inter_right
    exact (isClosed_eq (hH.comp continuous_snd)
      ((continuousOn_iff_continuous_domRestrict.mp c.continuousOn).comp continuous_fst)).inter
      (isClosed_le (hN.comp continuous_snd)
        ((continuousOn_iff_continuous_domRestrict.mp hL).comp continuous_fst))
  have hmem (t) (ht : t ∈ Icc a d) (v : TangentSpace S p)
      (he : fiberExponential F p v = c t) (hv : tangentNorm g p v ≤ L t) :
      ((⟨t,ht⟩ : Icc a d),E v) ∈ A := by
    have hv' : N (E v) ≤ L t := by simpa only [N, E.symm_apply_apply] using hv
    exact ⟨⟨mem_univ _,hv'.trans ((hle t ht).trans hlen.le)⟩,
      show H (E v) = c t by simpa only [H, E.symm_apply_apply] using he,hv'⟩
  have hstart : A.Nonempty :=
    ⟨_,hmem a (left_mem_Icc.mpr c.ordered) 0 ((zero_section_at C F hF p).2.trans ha.symm)
      (by simp [L])⟩
  obtain ⟨⟨⟨t,ht⟩,u⟩,⟨_,he,hv⟩,hmax⟩ := hA.exists_isMaxOn hstart
    (show ContinuousOn (fun z : Icc a d × Euclidean n => z.1.val) A from
      (continuous_subtype_val.comp continuous_fst).continuousOn)
  change H u = c t at he
  change N u ≤ L t at hv
  rcases ht.2.eq_or_lt with htd | htd
  · subst t
    exact ⟨E.symm u,he,hv⟩
  obtain ⟨U,b,ho,hU,hb,hb',hdisp⟩ := branch_displacement g hC hR hRm F hF p (E.symm u)
    ((hv.trans (hle t ht)).trans_lt hlen)
  change H u ∈ U at hU
  change b (H u) = _ at hb
  rw [he] at hU hb
  have hnear : c ⁻¹' U ∈ 𝓝[≥] t :=
    (c.continuousOn t ht).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE htd) (Icc_subset_Icc_left ht.1)) (ho.mem_nhds hU)
  obtain ⟨w,hw,hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hnear
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (show t < w from hw) htd)
  have hsd := (hs'.trans_le (min_le_right _ _)).le
  have hsU : ∀ z ∈ Icc t s, c z ∈ U := fun z hz =>
    hsub ⟨hz.1,hz.2.trans_lt (hs'.trans_le (min_le_left _ _))⟩
  have hd := (le_abs_self _).trans (hdisp
    (P202.Geometry.PiecewiseCurves.restrict c t s ht.1 hs.le hsd) hsU)
  change tangentNorm g p (b (c s)) - tangentNorm g p (b (c t)) ≤ ∫ z in t..s, speed g c z at hd
  rw [hb] at hd
  have heq : L t + (∫ z in t..s, speed g c z) = L s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le c.ordered]; exact Icc_subset_Icc_right ht.2))
      (hi.mono_set (by rw [uIcc_of_le hs.le,uIcc_of_le c.ordered]; exact Icc_subset_Icc ht.1 hsd))
  have hbs : tangentNorm g p (b (c s)) ≤ L s := by
    change tangentNorm g p (E.symm u) ≤ L t at hv
    linarith
  exact False.elim (hs.not_ge (hmax (hmem s ⟨ht.1.trans hs.le,hsd⟩ _
    (hb' _ (hsU s (right_mem_Icc.mpr hs.le))) hbs)))

theorem short_attainment [CompactSpace X] (g : P202.MetricData.RiemannianMetric S)
    (hC : IsLeviCivita g C) (hR : RepresentsCurvature C R) (hRm : curvatureBound g R)
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (p y : X) (hp : p ∈ connectedComponent y) (hy : lengthDistance g p y < 1/2) :
    ∃ v : TangentSpace S p, fiberExponential F p v = y ∧ tangentNorm g p v = lengthDistance g p y := by
  let : T2Space X := S.topologicalManifold.hausdorff
  let E := selectedCoordinates S p
  let N := fun u => tangentNorm g p (E.symm u)
  let H := fun u => fiberExponential F p (E.symm u)
  obtain ⟨hN,hK⟩ := fiber_norm_compact_coordinates g p E
  have hH : Continuous H := exponential_coordinates_continuous C F hF p (full_at g hC F hF p) E
  let A := {u | N u ≤ 1/2} ∩ {u | H u = y}
  have hA : IsCompact A := (hK _).inter_right (isClosed_eq hH continuous_const)
  have happrox (r : ℝ) (hr : lengthDistance g p y < r) (hr' : r ≤ 1/2) :
      ∃ u ∈ A, N u < r := by
    obtain ⟨a,d,c,ha,hd,hl⟩ := (componentDistance_lt_iff g y ⟨p,hp⟩
      ⟨y,mem_connectedComponent⟩ r).mp hr
    obtain ⟨v,he,hv⟩ := lift_short_curve g hC hR hRm F hF p c ha (hl.trans_le hr')
    have hvr : N (E v) < r := by simpa only [N,E.symm_apply_apply] using hv.trans_lt hl
    exact ⟨E v,⟨hvr.le.trans hr',show H (E v) = y by
      simpa only [H,E.symm_apply_apply] using he.trans hd⟩,hvr⟩
  obtain ⟨u,hu,_⟩ := happrox _ hy le_rfl
  obtain ⟨w,hw,hm⟩ := hA.exists_isMinOn ⟨u,hu⟩ hN.continuousOn
  refine ⟨E.symm w,hw.2,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨z,hz,hl⟩ := happrox (N w) h hw.1
    exact hl.not_ge (hm hz)
  · have he : fiberExponential F p (E.symm w) = y := hw.2
    rw [← he]
    exact distance_exponential_le_norm g C hC F hF p (full_at g hC F hF p) _
section Cover
variable {m : ℕ} {T : SmoothManifold (m+1) .euclidean X}
  {D : Connection (tangentBundle T)} {A : CurvatureTensor T} {u : ℝ → Phase T}

theorem normal_cover_compact [CompactSpace X] (g : P202.MetricData.RiemannianMetric T)
    (hD : IsLeviCivita g D) (hA : RepresentsCurvature D A) (hRm : curvatureBound g A)
    (F : CurveFamily (Phase T)) (hF : P202.GeodesicData.IsMaximalFamily T D F)
    {L : ℝ} (hu : isClosedGeodesic D L u)
    (E : JacobiSystem T D A realTime u m) (hE : IsOrthonormalNormalFrame g E)
    {r : ℝ} (hr : r ≤ 1/2) :
    neighborhood g u r ⊆ normalExp F E '' diskDomain m L r := by
  exact normal_cover_of_attainment g hD hA hRm F hF hu E hE
    (short_attainment g hD hA hRm F hF) hr

end Cover
end Jacobi

open P202.MetricData (tangentStructure tangentRealization)
set_option maxHeartbeats 800000

def speedBound (g : P202.MetricData.RiemannianMetric S) (f : ℝ → X) : Prop :=
  ∃ v, HasVelocityWithinAt S f univ 0 v ∧ tangentNorm g (f 0) v ≤ 2

theorem speedBound_chart (g : P202.MetricData.RiemannianMetric S) (f : ℝ → X)
    (hf : speedBound g f) (c : TangentIndex S) (p : X) (hp : p ∈ c.val.source)
    (he : f 0 = p) (w : P201Specs.Space n) (hw : HasDerivAt (chart c ∘ f) w 0) :
    tangentNorm g p (∑ i, w i • coordinateVector c i p) ≤ 2 := by
  subst p
  obtain ⟨v,hv,h⟩ := hf
  let E := (tangentStructure S).fiberCoordinates.equiv c.val c.property (f 0) hp
  have hd := P202.Geometry.CurveCovariantDerivative.velocity_coordinates hv
    (mem_univ _) c.val c.property hp
  have hd' : HasDerivAt (fun s => (c.val (f s)).val) (E v) 0 :=
    hasDerivWithinAt_univ.mp hd
  have heq : WithLp.ofLp w = E v := by
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hw).unique hd'
  have hc (i : Fin n) : E (coordinateVector c i (f 0)) = Pi.single i 1 := by
    have hb : f 0 ∈ (tangentBundle S).baseSet c := by
      rw [(tangentRealization S).baseSet c]
      exact hp
    change (tangentStructure S).fiberCoordinates.equiv _ _ _ _ _ = _
    rw [← (tangentRealization S).coordinates c (f 0) hp (coordinateVector c i (f 0))]
    exact ((tangentBundle S).fiberCoordinates c (f 0) hb).apply_symm_apply (Pi.single i 1)
  suffices (∑ i, w i • coordinateVector c i (f 0)) = v by rwa [this]
  apply E.injective
  rw [_root_.map_sum, ← heq]
  ext j
  simp [hc, Finset.sum_apply, Pi.single_apply]

def ray (x : P201Specs.Space n) (i : Fin n) (t : ℝ) :=
  x + t • (EuclideanSpace.basisFun (Fin n) ℝ) i

theorem gram_bound (g : P202.MetricData.RiemannianMetric S) (f : P201Specs.Space n → X)
    (x : P201Specs.Space n) (c : TangentIndex S) (hp : f x ∈ c.val.source)
    (A : P201Specs.Space n →L[ℝ] P201Specs.Space n) (ha : HasFDerivAt (chart c ∘ f) A x)
    (hv : ∀ i, speedBound g (f ∘ ray x i)) (i j : Fin n) :
    |((coordinateMatrix A).transpose * metricMatrix g c (f x) * coordinateMatrix A) i j| ≤ 4 := by
  let v := fun k => ∑ l, coordinateMatrix A l k • coordinateVector c l (f x)
  have h (k) : tangentNorm g (f x) (v k) ≤ 2 := by
    have h0 : ray x k 0 = x := by simp [ray]
    have hd : HasDerivAt (ray x k) ((EuclideanSpace.basisFun (Fin n) ℝ) k) 0 := by
      simpa only [one_smul, id_eq, ray] using!
        (((hasDerivAt_id' (0 : ℝ)).smul_const ((EuclideanSpace.basisFun (Fin n) ℝ) k)).const_add x)
    rw [← h0] at ha
    have he := speedBound_chart g _ (hv k) c _ hp (congrArg f h0) _ (ha.comp_hasDerivAt 0 hd)
    simpa only [v, coordinateMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using! he
  have he : ((coordinateMatrix A).transpose * metricMatrix g c (f x) * coordinateMatrix A) i j =
      P202.MetricData.pairing g (f x) (v i) (v j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, v, P202.MetricData.pairing,
      _root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, metricMatrix]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he]
  exact (P202.Geometry.NormalMinimality.abs_pairing_le g _ _ _).trans ((mul_le_mul (h i) (h j)
    (tangentNorm_nonneg _ _ _) (by norm_num)).trans (by norm_num))

section Columns
variable {m : ℕ} {T : SmoothManifold (m+1) .euclidean X}
  {D : Connection (tangentBundle T)} {A : CurvatureTensor T} {u : ℝ → Phase T}

theorem vertical_speed [CompactSpace X] (g : P202.MetricData.RiemannianMetric T)
    (hD : IsLeviCivita g D) (hA : RepresentsCurvature D A) (hRm : curvatureBound g A)
    (F : CurveFamily (Phase T)) (hF : P202.GeodesicData.IsMaximalFamily T D F)
    (E : JacobiSystem T D A realTime u m) (hE : IsOrthonormalNormalFrame g E)
    (x : P201Specs.Space (m+1)) (hx : ‖(splitCoordinates m x).2‖ ≤ 1/2) (i : Fin m) :
    speedBound g (normalExp F E ∘ ray x i.succ) := by
  let a := (splitCoordinates m x).1
  let z := (splitCoordinates m x).2
  let b := EuclideanSpace.basisFun (Fin m) ℝ i
  let v := E.frame a (WithLp.ofLp z)
  let w := E.frame a (WithLp.ofLp b)
  have hs (t : ℝ) : splitCoordinates m (ray x i.succ t) = (a,z + t • b) := by
    change ((ray x i.succ t) 0, WithLp.toLp 2 (fun j : Fin m => ray x i.succ t j.succ)) =
      (x 0, WithLp.toLp 2 (fun j : Fin m => x j.succ) + t • b)
    ext <;> simp [ray,b,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  have he : normalExp F E ∘ ray x i.succ =
      fun t : ℝ => fiberExponential F (u a).1 (v + t • w) := by
    funext t
    unfold Function.comp normalExp; rw [hs]; simp only [WithLp.ofLp_add,WithLp.ofLp_smul,map_add,map_smul,v,w]
  rw [he]
  have hd := full_at g hD F hF (u a).1 v
  refine ⟨_,P202.Geometry.ExponentialJacobi.fiber_ray_velocity D F hF _ v w hd,?_⟩
  rw [cast_norm]
  have hv : tangentNorm g (u a).1 v ≤ 1/2 := by
    unfold v; rw [frame_norm g _ (hE.1 a (mem_univ _))]
    exact hx
  apply (fiber_differential_bound g hD hA hRm F hF _ v w hv hd).trans
  dsimp only [w]
  rw [frame_norm g _ (hE.1 a (mem_univ _)), WithLp.toLp_ofLp]
  have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one i
  rw [hb]
  norm_num

def horizontal (F : CurveFamily (Phase T)) (E : JacobiSystem T D A realTime u m)
    (a : ℝ) (z : P201Specs.Space m) (s : ℝ) : X :=
  fiberExponential F (u (a+s)).1 (E.frame (a+s) (WithLp.ofLp z))

theorem horizontal_eq (F : CurveFamily (Phase T)) (E : JacobiSystem T D A realTime u m)
    (x : P201Specs.Space (m+1)) :
    normalExp F E ∘ ray x 0 =
      horizontal F E (splitCoordinates m x).1 (splitCoordinates m x).2 := by
  funext t
  have hs : splitCoordinates m (ray x 0 t) =
      ((splitCoordinates m x).1 + t, (splitCoordinates m x).2) := by
    change ((ray x 0 t) 0, WithLp.toLp 2 (fun j : Fin m => ray x 0 t j.succ)) =
      (x 0 + t, WithLp.toLp 2 (fun j : Fin m => x j.succ))
    ext <;> simp [ray,EuclideanSpace.basisFun_apply]
  unfold Function.comp normalExp; rw [hs]; rfl
end Columns

theorem volumeBound_of_derivatives
    (H : ∀ {m : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
      {T : SmoothManifold (m+1) .euclidean Y}
      (g : P202.MetricData.RiemannianMetric T)
      {D : Connection (tangentBundle T)} {A : CurvatureTensor T},
      IsLeviCivita g D → RepresentsCurvature D A → curvatureBound g A →
      ∀ (F : CurveFamily (Phase T)), P202.GeodesicData.IsMaximalFamily T D F →
      ∀ {L : ℝ} {u : ℝ → Phase T}, isUnitClosedGeodesic g D L u →
      ∀ E : JacobiSystem T D A realTime u m, IsOrthonormalNormalFrame g E →
      Continuous (normalExp F E) ∧
      (∀ (c : TangentIndex T) x, normalExp F E x ∈ c.val.source →
        DifferentiableAt ℝ (chart c ∘ normalExp F E) x) ∧
      ∀ a z, ‖z‖ ≤ 1/2 → speedBound g (horizontal F E a z)) :
    Specs.IndexGeometry.GEO12.Tube.volumeBound := by
  intro d
  cases d with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,?_⟩
    intro Y _ _ T g D hD A hA hRm P q hq
    exact (no_closed_zero hq).elim
  | succ m =>
    refine ⟨1/2,tubeConstant m,by norm_num,tubeConstant_pos m,?_⟩
    intro Y _ _ T g D hD A hA hRm P q hq r hr hr'
    obtain ⟨u,hu,he⟩ := unit_parameter g hD hq
    obtain ⟨E,hE⟩ := normal_frame g hD A hA hu
    obtain ⟨F,hF⟩ := P202.Geometry.JacobiVariation.family_exists T D
    obtain ⟨hc,hd,hh⟩ := H g hD hA hRm F hF hu E hE
    rw [he r]
    apply estimate_of_cover g hu.1.1.le hr u (normalExp F E)
      (normal_cover_compact g hD hA hRm F hF hu.1 E hE hr')
    intro p
    obtain ⟨e,he',hp⟩ := T.smoothStructure.property.1.1 (normalExp F E p.val)
    let c : TangentIndex T := ⟨e,he'⟩
    refine ⟨normalExp F E ⁻¹' e.source,c,fderiv ℝ (chart c ∘ normalExp F E),
      e.open_source.preimage hc,hp,fun _ hx => hx.2,?_⟩
    intro x hx
    have hf := (hd c x hx.2).hasFDerivAt
    refine ⟨hf.hasFDerivWithinAt, gram_bound g _ _ c hx.2 _ hf ?_⟩
    have hz : ‖(splitCoordinates m x).2‖ ≤ 1/2 :=
      (mem_ball_zero_iff.mp hx.1.2).le.trans hr'
    intro i
    cases i using Fin.cases with
    | zero => rw [horizontal_eq]; exact hh _ _ hz
    | succ k => exact vertical_speed g hD hA hRm F hF E hE x hz k

open private Geo0701.PeriodicNormal.exists_global_parallel from
  MathGenome.Internal.RiemannianGeometry01.Geo0701.PeriodicNormal
open P202.JacobiVariationData
open P202.Geometry.JacobiVariation (positionSmoothAt_flow_comp variation_field_exists
  variation_jacobi variation_initial_derivative)
open P202.Geometry.CurveCovariantDerivative (velocity_unique ordinary_reparam velocity_reparam)
section Horizontal
variable {m : ℕ} {T : SmoothManifold (m+1) .euclidean X}
  {D : Connection (tangentBundle T)} {A : CurvatureTensor T} {u : ℝ → Phase T}

theorem smooth_frame (E : JacobiSystem T D A realTime u m)
    (hu : IsGeodesicOn T D univ u) (z : P201Specs.Space m) :
    P202.CriticalityData.SmoothFieldAlongOn T (fun t => (u t).1)
      (fun t => E.frame t (WithLp.ofLp z)) univ := by
  obtain ⟨W,_,hs,_,hw⟩ := Geo0701.PeriodicNormal.exists_global_parallel D
    (γ := fun t => (u t).1)
    (fun a b => P202.Geometry.GeodesicCriticalityCorners.geodesic_position_smoothCurveOn
      D realTime u hu (subset_univ _)) (E.frame 0 (WithLp.ofLp z))
  rw [hw (fun t => E.frame t (WithLp.ofLp z)) rfl
    (fun t => E.frame_parallel _ t (mem_univ _))]
  exact hs

theorem horizontal_speed [CompactSpace X] (g : P202.MetricData.RiemannianMetric T)
    (hD : IsLeviCivita g D) (hA : RepresentsCurvature D A) (hRm : curvatureBound g A)
    (F : CurveFamily (Phase T)) (hF : P202.GeodesicData.IsMaximalFamily T D F)
    {L : ℝ} (hu : isUnitClosedGeodesic g D L u)
    (E : JacobiSystem T D A realTime u m) (hE : IsOrthonormalNormalFrame g E)
    (a : ℝ) (z : P201Specs.Space m) (hz : ‖z‖ ≤ 1/2) :
    speedBound g (horizontal F E a z) := by
  let v : ℝ → Phase T := fun s => ⟨(u (a+s)).1, E.frame (a+s) (WithLp.ofLp z)⟩
  have hv := smooth_frame E hu.1.2.1 z
  have hg (s : ℝ) : IsGeodesicOn T D univ (F.curve (v s)) := by
    rw [← compact_global g hD F hF (v s)]
    exact (hF _).2.2.1
  let V : GeodesicVariation D (F.curve (v 0)) univ :=
    { width := 1
      width_pos := one_pos
      phase := fun p => F.curve (v p.1) p.2
      central := fun _ => rfl
      geodesic := fun s _ => hg s
      smooth := by
        intro s _ t _
        obtain ⟨e,he,hp,f,hf,_,heq⟩ := hv.2 (a+s) (mem_univ _)
        rw [nhdsWithin_univ] at heq
        have hsc : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => a+r) s :=
          contDiffAt_const.add contDiffAt_id
        have h := positionSmoothAt_flow_comp D F hF v 0 s t
          ((continuousOn_univ.mp hv.1).continuousAt.comp hsc.continuousAt)
          ((tangentStructure T).chart e he)
          (SmoothManifolds.TangentBundle.chart_mem T (tangentStructure T) e he)
          (by rw [(tangentStructure T).chart_source]; exact hp)
          ((hf.congr_of_eventuallyEq heq).comp s hsc)
          (by change t - 0 ∈ (F.interval (v s)).carrier
              rw [compact_global g hD F hF]; exact mem_univ _)
        simpa only [sub_zero] using h }
  obtain ⟨J,hJ⟩ := variation_field_exists D V
  have hj := variation_jacobi T g D hD A hA univ isOpen_univ _ V J hJ
  have h0 : (fun s => V.phase (s,0)) = v := funext fun s => (hF (v s)).2.1
  have hφ : HasDerivAt (fun r : ℝ => a+r) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add a
  have hjet : HasInitialVelocityJet V 0 0 := by
    change (fun w : ℝ → Phase T => HasCovariantDerivativeAt D
      (fun s => (w s).1) (fun s => (w s).2) 0 0) (fun s => V.phase (s,0))
    rw [h0]
    have h := ordinary_reparam D (E.frame_parallel (WithLp.ofLp z) (a+0) (mem_univ _)) hφ
    rw [one_smul] at h
    exact h
  have hi := variation_initial_derivative g D hD isOpen_univ V J hJ 0 (mem_univ _) 0 hjet
  have hn : tangentNorm g (F.curve (v 0) 0).1 (J 0) = 1 := by
    have hin : ∀ (w : ℝ → Phase T), w = v → ∀ y : TangentSpace T (w 0).1,
        HasVelocityWithinAt T (fun s => (w s).1) univ 0 y → tangentNorm g (w 0).1 y = 1 := by
      rintro _ rfl y hy
      have ht := velocity_reparam (hu.1.2.1 (a+0) (mem_univ _)).1
        hφ.hasDerivWithinAt (mapsTo_univ _ univ)
      rw [one_smul] at ht
      rw [velocity_unique (mem_univ _) (uniqueDiffWithinAt_univ) hy ht]
      exact hu.2 _
    exact hin _ h0 (J 0) (hJ 0 (mem_univ _))
  have hs : tangentNorm g (F.curve (v 0) 0).1 (F.curve (v 0) 0).2 ≤ 1/2 := by
    rw [(hF (v 0)).2.1]
    dsimp only [v]
    rw [frame_norm g _ (hE.1 _ (mem_univ _)),WithLp.toLp_ofLp]
    exact hz
  have hb := intrinsic_jacobi_bound (I := realTime) g hD hA hRm (hg 0)
    (subset_univ _) hs hj hi 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨J 1,hJ 1 (mem_univ _),hb.trans ?_⟩
  rw [hn]
  simp
  norm_num
end Horizontal

open SmoothManifolds.ModelData (Euclidean)
open scoped Topology
open Filter
open P202.Geometry.GeodesicIVP (chartVelocity_eq domain_open_smooth)
section Joint
variable {m : ℕ} {T : SmoothManifold (m+1) .euclidean X}
  {D : Connection (tangentBundle T)} {A : CurvatureTensor T} {u : ℝ → Phase T}

def initialPhase (E : JacobiSystem T D A realTime u m) (x : P201Specs.Space (m+1)) :
    Phase T := ⟨(u (x 0)).1,E.frame (x 0) (fun i => x i.succ)⟩

theorem phase_differentiable (hu : IsGeodesicOn T D univ u)
    (E : JacobiSystem T D A realTime u m) (x : P201Specs.Space (m+1))
    (c : TangentIndex T) (hp : (u (x 0)).1 ∈ c.val.source) :
    let e := (tangentStructure T).chart c.val c.property
    ContinuousAt (initialPhase E) x ∧
      DifferentiableAt ℝ (fun y => (e (initialPhase E y)).val) x := by
  let e := (tangentStructure T).chart c.val c.property
  let w (i : Fin m) : ℝ → Phase T := fun t =>
    ⟨(u t).1,E.frame t (Pi.basisFun ℝ (Fin m) i)⟩
  have hd (i : Fin (m+1)) : DifferentiableAt ℝ (fun y : P201Specs.Space (m+1) => y i) x :=
    (PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i).differentiableAt
  have hv := (hu (x 0) (mem_univ _)).1
  have hc : ContinuousAt (fun y : P201Specs.Space (m+1) => (u (y 0)).1) x :=
    (hv.1.continuousAt (by simp)).comp (f := fun y : P201Specs.Space (m+1) => y 0) (hd 0).continuousAt
  have hnear : ∀ᶠ y : P201Specs.Space (m+1) in 𝓝 x, (u (y 0)).1 ∈ c.val.source :=
    hc.eventually (c.val.open_source.eventually_mem hp)
  have hsrc : ∀ᶠ y in 𝓝 x, initialPhase E y ∈ e.source := by
    unfold e
    rw [(tangentStructure T).chart_source]
    exact hnear
  have hb : (u (x 0)).1 ∈ (tangentBundle T).baseSet c := by
    rw [(tangentRealization T).baseSet c]
    exact hp
  have hvel (i : Fin m) : DifferentiableAt ℝ (chartVelocity T c (w i)) (x 0) := by
    obtain ⟨a,ha⟩ := P202.Geometry.CurveCovariantDerivative.exists_coefficients_deriv D
      (mem_univ _) (E.frame_parallel (Pi.basisFun ℝ (Fin m) i) (x 0) (mem_univ _))
      (SmoothManifolds.ConstantRankBundles.trivializationFrame (tangentBundle T) c) hb
    exact (hasDerivWithinAt_univ.mp ha).differentiableAt
  have hpos := hasDerivWithinAt_univ.mp
    (P202.Geometry.CurveCovariantDerivative.velocity_coordinates hv (mem_univ _) c.val c.property hp)
  let L := (tangentStructure T).productCoordinates.linearEquiv.toContinuousLinearMap
  let f (y : P201Specs.Space (m+1)) := L ((c.val (u (y 0)).1).val,
    ∑ i : Fin m, y i.succ • chartVelocity T c (w i) (y 0))
  have hf : DifferentiableAt ℝ f x := by
    apply L.differentiableAt.comp x
    apply DifferentiableAt.prodMk (hpos.differentiableAt.comp x (hd 0))
    exact DifferentiableAt.fun_sum fun i _ => (hd i.succ).smul ((hvel i).comp x (hd 0))
  have heq : (fun y => (e (initialPhase E y)).val) =ᶠ[𝓝 x] f := by
    filter_upwards [hnear] with y hy
    unfold e f
    rw [(tangentStructure T).chart_apply c.val c.property (initialPhase E y) hy]
    have he : (fun i : Fin m => y i.succ) =
        ∑ i : Fin m, y i.succ • Pi.basisFun ℝ (Fin m) i := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [chartVelocity_eq c (w _) (y 0) hy]
    dsimp only [initialPhase,w,L,ContinuousLinearEquiv.coe_coe]
    rw [he]
    simp only [_root_.map_sum,map_smul]
  have hd' := hf.congr_of_eventuallyEq heq
  refine ⟨?_,hd'⟩
  have hc' : ContinuousAt (fun y => e (initialPhase E y)) x :=
    tendsto_subtype_rng.mpr hd'.continuousAt
  exact ((e.continuousAt_symm (e.map_source hsrc.self_of_nhds)).comp (f := fun y => e (initialPhase E y)) hc').congr
    (hsrc.mono fun y hy => e.left_inv hy)

theorem normal_differentiable [CompactSpace X] (g : P202.MetricData.RiemannianMetric T)
    (hD : IsLeviCivita g D)
    (F : CurveFamily (Phase T)) (hF : P202.GeodesicData.IsMaximalFamily T D F)
    (hu : IsGeodesicOn T D univ u) (E : JacobiSystem T D A realTime u m) :
    Continuous (normalExp F E) ∧
    ∀ (c : TangentIndex T) x, normalExp F E x ∈ c.val.source →
      DifferentiableAt ℝ (chart c ∘ normalExp F E) x := by
  let v := initialPhase E
  have h (x : P201Specs.Space (m+1)) : ContinuousAt (normalExp F E) x ∧
      ∀ c : TangentIndex T, normalExp F E x ∈ c.val.source →
        DifferentiableAt ℝ (chart c ∘ normalExp F E) x := by
    obtain ⟨d,hd,hp⟩ := T.smoothStructure.property.1.1 (u (x 0)).1
    let c : TangentIndex T := ⟨d,hd⟩
    let e := (tangentStructure T).chart d hd
    have he := SmoothManifolds.TangentBundle.chart_mem T (tangentStructure T) d hd
    have hve : v x ∈ e.source := by
      unfold e
      rw [(tangentStructure T).chart_source]
      exact hp
    obtain ⟨hc,hv⟩ := phase_differentiable hu E x c hp
    have hL : ContinuousAt (fun y => ((1 : ℝ),v y)) x := continuousAt_const.prodMk hc
    have ht : ((1:ℝ),v x) ∈ flowDomain F := full_at g hD F hF _ _
    have hs : P202.GeodesicData.PositionSmoothAt T F (1,v x) :=
      ((domain_open_smooth T D F hF).2 _ ht).2
    refine ⟨hs.1.comp (f := fun y => ((1:ℝ),v y)) hL,?_⟩
    intro b hb
    obtain ⟨U,ho,hm,H,hH,hrep⟩ := hs.2 e he b.val b.property hve hb
    have hcoord : DifferentiableAt ℝ (fun y => ((1:ℝ),(e (v y)).val)) x :=
      (differentiableAt_const (1:ℝ)).prodMk hv
    have hd' : DifferentiableAt ℝ (fun y => (b.val (normalExp F E y)).val) x :=
      (((hH.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).comp x hcoord).congr_of_eventuallyEq
        (hrep.comp_tendsto hL).symm
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.differentiableAt.comp x hd'
  exact ⟨continuous_iff_continuousAt.mpr (fun x => (h x).1), fun c x => (h x).2 c⟩
end Joint

theorem volumeBound : Specs.IndexGeometry.GEO12.Tube.volumeBound := by
  apply volumeBound_of_derivatives
  intro m Y _ _ T g D A hD hA hRm F hF L u hu E hE
  obtain ⟨hc,hd⟩ := normal_differentiable g hD F hF hu.1.2.1 E
  exact ⟨hc,hd,horizontal_speed g hD hA hRm F hF hu E hE⟩

end IndexGeometry.GEO12.Tube
