import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarGradientTest
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakGradient
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarIntegration
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LipschitzSobolev
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.FlatLocalEuclidean
import MathGenome.Internal.FourierSobolev.P102.U4.BiLipschitzPullback
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PolarIntegration
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakGradient
set_option autoImplicit false

namespace Geo0701.PolarGradientTest

open Set Filter TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Topology
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open P202.ExponentialData P202.ExponentialJacobiData P202.CutCriterionData
open P202.CutTimeData P202.CutPolarData P202.PolarVolumeData
open P202.Geometry
open Geo0701.WeakLaplacianSpec
open _root_.Specs.Geo0701.PolarGradientTest
open _root_.Specs.Geo0701.LocalScalar (gradientValue)

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem distance_abs_sub_le (g : RiemannianMetric S) (p x y : M) :
    |lengthDistance g p x - lengthDistance g p y| ≤ lengthDistance g x y := by
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  let := d
  simpa only [← hd, dist_comm p] using abs_dist_sub_le x y p

private theorem distance_locallyLipschitz (g : RiemannianMetric S) (p : M) :
    locallyLipschitz g ⊤ (lengthDistance g p) := by
  intro x hx
  refine ⟨⊤, hx, le_rfl, 1, fun y _ z _ => ?_⟩
  simpa only [NNReal.coe_one, one_mul] using distance_abs_sub_le g p y z

section ChartCalculus

open SmoothManifolds.ModelData SmoothManifolds.BundleOperationsData
open SmoothManifolds.TangentBundleData

omit [ConnectedSpace M] in
private theorem chart_differential (c : TangentIndex S) (f : M → ℝ)
    {x : P201Specs.Space n} (hx : x ∈ (chart c).target)
    (hs : _root_.Specs.Geo0701.LocalScalarCalculus.SmoothAt (S := S) f ((chart c).symm x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (f ∘ (chart c).symm) x ∧
    ∀ i : Fin n, scalarDerivative S f ((chart c).symm x)
        (coordinateVector c i ((chart c).symm x)) =
      fderiv ℝ (f ∘ (chart c).symm) x (P201Specs.coordinate n i) := by
  let q := (chart c).symm x
  have hq : q ∈ c.val.source := (chart c).map_target hx
  have hqb : q ∈ (tangentBundle S).baseSet c := by
    rw [(tangentRealization S).baseSet]
    exact hq
  obtain ⟨W, hW, hqW, A, hA, heq⟩ :=
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs).2 c.val c.property hq
  let E := EuclideanSpace.equiv (Fin n) ℝ
  have hco (y : M) : E (chart c y) = (c.val y).val := rfl
  have hEq : E x = (c.val q).val := by rw [← hco, (chart c).right_inv hx]
  have hAat : ContDiffAt ℝ (⊤ : ℕ∞) A (E x) :=
    by rw [hEq]; exact hA.contDiffAt (hW.mem_nhds hqW)
  have hF : (f ∘ (chart c).symm) =ᶠ[𝓝 x] A ∘ E := by
    filter_upwards [heq.comp_tendsto ((chart c).continuousAt_symm hx),
      (chart c).open_target.mem_nhds hx] with y hy hyt
    change A (c.val ((chart c).symm y)).val = f ((chart c).symm y) at hy
    change f ((chart c).symm y) = A (E y)
    rw [← hy, ← hco, (chart c).right_inv hyt]
  refine ⟨(hAat.comp x E.contDiff.contDiffAt).congr_of_eventuallyEq hF, ?_⟩
  intro i
  rw [FlatLocalEuclidean.scalarDerivative_eq_fderiv c q hqb f A W hW hqW hA heq,
    hF.fderiv_eq, fderiv_comp x (hAat.differentiableAt (by simp)) E.differentiableAt,
    ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply, hEq]
  congr 1
  rw [coordinateVector, ← SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply
    (tangentBundle S) c q hqb, LinearEquiv.apply_symm_apply]
  ext j
  simp [E, P102.U4.coordinateVector, EuclideanSpace.basisFun_apply, Pi.single_apply]

omit [ConnectedSpace M] in
private theorem ae_of_chart (g : RiemannianMetric S) (V : Opens M) (P : M → Prop)
    (h : ∀ c : TangentIndex S,
      ∀ᵐ x ∂P201Specs.domainMeasure (chartDomain c V), P ((chart c).symm x)) :
    letI : MeasurableSpace M := borel M
    ∀ᵐ x ∂(P202.CutNullData.volume g).restrict V, P x := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  rw [ae_iff, Measure.restrict_apply' V.isOpen.measurableSet]
  apply CutLocusNull.coordinate_null g
  intro e he
  let c : TangentIndex S := ⟨e, he⟩
  let B : Set (P201Specs.Space n) := {x | ¬ P ((chart c).symm x)} ∩ chartDomain c V
  have hB : volume B = 0 := by
    have h' := ae_iff.mp (h c)
    rwa [Measure.restrict_apply' (chartDomain c V).isOpen.measurableSet] at h'
  let E := EuclideanSpace.equiv (Fin n) ℝ
  have hEB : (volume : Measure (Euclidean n)) (E '' B) = 0 := by
    rw [← (PiLp.volume_preserving_ofLp (Fin n)).map_eq]
    change (Measure.map E.toHomeomorph volume) (E '' B) = 0
    rw [E.toHomeomorph.measurableEmbedding.map_apply]
    change volume (E ⁻¹' (E '' B)) = 0
    rwa [Set.preimage_image_eq _ E.injective]
  apply measure_mono_null (t := E '' B) _ hEB
  rintro _ ⟨y, ⟨⟨hy, hyV⟩, hye⟩, rfl⟩
  have hyc : y ∈ (chart c).source := hye
  refine ⟨chart c y, ⟨?_, ?_⟩, rfl⟩
  · exact fun hp => hy (by rwa [(chart c).left_inv hyc] at hp)
  · exact ⟨(chart c).map_source hyc, by simpa only [mem_preimage, (chart c).left_inv hyc] using hyV⟩

omit [ConnectedSpace M] in
private theorem ae_classical_on (hre : Geo0701.WeakGradientSpec.gradient_restrictType.{u})
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hn : 0 < n)
    (V : Opens M) (f : M → ℝ) (G : (p : M) → TangentSpace S p)
    (hG : isWeakGradient g ⊤ f G)
    (hsm : ∀ x ∈ V, _root_.Specs.Geo0701.LocalScalarCalculus.SmoothAt (S := S) f x) :
    letI : MeasurableSpace M := borel M
    ∀ᵐ p ∂(P202.CutNullData.volume g).restrict V, G p = gradientValue g f p := by
  let : MeasurableSpace M := borel M
  apply ae_of_chart
  intro c
  let Ω := chartDomain c V
  let q := (chart c).symm
  let f₀ := f ∘ q
  let d (i : Fin n) := fun x => fderiv ℝ f₀ x (P201Specs.coordinate n i)
  let b (i : Fin n) := fun x => pairing g (q x) (G (q x)) (coordinateVector c i (q x))
  have hm (x : P201Specs.Space n) (hx : x ∈ Ω) :
      ContDiffAt ℝ (⊤ : ℕ∞) f₀ x ∧ ∀ i,
        scalarDerivative S f (q x) (coordinateVector c i (q x)) = d i x :=
    chart_differential c f hx.1 (hsm _ hx.2)
  have hLip : LocallyLipschitzOn (Ω : Set (P201Specs.Space n)) f₀ := by
    intro x hx
    obtain ⟨K, T, hT, hLT⟩ :=
      ((hm x hx).1.of_le (by simp)).exists_lipschitzOnWith
    exact ⟨K, T, mem_nhdsWithin_of_mem_nhds hT, hLT⟩
  have hD : ∀ᵐ x ∂P201Specs.domainMeasure Ω, HasFDerivAt f₀ (fderiv ℝ f₀ x) x :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      ((hm x hx).1.differentiableAt (by simp)).hasFDerivAt
  have hCD : ContDiffOn ℝ (⊤ : ℕ∞) f₀ Ω := fun x hx => (hm x hx).1.contDiffWithinAt
  have hd (i : Fin n) : LocallyIntegrableOn (d i) Ω volume := by
    have hF : ContinuousOn (fderiv ℝ f₀) Ω :=
      hCD.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
    exact (hF.clm_apply continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
  have hweak := hre g ⊤ V f G le_top hG c
  have hb (i : Fin n) : b i =ᵐ[P201Specs.domainMeasure Ω] d i := by
    apply (P102.U4.regular_injectivity n ℝ Ω _ _ (hweak.2 i).2.1 (hd i)).mp
    exact (hweak.2 i).2.2.symm.trans
      (P102.U4.weakDerivative_of_locallyLipschitzOn hn Ω f₀ (fderiv ℝ f₀) hLip hD i (hd i))
  have hforall : ∀ᵐ x ∂P201Specs.domainMeasure Ω, ∀ i, b i x = d i x :=
    ae_all_iff.mpr hb
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hforall] with x hx hbx
  have hq : q x ∈ (tangentBundle S).baseSet c := by
    rw [(tangentRealization S).baseSet]
    exact (chart c).map_target hx.1
  apply (P202.ScalarData.musical g (q x)).injective
  apply ((SmoothManifolds.ConstantRankBundles.trivializationFrame (tangentBundle S) c).basis
    ⟨q x, hq⟩).ext
  intro i
  rw [ScalarCalculus.coordinate_frame_vector]
  change b i x = pairing g (q x) (gradientValue g f (q x)) (coordinateVector c i (q x))
  rw [(LocalScalarCalculus.scalar_identities g C f (q x) (hsm _ hx.2)).1]
  exact (hbx i).trans ((hm x hx).2 i).symm

/-- In a small convex coordinate ball, straight segments have length bounded
by a constant times coordinate displacement. -/
private theorem chart_distance_locallyLipschitz (g : RiemannianMetric S) (p : M)
    (c : TangentIndex S) :
    LocallyLipschitzOn (chart c).target (lengthDistance g p ∘ (chart c).symm) := by
  let b := chart c
  let E := EuclideanSpace.equiv (Fin n) ℝ
  intro x hx
  let y := b.symm x
  have hy : y ∈ c.val.source := b.map_target hx
  obtain ⟨V, hV, hyV, δ, hδ, hsmall⟩ :=
    LocalShortCurves.coordinateNorm_small g c.val c.property y hy 1 (by norm_num)
  have hopen : IsOpen (b.target ∩ b.symm ⁻¹' V) :=
    b.isOpen_inter_preimage_symm hV
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds (show x ∈ b.target ∩ b.symm ⁻¹' V from ⟨hx, hyV⟩))
  have hnorm (q : M) (hq : q ∈ V) (hqc : q ∈ c.val.source) (z : Euclidean n) :
      LocalShortCurves.coordinateNorm g c.val c.property q z ≤ 2 / δ * ‖z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    let a := δ / (2 * ‖z‖)
    have ha : 0 < a := div_pos hδ (mul_pos (by norm_num) (norm_pos_iff.mpr hz))
    have hs : ‖a • z‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      dsimp [a]
      have hz' := norm_pos_iff.mpr hz
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2 * ‖z‖)).mpr
      nlinarith
    have hb := hsmall q hq (a • z) hs
    let Q := (tangentStructure S).fiberCoordinates.equiv c.val c.property q hqc
    have hn (w : Euclidean n) :
        LocalShortCurves.coordinateNorm g c.val c.property q w =
          tangentNorm g q (Q.symm w) := by
      have h := LocalShortCurves.coordinateNorm_eq g c.val c.property q hqc (Q.symm w)
      change LocalShortCurves.coordinateNorm g c.val c.property q (Q (Q.symm w)) = _ at h
      rwa [Q.apply_symm_apply] at h
    rw [hn, map_smul, SmoothMetrics.tangentNorm_smul, abs_of_pos ha, ← hn] at hb
    have hmul := (mul_lt_mul_iff_left₀ ha).mp
      (show LocalShortCurves.coordinateNorm g c.val c.property q z * a <
        (2 / δ * ‖z‖) * a from by
        rw [show (2 / δ * ‖z‖) * a = 1 by dsimp [a]; field_simp]
        simpa [mul_comm] using hb)
    exact hmul.le
  let K : ℝ≥0 := ⟨2 / δ, by positivity⟩
  refine ⟨K * ‖E.toContinuousLinearMap‖₊, Metric.ball x r,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  let A : ℝ →ᵃ[ℝ] P201Specs.Space n := AffineMap.lineMap s t
  let γ : ℝ → M := b.symm ∘ A
  have hA (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : A u ∈ b.target ∩ b.symm ⁻¹' V :=
    hrsub ((convex_ball x r).lineMap_mem hs ht hu)
  have hγ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ContinuousAt γ u :=
    (b.continuousAt_symm (hA u hu).1).comp (AffineMap.contDiff_lineMap s t (n := 1)).continuous.continuousAt
  have hsγ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : γ u ∈ c.val.source :=
    b.map_target (hA u hu).1
  have hcoords (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (fun z => (c.val (γ z)).val) =ᶠ[𝓝 u] AffineMap.lineMap (E s) (E t) := by
    have hnear : ∀ᶠ z in 𝓝 u, A z ∈ b.target :=
      (AffineMap.contDiff_lineMap s t (n := 1)).continuous.continuousAt
        (b.open_target.mem_nhds (hA u hu).1)
    filter_upwards [hnear] with z hz
    change E (b (b.symm (A z))) = AffineMap.lineMap (E s) (E t) z
    rw [b.right_inv hz]
    simp [A, AffineMap.lineMap_apply_module]
  let d : P202.CurveData.PiecewiseC1Curve S 0 1 :=
    { ordered := by norm_num
      toFun := γ
      continuousOn := fun u hu => (hγ u hu).continuousWithinAt
      pieces := 1
      node := ![0, 1]
      monotone_node := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> norm_num at *
      first_node := rfl
      last_node := rfl
      regular := by
        intro i
        fin_cases i
        intro u hu
        have hu' : u ∈ Icc (0 : ℝ) 1 := hu
        exact ⟨c.val, c.property, hsγ u hu', AffineMap.lineMap (E s) (E t),
          (AffineMap.contDiff_lineMap _ _).contDiffAt,
          (hcoords u hu').self_of_nhds.symm, (hcoords u hu').filter_mono nhdsWithin_le_nhds⟩ }
  have hlen : P202.CurveData.length g d ≤ (K : ℝ) * ‖E t - E s‖ := by
    have hsbound (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
        P202.CurveData.speed g d u ≤ (K : ℝ) * ‖E t - E s‖ := by
      have hu' := Ioo_subset_Icc_self hu
      have hvel := PiecewiseCurves.velocity_eq_coordinateExtension
        (hγ u hu') (Icc_mem_nhds hu.1 hu.2) c.val c.property (hsγ u hu')
        (AffineMap.contDiff_lineMap (E s) (E t)).contDiffAt
        ((hcoords u hu').filter_mono nhdsWithin_le_nhds)
      have hv : (tangentStructure S).fiberCoordinates.equiv c.val c.property (γ u)
          (hsγ u hu') (P202.CurveData.velocity S γ u) = E t - E s := by
        rw [hvel, LinearEquiv.apply_symm_apply, AffineMap.hasDerivAt_lineMap.deriv]
      have hbound := hnorm (γ u) (hA u hu').2 (hsγ u hu') (E t - E s)
      rw [← hv, LocalShortCurves.coordinateNorm_eq, hv] at hbound
      exact hbound
    simpa only [P202.CurveData.length, intervalIntegral.integral_const, sub_zero, one_smul] using
      intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
        (MetricFoundation.speed_integrable g d) intervalIntegrable_const hsbound
  have hdist : lengthDistance g (b.symm s) (b.symm t) ≤ P202.CurveData.length g d := by
    simpa only [d, γ, A, Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using CompleteExponentialMinimizers.lengthDistance_le_length g d
  have hdiff := (E.toContinuousLinearMap.le_opNorm (t - s))
  rw [ContinuousLinearEquiv.coe_coe, map_sub] at hdiff
  rw [Real.dist_eq]
  exact (distance_abs_sub_le g p (b.symm s) (b.symm t)).trans (hdist.trans (hlen.trans (by
    rw [NNReal.coe_mul, coe_nnnorm, mul_assoc, dist_comm s t, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hdiff K.coe_nonneg)))

open private chartEmbedding chartEmbedding_measurableEmbedding chartWeight
  chartWeight_continuous measure_chart_local from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

omit [ConnectedSpace M] in
private theorem ae_chart_of_volume (g : RiemannianMetric S) (c : TangentIndex S)
    (P : M → Prop) :
    letI : MeasurableSpace M := borel M
    (∀ᵐ q ∂P202.CutNullData.volume g, P q) →
    ∀ᵐ x ∂P201Specs.domainMeasure (chartDomain c ⊤), P ((chart c).symm x) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro h
  let μ := P202.CutNullData.volume g
  have hμ := (RiemannianVolume.measure_representation_exists g).choose_spec.1
  let : μ.Regular := hμ.1
  let e := c.val
  let A : Set e.source := {q | ¬ P q.val}
  let K := (tangentStructure S).fiberCoordinates
  have hA : (μ.comap (Subtype.val : e.source → M)) A = 0 := by
    rw [(MeasurableEmbedding.subtype_coe e.open_source.measurableSet).comap_apply]
    exact measure_mono_null (by rintro _ ⟨q,hq,rfl⟩; exact hq) (ae_iff.mp h)
  have hweight (q : e.source) : 0 < chartWeight g K e c.property q := by
    rw [chartWeight, (RiemannianVolume.density_coordinates g K e c.property q).1]
    exact (RiemannianVolume.density_coordinates g K e c.property q).2
  rw [measure_chart_local g μ hμ.2.2 K e c.property] at hA
  have hAc := withDensity_absolutelyContinuous'
    (chartWeight_continuous g K e c.property).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun q => (ENNReal.ofReal_pos.mpr (hweight q)).ne') hA
  rw [(chartEmbedding_measurableEmbedding e).comap_apply] at hAc
  rw [ae_iff, Measure.restrict_apply' (chartDomain c ⊤).isOpen.measurableSet]
  let E := EuclideanSpace.equiv (Fin n) ℝ
  have hzero : volume (E ⁻¹' (chartEmbedding e '' A)) = 0 := by
    have hm := E.toHomeomorph.measurableEmbedding.map_apply (μ := (volume : Measure (P201Specs.Space n)))
      (chartEmbedding e '' A)
    change (Measure.map (@WithLp.ofLp 2 (Fin n → ℝ)) volume) (chartEmbedding e '' A) = _ at hm
    rw [(PiLp.volume_preserving_ofLp (Fin n)).map_eq] at hm
    exact hm.symm.trans hAc
  apply measure_mono_null (t := E ⁻¹' (chartEmbedding e '' A)) _ hzero
  intro x hx
  have hx' : x ∈ (chart c).target := hx.2.1
  refine ⟨⟨(chart c).symm x, (chart c).map_target hx'⟩, hx.1, ?_⟩
  change E (chart c ((chart c).symm x)) = E x
  rw [(chart c).right_inv hx']

end ChartCalculus

variable (g : RiemannianMetric S) (C : Connection (tangentBundle S))
  (F : CurveFamily (Phase S)) (p : M)

private theorem ray_time (hc : LengthMetricComplete g) (hC : IsLeviCivita g C)
    (hF : IsMaximalFamily S C F) (v : TangentSpace S p) (t : ℝ) :
    t ∈ (F.interval ⟨p, v⟩).carrier := by
  rw [(HopfRinow.hopf_rinow S g C hC).1.mp hc _ _ _ (hF ⟨p, v⟩)]
  exact mem_univ _

omit [ConnectedSpace M] in
private theorem rescale_phase (hF : IsMaximalFamily S C F) (v : TangentSpace S p) (t : ℝ)
    (ht : t ≠ 0) (htime : t ∈ (F.interval ⟨p, v⟩).carrier) :
    F.curve ⟨p, t • v⟩ 1 = ⟨(F.curve ⟨p, v⟩ t).1, t • (F.curve ⟨p, v⟩ t).2⟩ := by
  obtain ⟨J, hJ, hmax⟩ := GeodesicIVP.maximal_affine S C ⟨p, v⟩
    (F.interval ⟨p, v⟩) (F.curve ⟨p, v⟩) (hF ⟨p, v⟩) t 0 ht (hF ⟨p, v⟩).1
  have hi : affineCurve S (F.curve ⟨p, v⟩) t 0 0 = (⟨p, t • v⟩ : Phase S) := by
    change (⟨(F.curve ⟨p, v⟩ (t * 0 + 0)).1, t • (F.curve ⟨p, v⟩ (t * 0 + 0)).2⟩ : Phase S) = _
    rw [mul_zero, add_zero, (hF ⟨p, v⟩).2.1]
  rw [hi] at hmax
  obtain ⟨hI, hq⟩ := GeodesicIVP.maximal_unique S C ⟨p, t • v⟩
    (F.interval ⟨p, t • v⟩) J (F.curve ⟨p, t • v⟩)
    (affineCurve S (F.curve ⟨p, v⟩) t 0) (hF ⟨p, t • v⟩) hmax
  have hone : (1 : ℝ) ∈ (F.interval ⟨p, t • v⟩).carrier := by
    rw [hI, hJ]
    simpa only [affineDomain, mem_ofPred_eq, mul_one, add_zero] using htime
  have hs := hq hone
  change F.curve ⟨p, t • v⟩ 1 =
    ⟨(F.curve ⟨p, v⟩ (t * 1 + 0)).1, t • (F.curve ⟨p, v⟩ (t * 1 + 0)).2⟩ at hs
  rw [mul_one, add_zero] at hs
  exact hs

private theorem ray_test_derivative (hc : LengthMetricComplete g) (hC : IsLeviCivita g C)
    (hF : IsMaximalFamily S C F) (φ : GlobalSmooth S) (v : UnitDirection g p) (t : ℝ) :
    HasDerivAt (fun s => φ.val (F.curve ⟨p, v.val⟩ s).1)
      (scalarDerivative S φ.val (F.curve ⟨p, v.val⟩ t).1 (F.curve ⟨p, v.val⟩ t).2) t := by
  have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S φ.val).mp φ.property
  exact hasDerivWithinAt_univ.mp (LocalScalarCalculus.curve_first_derivative φ.val
    (fun s => (F.curve ⟨p, v.val⟩ s).1) univ t (hs _)
    _ ((hF ⟨p, v.val⟩).2.2.1 t (ray_time g C F p hc hC hF v.val t)).1)

private theorem classical_pairing_on_ray (hc : LengthMetricComplete g) (hn : 0 < n)
    (hC : IsLeviCivita g C) (hF : IsMaximalFamily S C F)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (φ : GlobalSmooth S) (t : ℝ) (v : UnitDirection g p)
    (ht : (t, v) ∈ polarDomain g F p) :
    testPairing g (gradientValue g (lengthDistance g p)) φ (polarMap g F p (t,v)) =
      deriv (fun s => φ.val (F.curve ⟨p, v.val⟩ s).1) t := by
  let q := polarMap g F p (t,v)
  have hq := (C0210Fixed.polar_diffeomorphism S g hn hc C hC R hR F hF p).1.1 ht
  obtain ⟨hsmooth, w, hwq, hw, hunique, hnorm, hdual, e, he, hp, d, hd, hwd, hd₁, hd₂⟩ :=
    C0210Fixed.distance_regular S g hn hc C hC R hR F hF p q hq
  have hvec : MinimizingInitialVector g F p q (t • v.val) := by
    refine ⟨rfl, ?_⟩
    rw [SmoothMetrics.tangentNorm_smul, v.property, mul_one, abs_of_pos ht.1]
    exact (C0210Fixed.polar_radius S g hn hc C hC R hR F hF p (t,v) ht).2.symm
  have hw' := hunique _ hvec
  subst w
  have hscale := rescale_phase C F p hF v.val t (ne_of_gt ht.1) (ray_time g C F p hc hC hF v.val t)
  have hqr : q = (F.curve ⟨p, v.val⟩ t).1 := by
    have hs := congrArg (fun a : Phase S => a.1) hscale
    exact hs
  have hvel : castTangent S hqr
      ((tangentNorm g p (t • v.val))⁻¹ •
        castTangent S hwq (fiberDifferential S F p (t • v.val) (t • v.val))) =
      (F.curve ⟨p, v.val⟩ t).2 := by
    rw [hd₁, hd₂, SmoothMetrics.tangentNorm_smul, v.property, mul_one, abs_of_pos ht.1, map_smul]
    have hσ : castTangent S hqr (castTangent S hwq (F.curve ⟨p, t • v.val⟩ 1).2) =
        t • (F.curve ⟨p, v.val⟩ t).2 := by
      have cast_heq (x y : M) (hxy : x = y) (V : TangentSpace S x) :
          HEq (castTangent S hxy V) V := by
        cases hxy
        rfl
      exact eq_of_heq ((cast_heq _ _ _ _).trans
        ((cast_heq _ _ _ _).trans (Sigma.ext_iff.mp hscale).2))
    rw [hσ, smul_smul, inv_mul_cancel₀ (ne_of_gt ht.1), one_smul]
  have hgrad : gradientValue g (lengthDistance g p) q =
      (tangentNorm g p (t • v.val))⁻¹ •
        castTangent S hwq (fiberDifferential S F p (t • v.val) (t • v.val)) := by
    apply (P202.ScalarData.musical g q).injective
    ext X
    exact ((LocalScalarCalculus.scalar_identities g C (lengthDistance g p) q hsmooth).1 X).trans
      (hdual X).symm
  rw [(ray_test_derivative g C F p hc hC hF φ v t).deriv]
  change pairing g q (gradientValue g (lengthDistance g p) q) ((P202.ScalarData.gradient g φ).val q) = _
  have hsym (X Y : TangentSpace S q) : pairing g q X Y = pairing g q Y X :=
    g.symmetric q X Y
  rw [hsym, ScalarCalculus.gradient_pairing, hgrad]
  have hcast (x y : M) (hxy : x = y) (V : TangentSpace S x) :
      scalarDerivative S φ.val x V =
        scalarDerivative S φ.val y (castTangent S hxy V) := by
    cases hxy
    rfl
  rw [hcast q _ hqr, hvel]


omit [ConnectedSpace M] in
private theorem rayInterval_measurable (L : ℝ) (v : UnitDirection g p) :
    MeasurableSet (rayInterval g F p L v) :=
  measurableSet_Ioo.inter (measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const)

open _root_.Specs.Geo0701.PolarIntegration
open Geo0701.WeakGradientSpec

/-- The classical radial gradient off the pole and cut locus supplies a weak
gradient globally, by the chartwise weak derivatives of the distance. -/
theorem exists_weak_gradient_conditional : exists_weak_gradientType.{u} := by
  intro n M _ _ S g hn hc p
  have hpos : 0 < n := by omega
  obtain ⟨C, R, F, hC, hR, hF, _⟩ := C0210Fixed.complete_geometry S g hc
  let f := lengthDistance g p
  let G := gradientValue g f
  refine ⟨G, ?_⟩
  intro c
  let Ω := chartDomain c (⊤ : Opens M)
  let q := (chart c).symm
  let f₀ := f ∘ q
  let d (i : Fin n) := fun x => fderiv ℝ f₀ x (P201Specs.coordinate n i)
  have hlip : LocallyLipschitzOn (Ω : Set (P201Specs.Space n)) f₀ :=
    (chart_distance_locallyLipschitz g p c).mono (fun _ hx => hx.1)
  have hd (i : Fin n) : LocallyIntegrableOn (d i) Ω volume := by
    intro x hx
    obtain ⟨K, s, hs, hK⟩ := hlip hx
    rw [Ω.isOpen.nhdsWithin_eq hx] at hs ⊢
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp hs
    let B := Metric.ball x ρ
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    let : IsFiniteMeasure (volume.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (show B ⊆ Metric.closedBall x ρ from Metric.ball_subset_closedBall)).trans_lt
        ((isCompact_closedBall x ρ).measure_lt_top (μ := (volume : Measure (P201Specs.Space n))))⟩
    refine ⟨B, Metric.ball_mem_nhds x hρ, ?_⟩
    apply Integrable.of_bound (measurable_fderiv_apply_const ℝ f₀
      (P201Specs.coordinate n i)).aestronglyMeasurable
      ((K : ℝ) * ‖P201Specs.coordinate n i‖)
    filter_upwards [ae_restrict_mem hB] with y hy
    exact ((fderiv ℝ f₀ y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy) (hK.mono hρs))
        (norm_nonneg _))
  have hD : ∀ᵐ x ∂P201Specs.domainMeasure Ω, HasFDerivAt f₀ (fderiv ℝ f₀ x) x :=
    (LipschitzSobolev.aeDifferentiable (by omega) Ω f₀ hlip).mono
      (fun _ hx => hx.hasFDerivAt)
  have hreg : ∀ᵐ x ∂P201Specs.domainMeasure Ω, q x ∈ regularDomain g F p := by
    let : MeasurableSpace M := borel M
    apply ae_chart_of_volume g c (fun q => q ∈ regularDomain g F p)
    let : BorelSpace M := ⟨rfl⟩
    have ho := (C0210Fixed.polar_diffeomorphism S g hpos hc C hC R hR F hF p).2.1
    have hh := ae_restrict_mem (μ := P202.CutNullData.volume g) ho.measurableSet
    rwa [PolarVolumeIntegration.volume_regularDomain g hpos hc C hC F hF p] at hh
  let a (i j : Fin n) := fun x => (metricMatrix g c (q x))⁻¹ i j
  have ha (i j : Fin n) : ContinuousOn (a i j) Ω := by
    intro x hx
    have hxq : q x ∈ (tangentBundle S).baseSet c := by
      rw [(tangentRealization S).baseSet]
      exact (chart c).map_target hx.1
    have hs : ContinuousAt (fun y : M => (metricMatrix g c y)⁻¹ i j) (q x) :=
      (ScalarCalculus.inverse_metric_smooth g c ⟨q x,hxq⟩ i j).1
    exact (hs.comp ((chart c).continuousAt_symm hx.1)).continuousWithinAt
  refine ⟨hlip.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, fun i => ?_⟩
  let b := fun x => pairing g (q x) (G (q x)) (coordinateVector c i (q x))
  let k := fun x => (((tangentBundle S).trivialization c) ⟨q x, G (q x)⟩).2 i
  have hbd : b =ᵐ[P201Specs.domainMeasure Ω] d i := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hreg] with x hx hr
    have hs := (C0210Fixed.distance_regular S g hpos hc C hC R hR F hF p (q x) hr).1
    change pairing g (q x) (gradientValue g f (q x)) (coordinateVector c i (q x)) = _
    rw [(LocalScalarCalculus.scalar_identities g C f (q x) hs).1]
    exact (chart_differential c f hx.1 hs).2 i
  have hkd : k =ᵐ[P201Specs.domainMeasure Ω] fun x => ∑ j, a i j x * d j x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hreg] with x hx hr
    have hs := (C0210Fixed.distance_regular S g hpos hc C hC R hR F hF p (q x) hr).1
    have hxq : q x ∈ (tangentBundle S).baseSet c := by
      rw [(tangentRealization S).baseSet]
      exact (chart c).map_target hx.1
    obtain ⟨w, hw⟩ := LocalScalarCalculus.exists_representative_at hs
    obtain ⟨hdf, hgrad, _⟩ := LocalScalarCalculus.representative_calculus g C f (q x) w hw
    change (((tangentBundle S).trivialization c) ⟨q x, gradientValue g f (q x)⟩).2 i = _
    rw [hgrad]
    change P202.ScalarData.component c (P202.ScalarData.gradient g w) i (q x) = _
    rw [ScalarCalculus.gradient_coordinate_formula g w c ⟨q x,hxq⟩ i]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (congrFun (congrArg DFunLike.coe hdf.symm) (coordinateVector c j (q x))).trans
      ((chart_differential c f hx.1 hs).2 j)
  have hli : LocallyIntegrableOn (fun x => ∑ j, a i j x * d j x) Ω volume := by
    apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
    intro T hT hcT
    exact integrable_finsetSum _ fun j _ =>
      LocallyIntegrableOn.integrableOn_compact_subset
        ((hd j).continuousOn_mul (ha i j) Ω.isOpen.isLocallyClosed) hT hcT
  have hb : LocallyIntegrableOn b Ω volume :=
    LocallyIntegrableOn.congr hbd.symm (hd i)
  refine ⟨LocallyIntegrableOn.congr hkd.symm hli, hb, ?_⟩
  exact (P102.U4.weakDerivative_of_locallyLipschitzOn hpos Ω f₀ (fderiv ℝ f₀) hlip hD i (hd i)).trans
    ((P102.U4.regular_injectivity n ℝ Ω _ _ (hd i) hb).mpr hbd.symm)

/-- The polar-coordinate calculation for every weak gradient of distance. -/
theorem integral_formula_conditional
    (hre : gradient_restrictType.{u})
    (hibp : integration_by_partsType.{u})
    (hintegrable : integrable_iffType.{u})
    (hintegral : _root_.Specs.Geo0701.PolarIntegration.integral_formulaType.{u})
    (hae : ae_eq_pullbackType.{u}) :
    _root_.Specs.Geo0701.PolarGradientTest.integral_formulaType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p μ ω G hG φ L hL hsupport hball
  let ν := (volume : Measure ℝ).prod ω
  let := PolarVolumeDensity.sphere_finite g p
  let f := testPairing g G φ
  let f' := testPairing g (gradientValue g (lengthDistance g p)) φ
  let P := polarMap g F p
  let j := truncatedDensity g F p
  let ray := fun (v : UnitDirection g p) (t : ℝ) => (F.curve ⟨p,v.val⟩ t).1
  let h := fun (v : UnitDirection g p) (t : ℝ) =>
    deriv (φ.val ∘ ray v) t * radialDensity g F p (t,v)
  let H := fun tv : ℝ × UnitDirection g p => (rayInterval g F p L tv.2).indicator (h tv.2) tv.1
  change Integrable f μ ∧ Integrable H ν ∧
    (∀ᵐ v ∂ω, IntegrableOn (h v) (rayInterval g F p L v) volume) ∧
    (∫ x, f x ∂μ) = ∫ v, ∫ t in rayInterval g F p L v, h v t ∂volume ∂ω
  have hn₀ : 0 < n := by omega
  have hn₁ : 1 ≤ n := by omega
  have hlip := distance_locallyLipschitz g p
  have htest : isTest (⊤ : Opens M) φ := ⟨hsupport, by simp⟩
  have hf : Integrable f μ := by
    simpa only [IntegrableOn, Opens.coe_top, Measure.restrict_univ] using
      (hibp g C ⊤ (lengthDistance g p) G hC hn₁ hlip hG φ htest).1
  let V : Opens M := ⟨regularDomain g F p,
    (C0210Fixed.polar_diffeomorphism S g hn₀ hc C hC R hR F hF p).2.1⟩
  have hG' : ∀ᵐ x ∂μ, G x = gradientValue g (lengthDistance g p) x := by
    have hh := ae_classical_on hre g C hn₀ V (lengthDistance g p) G hG
      (fun x hx => (C0210Fixed.distance_regular S g hn₀ hc C hC R hR F hF p x hx).1)
    change ∀ᵐ x ∂μ.restrict (regularDomain g F p), _ at hh
    rwa [PolarVolumeIntegration.volume_regularDomain g hn₀ hc C hC F hF p] at hh
  have hff : f =ᵐ[μ] f' := by
    filter_upwards [hG'] with x hx
    simp only [f, f', testPairing, hx]
  have hprod := (hae S g hn hc C hC R hR F hF p).2 f f' hff
  have hpoint (tv : ℝ × UnitDirection g p) : f' (P tv) * j tv = H tv := by
    rcases tv with ⟨t,v⟩
    by_cases ht : (t,v) ∈ polarDomain g F p
    · have hj : j (t,v) = radialDensity g F p (t,v) := dite_eq_left ht
      by_cases hlt : t < L
      · have hi : t ∈ rayInterval g F p L v := ⟨⟨ht.1,hlt⟩,ht.2⟩
        simp only [H, indicator_of_mem hi, h, hj]
        exact congrArg (fun b : ℝ => b * radialDensity g F p (t,v))
          (classical_pairing_on_ray g C F p hc hn₀ hC hF R hR φ t v ht)
      · have hi : t ∉ rayInterval g F p L v := fun hh => hlt hh.1.2
        have hp : P (t,v) = ray v t :=
          (ExponentialNormalCoordinates.radial_identity_at C F hF p v.val t
            (ray_time g C F p hc hC hF v.val t)).2
        have hts : ray v t ∉ tsupport φ.val := by
          intro hmem
          have hb := hball hmem
          change lengthDistance g p (ray v t) < L at hb
          rw [← hp] at hb
          have hr : lengthDistance g p (P (t,v)) = t :=
            (C0210Fixed.polar_radius S g hn₀ hc C hC R hR F hF p (t,v) ht).2
          exact hlt (hr ▸ hb)
        have hcont : ContinuousAt (ray v) t :=
          (continuousWithinAt_univ _ _).mp
            ((hF ⟨p,v.val⟩).2.2.1 t (ray_time g C F p hc hC hF v.val t)).1.1
        have hz : (φ.val ∘ ray v) =ᶠ[𝓝 t] fun _ => 0 := by
          have hnhds : (tsupport φ.val)ᶜ ∈ 𝓝 (ray v t) :=
            isClosed_closure.isOpen_compl.mem_nhds hts
          filter_upwards [hcont hnhds] with s hs
          exact image_eq_zero_of_notMem_tsupport (f := φ.val) hs
        have hd : deriv (φ.val ∘ ray v) t = 0 := by
          simpa using hz.deriv_eq
        simp only [H, indicator_of_notMem hi]
        change testPairing g (gradientValue g (lengthDistance g p)) φ
          (polarMap g F p (t,v)) * j (t,v) = 0
        rw [classical_pairing_on_ray g C F p hc hn₀ hC hF R hR φ t v ht]
        change deriv (φ.val ∘ ray v) t * j (t,v) = 0
        rw [hd, zero_mul]
    · have hi : t ∉ rayInterval g F p L v := fun hh => ht ⟨hh.1.1, hh.2⟩
      have hj : j (t,v) = 0 := dite_eq_right ht
      simp only [H, indicator_of_notMem hi, hj, mul_zero]
  have hreplace : (fun tv => f (P tv) * j tv) =ᵐ[ν] H :=
    hprod.trans (Eventually.of_forall hpoint)
  have hH : Integrable H ν :=
    ((hintegrable S g hn hc C hC R hR F hF p f hf.aestronglyMeasurable).mp hf).congr hreplace
  refine ⟨hf, hH, ?_, ?_⟩
  · filter_upwards [hH.prod_left_ae] with v hv
    exact (integrable_indicator_iff (rayInterval_measurable g F p L v)).mp hv
  · calc
      (∫ x, f x ∂μ) = ∫ tv, f (P tv) * j tv ∂ν :=
        (hintegral S g hn hc C hC R hR F hF p f hf).2.2.1
      _ = ∫ tv, H tv ∂ν := integral_congr_ae hreplace
      _ = ∫ v, ∫ t, H (t,v) ∂volume ∂ω := integral_prod_symm H hH
      _ = ∫ v, ∫ t in rayInterval g F p L v, h v t ∂volume ∂ω := by
        congr 1
        funext v
        exact integral_indicator (rayInterval_measurable g F p L v)

end Geo0701.PolarGradientTest

universe v8_closure_0d2ad9430884478e_u0
theorem _root_.«Geo0701».«PolarGradientTest».«exists_weak_gradient» : _root_.«Specs».«Geo0701».«PolarGradientTest».«exists_weak_gradientType».{v8_closure_0d2ad9430884478e_u0} :=
  @_root_.«Geo0701».«PolarGradientTest».«exists_weak_gradient_conditional».{v8_closure_0d2ad9430884478e_u0}
theorem _root_.«Geo0701».«PolarGradientTest».«integral_formula» : _root_.«Specs».«Geo0701».«PolarGradientTest».«integral_formulaType».{v8_closure_0d2ad9430884478e_u0} :=
  @_root_.«Geo0701».«PolarGradientTest».«integral_formula_conditional».{v8_closure_0d2ad9430884478e_u0} (@_root_.«Geo0701».«WeakGradient».«gradient_restrict».{v8_closure_0d2ad9430884478e_u0}) (@_root_.«Geo0701».«WeakGradient».«integration_by_parts».{v8_closure_0d2ad9430884478e_u0}) (@_root_.«Geo0701».«PolarIntegration».«integrable_iff».{v8_closure_0d2ad9430884478e_u0}) (@_root_.«Geo0701».«PolarIntegration».«integral_formula».{v8_closure_0d2ad9430884478e_u0}) (@_root_.«Geo0701».«PolarIntegration».«ae_eq_pullback».{v8_closure_0d2ad9430884478e_u0})
