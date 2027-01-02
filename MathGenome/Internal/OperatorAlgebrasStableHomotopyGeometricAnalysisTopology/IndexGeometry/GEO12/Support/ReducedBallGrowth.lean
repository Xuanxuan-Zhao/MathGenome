import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MyersDiameterCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedBallGrowth
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IndexGeometry.GEO12.ReducedBallGrowth
open Set Filter SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.GeodesicData P202.ConnectionData P202.LeviCivitaData
open P202.ExponentialData P202.CompleteExponentialData P202.FirstVariationData
open P202.Geometry P202.Geometry.CompleteExponentialMinimizers
open scoped Topology ENNReal

section LocalLength
variable {n : ℕ} {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {S : SmoothManifold n .euclidean X} (m : P202.MetricData.RiemannianMetric S)

omit [PreconnectedSpace X] in
private lemma subcurve_lengths {a b : ℝ} (γ : P202.CurveData.PiecewiseC1Curve S a b)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    (∫ t in a..u, P202.CurveData.speed m γ t) + lengthDistance m (γ u) (γ v) ≤
    ∫ t in a..v, P202.CurveData.speed m γ t := by
  have H := lengthDistance_le_length m (PiecewiseCurves.restrict γ u v hu huv hv)
  change lengthDistance m (γ u) (γ v) ≤ ∫ t in u..v, P202.CurveData.speed m γ t at H
  have h := PiecewiseCurves.speed_integrable m γ
  have he := intervalIntegral.integral_add_adjacent_intervals
    (h.mono_set (by rw [uIcc_of_le hu,uIcc_of_le γ.ordered]
                    exact Icc_subset_Icc_right (huv.trans hv)))
    (h.mono_set (by rw [uIcc_of_le huv,uIcc_of_le γ.ordered]
                    exact Icc_subset_Icc hu hv))
  exact (add_le_add le_rfl H).trans_eq he

/-- Local comparisons from individual normal centers suffice, even when
there is no common radius. A partition can advance to its supremum
by using the normal neighborhood centered at that supremum. -/
lemma length_upper_of_local (d : X → X → ℝ≥0∞)
    (self : ∀ x, d x x = 0) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (small : ∀ x, ∀ᶠ y in 𝓝 x, d x y ≤ ENNReal.ofReal (lengthDistance m x y)) (p q : X) :
    d p q ≤ ENNReal.ofReal (lengthDistance m p q) := by
  apply le_of_forall_gt
  intro R hR
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, lengthDistance m p q < r ∧ ENNReal.ofReal r < R := by
    obtain ⟨z,hz,hz'⟩ := exists_between hR
    exact ⟨z.toReal,(ENNReal.ofReal_lt_iff_lt_toReal (lengthDistance_nonneg m p q)
      (ne_top_of_lt hz')).mp hz,by rwa [ENNReal.ofReal_toReal (ne_top_of_lt hz')]⟩
  obtain ⟨a,b,γ,h0,h1,hγ⟩ := short_competitor m p q hr
  let L (t : ℝ) := ∫ s in a..t, P202.CurveData.speed m γ s
  have ha : L a = 0 := by simp [L]
  have hn (t) (ht : t ∈ Icc a b) : 0 ≤ L t := by
    have h := subcurve_lengths m γ le_rfl ht.1 ht.2
    change L a + _ ≤ L t at h
    rw [ha,zero_add] at h
    exact (lengthDistance_nonneg _ _ _).trans h
  let B := {t ∈ Icc a b | d p (γ t) ≤ ENNReal.ofReal (L t)}
  have hbase : a ∈ B := ⟨⟨le_rfl,γ.ordered⟩,by simp [h0,self]⟩
  have hstep {u v} (hu : u ∈ B) (huv : u ≤ v) (hv : v ≤ b)
      (hd : d (γ u) (γ v) ≤ ENNReal.ofReal (lengthDistance m (γ u) (γ v))) : v ∈ B := by
    refine ⟨⟨hu.1.1.trans huv,hv⟩,(tri p (γ u) (γ v)).trans ?_⟩
    apply le_trans (add_le_add hu.2 hd)
    rw [← ENNReal.ofReal_add (hn u hu.1) (lengthDistance_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal (subcurve_lengths m γ hu.1.1 huv hv)
  have ne : B.Nonempty := ⟨a,hbase⟩
  have bd : BddAbove B := ⟨b,fun _ h => h.1.2⟩
  let t := sSup B
  have ht : t ∈ Icc a b := ⟨le_csSup bd hbase,csSup_le ne (fun _ h => h.1.2)⟩
  have hh := (γ.continuousOn t ht).tendsto.eventually (small (γ t))
  have ht' : t ∈ B := by
    have : (𝓝[B] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure ne bd)
    obtain ⟨u,hu,hdu⟩ := (eventually_mem_nhdsWithin.and
      (hh.filter_mono (nhdsWithin_mono t (show B ⊆ Icc a b from fun _ h => h.1)))).exists
    exact hstep hu (le_csSup bd hu) ht.2 (by rw [sym,lengthDistance_comm]; exact hdu)
  have he : t = b := by
    by_contra! h
    have htlt := ht.2.lt_of_ne h
    have hnear : Icc a b ∈ 𝓝[>] t :=
      mem_of_superset (Ioc_mem_nhdsGT htlt) (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))
    obtain ⟨v,⟨hv,hv'⟩,hd⟩ := ((eventually_mem_nhdsWithin.and (show ∀ᶠ v in 𝓝[>] t,
      v ∈ Icc a b from hnear)).and (hh.filter_mono (nhdsWithin_le_of_mem hnear))).exists
    exact (show t < v from hv).not_ge (le_csSup bd (hstep ht' (le_of_lt hv) hv'.2 hd))
  have hfinal := (show b ∈ B by rwa [← he]).2
  rw [h1] at hfinal
  exact hfinal.trans_lt ((ENNReal.ofReal_le_ofReal hγ.le).trans_lt hr')

lemma radial_minimum (C : Connection (tangentBundle S)) (hc : IsLeviCivita m C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (p : X) :
    ∀ᶠ q in 𝓝 p, ∃ γ : P202.CurveData.PiecewiseC1Curve S 0 1, γ 0 = p ∧ γ 1 = q ∧
      P202.SecondVariationData.IsAffineGeodesicSegment C γ 0 1 ∧
      P202.CurveData.length m γ = lengthDistance m p q := by
  obtain ⟨r,hr,h⟩ := local_attaining_vector m C hc F hF p
  have hcont : Continuous (lengthDistance m p) :=
    (lengthDistance_continuous m).comp (continuous_const.prodMk continuous_id)
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds
    (show lengthDistance m p p < r by rwa [lengthDistance_self]))] with q hq
  obtain ⟨v,he,hn,hdom⟩ := h q hq
  let w : Phase S := ⟨p,v⟩
  have H : Icc (0:ℝ) 1 ⊆ (F.interval w).carrier :=
    fun _ ht => (F.interval w).ordConnected.out (hF w).1 hdom ht
  let γ := geodesicRepresentative C (F.interval w) (F.curve w) (hF w).2.2.1 zero_le_one H
  refine ⟨γ,congrArg (fun u : Phase S => u.1) (hF w).2.1,he,
    MyersDiameterCompact.affineSegment_of_geodesic C _ _ (hF w).2.2.1 zero_lt_one H,?_⟩
  have hl := GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn m C hc
    (F.interval w) (F.curve w) (hF w).2.2.1 zero_lt_one H γ (fun _ _ => rfl)
  have hinit := congrArg (fun u : Phase S => P202.MetricData.tangentNorm m u.1 u.2) (hF w).2.1
  unfold P202.CurveData.length
  rw [hl,sub_zero,mul_one]
  exact hinit.trans hn

end LocalLength

open scoped _root_.Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.Atlas
open SmoothManifolds.MapData
open private smoothSegment compareLength singlePiece from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.IndexPaths
variable {M : Manifold} {k : RiemannianMetric M}

open IndexGeometry.GEO12.Pointed P202.CompletenessData
lemma distance_commute (k : RiemannianMetric M) (x y : M) : distance k x y = distance k y x := by
  let : ∀ u : M, ENorm (Tangent M u) := LengthGrowth.tangentENorm k
  let : ∀ u : M, ENormSMulClass ℝ (Tangent M u) := LengthGrowth.normScaling k
  rw [LengthGrowth.distance_eq,LengthGrowth.distance_eq]
  exact _root_.Manifold.riemannianEDist_comm

section Presentation
variable [ConnectedSpace M] {S : SmoothManifold M.dim .euclidean M}
  {m : P202.MetricData.RiemannianMetric S}

/-- Identify the infimum over native unit-interval curves with the
piecewise length metric on the boundaryless presentation. -/
theorem distance_presentation
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}
    {e : ∀ x, SmoothManifolds.TangentData.TangentSpace S x ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace M.presentation x}
    (hto : IsSmoothMap M.presentation S id) (hfrom : IsSmoothMap S M.presentation id)
    (he : ∀ x, SmoothManifolds.DifferentialData.IsDifferential S M.presentation id x
      (e x).toLinearMap)
    (hm : ∀ x v w, P202.MetricData.pairing m x v w =
      k.g x ((tangentEquiv M x).symm (e x v)) ((tangentEquiv M x).symm (e x w)))
    (hC : IsLeviCivita m C) (hF : IsMaximalFamily S C F) (x y : M) :
    distance k x y = ENNReal.ofReal (lengthDistance m x y) := by
  apply le_antisymm
  · apply length_upper_of_local m _ (LengthGrowth.distance_self k) (distance_commute k)
      (LengthGrowth.distance_triangle k) _ x y
    intro p
    filter_upwards [radial_minimum m C hC F hF p] with q hq
    obtain ⟨γ,h0,h1,hγ,hl⟩ := hq
    have hγ' := (smoothSegment hfrom hγ).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    rw [← hl,← compareLength e hfrom he hm γ hγ']
    exact iInf_le_of_le γ.toFun (iInf_le_of_le hγ' (iInf_le_of_le h0 (iInf_le _ h1)))
  · refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun h0 => le_iInf fun h1 => ?_
    subst x y
    have h := lengthDistance_le_length m (singlePiece hto hγ)
    exact (ENNReal.ofReal_le_ofReal h).trans (compareLength e hfrom he hm _ hγ).ge

end Presentation

open MeasureTheory RicciFlow
open private euclideanInteriorChart euclideanInteriorChart_source from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

section VolumeBridge
variable {S : SmoothManifold M.dim .euclidean M}
  {m : P202.MetricData.RiemannianMetric S}
  {e : ∀ x, SmoothManifolds.TangentData.TangentSpace S x ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace M.presentation x}
  (hto : IsSmoothMap M.presentation S id) (hfrom : IsSmoothMap S M.presentation id)
  (he : ∀ x, SmoothManifolds.DifferentialData.IsDifferential S M.presentation id x
      (e x).toLinearMap)
  (hm : ∀ x v w, P202.MetricData.pairing m x v w =
      k.g x ((tangentEquiv M x).symm (e x v)) ((tangentEquiv M x).symm (e x w)))

include hto hfrom in
private lemma chart_mem (a : M) :
    euclideanInteriorChart (chart M a) ∈ S.smoothStructure.val := by
  have H := S.smoothStructure.property
  rw [← H.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas H.1)
    (SmoothManifolds.subset_maximalExtension H.1)]
  intro d hd
  have ha := M.compatible (chart_mem_atlas _ a)
  apply SmoothManifolds.contDiffCompatible_of_germs
  · intro p hp hd'
    rw [euclideanInteriorChart_source] at hp
    exact (hto p).2 _ ha d hd hp.1 hd'
  · intro p hd' hp
    rw [euclideanInteriorChart_source] at hp
    exact (hfrom p).2 d hd _ ha hd' hp.1

private lemma chart_source (h : Closed M) (a : M) :
    (euclideanInteriorChart (chart M a)).source = (extChartAt M.model a).source := by
  rw [euclideanInteriorChart_source,extChartAt_source]
  refine inter_eq_left.mpr ?_
  intro x hx
  have hi : (chart M x x).val ∈ interior (range M.model) := by
    rw [← Support.AtlasComparison.extValue]
    exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr (by
      change x ∉ M.model.boundary M
      simp [h.2])
  have hs : range M.model ⊆ SmoothManifolds.ModelData.modelSet M.dim M.kind := by
    rintro _ ⟨z,rfl⟩
    rw [M.inclusion]
    exact z.property
  by_contra hn
  have hb := (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation (chart M a)
    (M.compatible (chart_mem_atlas _ a)) x hx).mpr
    ((SmoothManifolds.mem_modelFace_iff_not_mem_interior (chart M a x)).mpr hn)
  exact (SmoothManifolds.mem_modelFace_iff_not_mem_interior (chart M x x)).mp
    ((SmoothManifolds.intrinsicBoundary_iff_chart M.presentation (chart M x)
      (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)).mp hb) (interior_mono hs hi)

include hfrom he hm in
private lemma chart_gram (a : M) (hc : euclideanInteriorChart (chart M a) ∈ S.smoothStructure.val)
    (x : M) (hx : x ∈ (euclideanInteriorChart (chart M a)).source) :
    Real.sqrt (P202.VolumeData.gramMatrix m (P202.MetricData.tangentStructure S).fiberCoordinates
      _ hc ⟨x,hx⟩).det = OrdinaryLocalizedHeat.gramRoot k a x := by
  let c := euclideanInteriorChart (chart M a)
  let K := (P202.MetricData.tangentStructure S).fiberCoordinates
  let J := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have ha := M.compatible (chart_mem_atlas _ a)
  have hx' : x ∈ (chart M a).source := by rw [euclideanInteriorChart_source] at hx; exact hx.1
  have hv (i : Fin M.dim) :
      (tangentEquiv M x).symm (e x ((K.equiv c hc x hx).symm (Pi.basisFun ℝ _ i))) =
        coordField a i x := by
    apply (tangentEquiv M x).injective
    rw [LinearEquiv.apply_symm_apply]
    apply (J.equiv _ ha x hx').injective
    have hj := SmoothManifolds.differential_jacobian S M.presentation id hfrom x _ (he x)
      c (chart M a) hc ha hx hx' (K.equiv c hc x hx) (J.equiv _ ha x hx')
      (K.isCoordinates _ hc x hx) (J.isCoordinates _ ha x hx')
      univ id isOpen_univ (mem_univ _) contDiffOn_id EventuallyEq.rfl
      ((K.equiv c hc x hx).symm (Pi.basisFun ℝ _ i))
    have hh := Transport.coordinates a x hx' (coordField a i x)
    rw [(P202.MetricData.tangentRealization M.presentation).coordinates (Transport.index a) x hx'] at hh
    have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := a)
      (show x ∈ (extChartAt M.model a).source by simpa using hx')
    refine hj.trans (Eq.trans ?_ hh.symm)
    rw [fderiv_id, LinearEquiv.apply_symm_apply]
    unfold coordField Geometry.extend components
    exact (TensorCalculus.coord_basis (x := a) i).symm.trans (hi.inverse_apply_eq.mp rfl)
  unfold P202.VolumeData.gramMatrix OrdinaryLocalizedHeat.gramRoot
  dsimp only [K,c] at hv
  simp only [hm, hv]

include hto hfrom he hm in
theorem volume_presentation (h : Closed M) (V : Volume k) :
    V.measure.μ = P202.CutNullData.volume m := by
  let : CompactSpace M := h.1
  obtain ⟨μ,hμ,hfin,hint,H⟩ := RiemannianVolume.measure_chart_exists m
  have eu : μ = P202.CutNullData.volume m :=
    (RiemannianVolume.measure_representation_exists m).choose_spec.2 μ ⟨hμ,hfin,hint⟩
  rw [← eu]
  let U := fun x : M => (extChartAt M.model x).source
  have ho : ∀ x, IsOpen (U x) := fun x => isOpen_extChartAt_source x
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  apply Measure.ext_of_biUnion_eq_univ (s := U) s.countable_toSet (univ_subset_iff.mp hs)
  intro a _
  let c := euclideanInteriorChart (chart M a)
  let b := extChartAt M.model a
  have hc := chart_mem hto hfrom a
  have es : c.source = b.source := chart_source h a
  have ec (x : M) : (c x).val = b x := (M.inclusion _).symm
  let z := fun y : Model M => (⟨y,mem_univ _⟩ : SmoothManifolds.ModelData.ModelSpace M.dim .euclidean)
  have et (y : Model M) : z y ∈ c.target ↔ y ∈ b.target := by
    constructor
    · intro hy
      have hx := c.map_target hy
      rw [es] at hx
      have eq := ec (c.symm (z y))
      rw [c.right_inv hy] at eq
      change y = b _ at eq
      exact eq.symm ▸ b.map_source hx
    · intro hy
      have hx := b.map_target hy
      rw [← es] at hx
      have eq : c (b.symm y) = z y := Subtype.ext ((ec _).trans (b.right_inv hy))
      exact eq ▸ c.map_source hx
  ext D hd
  let f := (D ∩ U a).indicator (1 : M → ℝ≥0∞)
  have ht := hd.inter (ho a).measurableSet
  have hf : Measurable f := measurable_const.indicator ht
  have hf' : Function.support f ⊆ c.source := by
    rw [es]
    exact support_indicator_subset.trans inter_subset_right
  have hF := (H (P202.MetricData.tangentStructure S).fiberCoordinates c hc).1 f hf hf'
  have hl := OrdinaryDensity.chart_lintegral V a hf
  have htarget : MeasurableSet b.target := by
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  rw [Measure.restrict_apply hd,Measure.restrict_apply hd,← lintegral_indicator_one ht,
    ← lintegral_indicator_one ht]
  have er : (∫⁻ x, f x ∂V.measure.μ) = ∫⁻ x in b.source, f x ∂V.measure.μ := by
    simp only [f,lintegral_indicator_one ht,Measure.restrict_apply ht,inter_assoc, U,b,inter_self]
  refine er.trans (hl.trans (Eq.trans ?_ hF.symm))
  rw [← lintegral_indicator htarget]
  apply lintegral_congr
  intro y
  unfold P202.VolumeData.chartLIntegrand
  rw [dif_pos (show y ∈ SmoothManifolds.ModelData.modelSet M.dim .euclidean from mem_univ _)]
  by_cases hy : y ∈ b.target
  · have hz := (et y).mpr hy
    rw [dif_pos hz,indicator_of_mem hy,chart_gram hfrom he hm a hc, mul_comm]
    have eq : c.symm (z y) = b.symm y := by
      have hx := c.map_target hz
      rw [es] at hx
      have ey := ec (c.symm (z y))
      rw [c.right_inv hz] at ey
      exact (b.left_inv hx).symm.trans (congrArg b.symm ey.symm)
    rw [eq]
  · rw [dif_neg (mt (et y).mp hy),indicator_of_notMem hy]
end VolumeBridge

private lemma low_dim (h : M.dim ≤ 1) (x : M) (v : Tangent M x) :
    ricci k x v v = 0 := by
  unfold ricci traceMetric
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero_of_right
  change rm k x (basis x i) v v (basis x j) = 0
  rw [TensorCalculus.rm_second_sum]
  apply Finset.sum_eq_zero
  intro l _
  have e : l = i := Fin.ext (by omega)
  subst l
  apply mul_eq_zero_of_right
  linarith only [TensorCalculus.firstSkew M k x (basis x i) (basis x i) v (basis x j)]

private lemma metric_nonneg (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    0 ≤ g.g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (g.positive x v hv).le

private lemma scaled_ricci {g : RiemannianMetric M} {r : ℝ} (hr : 0 < r)
    (hk : ∀ x v w, k.g x v w = r * g.g x v w) :
    ricci k = ricci g := by
  have eq : k = LengthFirst.ParabolicScale.metric (inv_pos.mpr hr) g := by
    have ee : k.g = (LengthFirst.ParabolicScale.metric (inv_pos.mpr hr) g).g := by
      funext x
      ext v w
      rw [hk,LengthFirst.ParabolicScale.metric_apply,inv_inv]
    have inj : Function.Injective (@RiemannianMetric.g M) := by
      rintro ⟨u,_⟩ ⟨v,_⟩ huv
      cases huv
      rfl
    exact inj ee
  rw [eq]
  funext x v w
  exact LengthFirst.ParabolicScale.ricci_eq _ _ _ _ _

private lemma rescaled_lower {g : ℝ → RiemannianMetric M} {T B r b s : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hb : b < 0) (hs : s ≤ b) (ht : -r * T ≤ s)
    (hk : ∀ x v w, k.g x v w = r * (g (T+s/r)).g x v w)
    (H : ∀ t ∈ Ico 0 T, ∀ x : M, ∀ v : Tangent M x,
      |ricci (g t) x v v| ≤ B / (T-t) * (g t).g x v v)
    (x : M) (v : Tangent M x) :
    ((M.dim-1 : ℕ) : ℝ) * (-(B / (-b))) * k.g x v v ≤ ricci k x v v := by
  by_cases hd : M.dim ≤ 1
  · rw [low_dim hd,show M.dim - 1 = 0 by omega]
    simp
  have ht' : T+s/r ∈ Ico 0 T := by
    have h1 : -T ≤ s/r := (le_div_iff₀ hr).mpr (by linarith)
    have h2 := div_neg_of_neg_of_pos (hs.trans_lt hb) hr
    exact ⟨by linarith,by linarith⟩
  have hn : (1:ℝ) ≤ ((M.dim-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M.dim-1 by omega)
  have he : B / (T-(T+s/r)) = (B / (-s))*r := by
    rw [show T-(T+s/r) = -s/r by ring]
    field_simp
  have hle := div_le_div_of_nonneg_left hB (neg_pos.mpr hb) (neg_le_neg hs)
  have h := (abs_le.mp (H _ ht' x v)).1
  rw [he, mul_assoc, ← hk] at h
  rw [scaled_ricci hr hk,mul_neg,neg_mul]
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (hle.trans (le_mul_of_one_le_left (div_nonneg hB (neg_pos.mpr hb).le) hn))
    (metric_nonneg k x v))) h

theorem bounds : Specs.IndexGeometry.GEO12.ReducedBallGrowth.bounds := by
  intro M g T hM p l _ r hr _ k hk N q h _ _ _ _ E flow W I hI hneg
  obtain ⟨hcl,hconn,hT,hg,C,hC⟩ := hM
  letI : ConnectedSpace M := hconn
  letI : CompactSpace M := hcl.1
  obtain ⟨B,hB,_,H⟩ := GrowthContractions.contract M g T C hcl hT hg hC
  obtain ⟨b,hb,hub⟩ : ∃ b : ℝ, b < 0 ∧ ∀ s ∈ I, s ≤ b := by
    rcases I.eq_empty_or_nonempty with h0|h0
    · exact ⟨-1,by norm_num,by simp [h0]⟩
    obtain ⟨b,hb,hmax⟩ := hI.exists_isMaxOn h0 continuousOn_id
    exact ⟨b,hneg hb,fun _ hs => hmax hs⟩
  let K := -(B / (-b))
  have hK : K ≤ 0 := neg_nonpos.mpr (div_nonneg hB (neg_pos.mpr hb).le)
  obtain ⟨A,hA,est⟩ := VolumeComparison.bounds M.dim
  refine ⟨A,(M.dim:ℝ)*(1+Real.sqrt (-K)),hA,?_⟩
  filter_upwards [flow.1 I hI hneg] with j hj
  intro s hs
  obtain ⟨S,m,L,R,F,e,hto,hfrom,he,hm,hL,hR,hF⟩ :=
    Support.Geodesics.boundaryless M (k j s) hcl.2
  have hd := distance_presentation hto hfrom he hm hL hF
  have hd' (x : M) : (distance (k j s) p x).toReal = lengthDistance m p x := by
    rw [hd, ENNReal.toReal_ofReal (lengthDistance_nonneg m p x)]
  refine ⟨?_,fun x => by rw [hd]; exact ENNReal.ofReal_ne_top,?_⟩
  · simp_rw [hd']
    exact ((lengthDistance_continuous m).comp (continuous_const.prodMk continuous_id)).measurable
  have complete : LengthMetricComplete m := by
    obtain ⟨d,ht,hdis⟩ := lengthDistance_metric m
    letI := d.replaceTopology ht.symm
    exact ⟨d.replaceTopology ht.symm,rfl,hdis,inferInstance⟩
  have lower : P202.PolarComparisonData.RicciLowerBound m R K := by
    intro x v
    rw [GrowthIndex.change_atlas M (k j s) hcl S m L R e hto hfrom he hm hL hR,hm]
    exact rescaled_lower hB (hr j) hb (hub s hs) (hj hs).1 (hk j s (hj hs)) H x _
  intro n
  let u := (n:ℝ)+1
  have hu : 0 < u := by unfold u; positivity
  have hv := volume_presentation hto hfrom he hm hcl (W j s)
  have ball : {x | distance (k j s) p x < ENNReal.ofReal u} =
      P202.PolarIntegrationData.metricBall m p u := by
    ext x
    change distance (k j s) p x < ENNReal.ofReal u ↔ lengthDistance m p x < u
    rw [hd,ENNReal.ofReal_lt_ofReal_iff hu]
  have fin := OrdinaryDensity.finite_volume hcl (W j s)
  have hf := measure_ne_top (W j s).measure.μ {x | distance (k j s) p x < ENNReal.ofReal u}
  rw [hv,ball] at hf ⊢
  exact (ENNReal.ofReal_toReal hf).symm.le.trans
    (ENNReal.ofReal_le_ofReal (est S m complete L hL R hR K hK lower p u hu).2)

end IndexGeometry.GEO12.ReducedBallGrowth
