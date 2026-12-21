import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.LengthDistance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GenomeMetrics
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.BundleOperationsData
open P202.CurveData P202.CompleteExponentialData P202.CompletenessData
open P202.MetricData (tangentStructure tangentNorm pairing IsLocalIsometry)
open Specs.GeoEleven.GenomeMetrics Specs.GeoEleven.RiemannianDefs

namespace GeoEleven.LengthDistance

open Specs.GeoEleven.LengthDistance

noncomputable section

abbrev coordinateC1On : coordinateC1OnType := @coordinateC1OnDef
abbrev piecewiseC1 : piecewiseC1Type := @piecewiseC1Def
abbrev speed : speedType := @speedDef
abbrev length : lengthType := @lengthDef
abbrev distance : distanceType := @distanceDef
abbrev complete : completeType := @completeDef

universe u
variable {E F : Type*} {M N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {n m : ℕ} {A : E ≃L[ℝ] Euclidean n} {B : F ≃L[ℝ] Euclidean m}
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} {T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N}

local notation "IE" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "Metric" => P202.MetricData.RiemannianMetric
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

omit [IsManifold IE ∞ M] in
private theorem coordinateC1On_iffAux : coordinateC1On_iffAt (A := A) (S := S) := by
  intro hS c J
  constructor
  · intro h t ht
    obtain ⟨e, he, hp, x, hx, hxt, hagree⟩ := h t ht
    refine ⟨GenomeAtlas.chart A e, hS.symm ▸ mem_image_of_mem _ he, hp,
      A ∘ x, A.contDiff.contDiffAt.comp t hx, congrArg A hxt, ?_⟩
    exact hagree.fun_comp A
  · intro h t ht
    obtain ⟨d, hd, hp, x, hx, hxt, hagree⟩ := h t ht
    rw [show S.smoothStructure.val = _ from hS] at hd
    obtain ⟨e, he, rfl⟩ := hd
    refine ⟨e, he, hp, A.symm ∘ x, A.symm.contDiff.contDiffAt.comp t hx, ?_, ?_⟩
    · change A.symm (x t) = e (c t)
      rw [hxt]
      exact A.symm_apply_apply _
    · filter_upwards [hagree] with s hs
      change e (c s) = A.symm (x s)
      rw [← hs]
      exact (A.symm_apply_apply _).symm

private theorem piecewiseC1_iffAux : piecewiseC1_iffAt (A := A) (S := S) := by
  intro hS a b c
  constructor
  · rintro ⟨hab, hc, k, node, hm, ha, hb, hreg⟩
    exact ⟨⟨hab, c, hc, k, node, hm, ha, hb,
      fun i => (coordinateC1On_iffAux hS c _).mp (hreg i)⟩, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d.ordered, d.continuousOn, d.pieces, d.node, d.monotone_node,
      d.first_node, d.last_node, fun i => (coordinateC1On_iffAux hS d _).mpr (d.regular i)⟩

omit [IsManifold IE ∞ M] in
private theorem comparison_unique {L K : FiberComparison E S}
    (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    (hK : ∀ p, GenomeTangent.Evaluates p (K p)) (p : M) (v : _root_.TangentSpace IE p) :
    L p v = K p v := by
  apply Subtype.ext
  apply LinearMap.ext
  intro g
  obtain ⟨r, hr⟩ : ∃ r : M → ℝ, Germ.ofFun r = g.val :=
    g.val.inductionOn (fun r => ⟨r, rfl⟩)
  exact (hL p v g r hr).trans (hK p v g r hr).symm

private theorem chartDerivative (hS : GenomeAtlas.Matches A S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas IE ∞ M)
    (p : M) (hp : p ∈ e.source) (hd : GenomeAtlas.chart A e ∈ S.smoothStructure.val)
    (v : _root_.TangentSpace IE p) :
    (tangentStructure S).fiberCoordinates.equiv (GenomeAtlas.chart A e) hd p hp (L p v) =
      A (mfderiv IE IE e p v) := by
  obtain ⟨K, hK, hcoord⟩ := GenomeTangent.fiberComparison A S hS
  rw [comparison_unique hL hK p v]
  exact hcoord e he p hp _ ((tangentStructure S).fiberCoordinates.isCoordinates _ _ _ _) v

omit [IsManifold IE ∞ M] in
private theorem mdifferentiableWithinAt_of_chart
    {c : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hc : ContinuousWithinAt c J t) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas IE ∞ M) (hp : c t ∈ e.source)
    (hd : DifferentiableWithinAt ℝ (fun s => A (e (c s))) J t) :
    MDifferentiableWithinAt IR IE c J t := by
  have hd' : DifferentiableWithinAt ℝ (fun s => e (c s)) J t := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      A.symm.differentiableAt.comp_differentiableWithinAt t hd
  have hinv := (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)).mdifferentiableAt (by simp)
  have H := hinv.comp_mdifferentiableWithinAt t hd'.mdifferentiableWithinAt
  apply H.congr_of_eventuallyEq _ (e.left_inv hp).symm
  filter_upwards [hc.preimage_mem_nhdsWithin (e.open_source.mem_nhds hp)] with s hs
  exact (e.left_inv hs).symm

/-- Identify the tangent from an actual chart derivative, with the same
formula both on open time neighborhoods and on closed pieces. -/
private theorem chart_velocity (hS : GenomeAtlas.Matches A S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (hJ : UniqueMDiffWithinAt IR J t)
    (hc : ContinuousWithinAt c J t)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (hp : c t ∈ d.source) (v : TS S (c t))
    (hv : HasDerivWithinAt (fun s => (d (c s)).val)
      ((tangentStructure S).fiberCoordinates.equiv d hd (c t) hp v) J t) :
    v = L (c t) (mfderivWithin IR IE c J t (1 : ℝ)) := by
  have hd' := hd
  rw [show S.smoothStructure.val = _ from hS] at hd'
  obtain ⟨e, he, rfl⟩ := hd'
  have hdiff := mdifferentiableWithinAt_of_chart (A := A) hc he hp hv.differentiableWithinAt
  have he' := (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
  have hA := A.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt (x := e (c t))
  have comp := (hA.comp (c t) he'.hasMFDerivAt).comp_hasMFDerivWithinAt t
    hdiff.hasMFDerivWithinAt
  have hfun := comp.mfderivWithin hJ
  have hv' := hv.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hJ
  apply ((tangentStructure S).fiberCoordinates.equiv (GenomeAtlas.chart A e) hd (c t) hp).injective
  rw [chartDerivative hS L hL e he (c t) hp hd]
  have hAt := congrArg (fun f : ℝ →L[ℝ] Euclidean n => f 1) (hv'.symm.trans hfun)
  rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hAt
  exact hAt

private theorem velocityWithin_agreesAux : velocityWithin_agreesAt (A := A) (S := S) := by
  intro hS L hL c a b t hab ht hc d hd hp v hv
  exact chart_velocity hS L hL (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
    (uniqueDiffOn_Icc hab t ht)) hc d hd hp v hv

/-- The one-sided velocity of a regular piece is its manifold derivative
within that piece, including at each endpoint. -/
theorem withinVelocity_eq (hS : GenomeAtlas.Matches A S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {c : ℝ → M} {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hreg : CoordinateC1On S c (Icc a b)) (hc : ContinuousOn c (Icc a b)) :
    P202.Geometry.PiecewiseCurves.withinVelocity S c (Icc a b) t =
      L (c t) (mfderivWithin IR IE c (Icc a b) t (1 : ℝ)) := by
  obtain ⟨hcont, d, hd, hp, hv⟩ := P202.Geometry.PiecewiseCurves.withinVelocity_spec hreg hc ht
  exact velocityWithin_agreesAux hS L hL c a b t hab ht hcont d hd hp _ hv

private theorem length_agreesAux : length_agreesAt (A := A) (S := S) := by
  intro hS L hL g G hG a b c
  unfold lengthDef P202.CurveData.length
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(breakpoints c).finite_toSet.countable.ae_notMem MeasureTheory.volume] with t ht htab
  rw [uIoc_of_le c.ordered] at htab
  obtain ⟨hc, d, hd, hp, hv⟩ :=
    P202.Geometry.PiecewiseCurves.hasVelocityAt_off_breakpoints c
      ⟨htab.1.le, htab.2⟩ ht
  have hvel := chart_velocity hS L hL (J := univ) (uniqueMDiffWithinAt_univ IR)
    hc.continuousWithinAt d hd hp _ hv.hasDerivWithinAt
  rw [mfderivWithin_univ] at hvel
  unfold speedDef P202.CurveData.speed tangentNorm
  rw [hvel, hG]

private theorem distance_agreesAux : distance_agreesAt (A := A) (S := S) := by
  intro hS L hL g G hG p q
  unfold distanceDef lengthDistance
  congr 1
  ext l
  constructor
  · rintro ⟨a, b, c, hc, hp, hq, hl⟩
    obtain ⟨d, rfl⟩ := (piecewiseC1_iffAux hS a b c).mp hc
    exact ⟨a, b, d, hp, hq, hl.trans (length_agreesAux hS L hL g G hG a b d)⟩
  · rintro ⟨a, b, d, hp, hq, hl⟩
    exact ⟨a, b, d.toFun, (piecewiseC1_iffAux hS a b d).mpr ⟨d, rfl⟩, hp, hq,
      hl.trans (length_agreesAux hS L hL g G hG a b d).symm⟩

private theorem complete_iffAux : complete_iffAt (A := A) (S := S) := by
  intro hS L hL g G hG
  have hd := distance_agreesAux hS L hL g G hG
  unfold completeDef LengthMetricComplete
  constructor
  · rintro ⟨d, htop, hdist, hcomplete⟩
    exact ⟨d, htop, fun p q => (hdist p q).trans (hd p q), hcomplete⟩
  · rintro ⟨d, htop, hdist, hcomplete⟩
    exact ⟨d, htop, fun p q => (hdist p q).trans (hd p q).symm, hcomplete⟩

private theorem distance_metricAux [PreconnectedSpace M] [FiniteDimensional ℝ E]
    [T2Space M] [SecondCountableTopology M] : distance_metricAt (E := E) (M := M) := by
  intro g
  obtain ⟨A⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) A
  obtain ⟨L, e, hL, he, _⟩ := GenomeMetrics.metricEquivalence A S hS
  obtain ⟨d, htop, hdist⟩ := Geo0701.C0101.lengthDistance_metric (e g)
  exact ⟨d, htop, fun p q =>
    (hdist p q).trans (distance_agreesAux hS L hL g (e g) (he g) p q).symm⟩

private theorem pathLengths_image
    {G : Metric S} {H : Metric T} (f : M ≃ N)
    (hf : IsLocalIsometry G H f) (hi : IsLocalIsometry H G f.symm)
    (p q : M) :
    P202.DistanceData.pathLengths H (f p) (f q) = P202.DistanceData.pathLengths G p q := by
  have hpost : P202Specs.Geometry.MetricFoundation.localIsometry_length_existsType.{u} :=
    (Geo0701.C0101.metric_distance.{u}).2.2.1
  ext l
  constructor
  · rintro ⟨a, b, c, hp, hq, hl⟩
    obtain ⟨d, hd, hlen⟩ := hpost H G f.symm hi c
    exact ⟨a, b, d, by rw [hd, hp, f.symm_apply_apply], by rw [hd, hq, f.symm_apply_apply],
      hl.trans hlen.symm⟩
  · rintro ⟨a, b, c, hp, hq, hl⟩
    obtain ⟨d, hd, hlen⟩ := hpost G H f hf c
    exact ⟨a, b, d, by rw [hd, hp], by rw [hd, hq], hl.trans hlen.symm⟩

private theorem inverse_pullback
    (g : RiemannianMetricData (M := M) IE) (h : RiemannianMetricData (M := N) IF)
    (f : Diffeomorph IE IF M N ∞)
    (hf : pullbackTangentFormValue f h.inner = g.inner) :
    pullbackTangentFormValue f.symm g.inner = h.inner := by
  funext q
  ext v w
  have hcomp : mfderiv IE IF f (f.symm q) ∘L mfderiv IF IE f.symm q =
      ContinuousLinearMap.id ℝ (_root_.TangentSpace IF q) := by
    rw [← mfderiv_comp q (f.mdifferentiable (by simp) _) (f.symm.mdifferentiable (by simp) q)]
    have hid : (f : M → N) ∘ (f.symm : N → M) = id := funext f.apply_symm_apply
    rw [hid, mfderiv_id]
  have hpull := congrArg (fun G : TangentBilinearForm (M := M) IE =>
    G (f.symm q) (mfderiv IF IE f.symm q v) (mfderiv IF IE f.symm q w)) hf
  change g.inner (f.symm q) (mfderiv IF IE f.symm q v) (mfderiv IF IE f.symm q w) =
    h.inner q v w
  rw [← hpull]
  change h.inner (f (f.symm q))
    ((mfderiv IE IF f (f.symm q) ∘L mfderiv IF IE f.symm q) v)
    ((mfderiv IE IF f (f.symm q) ∘L mfderiv IF IE f.symm q) w) = _
  rw [hcomp]
  let form : N → F → F → ℝ := fun x y z => h.inner x y z
  change form (f (f.symm q)) v w = form q v w
  rw [f.apply_symm_apply]

private theorem distance_isometryAux [PreconnectedSpace M] [PreconnectedSpace N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M]
    [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] :
    distance_isometryAt (E := E) (F := F) (M := M) (N := N) := by
  rintro g h ⟨f, hf⟩ p q
  obtain ⟨A⟩ := GenomeAtlas.coordinates E
  obtain ⟨B⟩ := GenomeAtlas.coordinates F
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) A
  obtain ⟨T, hT⟩ := GenomeAtlas.toGenome (M := N) B
  obtain ⟨L, e, hL, he, _⟩ := GenomeMetrics.metricEquivalence A S hS
  obtain ⟨K, j, hK, hj, _⟩ := GenomeMetrics.metricEquivalence B T hT
  have hf' := (GenomeMetrics.localIsometry A B S T hS hT L K hL hK
    g (e g) (he g) h (j h) (hj h) f).mp
      ⟨f.isLocalDiffeomorph.isLocalDiffeomorphOn _, fun x _ => congrFun hf x⟩
  have hi' := (GenomeMetrics.localIsometry B A T S hT hS K L hK hL
    h (j h) (hj h) g (e g) (he g) f.symm).mp
      ⟨f.symm.isLocalDiffeomorph.isLocalDiffeomorphOn _,
        fun x _ => congrFun (inverse_pullback g h f hf) x⟩
  change distanceDef h (f p) (f q) = distanceDef g p q
  rw [distance_agreesAux hT K hK h (j h) (hj h), distance_agreesAux hS L hL g (e g) (he g)]
  exact congrArg sInf (pathLengths_image f.toEquiv hf' hi' p q)

theorem coordinateC1On_iff : coordinateC1On_iffType := by
  intro E M _ _ _ _ _ n A S
  exact coordinateC1On_iffAux (A := A) (S := S)

theorem piecewiseC1_iff : piecewiseC1_iffType := by
  intro E M _ _ _ _ _ n A S
  exact piecewiseC1_iffAux (A := A) (S := S)

theorem velocityWithin_agrees : velocityWithin_agreesType := by
  intro E M _ _ _ _ _ n A S
  exact velocityWithin_agreesAux (A := A) (S := S)

theorem length_agrees : length_agreesType := by
  intro E M _ _ _ _ _ n A S
  exact length_agreesAux (A := A) (S := S)

theorem distance_agrees : distance_agreesType := by
  intro E M _ _ _ _ _ n A S
  exact distance_agreesAux (A := A) (S := S)

theorem complete_iff : complete_iffType := by
  intro E M _ _ _ _ _ n A S
  exact complete_iffAux (A := A) (S := S)

theorem distance_metric : distance_metricType := by
  intro E M _ _ _ _ _ _ _ _ _
  exact distance_metricAux (E := E) (M := M)

theorem distance_isometry : distance_isometryType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact distance_isometryAux (E := E) (F := F) (M := M) (N := N)

end
end GeoEleven.LengthDistance
