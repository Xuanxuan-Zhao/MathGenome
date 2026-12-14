import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OppositeSideComparison
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0404
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SideSupports
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelSideEquation
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TriangleData
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace Geo0701.OppositeSideComparison

open Set Filter
open scoped ENNReal Topology ContDiff
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.CompleteExponentialData
  P202.SecondVariationData P202.MinimizingIndexData P202.Geometry
open Specs.Geo0701.TriangleData
open Specs.Geo0701.OppositeSideComparison
open CompleteExponentialMinimizers
open ModelFunctions (b m s)

open private radius_bound from MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelSideEquation

universe u v

private theorem perimeter_cyclic {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} (T : Triangle g C) (i : Fin 3) :
    T.perimeter = (T.side (i + 2)).length + (T.side i).length + (T.side (i + 1)).length := by
  fin_cases i
  · change T.perimeter = (T.side 2).length + (T.side 0).length + (T.side 1).length
    unfold Triangle.perimeter
    ring
  · rfl
  · change T.perimeter = (T.side 1).length + (T.side 2).length + (T.side 0).length
    unfold Triangle.perimeter
    ring

private theorem supports_for_side {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ConnectedSpace M] {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    (hn : 2 ≤ n) (hg : P202.CompletenessData.LengthMetricComplete g)
    {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (k : ℝ) (hsec : ∀ (x : M) (X Y : TangentSpace S x) (h : LinearIndependent ℝ ![X, Y]),
      k ≤ sectionalCurvature g R x X Y h)
    (p : M) {x y : M} (side : Side g C x y)
    (hL : side.length ∈ ModelFunctions.comparisonInterval k)
    (hr : ∀ t ∈ Icc 0 side.length, ENNReal.ofReal (lengthDistance g p (side.point t)) < b k) :
    let u := fun t => m k (lengthDistance g p (side.point t))
    ContinuousOn u (Icc 0 side.length) ∧
      ∀ t ∈ Ioo 0 side.length, ∀ η > (0 : ℝ),
        ∃ (h : ℝ → ℝ) (V : Set ℝ), IsOpen V ∧ t ∈ V ∧ ContDiffOn ℝ ∞ h V ∧
          h t = u t ∧ (∀ z ∈ V, u z ≤ h z) ∧ deriv (deriv h) t + k * h t ≤ 1 + η := by
  have hpos : 0 < side.length := hL.1
  let γ := geodesicRepresentative C side.domain side.phase side.geodesic
    hpos.le side.segment_subset
  have hγ : IsAffineGeodesicSegment C γ 0 side.length :=
    CutCriterion.affine_segment_of_geodesic C side.domain side.phase side.geodesic
      hpos side.segment_subset
  have hunit : ∀ t ∈ Icc 0 side.length,
      tangentNorm g (γ t) (segmentTangent S γ 0 side.length t) = 1 := by
    intro t ht
    change tangentNorm g (side.phase t).1
      (segmentTangent S (fun r => (side.phase r).1) 0 side.length t) = 1
    rw [IndexLemma.segmentTangent_eq_phase C side.domain side.phase side.geodesic
      hpos side.segment_subset ht]
    exact side.unit_speed hpos t ht
  have hlen : length g γ = side.length := by
    change (∫ t in 0..side.length, speed g γ t) = side.length
    rw [GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C hC
      side.domain side.phase side.geodesic hpos side.segment_subset γ (fun _ _ => rfl),
      side.unit_speed hpos 0 ⟨le_rfl, hpos.le⟩, one_mul, sub_zero]
  have hmin : IsLengthMinimizing g γ := by
    intro l r σ hstart hend
    have h := lengthDistance_le_length g σ
    rwa [hstart, hend, show γ 0 = x from side.start_eq,
      show γ side.length = y from side.end_eq, ← show side.length = lengthDistance g x y from rfl,
      ← hlen] at h
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  obtain ⟨hcont, hsupp⟩ := SideSupports.side_supports hn S g hg C hC R hR F hF k hsec
    p hL γ hγ hmin hunit hr
  refine ⟨hcont, ?_⟩
  intro t ht η hη
  obtain ⟨h, ⟨V, hV, htV, hsmooth⟩, hcontact, hupper, hode⟩ := hsupp t ht η hη
  obtain ⟨U, hU, hUopen, htU⟩ := mem_nhds_iff.mp hupper
  exact ⟨h, V ∩ U, hV.inter hUopen, ⟨htV, htU⟩,
    hsmooth.mono inter_subset_left, hcontact, fun z hz => hU hz.2, hode⟩

/-- The model side equation gives comparison for any matching pair of triangles. -/
theorem compare_of_sideEquation {m' : ℕ} {N : Type v} [TopologicalSpace N]
    [PreconnectedSpace N] {S' : SmoothManifold m' .euclidean N}
    {g' : RiemannianMetric S'} {C' : Connection (tangentBundle S')} {k : ℝ}
    (hmodel : Specs.Geo0701.ModelSideEquation.SideEquation k g' C') :
    Comparison.{u, v} k g' C' := by
  intro n M _ _ hn S g hg C hC R hR hsec T T' hmatch hper i t ht
  let side := T.side i
  let side' := T'.side i
  let L := side.length
  let L' := side'.length
  let p := T.vertex (i + 2)
  let o := T'.vertex (i + 2)
  let d := fun z => lengthDistance g p (side.point z)
  let d' := fun z => lengthDistance g' o (side'.point z)
  change d' t ≤ d t ∧ (t = 0 ∨ t = L → d' t = d t)
  have hL' : L' = L := (hmatch i).symm
  have ht' : t ∈ Icc 0 L' := hL'.symm ▸ ht
  have hnext : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have hcycle : i + 2 + 1 = i := by fin_cases i <;> decide
  have ha : d 0 = (T.side (i + 2)).length := by
    change lengthDistance g p (side.phase 0).1 = lengthDistance g p (T.vertex (i + 2 + 1))
    rw [side.start_eq, hcycle]
  have ha' : d' 0 = (T'.side (i + 2)).length := by
    change lengthDistance g' o (side'.phase 0).1 = lengthDistance g' o (T'.vertex (i + 2 + 1))
    rw [side'.start_eq, hcycle]
  have hstart : d 0 = lengthDistance g p (T.vertex i) :=
    congrArg (lengthDistance g p) side.start_eq
  have hfinish : d L = lengthDistance g p (T.vertex (i + 1)) :=
    congrArg (lengthDistance g p) side.end_eq
  have hfinish' : d' L' = lengthDistance g' o (T'.vertex (i + 1)) :=
    congrArg (lengthDistance g' o) side'.end_eq
  have hb : d L = (T.side (i + 1)).length := by
    rw [hfinish, Side.length, hnext]
    exact lengthDistance_comm g _ _
  have hb' : d' L' = (T'.side (i + 1)).length := by
    rw [hfinish', Side.length, hnext]
    exact lengthDistance_comm g' _ _
  have hzero : d' 0 = d 0 := ha'.trans ((hmatch (i + 2)).symm.trans ha.symm)
  have hend : d' L' = d L := hb'.trans ((hmatch (i + 1)).symm.trans hb.symm)
  have hendpoint : t = 0 ∨ t = L → d' t = d t := by
    rintro (rfl | rfl)
    · exact hzero
    · rwa [hL'] at hend
  refine ⟨?_, hendpoint⟩
  by_cases he : t = 0 ∨ t = L
  · exact (hendpoint he).le
  have htI : t ∈ Ioo 0 L := ⟨lt_of_le_of_ne ht.1 (Ne.symm fun h => he (.inl h)),
    lt_of_le_of_ne ht.2 (fun h => he (.inr h))⟩
  have hpos : 0 < L := htI.1.trans htI.2
  have hpos' : 0 < L' := hL'.symm ▸ hpos
  have hsum : T.perimeter = d 0 + L + d L := by
    rw [ha, hb, perimeter_cyclic T i]
  have hper' : ENNReal.ofReal ((d 0 + L + d L) / 2) < b k := by
    by_cases hk : 0 < k
    · have hr := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
      have hhalf : T.perimeter / 2 < Real.pi / Real.sqrt k := by
        linarith only [hper hk]
      simpa only [← hsum, b, P202.PolarIntegrationData.rho, ite_eq_left hk] using
        (ENNReal.ofReal_lt_ofReal_iff hr).2 hhalf
    · simp [P202.PolarIntegrationData.rho, hk]
  have hLle : L ≤ (d 0 + L + d L) / 2 := by
    have htri := lengthDistance_triangle g (T.vertex i) p (T.vertex (i + 1))
    rw [lengthDistance_comm g (T.vertex i) p] at htri
    rw [hstart, hfinish]
    change L ≤ _ at htri
    linarith only [htri]
  have hLI : L ∈ ModelFunctions.comparisonInterval k :=
    (ModelFunctions.mem_comparisonInterval k L).2
      ⟨hpos, (ENNReal.ofReal_le_ofReal hLle).trans_lt hper'⟩
  have hrange : ∀ z ∈ Icc 0 L, ENNReal.ofReal (d z) < b k := by
    intro z hz
    apply (ENNReal.ofReal_le_ofReal (radius_bound p side hz)).trans_lt
    rwa [hstart, hfinish] at hper'
  obtain ⟨hu, hsupp⟩ := supports_for_side hn hg hC R hR k hsec p side hLI hrange
  let radial : Side g' C' (T'.vertex i) o :=
    hcycle ▸ (T'.side (i + 2)).reverse
  have hradial : radial.length = d' 0 := by
    change lengthDistance g' (T'.vertex i) o = lengthDistance g' o (side'.phase 0).1
    rw [side'.start_eq, lengthDistance_comm]
  have hmodelper : ENNReal.ofReal ((radial.length + L' + d' L') / 2) < b k := by
    rw [hradial, hzero, hend, hL']
    exact hper'
  obtain ⟨hrange', hw', hODE', hdegenerate, hformula⟩ :=
    hmodel o (T'.vertex i) (T'.vertex (i + 1)) radial side' hpos' hmodelper
  let w := fun z => m k (d' z)
  change ContinuousOn w (Icc 0 L') at hw'
  change ∀ z ∈ Ioo 0 L', HasDerivAt (deriv w) (1 - k * w z) z at hODE'
  have hwDiff : DifferentiableOn ℝ w (Ioo 0 L') := by
    intro z hz
    have hlocal := Icc_mem_nhds hz.1 hz.2
    apply DifferentiableAt.differentiableWithinAt
    rcases (lengthDistance_nonneg g' (T'.vertex i) o).eq_or_lt with hflat | hpositive
    · have heq : w =ᶠ[𝓝 z] m k := eventually_of_mem hlocal
        (fun _ hy => congrArg (m k) (hdegenerate hflat.symm hy))
      exact ((ModelIdentities.hasDerivAt_m k z).congr_of_eventuallyEq heq).differentiableAt
    · let β := includedAngle radial side' hpositive hpos'
      let f := fun x =>
        m k radial.length + deriv (s k) radial.length * m k x -
          s k radial.length * s k x * Real.cos β
      have heq : w =ᶠ[𝓝 z] f := eventually_of_mem hlocal (hformula hpositive).2
      have hf : DifferentiableAt ℝ f z := by
        dsimp only [f]
        have hm := (ModelIdentities.hasDerivAt_m k z).differentiableAt
        have hs := (ModelIdentities.hasDerivAt_s k z).differentiableAt
        exact ((differentiableAt_const _).add (hm.const_mul _)).sub
          ((hs.const_mul _).mul_const _)
      exact hf.congr_of_eventuallyEq heq
  have hwDiff₂ : DifferentiableOn ℝ (deriv w) (Ioo 0 L') := fun z hz =>
    (hODE' z hz).differentiableAt.differentiableWithinAt
  have hODE : ∀ z ∈ Ioo 0 L', deriv (deriv w) z + k * w z = 1 := by
    intro z hz
    rw [(hODE' z hz).deriv, sub_add_cancel]
  have hmatchEnd : w L = m k (d L) :=
    congrArg (m k) (by simpa only [hL'] using hend)
  rw [hL'] at hw' hwDiff hwDiff₂ hODE
  have hcmp := C0404.interval_comparison k L (fun z => m k (d z)) w hLI hu hw'
    (congrArg (m k) hzero) hmatchEnd hwDiff hwDiff₂ hODE hsupp t ht
  exact (ModelIdentities.strictMonoOn_m k).le_iff_le
    ⟨lengthDistance_nonneg g' _ _, hrange' t ht'⟩
    ⟨lengthDistance_nonneg g _ _, hrange t ht⟩ |>.mp hcmp

theorem euclidean : euclideanType.{u} := by
  intro G hG
  let := hG.1
  change Comparison.{u, 0} 0 G.metric G.connection
  exact compare_of_sideEquation.{u, 0} (ModelSideEquation.euclidean 2 le_rfl G hG)

theorem spherical : sphericalType.{u} := by
  intro k hk A B hB
  let := hB.1
  change Comparison.{u, 0} k B.metric B.connection
  exact compare_of_sideEquation.{u, 0} (ModelSideEquation.spherical 2 le_rfl k hk A B hB)

theorem hyperbolic : hyperbolicType.{u} := by
  intro k hk S g C hS hg hC
  have hR : 0 < (Real.sqrt (-k))⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (neg_pos.mpr hk))
  let := (HyperboloidModel.topology 2 _ hR).1
  change Comparison.{u, 0} k g C
  exact compare_of_sideEquation.{u, 0} (ModelSideEquation.hyperbolic 2 le_rfl k hk S g C hS hg hC)

end Geo0701.OppositeSideComparison
