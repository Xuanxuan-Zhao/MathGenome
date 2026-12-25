import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_FiniteDefect
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_KleinTriangle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TriangleGB
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalGaussBonnetLocalization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.LinearAlgebra.Matrix.Nonsingular

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators Classical
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.ModelPolarData P202.GeodesicData
open P202Specs.PlanarRegionTopology
open P202Specs.ChartRegionStokes (chartTarget modelPoint PositiveChart)
open P202Specs.LocalGaussBonnet (chartPoint)
open P202.HyperboloidData (Spatial Ambient spatialDot graphPoint ambientDifferential)

namespace JointGeometry.FiniteDefect

open SpaceFormSpecs KleinTriangleSpecs
open KleinSpecs (spatialCoordinates)
open private norm_sq_coordinates project_mem project_lift lift_project from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein
open private lift_mem_upperSheet from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_KleinTriangle

private abbrev H := Hyperboloid 2

private theorem openDisk_iff (x : Spatial 2) :
    x ∈ openDisk ↔ spatialCoordinates 2 x ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  change spatialDot x x < 1 ↔ _
  rw [← norm_sq_coordinates]
  constructor <;> intro h <;> nlinarith [norm_nonneg (spatialCoordinates 2 x)]

private theorem open_openDisk : IsOpen openDisk := by
  have hd : openDisk = (spatialCoordinates 2) ⁻¹' Metric.ball 0 1 :=
    Set.ext openDisk_iff
  rw [hd]
  exact Metric.isOpen_ball.preimage (spatialCoordinates 2).continuous

private theorem project_coordinates (p : H) :
    spatialCoordinates 2 (project p) = KleinSpecs.project p := by
  simp only [project, KleinSpecs.project, map_smul]

private theorem lift_coordinates (x : Spatial 2) :
    KleinSpecs.lift (spatialCoordinates 2 x) = lift x := by
  simp [KleinSpecs.lift, lift, norm_sq_coordinates]

private theorem project_in_disk (p : H) : project p ∈ openDisk :=
  (openDisk_iff _).mpr (project_coordinates p ▸ project_mem p)

private def liftPoint (x : Spatial 2) (hx : x ∈ openDisk) : H :=
  ⟨lift x, lift_mem_upperSheet hx⟩

private theorem project_liftPoint (x : Spatial 2) (hx : x ∈ openDisk) :
    project (liftPoint x hx) = x := by
  apply (spatialCoordinates 2).injective
  rw [project_coordinates]
  convert project_lift (hx := (openDisk_iff x).mp hx) using 1
  exact congrArg KleinSpecs.project (Subtype.ext (lift_coordinates x).symm)

private theorem liftPoint_project (p : H) :
    liftPoint (project p) (project_in_disk p) = p := by
  apply Subtype.ext
  change lift (project p) = p.val
  rw [← lift_coordinates, project_coordinates]
  exact lift_project p

private theorem contDiffOn_lift : ContDiffOn ℝ (⊤ : ℕ∞) lift openDisk := by
  let r : Spatial 2 → ℝ := fun x => 1 - spatialDot x x
  have hr : ContDiff ℝ (⊤ : ℕ∞) r := by
    unfold r spatialDot
    simp only [Fin.sum_univ_two]
    fun_prop
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (Real.sqrt (r x))⁻¹) openDisk :=
    (hr.contDiffOn.sqrt fun x hx => (sub_pos.mpr hx : 0 < r x).ne').inv
      (fun x hx => (Real.sqrt_pos.2 (sub_pos.mpr hx : 0 < r x)).ne')
  exact (ht.smul contDiffOn_id).prodMk ht

private theorem continuous_project : Continuous (project : H → Spatial 2) := by
  have ht : Continuous (fun p : H => p.val.2) := continuous_snd.comp continuous_subtype_val
  exact (ht.inv₀ fun p => p.property.2.ne').smul
    (continuous_fst.comp continuous_subtype_val)

private def diskModel : Set (ModelSpace 2 .euclidean) := Subtype.val ⁻¹' openDisk

private def kleinChart : ModelChart 2 .euclidean H where
  toFun p := ⟨project p, mem_univ _⟩
  invFun x := if hx : x ∈ diskModel then liftPoint x.val hx
    else liftPoint 0 (by simp [openDisk, spatialDot])
  source := univ
  target := diskModel
  map_source' p _ := project_in_disk p
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    change (if hx : project p ∈ openDisk then liftPoint (project p) hx else _) = p
    rw [dite_eq_left (project_in_disk p), liftPoint_project]
  right_inv' x hx := by
    change (⟨project (if h : x ∈ diskModel then liftPoint x.val h else _), _⟩ : ModelSpace 2 .euclidean) = x
    rw [dite_eq_left hx]
    exact Subtype.ext (project_liftPoint x.val hx)
  open_source := isOpen_univ
  open_target := open_openDisk.preimage continuous_subtype_val
  continuousOn_toFun := (continuous_project.subtype_mk _).continuousOn
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (contDiffOn_lift.continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hx => hx)).congr
    intro x hx
    change x ∈ diskModel at hx
    simp only [Function.comp_apply]
    rw [dite_eq_left hx]
    rfl

private theorem kleinChart_target : chartTarget kleinChart = Metric.ball 0 1 := by
  ext x
  change (spatialCoordinates 2).symm x ∈ openDisk ↔ _
  rw [openDisk_iff, ContinuousLinearEquiv.apply_symm_apply]

private theorem kleinChart_inverse (x : ModelSpace 2 .euclidean) (hx : x ∈ kleinChart.target) :
    (kleinChart.symm x).val = lift x.val := by
  change x ∈ diskModel at hx
  change ((if h : x ∈ diskModel then liftPoint x.val h else _) : H).val = _
  rw [dite_eq_left hx]
  rfl

open P202.Geometry.HyperboloidModel (graphPoint_projection)
open SmoothManifolds (maximalExtension_isContDiffAtlas atlas_subset_maximalExtension contDiffCompatible_symm)
open P202.GlobalGaussBonnet (globalChartOrientation globalChartOrientation_positive)

private theorem kleinChart_mem {S : SmoothManifold 2 .euclidean H}
    (c : ModelChart 2 .euclidean H) (hc : c ∈ S.smoothStructure.val)
    (hs : c.source = univ) (ht : c.target = univ)
    (hproj : ∀ p, (c p).val = p.val.1) :
    kleinChart ∈ S.smoothStructure.val := by
  have hcover : IsContDiffAtlas (⊤ : ℕ∞) {c} := by
    refine ⟨fun p => ⟨c, mem_singleton _, hs ▸ mem_univ p⟩, ?_⟩
    intro e he f hf
    rw [mem_singleton_iff.mp he, mem_singleton_iff.mp hf]
    exact S.smoothStructure.property.1.2 c hc c hc
  rw [S.smoothStructure.property.2 _
    (maximalExtension_isContDiffAtlas hcover)
    (atlas_subset_maximalExtension S.smoothStructure.property.1
      (singleton_subset_iff.mpr hc)) |> Eq.symm]
  intro d hd
  rw [mem_singleton_iff.mp hd]
  apply contDiffCompatible_symm
  have graph (x : ModelSpace 2 .euclidean) : (c.symm x).val = graphPoint 1 x.val := by
    rw [← graphPoint_projection (c.symm x), ← hproj,
      c.right_inv (ht ▸ mem_univ x)]
  let F : Spatial 2 → Spatial 2 := fun x => (graphPoint 1 x).2⁻¹ • x
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    have hg := (P202.Geometry.HyperboloidModel.graph_smooth 2 1 zero_lt_one)
    exact (hg.snd.inv fun x => ne_of_gt (Real.sqrt_pos.2 (by
      have h := P202.Geometry.HyperboloidModel.spatialDot_self_nonneg x
      linarith : 0 < (1 : ℝ) ^ 2 + spatialDot x x))).smul contDiff_id
  constructor
  · intro x _
    refine ⟨univ, isOpen_univ, mem_univ _, F, hF.contDiffOn, ?_⟩
    intro y _ _
    change F y.val = project (c.symm y)
    rw [project, graph]
    rfl
  · intro x hx
    have hmem (y : ModelSpace 2 .euclidean) (hy : y ∈ (c.symm.trans kleinChart).target) :
        y ∈ kleinChart.target := by
      rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy.1
    refine ⟨openDisk, open_openDisk, hmem x hx, fun x => (lift x).1,
      contDiffOn_lift.fst, ?_⟩
    intro y hy _
    change (lift y.val).1 = (c (kleinChart.symm y)).val
    rw [hproj, kleinChart_inverse y (hmem y hy)]

private theorem hyperbolic_curvature {S : SmoothManifold 2 .euclidean H}
    (c : ModelChart 2 .euclidean H) (hc : c ∈ S.smoothStructure.val)
    (hs : c.source = univ) (hproj : ∀ p, (c p).val = p.val.1)
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) :
    ∃ R : CurvatureTensor S, RepresentsCurvature C R ∧
      ∀ p, P202Specs.LocalGaussBonnet.gaussianCurvature g R p = -1 := by
  obtain ⟨R, hR, _⟩ := P202.Geometry.CurvatureAlgebra.tensor_exists_unique C
  refine ⟨R, hR, ?_⟩
  have hformula : ∀ p v w z, R.val p v w z =
      (-1 : ℝ) • (pairing g p w z • v - pairing g p v z • w) := by
    intro p v w z
    let X := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p v
    let Y := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p w
    let Z := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p z
    simpa only [X, Y, Z, P202.Geometry.CurvatureAlgebra.fieldLift_value, one_pow, inv_one]
      using (hR X Y Z p).trans
        (P202.Geometry.HyperboloidModel.constant_curvature_tensor zero_lt_one
          S c hc hs hproj g hg C hC X Y Z p)
  have hK := P202.Geometry.EuclideanSphericalModels.sectionalCurvature_of_round_formula
    g R (-1) hformula
  intro p
  rw [P202.LocalGaussBonnet.gaussianCurvature_eq_referenceSectional]
  exact hK _ _ _ _


private theorem chartPoint_project (x : Plane) (hx : x ∈ Metric.ball 0 1) :
    KleinSpecs.project (chartPoint kleinChart x) = x := by
  have hx' : x ∈ chartTarget kleinChart := kleinChart_target ▸ hx
  have he := kleinChart.right_inv (show modelPoint x ∈ kleinChart.target from hx')
  apply (spatialCoordinates 2).symm.injective
  rw [← project_coordinates, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val he

private theorem kleinProject_injective : Function.Injective (KleinSpecs.project (n := 2)) := by
  intro p q h
  apply Subtype.ext
  rw [← lift_project p, ← lift_project q]
  exact congrArg KleinSpecs.lift h

private theorem radial_geodesic {S : SmoothManifold 2 .euclidean H}
    (c : ModelChart 2 .euclidean H) (hc : c ∈ S.smoothStructure.val)
    (hs : c.source = univ) (hproj : ∀ p, (c p).val = p.val.1)
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) {p q : H} (hpq : q ≠ p) :
    ∃ (r : ℝ) (e : Ambient 2) (γ : ℝ → Phase S), 0 < r ∧
      IsGeodesicOn S C univ γ ∧
      q.val = Real.cosh r • p.val + Real.sinh r • e ∧
      ∀ t, (γ t).1.val = Real.cosh t • p.val + Real.sinh t • e := by
  obtain ⟨hr, e, ⟨he, he₁, hq⟩, _⟩ := LorentzDistance.radial_direction p q hpq
  have htan := P202.Geometry.HyperboloidModel.tangent_identification 2 1 zero_lt_one S c hc hs hproj
  have hem : e ∈ range (ambientDifferential S p) := by
    rw [(htan p).2]
    exact he
  obtain ⟨u, hu⟩ := hem
  have hu₁ : pairing g p u u = 1 := by rw [hg, hu]; exact he₁
  have hcoord := P202.Geometry.HyperboloidModel.hyperboloid_coordinateAcceleration
    zero_lt_one S c hc hs hproj g hg C hC
  obtain ⟨γ, _, hγ, _, hf⟩ := P202.Geometry.HyperboloidModel.unit_global_geodesic
    zero_lt_one S c hc hs hproj g hg C hcoord p u hu₁
  exact ⟨_, e, γ, hr, hγ, hq, fun t => by
    simpa only [P202.HyperboloidData.unitCurve, div_one, one_mul, hu] using (hf t).1⟩

/-- Central projection is unchanged by a nonzero scaling of an ambient representative. -/
private theorem project_eq_of_scaled {p : H} {w : Ambient 2} {k : ℝ}
    (h : w = k • p.val) (hw : w.2 = 1) :
    KleinSpecs.project p = spatialCoordinates 2 w.1 := by
  have ht : k * p.val.2 = 1 := by simpa [h] using hw
  have hk' : p.val.2⁻¹ = k := (eq_inv_of_mul_eq_one_left ht).symm
  rw [KleinSpecs.project, hk', h]
  exact (map_smul (spatialCoordinates 2) k p.val.1).symm

/-- A chord is locally a regular reparametrization of the radial geodesic
between its two prescribed finite endpoints. -/
private theorem chord_geodesic {S : SmoothManifold 2 .euclidean H}
    (c : ModelChart 2 .euclidean H) (hc : c ∈ S.smoothStructure.val)
    (hs : c.source = univ) (hproj : ∀ p, (c p).val = p.val.1)
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    {x y : Plane} (hx : x ∈ Metric.ball 0 1) (hy : y ∈ Metric.ball 0 1) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → Phase S) (φ : ℝ → ℝ),
      IsGeodesicOn S C I.carrier γ ∧ ContDiffAt ℝ 1 φ t ∧ deriv φ t ≠ 0 ∧
      φ t ∈ I.carrier ∧
      (fun s => (γ (φ s)).1) =ᶠ[𝓝 t]
        (fun s => chartPoint kleinChart (x + s • (y - x))) := by
  let p := chartPoint kleinChart x
  let q := chartPoint kleinChart y
  have hp : KleinSpecs.project p = x := chartPoint_project _ hx
  have hq : KleinSpecs.project q = y := chartPoint_project _ hy
  have hpq : q ≠ p := by
    intro he
    exact hxy (hp.symm.trans (he ▸ hq))
  obtain ⟨r, e, γ, hr, hγ, hqr, hγr⟩ := radial_geodesic c hc hs hproj g hg C hC hpq
  let a : ℝ := p.val.2⁻¹
  let b : ℝ := Real.cosh r / q.val.2
  let d : ℝ := Real.sinh r / q.val.2
  have ha : 0 < a := inv_pos.mpr p.property.2
  have hd : 0 < d := div_pos (Real.sinh_pos_iff.mpr hr) q.property.2
  have hbd : d < b := by
    apply div_lt_div_of_pos_right _ q.property.2
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-r)]
  let α : ℝ → ℝ := fun s => a + s * (b - a)
  let β : ℝ → ℝ := fun s => s * d
  have hαβ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < β s ∧ β s < α s := by
    refine ⟨mul_pos hs.1 hd, ?_⟩
    have h₁ := mul_pos (sub_pos.mpr hs.2) ha
    have h₂ := mul_pos hs.1 (sub_pos.mpr hbd)
    dsimp [α, β]
    nlinarith
  let φ : ℝ → ℝ := fun s => (Real.log (α s + β s) - Real.log (α s - β s)) / 2
  have hm : 0 < α t - β t := sub_pos.mpr (hαβ _ ht).2
  have hplus : 0 < α t + β t := by linarith [(hαβ _ ht).1]
  have hα' : HasDerivAt α (b - a) t := by
    simpa [α] using (((hasDerivAt_id t).mul_const (b - a)).const_add a)
  have hβ' : HasDerivAt β d t := by simpa [β] using (hasDerivAt_id t).mul_const d
  have hφ' : HasDerivAt φ
      (((b - a + d) / (α t + β t) - (b - a - d) / (α t - β t)) / 2) t :=
    ((((hα'.add hβ').log hplus.ne').sub ((hα'.sub hβ').log hm.ne')).div_const 2)
  have hreg : deriv φ t ≠ 0 := by
    rw [hφ'.deriv]
    have he : (((b - a + d) / (α t + β t) - (b - a - d) / (α t - β t)) / 2) =
        a * d / ((α t + β t) * (α t - β t)) := by
      field_simp [hplus.ne', hm.ne']
      dsimp [α, β]
      ring
    rw [he]
    exact (div_pos (mul_pos ha hd) (mul_pos hplus hm)).ne'
  have hφ : ContDiffAt ℝ 1 φ t := by
    have hα : ContDiff ℝ 1 α := by dsimp [α]; fun_prop
    have hβ : ContDiff ℝ 1 β := by dsimp [β]; fun_prop
    exact (((hα.contDiffAt.add hβ.contDiffAt).log hplus.ne').sub
      ((hα.contDiffAt.sub hβ.contDiffAt).log hm.ne')).div_const 2
  refine ⟨⟨⟨univ, ⟨0, mem_univ _⟩, ordConnected_univ⟩, isOpen_univ⟩,
    γ, φ, hγ, hφ, hreg, mem_univ _, ?_⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hsi
  have hbₛ := hαβ s hsi
  have hαₛ : 0 < α s := hbₛ.1.trans hbₛ.2
  let z := β s / α s
  have hz : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_trans (by norm_num) (div_pos hbₛ.1 hαₛ), (div_lt_one hαₛ).mpr hbₛ.2⟩
  have hφs : φ s = Real.artanh z := by
    rw [Real.artanh_eq_half_log ⟨hz.1.le, hz.2.le⟩]
    have hmₛ : 0 < α s - β s := sub_pos.mpr hbₛ.2
    have hplusₛ : 0 < α s + β s := add_pos hαₛ hbₛ.1
    have he : (1 + z) / (1 - z) = (α s + β s) / (α s - β s) := by
      dsimp [z]
      have hn : 1 - β s / α s ≠ 0 := sub_ne_zero.mpr hz.2.ne'
      field_simp [hαₛ.ne', hmₛ.ne', hn]
    rw [he, Real.log_div hplusₛ.ne' hmₛ.ne']
    dsimp [φ]
    ring
  have hratio : Real.sinh (φ s) = z * Real.cosh (φ s) := by
    rw [hφs, Real.sinh_artanh hz, Real.cosh_artanh hz, div_eq_mul_inv, one_div]
  let w : Ambient 2 := ((1 - s) * a) • p.val + (s * q.val.2⁻¹) • q.val
  have hw : w.2 = 1 := by
    change ((1 - s) * a) * p.val.2 + (s * q.val.2⁻¹) * q.val.2 = 1
    dsimp [a]
    field_simp [p.property.2.ne', q.property.2.ne']
    ring
  have he : w = (α s / Real.cosh (φ s)) • (γ (φ s)).1.val := by
    have h₁ : α s / Real.cosh (φ s) * Real.cosh (φ s) = α s :=
      div_mul_cancel₀ _ (Real.cosh_pos _).ne'
    have h₂ : α s / Real.cosh (φ s) * Real.sinh (φ s) = β s := by
      rw [hratio]
      dsimp [z]
      field_simp [(Real.cosh_pos (φ s)).ne', hαₛ.ne']
    rw [hγr, smul_add, smul_smul, smul_smul, h₁, h₂]
    dsimp only [w]
    rw [congrArg (fun Q : Ambient 2 => ((1 - s) * a) • p.val + (s * q.val.2⁻¹) • Q) hqr]
    dsimp [α, β, b, d]
    simp only [div_eq_mul_inv]
    module
  have hsp : spatialCoordinates 2 w.1 = x + s • (y - x) := by
    change spatialCoordinates 2 (((1 - s) * a) • p.val.1 +
      (s * q.val.2⁻¹) • q.val.1) = _
    rw [map_add, map_smul, map_smul, ← smul_smul, ← smul_smul]
    change (1 - s) • KleinSpecs.project p + s • KleinSpecs.project q = _
    rw [hp, hq]
    module
  have hxs : x + s • (y - x) ∈ Metric.ball (0 : Plane) 1 := by
    have heq : x + s • (y - x) = (1 - s) • x + s • y := by module
    rw [heq]
    exact convex_ball _ _ hx hy (sub_nonneg.mpr hsi.2.le) hsi.1.le (by ring)
  apply kleinProject_injective
  rw [chartPoint_project _ hxs, ← hsp]
  exact project_eq_of_scaled he hw


open P202Specs.MetricBoundaryTurning (chartVector)
open P202.SurfaceBoundaryData (metricCore)

private theorem ambient_chartVector {S : SmoothManifold 2 .euclidean H}
    (hc : kleinChart ∈ S.smoothStructure.val)
    (x u : Plane) (hx : x ∈ Metric.ball 0 1) :
    ambientDifferential S (chartPoint kleinChart x) (chartVector kleinChart hc x u) =
      fderiv ℝ lift ((spatialCoordinates 2).symm x) ((spatialCoordinates 2).symm u) := by
  let z := (spatialCoordinates 2).symm x
  let w := (spatialCoordinates 2).symm u
  let p := chartPoint kleinChart x
  have hz : z ∈ openDisk := (openDisk_iff z).mpr (by simpa [z] using hx)
  have hxt : modelPoint x ∈ kleinChart.target :=
    show x ∈ chartTarget kleinChart from kleinChart_target ▸ hx
  have hd := (contDiffOn_lift.contDiffAt (open_openDisk.mem_nhds hz)).differentiableAt
    (by simp)
  have hscalar (L : Ambient 2 →L[ℝ] ℝ) :
      scalarDerivative S (fun q => L q.val) p (chartVector kleinChart hc x u) =
        L (fderiv ℝ lift z w) := by
    have hsm : SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val (fun q => L q.val) p := by
      apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      apply SmoothManifolds.scalarContDiffAt_of_chart S.smoothStructure.property.1 hc (mem_univ p)
      refine ⟨openDisk, open_openDisk, project_in_disk p, L ∘ lift,
        L.contDiff.comp_contDiffOn contDiffOn_lift, Eventually.of_forall ?_⟩
      intro q
      exact congrArg (fun r : H => L r.val) (liftPoint_project q)
    have hcalc := P202.SurfaceConnectionForm.scalarDerivative_chart kleinChart hc
      (fun q : H => L q.val) z hxt hsm (chartVector kleinChart hc x u)
    have hcoord : (tangentStructure S).fiberCoordinates.equiv kleinChart hc p
        (kleinChart.map_target hxt) (chartVector kleinChart hc x u) = w := by
      unfold chartVector
      rw [dite_eq_left hxt]
      exact LinearEquiv.apply_symm_apply _ _
    change scalarDerivative S (fun q => L q.val) p (chartVector kleinChart hc x u) =
      fderiv ℝ (fun y : Spatial 2 => L (kleinChart.symm ⟨y, mem_univ _⟩).val) z
        ((tangentStructure S).fiberCoordinates.equiv kleinChart hc p
          (kleinChart.map_target hxt) (chartVector kleinChart hc x u)) at hcalc
    rw [hcoord] at hcalc
    have heq : (fun y : Spatial 2 => L (kleinChart.symm ⟨y, mem_univ _⟩).val) =ᶠ[𝓝 z] L ∘ lift := by
      filter_upwards [open_openDisk.mem_nhds hz] with y hy
      exact congrArg L (kleinChart_inverse ⟨y, mem_univ _⟩ hy)
    rw [hcalc, heq.fderiv_eq]
    exact congrArg (fun D : Spatial 2 →L[ℝ] ℝ => D w)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  apply Prod.ext
  · funext i
    exact hscalar ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Spatial 2) ℝ))
  · exact hscalar (ContinuousLinearMap.snd ℝ (Spatial 2) ℝ)

private theorem angle_in_chart {S : SmoothManifold 2 .euclidean H}
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g)
    (hc : kleinChart ∈ S.smoothStructure.val)
    (x u v : Plane) (hx : x ∈ Metric.ball 0 1) :
    JointGeometry.Triangle.tangentRayAngle g kleinChart hc x u v =
      let z := (spatialCoordinates 2).symm x
      let a := (spatialCoordinates 2).symm u
      let b := (spatialCoordinates 2).symm v
      Real.arccos (tangentPairing z a b /
        (Real.sqrt (tangentPairing z a a) * Real.sqrt (tangentPairing z b b))) := by
  let p := chartPoint kleinChart x
  let := (metricCore g p).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (metricCore g p).toCore
  unfold JointGeometry.Triangle.tangentRayAngle InnerProductGeometry.angle
  change Real.arccos (pairing g p (chartVector kleinChart hc x u) (chartVector kleinChart hc x v) /
    (Real.sqrt (pairing g p (chartVector kleinChart hc x u) (chartVector kleinChart hc x u)) *
     Real.sqrt (pairing g p (chartVector kleinChart hc x v) (chartVector kleinChart hc x v)))) = _
  have hpairs (a b : Plane) := hg p (chartVector kleinChart hc x a) (chartVector kleinChart hc x b)
  rw [hpairs u v, hpairs u u, hpairs v v]
  have hdiff (a : Plane) : ambientDifferential S p (chartVector kleinChart hc x a) =
      fderiv ℝ lift ((spatialCoordinates 2).symm x) ((spatialCoordinates 2).symm a) :=
    ambient_chartVector hc x a hx
  rw [hdiff u, hdiff v]
  rfl


private def vertices (T : Triangle) : Fin 3 → Plane :=
  spatialCoordinates 2 ∘ T.vertex

private theorem vertices_det_ne_zero (T : Triangle) :
    JointGeometry.Triangle.det (vertices T 1 - vertices T 0) (vertices T 2 - vertices T 0) ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    (T.vertex j.succ - T.vertex 0) i
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.vertex (0 : Fin 3)).mp T.independent
  have hA : LinearIndependent ℝ A.col := by
    let f : Fin 2 → {j : Fin 3 // j ≠ 0} := fun j => ⟨j.succ, Fin.succ_ne_zero _⟩
    have hi : Function.Injective f :=
      fun i j he => Fin.succ_injective _ (congrArg Subtype.val he)
    exact hli.comp f hi
  have ha := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col hA)
  convert ha using 1
  rw [Matrix.det_fin_two]
  change _ * _ - _ * _ =
    (T.vertex 1 - T.vertex 0) 0 * (T.vertex 2 - T.vertex 0) 1 -
    (T.vertex 2 - T.vertex 0) 0 * (T.vertex 1 - T.vertex 0) 1
  change (T.vertex 1 - T.vertex 0) 0 * (T.vertex 2 - T.vertex 0) 1 -
    (T.vertex 1 - T.vertex 0) 1 * (T.vertex 2 - T.vertex 0) 0 = _
  ring

private theorem image_hull (T : Triangle) :
    (spatialCoordinates 2) '' convexHull ℝ (range T.vertex) =
      convexHull ℝ (range (vertices T)) := by
  exact ((spatialCoordinates 2).toLinearEquiv.toLinearMap.image_convexHull _).trans
    (congrArg (convexHull ℝ) (range_comp _ _).symm)

private theorem region_image (T : Triangle)
    (hD : convexHull ℝ (range (vertices T)) ⊆ Metric.ball 0 1) :
    chartPoint kleinChart '' convexHull ℝ (range (vertices T)) = region T := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp := chartPoint_project x (hD hx)
    rw [← image_hull] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have he : project (chartPoint kleinChart (spatialCoordinates 2 y)) = y := by
      apply (spatialCoordinates 2).injective
      exact (project_coordinates _).trans hp
    exact ⟨he.symm ▸ hy, project_in_disk _⟩
  · intro hp
    change project p ∈ diskRegion T at hp
    have hpD : KleinSpecs.project p ∈ convexHull ℝ (range (vertices T)) := by
      rw [← image_hull, ← project_coordinates]
      exact mem_image_of_mem _ hp.1
    exact ⟨_, hpD, kleinProject_injective (chartPoint_project _ (hD hpD))⟩

private theorem tangentPairing_comm (x u v : Spatial 2) :
    tangentPairing x u v = tangentPairing x v u :=
  P202.Geometry.HyperboloidModel.lorentz_comm _ _

private theorem corner_eq_angle {S : SmoothManifold 2 .euclidean H}
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g)
    (hc : kleinChart ∈ S.smoothStructure.val) (T : Triangle)
    (hT : ∀ i, T.vertex i ∈ openDisk) (i : Fin 3) :
    let v := vertices T
    let k := finRotate 3 i
    Triangle.tangentRayAngle g kleinChart hc (v k) (v i - v k)
      (v (finRotate 3 k) - v k) = angle T k := by
  dsimp only
  let k := finRotate 3 i
  have hi : i = k + 2 := by fin_cases i <;> decide
  have hk : finRotate 3 k = k + 1 := finRotate_apply _
  change Triangle.tangentRayAngle g kleinChart hc (vertices T k) (vertices T i - vertices T k)
    (vertices T (finRotate 3 k) - vertices T k) = angle T k
  have hkv : vertices T k ∈ Metric.ball 0 1 := (openDisk_iff _).mp (hT k)
  rw [angle_in_chart g hg hc _ _ _ hkv]
  have hbase (j : Fin 3) : (spatialCoordinates 2).symm (vertices T j) = T.vertex j :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  simp only [map_sub, hbase]
  rw [hk]
  unfold angle
  dsimp only
  rw [ite_eq_left (show spatialDot (T.vertex k) (T.vertex k) < 1 from hT k)]
  -- The Gauss–Bonnet corner lists the predecessor ray first.
  conv_lhs => rw [hi, tangentPairing_comm, mul_comm]

private theorem defect_of_pos {S : SmoothManifold 2 .euclidean H}
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g)
    (hS : HasProjectionChart S) (T : Triangle) (hT : ∀ i, T.vertex i ∈ openDisk)
    (hpos : 0 < Triangle.det (vertices T 1 - vertices T 0) (vertices T 2 - vertices T 0)) :
    area g hg T < ⊤ ∧ (area g hg T).toReal = Real.pi - ∑ i : Fin 3, angle T i := by
  obtain ⟨c, hc, hs, ht, hproj⟩ := hS
  have hkc := kleinChart_mem c hc hs ht hproj
  let o := globalChartOrientation (tangentStructure S).fiberCoordinates kleinChart hkc rfl
  have ho := globalChartOrientation_positive (tangentStructure S).fiberCoordinates
    kleinChart hkc rfl (P202.VolumeData.cotangentBundle S)
  obtain ⟨C, hC, _⟩ := P202.Geometry.LeviCivita.exists_unique g
  obtain ⟨R, hR, hκ⟩ := hyperbolic_curvature c hc hs hproj g hg C hC
  have hD : convexHull ℝ (range (vertices T)) ⊆ Metric.ball 0 1 := by
    apply convexHull_min _ (convex_ball _ _)
    rintro x ⟨i, rfl⟩
    exact (openDisk_iff _).mp (hT i)
  have hv (i : Fin 3) : vertices T i ∈ Metric.ball 0 1 :=
    (openDisk_iff _).mp (hT i)
  have hside (i : Fin 3) (t : ℝ) (ht' : t ∈ Ioo (0 : ℝ) 1) :
      ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → Phase S) (φ : ℝ → ℝ),
        IsGeodesicOn S C I.carrier γ ∧ ContDiffAt ℝ 1 φ t ∧
        deriv φ t ≠ 0 ∧ φ t ∈ I.carrier ∧
        (fun s => (γ (φ s)).1) =ᶠ[𝓝 t]
          (fun s => chartPoint kleinChart (Triangle.side (vertices T) i s)) := by
    apply chord_geodesic c hc hs hproj g hg C hC (hv i) (hv (finRotate 3 i)) _ ht'
    apply (spatialCoordinates 2).injective.ne
    apply T.independent.injective.ne
    fin_cases i <;> decide
  obtain ⟨μ, hreg, hfinite, hint, harea, _, _, hgb⟩ :=
    Triangle.triangleGaussBonnet g C hC R hR o kleinChart hkc ho
      (vertices T) hpos (kleinChart_target.symm ▸ hD) (-1) (fun _ _ => hκ _) hside
  let hvol := P202.Geometry.RiemannianVolume.measure_representation_exists g
  have hμ : μ = P202.CutNullData.volume g :=
    hvol.unique ⟨hreg, hfinite, hint⟩ hvol.choose_spec.1
  rw [region_image T hD, hμ] at harea hgb
  have hsum : (∑ i : Fin 3, (Real.pi - angle T (finRotate 3 i))) =
      ∑ i : Fin 3, (Real.pi - angle T i) :=
    Fintype.sum_equiv (finRotate 3) _ _ (fun _ => rfl)
  simp only [corner_eq_angle g hg hkc T hT] at hgb
  rw [hsum, Finset.sum_sub_distrib, Fin.sum_univ_three (fun _ : Fin 3 => Real.pi)] at hgb
  refine ⟨harea, ?_⟩
  change (P202.CutNullData.volume g (region T)).toReal = _
  linarith

private def swapVertices (T : Triangle) : Triangle where
  vertex := T.vertex ∘ Equiv.swap 1 2
  mem_closedDisk i := T.mem_closedDisk (Equiv.swap 1 2 i)
  independent := T.independent.comp_embedding (Equiv.swap 1 2).toEmbedding

private theorem swap_region (T : Triangle) : region (swapVertices T) = region T := by
  have h : range (swapVertices T).vertex = range T.vertex := by
    rw [show (swapVertices T).vertex = T.vertex ∘ Equiv.swap 1 2 from rfl, range_comp,
      (Equiv.swap (1 : Fin 3) 2).surjective.range_eq, image_univ]
  unfold region diskRegion
  rw [h]

private theorem swap_angle (T : Triangle) (hT : ∀ i, T.vertex i ∈ openDisk) (i : Fin 3) :
    angle (swapVertices T) i = angle T (Equiv.swap 1 2 i) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h₁ : σ (i + 1) = σ i + 2 := by fin_cases i <;> decide
  have h₂ : σ (i + 2) = σ i + 1 := by fin_cases i <;> decide
  unfold angle
  change (if (swapVertices T).vertex i ∈ openDisk then _ else _) =
    (if T.vertex (σ i) ∈ openDisk then _ else _)
  rw [ite_eq_left (show (swapVertices T).vertex i ∈ openDisk from hT (σ i)), ite_eq_left (hT (σ i))]
  simp only [swapVertices, Function.comp_apply, ← show σ = Equiv.swap 1 2 from rfl, h₁, h₂]
  rw [tangentPairing_comm, mul_comm]

/-- The area of every fully finite Klein triangle is its angular defect. -/
theorem finiteDefect : FiniteDefectSpecs.finiteDefectType := by
  intro S g hg hS T hT
  rcases lt_or_gt_of_ne (vertices_det_ne_zero T) with hn | hp
  · have hpos : 0 < Triangle.det (vertices (swapVertices T) 1 - vertices (swapVertices T) 0)
        (vertices (swapVertices T) 2 - vertices (swapVertices T) 0) := by
      change 0 < Triangle.det (vertices T 2 - vertices T 0) (vertices T 1 - vertices T 0)
      unfold Triangle.det at *
      linarith only [hn]
    obtain ⟨hf, he⟩ := defect_of_pos g hg hS (swapVertices T) (fun i => hT (Equiv.swap 1 2 i)) hpos
    have ha : area g hg (swapVertices T) = area g hg T := by
      unfold area
      rw [swap_region]
    rw [ha] at hf he
    rw [Fintype.sum_equiv (Equiv.swap 1 2) _ _ (swap_angle T hT)] at he
    exact ⟨hf, he⟩
  · exact defect_of_pos g hg hS T hT hp

end JointGeometry.FiniteDefect
