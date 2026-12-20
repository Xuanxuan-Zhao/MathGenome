import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.DilationQuotient
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.StandardCoverings
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori

set_option autoImplicit false

namespace Geo0702.Causal.DilationQuotient

open Set Function Filter
open scoped Topology
open Specs.Geo0702.Causal.DilationQuotient (PuncturedPlane Angle Torus radius logRadius direction
  projectionValue angleHomeomorph)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.SphereTorusData
  SmoothManifolds.MapData SmoothManifolds.ProductData SmoothManifolds.CoveringData
  SmoothManifolds.StandardCoveringData

noncomputable def projection : Specs.Geo0702.Causal.DilationQuotient.ProjectionType :=
  projectionValue

private theorem radius_pos (x : PuncturedPlane) : 0 < radius x.val := by
  apply Real.sqrt_pos.2
  rw [squareSum, Fin.sum_univ_two]
  by_contra! h
  have h0 : x.val 0 = 0 := by nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  have h1 : x.val 1 = 0 := by nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  apply x.property
  funext i
  fin_cases i <;> assumption

private theorem radius_smul (c : ℝ) (hc : 0 ≤ c) (x : Euclidean 2) :
    radius (c • x) = c * radius x := by
  have h : squareSum (c • x) = c ^ 2 * squareSum x := by
    simp only [squareSum, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  rw [radius, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rfl

private theorem radius_direction (s : Sphere 1) : radius s.val = 1 := by
  rw [radius, s.property, Real.sqrt_one]

private theorem radius_smul_direction (x : PuncturedPlane) :
    radius x.val • (direction x).val = x.val := by
  funext i
  change radius x.val * (x.val i / radius x.val) = x.val i
  field_simp [(radius_pos x).ne']

private theorem exp_logRadius (x : PuncturedPlane) :
    Real.exp (logRadius x * Real.log 2) = radius x.val := by
  rw [logRadius, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    Real.exp_log (radius_pos x)]

private noncomputable def fromPolar (s : Sphere 1) (t : ℝ) : PuncturedPlane :=
  ⟨Real.exp (t * Real.log 2) • s.val, by
    intro h
    have hr := radius_smul (Real.exp (t * Real.log 2)) (Real.exp_pos _).le s.val
    rw [radius_direction s, mul_one, h] at hr
    have hz : radius 0 = 0 := by simp [radius, squareSum]
    exact (Real.exp_pos _).ne' (hr.symm.trans hz)⟩

private theorem logRadius_fromPolar (s : Sphere 1) (t : ℝ) :
    logRadius (fromPolar s t) = t := by
  change Real.logb 2 (radius (Real.exp (t * Real.log 2) • s.val)) = t
  rw [radius_smul _ (Real.exp_pos _).le, radius_direction s, mul_one, Real.logb,
    Real.log_exp, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private theorem direction_fromPolar (s : Sphere 1) (t : ℝ) :
    direction (fromPolar s t) = s := by
  apply Subtype.ext
  funext i
  change Real.exp (t * Real.log 2) * s.val i /
    radius (Real.exp (t * Real.log 2) • s.val) = s.val i
  rw [radius_smul _ (Real.exp_pos _).le, radius_direction s, mul_one,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

private theorem fromPolar_inverse (x : PuncturedPlane) :
    fromPolar (direction x) (logRadius x) = x := by
  apply Subtype.ext
  change Real.exp (logRadius x * Real.log 2) • (direction x).val = x.val
  rw [exp_logRadius, radius_smul_direction]

private theorem continuous_squareSum : Continuous (squareSum (n := 2)) := by
  unfold squareSum
  simp only [Fin.sum_univ_two]
  exact ((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2)

private theorem continuous_radius : Continuous radius :=
  continuous_squareSum.sqrt

private theorem continuous_logRadius : Continuous logRadius :=
  Real.continuous_logb'.comp
    ((continuous_radius.comp continuous_subtype_val).subtype_mk radius_pos)

private theorem continuous_direction : Continuous direction := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_subtype_val).div
    (continuous_radius.comp continuous_subtype_val) (fun x => (radius_pos x).ne')

private noncomputable def polar : PuncturedPlane ≃ₜ Sphere 1 × ℝ where
  toFun x := (direction x, logRadius x)
  invFun z := fromPolar z.1 z.2
  left_inv := fromPolar_inverse
  right_inv z := Prod.ext (direction_fromPolar z.1 z.2) (logRadius_fromPolar z.1 z.2)
  continuous_toFun := continuous_direction.prodMk continuous_logRadius
  continuous_invFun := ((Real.continuous_exp.comp (continuous_snd.mul continuous_const)).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

private theorem angle_eq_iff (t u : ℝ) :
    (t : Angle) = (u : Angle) ↔ ∃ k : ℤ, u = t + k := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

theorem fibers : Specs.Geo0702.Causal.DilationQuotient.Fibers := by
  intro x y
  constructor
  · intro h
    have hs : direction x = direction y := congrArg Prod.fst h
    obtain ⟨k, hk⟩ := (angle_eq_iff _ _).mp (congrArg Prod.snd h)
    refine ⟨k, ?_⟩
    calc
      y.val = Real.exp (logRadius y * Real.log 2) • (direction y).val := by
        rw [exp_logRadius, radius_smul_direction]
      _ = (2 : ℝ)^k • x.val := by
        rw [hk, ← hs, add_mul, Real.exp_add, exp_logRadius, mul_comm,
          ← smul_smul, radius_smul_direction, mul_comm (↑k : ℝ) (Real.log 2),
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
  · rintro ⟨k, hk⟩
    have hc : 0 < (2 : ℝ)^k := zpow_pos (by norm_num) _
    have hr : radius y.val = (2 : ℝ)^k * radius x.val := by rw [hk, radius_smul _ hc.le]
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change x.val i / radius x.val = y.val i / radius y.val
      rw [hr, hk]
      change x.val i / radius x.val = ((2 : ℝ)^k * x.val i) / ((2 : ℝ)^k * radius x.val)
      rw [mul_div_mul_left _ _ hc.ne']
    · apply (angle_eq_iff _ _).mpr
      refine ⟨k, ?_⟩
      change Real.logb 2 (radius y.val) = Real.logb 2 (radius x.val) + _
      rw [hr, Real.logb_mul hc.ne' (radius_pos x).ne', ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1), add_comm]

private theorem product_covering {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : A → A) f) := by
  intro p
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := ↥(f ⁻¹' {p.2}))
  obtain ⟨hdisc, U, hp, hU, hpre, H, hH⟩ := hf p.2
  have heq : Prod.map (id : A → A) f ⁻¹' (univ ×ˢ U) = univ ×ˢ (f ⁻¹' U) := by
    ext z
    rfl
  refine ⟨hdisc, univ ×ˢ U, ⟨mem_univ _, hp⟩, isOpen_univ.prod hU,
    heq ▸ isOpen_univ.prod hpre, ?_, ?_⟩
  · exact (Homeomorph.setCongr heq).trans
      ((Homeomorph.Set.prod _ _).trans
      (((Homeomorph.Set.univ A).prodCongr H).trans
      ((Homeomorph.prodAssoc _ _ _).symm.trans
        ((((Homeomorph.Set.univ A).symm.prodCongr (Homeomorph.refl U)).trans
          (Homeomorph.Set.prod _ _).symm).prodCongr (Homeomorph.refl _)))))
  · intro z
    apply Prod.ext
    · rfl
    · exact hH ⟨z.val.2, z.property.2⟩

theorem isCoveringMap_projection : IsCoveringMap projection := by
  let : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  exact (product_covering (A := Sphere 1) (AddCircle.isCoveringMap_coe (1 : ℝ))).comp_homeomorph polar

theorem surjective_projection : Surjective projection := by
  intro p
  obtain ⟨t, ht⟩ := Quotient.exists_rep p.2
  exact ⟨polar.symm (p.1, t), by
    change Prod.map id ((↑) : ℝ → Angle) (polar (polar.symm (p.1, t))) = p
    rw [polar.apply_symm_apply]
    exact Prod.ext rfl ht⟩

theorem isOpenQuotientMap_projection : IsOpenQuotientMap projection :=
  ⟨surjective_projection, isCoveringMap_projection.continuous, isCoveringMap_projection.isOpenMap⟩

private theorem torus_compact_connected :
    IsCompact (univ : Set Torus) ∧ IsConnected (univ : Set Torus) := by
  obtain ⟨h, _⟩ := (SmoothManifolds.SphereTorus.angleQuotient 1).2.2
  let e : Angle ≃ₜ Sphere 1 :=
    angleHomeomorph.symm.trans (h.trans (Homeomorph.funUnique (Fin 1) (Sphere 1)))
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let : CompactSpace (Sphere 1) := e.compactSpace
  let : ConnectedSpace (Sphere 1) := e.surjective.connectedSpace e.continuous
  exact ⟨isCompact_univ, isConnected_univ⟩

open SmoothManifolds (ModelKind)
open SmoothManifolds.SphereTorus (contDiff_squareSum contDiffOn_insertRoot)
open scoped ContDiff

private theorem punctured_open : IsOpen ({x : Euclidean 2 | x ≠ 0} : Set (Euclidean 2)) :=
  isOpen_compl_singleton

private noncomputable def planeChart : ModelChart 2 .euclidean PuncturedPlane :=
  ((Homeomorph.Set.univ (Euclidean 2)).symm.toOpenPartialHomeomorph).subtypeRestr
    (s := ⟨_, punctured_open⟩) ⟨fromPolar (anglePoint 0) 0⟩

private theorem planeChart_source : planeChart.source = univ := by
  unfold planeChart
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl

private theorem planeChart_val (x : PuncturedPlane) : (planeChart x).val = x.val := rfl

private theorem planeChart_mem {E : SmoothManifold 2 .euclidean (Euclidean 2)}
    (hE : E.smoothStructure.val = maximalExtension ⊤ (euclideanAtlas 2)) :
    planeChart ∈ openSubsetAtlas E.smoothStructure.val _ punctured_open := by
  refine ⟨⟨fromPolar (anglePoint 0) 0⟩, _, ?_, rfl⟩
  rw [hE]
  exact SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.StandardCoverings.euclideanAtlas_isContDiffAtlas 2) rfl

private abbrev ProductModel := ProductCoordinates 1 .euclidean 1 .euclidean .euclidean

private def torusAtlas (C : ProductModel) : Set (ModelChart 2 .euclidean Torus) :=
  productAtlas C (hemisphereAtlas 1) (transportAtlas angleHomeomorph (angleAtlas 1))

private theorem torusAtlas_smooth (C : ProductModel) : IsContDiffAtlas ⊤ (torusAtlas C) :=
  SmoothManifolds.productAtlas_isContDiffAtlas C ⊤ _ _
    (SmoothManifolds.SphereTorus.hemisphereAtlas_isContDiffAtlas 1)
    (SmoothManifolds.transportAtlas_isContDiffAtlas ⊤ _ angleHomeomorph
      (SmoothManifolds.SphereTorus.angleManifold 1).2.1)

private def constantTuple (t : ℝ) : Euclidean 1 := fun _ => t

private theorem angleHomeomorph_projection (t : ℝ) :
    angleHomeomorph (quotientProjection 1 (constantTuple t)) = (t : Angle) := rfl

private def angleChartTransport (d : ModelChart 1 .euclidean (FlatTorus 1)) :
    ModelChart 1 .euclidean Angle :=
  angleHomeomorph.symm.toOpenPartialHomeomorph.trans d

private theorem angleChart_lift {a : ℝ} {d : ModelChart 1 .euclidean (FlatTorus 1)}
    (hd : IsAngleChart (constantTuple a) (1 / 8) d) {t : ℝ}
    (ht : |t - a| < 1 / 8) :
    (t : Angle) ∈ (angleChartTransport d).source ∧
      (angleChartTransport d (t : Angle)).val = constantTuple t := by
  have hb : constantTuple t ∈ angleBox (constantTuple a) (1 / 8) := fun _ => ht
  have hf : quotientProjection 1 (constantTuple t) ∈ d.source := by
    rw [hd.1]
    exact mem_image_of_mem _ hb
  rw [← angleHomeomorph_projection t]
  constructor
  · simp [angleChartTransport, hf]
  · change (d (angleHomeomorph.symm (angleHomeomorph
      (quotientProjection 1 (constantTuple t))))).val = constantTuple t
    rw [angleHomeomorph.symm_apply_apply]
    exact hd.2.2.1 _ hb

private theorem centered_charts (p : Sphere 1) (a : ℝ) :
    ∃ (i : Fin 2) (s : Bool) (c : ModelChart 1 .euclidean (Sphere 1))
      (d : ModelChart 1 .euclidean (FlatTorus 1)),
      IsHemisphereChart i s c ∧ p ∈ c.source ∧ IsAngleChart (constantTuple a) (1 / 8) d := by
  obtain ⟨c, ⟨i, s, hc⟩, hp⟩ :=
    (SmoothManifolds.SphereTorus.hemisphereAtlas_isContDiffAtlas 1).1 p
  obtain ⟨d, hd⟩ := (SmoothManifolds.SphereTorus.angleManifold 1).1
    (constantTuple a) (1 / 8) (by norm_num) (by norm_num)
  exact ⟨i, s, c, d, hc, hp, hd⟩

private theorem chart_in_torus_atlas (C : ProductModel)
    {i : Fin 2} {s : Bool} {c : ModelChart 1 .euclidean (Sphere 1)}
    {a : ℝ} {d : ModelChart 1 .euclidean (FlatTorus 1)}
    (hc : IsHemisphereChart i s c) (hd : IsAngleChart (constantTuple a) (1 / 8) d) :
    productChart C c (angleChartTransport d) ∈ torusAtlas C :=
  ⟨c, ⟨i, s, hc⟩, angleChartTransport d,
    ⟨d, ⟨constantTuple a, 1 / 8, by norm_num, by norm_num, hd⟩, rfl⟩, rfl⟩

private theorem contDiffOn_radius :
    ContDiffOn ℝ (⊤ : ℕ∞) radius {x | x ≠ 0} :=
  (contDiff_squareSum 2).contDiffOn.sqrt fun x hx =>
    fun h => (radius_pos ⟨x, hx⟩).ne' (by simp [radius, h])

private theorem contDiffOn_ambientLogRadius :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Real.logb 2 (radius x)) {x | x ≠ 0} :=
  (contDiffOn_radius.log fun x hx => (radius_pos ⟨x, hx⟩).ne').div_const _

private theorem eventually_angleBox {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, |f y - f x| < 1 / 8 := by
  have hg := (hf.sub (continuousAt_const (y := f x))).abs
  exact hg.eventually_lt continuousAt_const (by norm_num)

private theorem smooth_projection
    (S : SmoothManifold 2 .euclidean PuncturedPlane) (T : SmoothManifold 2 .euclidean Torus)
    (C : ProductModel) (hS : planeChart ∈ S.smoothStructure.val)
    (hT : torusAtlas C ⊆ T.smoothStructure.val) :
    IsSmoothMap S T projection := by
  intro x
  obtain ⟨i, s, c, d, hc, hx, hd⟩ := centered_charts (direction x) (logRadius x)
  let D := productChart C c (angleChartTransport d)
  have ht := angleChart_lift hd (t := logRadius x) (by norm_num)
  have hxD : projection x ∈ D.source := by
    rw [SmoothManifolds.productChart_source]
    exact ⟨hx, ht.1⟩
  have hxp : x ∈ planeChart.source := by rw [planeChart_source]; trivial
  refine (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 _ _).mpr
      ⟨isCoveringMap_projection.continuous.continuousAt, planeChart, hS,
        D, hT (chart_in_torus_atlas C hc hd), hxp, hxD, ?_⟩
  let F : Euclidean 2 → Euclidean 2 := fun v => C.linearEquiv
    (fun j => v (i.succAbove j) / radius v, constantTuple (Real.logb 2 (radius v)))
  refine ⟨{v | v ≠ 0}, punctured_open, x.property, F, ?_, ?_⟩
  · apply C.linearEquiv.contDiff.comp_contDiffOn
    apply ContDiffOn.prodMk
    · exact contDiffOn_pi.mpr fun j =>
        (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (i.succAbove j)).contDiffOn.div
          contDiffOn_radius fun z hz => (radius_pos ⟨z, hz⟩).ne'
    · exact contDiffOn_pi.mpr fun _ => contDiffOn_ambientLogRadius
  · filter_upwards [eventually_angleBox (continuous_logRadius.continuousAt (x := x)),
      (continuous_direction.continuousAt (x := x)).preimage_mem_nhds
        (c.open_source.mem_nhds hx)] with y hy hyc
    rw [planeChart_val, SmoothManifolds.productChart_val]
    change F y.val = C.linearEquiv ((c (direction y)).val, (angleChartTransport d
      (logRadius y : Angle)).val)
    rw [hc.2.2.1 _ hyc, (angleChart_lift hd hy).2]
    rfl

private theorem branch_projection (q : OpenPartialHomeomorph PuncturedPlane Torus)
    (hq : EqOn q projection q.source) {y : Torus} (hy : y ∈ q.target) :
    projection (q.symm y) = y := by
  rw [← hq (q.map_target hy), q.right_inv hy]

private theorem smooth_branch
    (S : SmoothManifold 2 .euclidean PuncturedPlane) (T : SmoothManifold 2 .euclidean Torus)
    (C : ProductModel) (hS : planeChart ∈ S.smoothStructure.val)
    (hT : torusAtlas C ⊆ T.smoothStructure.val)
    (q : OpenPartialHomeomorph PuncturedPlane Torus) (hq : EqOn q projection q.source) :
    ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val q.symm q.target := by
  intro y hy
  let a := logRadius (q.symm y)
  obtain ⟨i, s, c, d, hc, hyc, hd⟩ := centered_charts y.1 a
  let D := productChart C c (angleChartTransport d)
  have hangle : (a : Angle) = y.2 := congrArg Prod.snd (branch_projection q hq hy)
  have ht := angleChart_lift hd (t := a) (by norm_num)
  have hyD : y ∈ D.source := by
    rw [SmoothManifolds.productChart_source]
    exact ⟨hyc, hangle ▸ ht.1⟩
  have hqp : q.symm y ∈ planeChart.source := by rw [planeChart_source]; trivial
  refine (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    T.smoothStructure.property.1 S.smoothStructure.property.1 _ _).mpr
      ⟨q.symm.continuousAt hy, D, hT (chart_in_torus_atlas C hc hd),
        planeChart, hS, hyD, hqp, ?_⟩
  let L := C.linearEquiv.symm
  let U : Set (Euclidean 2) := {z | squareSum (L z).1 < 1}
  let F : Euclidean 2 → Euclidean 2 := fun z =>
    Real.exp ((L z).2 0 * Real.log 2) • insertRoot i s (L z).1
  have hcoords (p : Torus) :
      L (D p).val = ((c p.1).val, (angleChartTransport d p.2).val) :=
    C.linearEquiv.symm_apply_apply _
  refine ⟨U, isOpen_lt ((contDiff_squareSum 1).continuous.comp L.continuous.fst) continuous_const,
    ?_, F, ?_, ?_⟩
  · change squareSum (L (D y).val).1 < 1
    rw [hcoords]
    have hmem := c.map_source hyc
    rwa [hc.2.1] at hmem
  · have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun z => Real.exp ((L z).2 0 * Real.log 2)) :=
      (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp
        L.contDiff.snd).mul contDiff_const).exp
    have hroot : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => insertRoot i s (L z).1) U :=
      (contDiffOn_insertRoot i s).comp L.contDiff.fst.contDiffOn fun z hz => hz
    exact hexp.contDiffOn.smul hroot
  · -- Continuity keeps this inverse branch within the angle chart's chosen real interval.
    have hcont : ContinuousAt (logRadius ∘ q.symm) y :=
      continuous_logRadius.continuousAt.comp (q.symm.continuousAt hy)
    filter_upwards [eventually_angleBox hcont, q.open_target.mem_nhds hy,
      continuous_fst.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hyc)] with p hp hpt hpc
    have hproj := branch_projection q hq hpt
    have hsphere : direction (q.symm p) = p.1 := congrArg Prod.fst hproj
    have hlift : (logRadius (q.symm p) : Angle) = p.2 := congrArg Prod.snd hproj
    have hroot : insertRoot i s (c p.1).val = p.1.val := by
      rw [← hc.2.2.2 _ (c.map_source hpc), c.left_inv hpc]
    change Real.exp ((L (D p).val).2 0 * Real.log 2) • insertRoot i s (L (D p).val).1 =
      (planeChart (q.symm p)).val
    change |logRadius (q.symm p) - a| < 1 / 8 at hp
    rw [hcoords, ← hlift, (angleChart_lift hd hp).2, hroot, planeChart_val]
    change Real.exp (logRadius (q.symm p) * Real.log 2) • p.1.val = (q.symm p).val
    rw [← hsphere, exp_logRadius, radius_smul_direction]

theorem quotientGeometry : Specs.Geo0702.Causal.DilationQuotient.QuotientGeometry := by
  obtain ⟨hcompact, hconnected⟩ := torus_compact_connected
  refine ⟨hcompact, hconnected, isOpenQuotientMap_projection, ?_⟩
  obtain ⟨E, hE⟩ := SmoothManifolds.StandardCoverings.euclideanManifold 2
  obtain ⟨S, _, hS, _⟩ := SmoothManifolds.exists_openSubset_smoothManifold E _ punctured_open
  obtain ⟨C⟩ := SmoothManifolds.exists_euclidean_productCoordinates 1 1
  have hA := torusAtlas_smooth C
  let T : SmoothManifold 2 .euclidean Torus :=
    ⟨⟨inferInstance, inferInstance, _, hA.1⟩, ⟨_, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  have hP : planeChart ∈ S.smoothStructure.val := by
    rw [hS]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ E.smoothStructure.property.1
        _ punctured_open) (planeChart_mem hE)
  have hPT : torusAtlas C ⊆ T.smoothStructure.val := SmoothManifolds.subset_maximalExtension hA
  have hf := smooth_projection S T C hP hPT
  have hg := smooth_branch S T C hP hPT
  refine ⟨E, punctured_open, S, C, T, hE, hS, rfl,
    ⟨isCoveringMap_projection, hf, hg⟩, ?_⟩
  intro x
  obtain ⟨q, hx, hq⟩ := isCoveringMap_projection.isLocalHomeomorph x
  have heq : EqOn q projection q.source := fun p _ => (congrFun hq p).symm
  refine ⟨q, hx, heq, ?_, ?_⟩
  · intro p hp
    rw [← hq]
    exact hf p
  · intro p hp
    have hproj := branch_projection q heq hp
    refine ⟨congrArg Prod.snd hproj, ?_⟩
    rw [← congrArg Prod.fst hproj]
    exact (congrArg Subtype.val (fromPolar_inverse (q.symm p))).symm

end Geo0702.Causal.DilationQuotient
