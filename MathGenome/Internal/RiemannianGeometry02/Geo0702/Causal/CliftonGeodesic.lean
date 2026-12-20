import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CliftonGeodesic
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CliftonMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PseudoConnection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.FlatLocalEuclidean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0702.Causal.CliftonGeodesic

open SmoothManifolds (differential differential_spec)
open SmoothManifolds.FiniteRegularityData SmoothManifolds.Tensors
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TensorData SmoothManifolds.BundleOperationsData
  SmoothManifolds.SphereTorusData
open P202.MetricData (tangentStructure tangentRealization)
open P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
open P202.Geometry.GeodesicIVP
open Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.DilationQuotient
  Specs.Geo0702.Causal.CliftonMetric Specs.Geo0702.Causal.CliftonGeodesic
open Set Filter
open scoped Topology

noncomputable section

private abbrev Plane := Euclidean 2

private def axis (x : ℝ) : Plane := Pi.single 0 x

private def abscissa (t : ℝ) : ℝ := (1 - t)⁻¹

private theorem abscissa_pos {t : ℝ} (ht : t < 1) : 0 < abscissa t :=
  inv_pos.mpr (sub_pos.mpr ht)

private theorem abscissa_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt abscissa (abscissa t ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  change HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t
  simpa [abscissa, inv_pow, one_div] using hd.fun_inv (sub_ne_zero.mpr ht.ne')

private theorem axis_deriv {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => axis (f t)) (axis d) x := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [axis] using h
  · simpa [axis] using hasDerivAt_const x (0 : ℝ)

private theorem speed_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => axis (abscissa s ^ 2)) (axis (2 * abscissa t ^ 3)) t := by
  apply axis_deriv
  convert (abscissa_deriv ht).pow 2 using 1
  ring

private def planeCurve (t : ℝ) : PuncturedPlane :=
  if ht : t < 1 then
    ⟨axis (abscissa t), fun h => (abscissa_pos ht).ne' (by
      simpa [axis] using congrFun h (0 : Fin 2))⟩
  else ⟨axis 1, by
    intro h
    have := congrFun h (0 : Fin 2)
    simp [axis] at this⟩

private theorem planeCurve_val {t : ℝ} (ht : t < 1) :
    (planeCurve t).val = axis (abscissa t) := by simp [planeCurve, ht]

private theorem planeCurve_continuousAt {t : ℝ} (ht : t < 1) :
    ContinuousAt planeCurve t := by
  apply tendsto_subtype_rng.mpr
  apply (axis_deriv (abscissa_deriv ht)).continuousAt.congr
  filter_upwards [Iio_mem_nhds ht] with s hs using (planeCurve_val hs).symm

private abbrev coord {M : Type} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (c : TangentIndex S) (p : M) (hp : p ∈ c.val.source) : TangentSpace S p ≃ₗ[ℝ] Plane :=
  (tangentStructure S).fiberCoordinates.equiv c.val c.property p hp

private theorem bundle_coord_vector {M : Type} [TopologicalSpace M]
    {S : SmoothManifold 2 .euclidean M} (c : TangentIndex S)
    (p : (tangentBundle S).baseSet c) (i : Fin 2) :
    (tangentBundle S).fiberCoordinates c p.val p.property (coordinateVector c i p.val) =
      Pi.single i 1 := by
  change (((tangentBundle S).trivialization c) ⟨p.val,
    ((tangentBundle S).trivialization c).symm p.val (Pi.single i 1)⟩).2 = _
  exact congrArg Prod.snd (((tangentBundle S).trivialization c).apply_mk_symm
    (b := p.val) (by rw [(tangentBundle S).trivialization_baseSet c]; exact p.property) _)

private theorem coord_vector {M : Type} [TopologicalSpace M]
    {S : SmoothManifold 2 .euclidean M} (c : TangentIndex S)
    (p : M) (hp : p ∈ c.val.source) (i : Fin 2) :
    coord c p hp (coordinateVector c i p) = Pi.single i 1 := by
  rw [← (tangentRealization S).coordinates c p hp]
  exact bundle_coord_vector c ⟨p, (tangentRealization S).baseSet c ▸ hp⟩ i

private def H (x : Plane) : ℝ := (squareSum x)⁻¹

private theorem squareSum_formula (x : Plane) : squareSum x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [squareSum, Fin.sum_univ_two, pow_two]

private theorem H_smooth : ContDiffOn ℝ (⊤ : ℕ∞) H {x | squareSum x ≠ 0} :=
  (SmoothManifolds.SphereTorus.contDiff_squareSum 2).contDiffOn.inv (fun _ hx => hx)

private theorem H_partial {a : ℝ} (ha : a ≠ 0) :
    fderiv ℝ H (axis a) (axis 1) = -2 / a^3 := by
  have hs : squareSum (axis a) ≠ 0 := by
    simpa [squareSum_formula, axis] using pow_ne_zero 2 ha
  have hopen : IsOpen {x : Plane | squareSum x ≠ 0} :=
    isOpen_ne_fun (SmoothManifolds.SphereTorus.contDiff_squareSum 2).continuous continuous_const
  have hdiff := H_smooth.contDiffAt (hopen.mem_nhds hs)
  have hd := (hdiff.differentiableAt (by simp)).hasFDerivAt
  have h₁ := hd.comp_hasDerivAt a (axis_deriv (hasDerivAt_id a))
  have h₂ : HasDerivAt (fun x : ℝ => H (axis x)) (-2 / a^3) a := by
    have hinv := ((hasDerivAt_id a).pow 2).inv (pow_ne_zero 2 ha)
    convert hinv using 1
    · funext x
      simp [H, squareSum_formula, axis, id]
    · simp [id]
      field_simp
  exact h₁.unique h₂

section Chart

variable {M : Type} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

private def crossMatrix (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then 0 else h

private theorem crossMatrix_inv {h : ℝ} (hh : h ≠ 0) :
    (crossMatrix h)⁻¹ = crossMatrix h⁻¹ := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_two, hh]

private theorem christoffel_axis (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (c : TangentIndex S) (p : (tangentBundle S).baseSet c)
    (a : ℝ) (ha : a ≠ 0) (hpos : (c.val p.val).val = axis a)
    (hmetric : ∀ x ∈ c.val.source, ∀ v w : TangentSpace S x,
      ∀ hx : x ∈ c.val.source,
        g.form x v w = (coord c x hx v 0 * coord c x hx w 1 +
          coord c x hx v 1 * coord c x hx w 0) / squareSum (c.val x).val) :
    ∀ k, christoffel C c p k 0 0 = axis (-2 / a) k := by
  let A := Specs.Geo0702.Causal.PseudoConnection.metricMatrix g c
  have hp : p.val ∈ c.val.source := (tangentRealization S).baseSet c ▸ p.property
  have hA (x : M) (hx : x ∈ c.val.source) : A x = crossMatrix (H (c.val x).val) := by
    ext i j
    change g.form x (coordinateVector c i x) (coordinateVector c j x) = _
    rw [hmetric x hx _ _ hx, coord_vector, coord_vector]
    fin_cases i <;> fin_cases j <;> simp [crossMatrix, H, one_div]
  have hsq : squareSum (c.val p.val).val = a^2 := by
    rw [hpos, squareSum_formula]
    simp [axis]
  have hH : H (c.val p.val).val ≠ 0 := by
    rw [H, hsq]
    exact inv_ne_zero (pow_ne_zero _ ha)
  have hd00 (i : Fin 2) :
      scalarDerivative S (fun x => A x 0 0) p.val (coordinateVector c i p.val) = 0 := by
    rw [P202.Geometry.FlatLocalEuclidean.scalarDerivative_eq_fderiv c p.val p.property _
      (fun _ => 0) univ isOpen_univ (mem_univ _) contDiffOn_const]
    · simp
    · filter_upwards [c.val.open_source.mem_nhds hp] with x hx
      simp [hA x hx, crossMatrix]
  have hd01 : scalarDerivative S (fun x => A x 0 1) p.val (coordinateVector c 0 p.val) =
      -2 / a^3 := by
    rw [P202.Geometry.FlatLocalEuclidean.scalarDerivative_eq_fderiv c p.val p.property _
      H {x | squareSum x ≠ 0} (isOpen_ne_fun
        (SmoothManifolds.SphereTorus.contDiff_squareSum 2).continuous continuous_const)
      (by change squareSum (c.val p.val).val ≠ 0; rw [hsq]; exact pow_ne_zero _ ha) H_smooth]
    · rw [bundle_coord_vector c p, hpos]
      exact H_partial ha
    · filter_upwards [c.val.open_source.mem_nhds hp] with x hx
      simp [hA x hx, crossMatrix]
  intro k
  rw [PseudoConnection.christoffel_formula g C hC c p]
  change (1 / 2 : ℝ) * ∑ l : Fin 2, (A p.val)⁻¹ k l *
    (scalarDerivative S (fun x => A x 0 l) p.val (coordinateVector c 0 p.val) +
      scalarDerivative S (fun x => A x 0 l) p.val (coordinateVector c 0 p.val) -
      scalarDerivative S (fun x => A x 0 0) p.val (coordinateVector c l p.val)) = _
  rw [hA _ hp, crossMatrix_inv hH, Fin.sum_univ_two, hd00, hd00, hd01]
  fin_cases k
  · simp [crossMatrix, H, hsq, axis]
    field_simp
    ring
  · simp [crossMatrix, H, hsq, axis]

private theorem axis_geodesic_at
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (q : ℝ → Phase S) (t : ℝ) (ht : t < 1)
    (c : TangentIndex S) (hp : (q t).1 ∈ c.val.source)
    (hc : ContinuousAt (fun s => (q s).1) t)
    (hx : (fun s => (c.val (q s).1).val) =ᶠ[𝓝 t] fun s => axis (abscissa s))
    (hv : chartVelocity S c q =ᶠ[𝓝 t] fun s => axis (abscissa s ^ 2))
    (hmetric : ∀ x ∈ c.val.source, ∀ v w : TangentSpace S x,
      ∀ hx : x ∈ c.val.source,
        g.form x v w = (coord c x hx v 0 * coord c x hx w 1 +
          coord c x hx v 1 * coord c x hx w 0) / squareSum (c.val x).val) :
    IsGeodesicOn S C {t} q := by
  intro s hs
  have hst : s = t := hs
  subst s
  have hpB : (q t).1 ∈ (tangentBundle S).baseSet c :=
    (tangentRealization S).baseSet c ▸ hp
  apply coordinate_equation_implies_geodesic_at C q t c hpB hc
  · rw [hv.eq_of_nhds]
    exact (axis_deriv (abscissa_deriv ht)).congr_of_eventuallyEq hx
  · have ha := (abscissa_pos ht).ne'
    rw [hv.eq_of_nhds]
    convert (speed_deriv ht).congr_of_eventuallyEq hv using 1
    funext k
    unfold coordinateAcceleration
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      christoffel_axis g C hC c ⟨_, hpB⟩ _ ha hx.eq_of_nhds hmetric k]
    fin_cases k
    · simp [axis]
      field_simp
    · simp [axis]

end Chart


section Cover

variable {S : SmoothManifold 2 .euclidean PuncturedPlane}
  {T : SmoothManifold 2 .euclidean Torus}
  (e : TangentIndex S) (he : ∀ p, p ∈ e.val.source)
  (hf : IsLocalDiffeomorphism S T projectionValue)
  (b : OpenPartialHomeomorph PuncturedPlane Torus)
  (hb : EqOn b projectionValue b.source)

include hb in
private theorem branch_right {y : Torus} (hy : y ∈ b.target) :
    projectionValue (b.symm y) = y :=
  (hb (b.map_target hy)).symm.trans (b.right_inv hy)

include hf hb in
private theorem branch_smooth (y : Torus) (hy : y ∈ b.target) :
    ManifoldSmoothAt T.smoothStructure.val S.smoothStructure.val b.symm y := by
  let x := b.symm y
  have hxy : projectionValue x = y := branch_right b hb hy
  obtain ⟨inv, hi, _, hleft, _⟩ := hf.2 x
  rw [hxy] at hi
  apply SmoothManifolds.manifoldContDiffAt_congr hi
  filter_upwards [b.open_target.mem_nhds hy, hleft.comp_tendsto (b.symm.continuousAt hy)]
    with z hz h
  change inv (projectionValue (b.symm z)) = b.symm z at h
  rwa [branch_right b hb hz] at h

include he hf hb in
private theorem branch_chart_mem : b.symm.trans e.val ∈ T.smoothStructure.val := by
  have hA := T.smoothStructure.property
  have hmax := hA.2 (maximalExtension ⊤ T.smoothStructure.val)
    (SmoothManifolds.maximalExtension_isContDiffAtlas hA.1)
    (SmoothManifolds.subset_maximalExtension hA.1)
  rw [← hmax]
  intro d hd
  apply SmoothManifolds.contDiffCompatible_of_germs
  · intro y hy hyd
    have hy' : y ∈ b.target := hy.1
    have hy_eq := branch_right b hb hy'
    have hd' : projectionValue (b.symm y) ∈ d.source := by rwa [hy_eq]
    have hh := (hf.1 (b.symm y)).2 e.val e.property d hd (he _) hd'
    have hpre := SmoothManifolds.LocalCoordinateExtension.precomp hh
      (b.symm.continuousAt hy') rfl
    apply SmoothManifolds.LocalCoordinateExtension.congr hpre
    filter_upwards [b.open_target.mem_nhds hy'] with z hz
    change (d (projectionValue (b.symm z))).val = (d z).val
    rw [branch_right b hb hz]
  · intro y hyd hy
    exact (branch_smooth hf b hb y hy.1).2 d hd e.val e.property hyd (he _)

include hb in
private theorem branch_chart_val {x : PuncturedPlane} (hx : x ∈ b.source) :
    (b.symm.trans e.val) (projectionValue x) = e.val x := by
  rw [← hb hx]
  change e.val (b.symm (b x)) = _
  rw [b.left_inv hx]

private theorem branch_differential (x : PuncturedPlane) (hx : x ∈ b.source)
    (v : TangentSpace S x) :
    let d : TangentIndex T := ⟨b.symm.trans e.val, branch_chart_mem e he hf b hb⟩
    let hxd : projectionValue x ∈ d.val.source :=
      ⟨hb hx ▸ b.map_source hx, he _⟩
    coord d _ hxd (differential S T projectionValue hf.1 x v) = coord e x (he x) v := by
  dsimp only
  let d : TangentIndex T := ⟨b.symm.trans e.val, branch_chart_mem e he hf b hb⟩
  have hxd : projectionValue x ∈ d.val.source := ⟨hb hx ▸ b.map_source hx, he _⟩
  change coord d _ hxd (differential S T projectionValue hf.1 x v) = _
  have hJ : chartDerivative e.val d.val projectionValue x = ContinuousLinearMap.id ℝ Plane := by
    apply SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e.val _ x (he x)
    refine ⟨id, hasFDerivAt_id _, ?_⟩
    filter_upwards [b.open_source.mem_nhds hx] with z hz
    exact congrArg Subtype.val (branch_chart_val e b hb hz).symm
  have h := SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative S T _
    hf.1 x _ (differential_spec S T _ hf.1 x) e.val d.val e.property d.property
    (he x) hxd (coord e x (he x)) (coord d _ hxd)
    ((tangentStructure S).fiberCoordinates.isCoordinates e.val e.property x (he x))
    ((tangentStructure T).fiberCoordinates.isCoordinates d.val d.property _ hxd) v
  rw [hJ] at h
  simpa only [ContinuousLinearMap.id_apply] using h

end Cover

theorem geodesics : GeodesicsType := by
  intro S T e he hs heval g g' o o' X hp coordPlane hmetric hX hisom hfuture C C' hC hC'
  let c : TangentIndex S := ⟨e, he⟩
  let q : ℝ → Phase S := fun t =>
    ⟨planeCurve t, (coord c (planeCurve t) (hs _)).symm (axis (abscissa t ^ 2))⟩
  let r : ℝ → Phase T := fun t =>
    ⟨projectionValue (q t).1, differential S T projectionValue hp.1 (q t).1 (q t).2⟩
  have hqv (t : ℝ) : coord c (q t).1 (hs _) (q t).2 = axis (abscissa t ^ 2) :=
    (coord c (planeCurve t) (hs _)).apply_symm_apply _
  have hqx {t : ℝ} (ht : t < 1) : (c.val (q t).1).val = axis (abscissa t) :=
    (heval _).trans (planeCurve_val ht)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change (planeCurve t).val 0 = _ ∧ (planeCurve t).val 1 = _
    rw [planeCurve_val ht]
    simp [axis, abscissa, one_div]
  · intro t ht
    refine axis_geodesic_at g.toPseudoMetric C hC q t ht c (hs _)
      (planeCurve_continuousAt ht) ?_ ?_ ?_ t (mem_singleton t)
    · filter_upwards [Iio_mem_nhds ht] with s hs' using hqx hs'
    · exact Eventually.of_forall fun s => (chartVelocity_eq c q s (hs _)).trans (hqv s)
    · intro x _ v w _
      rw [heval]
      exact hmetric x v w
  · intro t ht
    obtain ⟨b, hbt, hb⟩ := Geo0702.Causal.DilationQuotient.isCoveringMap_projection.isLocalHomeomorph
      (q t).1
    have hbe : EqOn b projectionValue b.source := fun x _ => (congrFun hb x).symm
    let d : TangentIndex T := ⟨b.symm.trans e, branch_chart_mem c hs hp b hbe⟩
    have hr_source {x : PuncturedPlane} (hx : x ∈ b.source) :
        projectionValue x ∈ d.val.source := ⟨hbe hx ▸ b.map_source hx, hs _⟩
    have hcont : ContinuousAt (fun s => (r s).1) t :=
      ContinuousAt.comp (f := planeCurve) (g := projectionValue)
        (hp.1 (q t).1).1 (planeCurve_continuousAt ht)
    have hbt' : ∀ᶠ s in 𝓝 t, (q s).1 ∈ b.source :=
      (planeCurve_continuousAt ht).preimage_mem_nhds (b.open_source.mem_nhds hbt)
    refine axis_geodesic_at g'.toPseudoMetric C' hC' r t ht d (hr_source hbt) hcont
      ?_ ?_ ?_ t (mem_singleton t)
    · filter_upwards [hbt', Iio_mem_nhds ht] with s hbs hs'
      change (d.val (projectionValue (q s).1)).val = axis (abscissa s)
      exact (congrArg Subtype.val (branch_chart_val c b hbe hbs)).trans (hqx hs')
    · filter_upwards [hbt'] with s hbs
      rw [chartVelocity_eq d r s (hr_source hbs)]
      exact (branch_differential c hs hp b hbe _ hbs _).trans (hqv s)
    · intro y hy v w hy'
      have hyb : y ∈ b.target := hy.1
      have hxy := branch_right b hbe hyb
      have hx := b.map_target hyb
      generalize hxe : b.symm y = x at hxy hx
      subst y
      let D := differential S T projectionValue hp.1 x
      have hD := differential_bijective_of_localDiffeomorphism S T projectionValue hp x
      obtain ⟨v₀, rfl⟩ := hD.2 v
      obtain ⟨w₀, rfl⟩ := hD.2 w
      rw [hisom, hmetric, branch_differential c hs hp b hbe x hx v₀,
        branch_differential c hs hp b hbe x hx w₀]
      rw [branch_chart_val c b hbe hx, heval]
      rfl
  · intro t ht
    let p := (q t).1
    let v := (q t).2
    let D := differential S T projectionValue hp.1 p
    have hva : coord c p (hs _) v = axis (abscissa t ^ 2) := hqv t
    have hvne : v ≠ 0 := by
      intro h
      rw [h, map_zero] at hva
      have hzero := congrFun hva (0 : Fin 2)
      simp [axis] at hzero
      exact (pow_ne_zero 2 (abscissa_pos ht).ne') hzero.symm
    have hvzero : g.toPseudoMetric.form p v v = 0 := by
      rw [hmetric, hva]
      simp [planePairing, axis]
    have hsq : 0 < squareSum p.val := by
      change 0 < squareSum (planeCurve t).val
      rw [planeCurve_val ht, squareSum_formula]
      simpa [axis] using pow_pos (abscissa_pos ht) 2
    have hrad : 0 < radius p.val := Real.sqrt_pos.2 hsq
    have hneg : g.toPseudoMetric.form p (X p) v < 0 := by
      rw [hmetric, (hX p).1, hva]
      simpa [planePairing, planeField, axis] using
        (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hrad (pow_pos (abscissa_pos ht) 2))) hsq)
    have hvfuture := ((Geo0702.Causal.ConeAlgebra.timeDirectionSign o p (X p) v
      (hX p).2 hvzero.le).2.2.1).mpr hneg
    refine ⟨⟨hvne, hvzero⟩, hvfuture, ⟨?_, (hisom p v v).trans hvzero⟩,
      (hfuture p v).mpr hvfuture⟩
    intro h
    apply hvne
    have hD := differential_bijective_of_localDiffeomorphism S T projectionValue hp p
    apply hD.1
    exact h.trans (map_zero D).symm

end

end Geo0702.Causal.CliftonGeodesic
