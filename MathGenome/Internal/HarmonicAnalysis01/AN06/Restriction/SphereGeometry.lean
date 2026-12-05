import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.SphereGeometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set Module
open scoped ENNReal InnerProductSpace ContDiff Pointwise Topology

namespace AN06.Restriction

noncomputable section

open AN06.Fourier (Euclidean coordinateBasis)

abbrev UnitSphere (n : ℕ) := Specs.AN06.Restriction.UnitSphere n
abbrev surfaceMeasure (n : ℕ) : Measure (UnitSphere n) := Specs.AN06.Restriction.surfaceMeasure n
abbrev splitCoordinates (d : ℕ) :
    Euclidean (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Euclidean d × ℝ) :=
  Specs.AN06.Restriction.splitCoordinates d
abbrev sphereHeight {d : ℕ} (x : Euclidean d) : ℝ := Specs.AN06.Restriction.sphereHeight x
abbrev sphereDensity {d : ℕ} (x : Euclidean d) : ℝ := Specs.AN06.Restriction.sphereDensity x
abbrev northCap {d : ℕ} (r : ℝ) : Set (UnitSphere (d + 1)) := Specs.AN06.Restriction.northCap r
abbrev closedNorthCap {d : ℕ} (r : ℝ) : Set (UnitSphere (d + 1)) :=
  Specs.AN06.Restriction.closedNorthCap r
abbrev sphereGraph {d : ℕ} (x : Euclidean d) : UnitSphere (d + 1) :=
  Specs.AN06.Restriction.sphereGraph x
abbrev radialGraph {d : ℕ} (p : Euclidean d × ℝ) : Euclidean d × ℝ :=
  Specs.AN06.Restriction.radialGraph p
abbrev sphereIsometry {n : ℕ} (e : Euclidean n ≃ₗᵢ[ℝ] Euclidean n) (p : UnitSphere n) :
    UnitSphere n := Specs.AN06.Restriction.sphereIsometry e p

variable {d n : ℕ}

theorem split_coordinates_apply : Specs.AN06.Restriction.splitCoordinatesApplyType := by
  intro d x
  let e := splitCoordinates d
  change (∀ j : Fin d, (e x).fst j = x j.castSucc) ∧ (e x).snd = x (Fin.last d)
  have h₁ (j : Fin d) :
      e (coordinateBasis (d + 1) j.castSucc) =
        WithLp.toLp 2 (coordinateBasis d j, (0 : ℝ)) := by
    change (coordinateBasis (d + 1)).equiv
      ((coordinateBasis d).prod (OrthonormalBasis.singleton (Fin 1) ℝ))
        finSumFinEquiv.symm (coordinateBasis (d + 1) j.castSucc) = _
    rw [OrthonormalBasis.equiv_apply_basis]
    have hj : finSumFinEquiv.symm j.castSucc = Sum.inl (α := Fin d) (β := Fin 1) j := by
      apply finSumFinEquiv.injective
      simp
    simp [hj]
  have h₂ : e (coordinateBasis (d + 1) (Fin.last d)) =
      WithLp.toLp 2 ((0 : Euclidean d), (1 : ℝ)) := by
    change (coordinateBasis (d + 1)).equiv
      ((coordinateBasis d).prod (OrthonormalBasis.singleton (Fin 1) ℝ))
        finSumFinEquiv.symm (coordinateBasis (d + 1) (Fin.last d)) = _
    rw [OrthonormalBasis.equiv_apply_basis]
    have hj : finSumFinEquiv.symm (Fin.last d) = Sum.inr (α := Fin d) (0 : Fin 1) := by
      apply finSumFinEquiv.injective
      simp
    simp [hj]
  constructor
  · intro j
    have h := e.inner_map_map x (coordinateBasis (d + 1) j.castSucc)
    rw [h₁, WithLp.prod_inner_apply] at h
    change AN06.Fourier.dot (e x).fst (coordinateBasis d j) + ⟪(e x).snd, (0 : ℝ)⟫_ℝ =
      AN06.Fourier.dot x (coordinateBasis (d + 1) j.castSucc) at h
    simpa only [inner_zero_right, add_zero, AN06.Fourier.dot_coordinateBasis] using h
  · have h := e.inner_map_map x (coordinateBasis (d + 1) (Fin.last d))
    rw [h₂, WithLp.prod_inner_apply] at h
    change ⟪(e x).fst, (0 : Euclidean d)⟫_ℝ + ⟪(e x).snd, (1 : ℝ)⟫_ℝ =
      AN06.Fourier.dot x (coordinateBasis (d + 1) (Fin.last d)) at h
    simpa [AN06.Fourier.dot_coordinateBasis] using h

private def coordinatesEquiv (d : ℕ) : Euclidean (d + 1) ≃L[ℝ] Euclidean d × ℝ :=
  (splitCoordinates d).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

theorem split_coordinates_measure_preserving :
    Specs.AN06.Restriction.splitCoordinatesMeasurePreservingType := by
  intro d
  exact (WithLp.volume_preserving_ofLp (Euclidean d) ℝ).comp
    (splitCoordinates d).measurePreserving

theorem surface_mass : Specs.AN06.Restriction.surfaceMassType := by
  intro n hn
  change 0 < (volume : Measure (Euclidean n)).toSphere univ ∧
    (volume : Measure (Euclidean n)).toSphere univ < ⊤
  constructor
  · apply pos_iff_ne_zero.2
    intro h
    have hzero := (Measure.measure_univ_eq_zero (μ := (volume : Measure (Euclidean n)).toSphere)).1 h
    have hdim := (Measure.toSphere_eq_zero_iff_finrank (volume : Measure (Euclidean n))).1 hzero
    simp only [finrank_euclideanSpace_fin] at hdim
    omega
  · exact measure_lt_top _ _

theorem sphere_isometry_volume : Specs.AN06.Restriction.sphereIsometryVolumeType :=
  fun e => e.measurePreserving

private theorem norm_sphere (p : UnitSphere n) : ‖p.val‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using p.property

private def sphereHomeomorph (e : Euclidean n ≃ₗᵢ[ℝ] Euclidean n) :
    UnitSphere n ≃ₜ UnitSphere n where
  toFun := sphereIsometry e
  invFun := sphereIsometry e.symm
  left_inv p := Subtype.ext (e.symm_apply_apply p.val)
  right_inv p := Subtype.ext (e.apply_symm_apply p.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem sphere_isometry_surface : Specs.AN06.Restriction.sphereIsometrySurfaceType := by
  intro n e
  let he := sphereHomeomorph e
  change MeasurePreserving he (surfaceMeasure n) (surfaceMeasure n)
  refine ⟨he.continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [he.measurableEmbedding.map_apply]
  change (volume : Measure (Euclidean n)).toSphere (he ⁻¹' s) =
    (volume : Measure (Euclidean n)).toSphere s
  rw [Measure.toSphere_apply' _ (he.continuous.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let cone (t : Set (UnitSphere n)) : Set (Euclidean n) :=
    Ioo (0 : ℝ) 1 • (Subtype.val '' t)
  change volume (cone (he ⁻¹' s)) = volume (cone s)
  have hc : e ⁻¹' cone s = cone (he ⁻¹' s) := by
    ext x
    change e x ∈ cone s ↔ x ∈ cone (he ⁻¹' s)
    constructor
    · rintro ⟨a, ha, _, ⟨p, hp, rfl⟩, h⟩
      refine ⟨a, ha, _, ⟨he.symm p, by simpa using hp, rfl⟩, ?_⟩
      change a • e.symm p.val = x
      change a • p.val = e x at h
      rw [← e.symm.map_smul, h, e.symm_apply_apply]
    · rintro ⟨a, ha, _, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨a, ha, _, ⟨he p, hp, rfl⟩, (e.map_smul a p.val).symm⟩
  rw [← hc]
  have hm : ((volume : Measure (Euclidean n)).map e.toHomeomorph) = volume :=
    e.measurePreserving.map_eq
  exact (e.toHomeomorph.measurableEmbedding.map_apply volume (cone s)).symm.trans
    (congrArg (fun m : Measure (Euclidean n) => m (cone s)) hm)

private theorem isOpen_northCap (r : ℝ) : IsOpen (northCap (d := d) r) := by
  have h : Continuous (fun x : UnitSphere (d + 1) =>
      WithLp.ofLp (splitCoordinates d x.val)) :=
    (coordinatesEquiv d).continuous.comp continuous_subtype_val
  exact (isOpen_lt h.fst.norm continuous_const).inter (isOpen_lt continuous_const h.snd)

private theorem sphereHeight_sq {x : Euclidean d} (hx : ‖x‖ < 1) :
    sphereHeight x ^ 2 = 1 - ‖x‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg x])

private theorem sphereHeight_pos {x : Euclidean d} (hx : ‖x‖ < 1) : 0 < sphereHeight x :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg x])

private theorem sphereGraph_coord {x : Euclidean d} (hx : ‖x‖ < 1) :
    splitCoordinates d (sphereGraph x).val = WithLp.toLp 2 (x, sphereHeight x) := by
  unfold sphereGraph Specs.AN06.Restriction.sphereGraph
  rw [dite_eq_left hx]
  exact (splitCoordinates d).apply_symm_apply _

private theorem sphereGraph_coord_fst {x : Euclidean d} (hx : ‖x‖ < 1) :
    (splitCoordinates d (sphereGraph x).val).fst = x := by
  rw [sphereGraph_coord hx]
  rfl

private theorem sphereGraph_coord_snd {x : Euclidean d} (hx : ‖x‖ < 1) :
    (splitCoordinates d (sphereGraph x).val).snd = sphereHeight x := by
  rw [sphereGraph_coord hx]
  rfl

private theorem norm_sq_components (p : UnitSphere (d + 1)) :
    ‖(splitCoordinates d p.val).fst‖ ^ 2 + (splitCoordinates d p.val).snd ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (splitCoordinates d p.val)
  rw [LinearIsometryEquiv.norm_map, norm_sphere] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private theorem eq_sphereGraph {p : UnitSphere (d + 1)}
    (hp : 0 < (splitCoordinates d p.val).snd) :
    ∃ _hx : ‖(splitCoordinates d p.val).fst‖ < 1,
      sphereGraph (splitCoordinates d p.val).fst = p := by
  let q := splitCoordinates d p.val
  have h : ‖q.fst‖ ^ 2 + q.snd ^ 2 = 1 := norm_sq_components p
  have hsq : ‖q.fst‖ ^ 2 < 1 := by
    change 0 < q.snd at hp
    nlinarith [sq_pos_of_pos hp]
  have hx : ‖q.fst‖ < 1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)
  refine ⟨hx, Subtype.ext ((splitCoordinates d).injective ?_)⟩
  rw [sphereGraph_coord hx]
  change WithLp.toLp 2 (q.fst, sphereHeight q.fst) = q
  apply WithLp.ofLp_injective
  change (q.fst, sphereHeight q.fst) = WithLp.ofLp q
  congr 1
  exact (sq_eq_sq₀ (sphereHeight_pos hx).le hp.le).1 (by rw [sphereHeight_sq hx]; linarith)

theorem sphere_graph_chart : Specs.AN06.Restriction.sphereGraphChartType := by
  intro d r hr
  have hunit {x : Euclidean d} (hx : x ∈ ball 0 r) : ‖x‖ < 1 :=
    (mem_ball_zero_iff.1 hx).trans_le hr
  constructor
  · intro x hx y hy h
    exact (sphereGraph_coord_fst (hunit hx)).symm.trans
      ((congrArg (fun p : UnitSphere (d + 1) => (splitCoordinates d p.val).fst) h).trans
        (sphereGraph_coord_fst (hunit hy)))
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ‖(splitCoordinates d (sphereGraph x).val).fst‖ < r ∧
        0 < (splitCoordinates d (sphereGraph x).val).snd
      rw [sphereGraph_coord_fst (hunit hx), sphereGraph_coord_snd (hunit hx)]
      exact ⟨mem_ball_zero_iff.1 hx, sphereHeight_pos (hunit hx)⟩
    · intro hp
      change ‖(splitCoordinates d p.val).fst‖ < r ∧ 0 < (splitCoordinates d p.val).snd at hp
      obtain ⟨_, he⟩ := eq_sphereGraph hp.2
      exact ⟨_, mem_ball_zero_iff.2 hp.1, he⟩

private theorem sphereGraph_measurable : Measurable (sphereGraph (d := d)) := by
  classical
  apply Measurable.subtype_mk (f := fun x : Euclidean d => (sphereGraph x).val)
  let f : Euclidean d → Euclidean (d + 1) :=
    fun x => (coordinatesEquiv d).symm (x, sphereHeight x)
  have hf : Continuous f :=
    (coordinatesEquiv d).symm.continuous.comp
      (continuous_id.prodMk (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_norm.pow 2))))
  let _ : DecidablePred (fun x => x ∈ ball (0 : Euclidean d) 1) := Classical.decPred _
  let F := (ball (0 : Euclidean d) 1).piecewise f (fun _ => f 0)
  have hF : Measurable F :=
    hf.measurable.piecewise measurableSet_ball measurable_const
  have heq : (fun x : Euclidean d => (sphereGraph x).val) = F := by
    funext x
    by_cases hx : ‖x‖ < 1
    · have hx' : x ∈ ball (0 : Euclidean d) 1 := mem_ball_zero_iff.2 hx
      simp only [F, piecewise_eq_of_mem _ _ _ hx', sphereGraph,
        Specs.AN06.Restriction.sphereGraph, dite_eq_left hx]
      rfl
    · have hx' : x ∉ ball (0 : Euclidean d) 1 := mt mem_ball_zero_iff.1 hx
      simp only [F, piecewise_eq_of_notMem _ _ _ hx', sphereGraph,
        Specs.AN06.Restriction.sphereGraph, dite_eq_right hx]
      rfl
  exact heq.symm ▸ hF


theorem finite_cap_cover : Specs.AN06.Restriction.finiteCapCoverType := by
  classical
  intro d r hr hr'
  let pole : UnitSphere (d + 1) := sphereGraph (0 : Euclidean d)
  have hpole : pole ∈ northCap (d := d) r := by
    change ‖(splitCoordinates d pole.val).fst‖ < r ∧
      0 < (splitCoordinates d pole.val).snd
    have hzero : ‖(0 : Euclidean d)‖ < 1 := by simp
    change ‖(splitCoordinates d (sphereGraph 0).val).fst‖ < r ∧
      0 < (splitCoordinates d (sphereGraph 0).val).snd
    rw [sphereGraph_coord_fst hzero, sphereGraph_coord_snd hzero]
    exact ⟨by simpa using hr, sphereHeight_pos hzero⟩
  have : CompactSpace (UnitSphere (d + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let U (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1)) :=
    sphereIsometry e '' northCap (d := d) r
  have hU (e) : IsOpen (U e) := (sphereHomeomorph e).isOpenMap _ (isOpen_northCap r)
  have hcov : (univ : Set (UnitSphere (d + 1))) ⊆ ⋃ e, U e := by
    intro p _
    let e := (ℝ ∙ (pole.val - p.val))ᗮ.reflection
    have he : e pole.val = p.val :=
      Submodule.reflection_sub ((norm_sphere pole).trans (norm_sphere p).symm)
    exact mem_iUnion.2 ⟨e, pole, hpole, Subtype.ext he⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  exact ⟨s, subset_antisymm (subset_univ _) hs⟩

theorem sphere_height_smooth : Specs.AN06.Restriction.sphereHeightSmoothType := by
  intro d x hx
  apply ContDiffAt.contDiffWithinAt
  exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    (by nlinarith [norm_nonneg x, mem_ball_zero_iff.1 hx])

theorem sphere_density_smooth : Specs.AN06.Restriction.sphereDensitySmoothType := by
  intro d
  exact (sphere_height_smooth d).inv fun x hx => (sphereHeight_pos (mem_ball_zero_iff.1 hx)).ne'

theorem sphere_density_bounds : Specs.AN06.Restriction.sphereDensityBoundsType := by
  intro d r hr x hx
  have hxr := mem_closedBall_zero_iff.1 hx
  have hr₀ := (norm_nonneg x).trans hxr
  have hx1 := hxr.trans_lt hr
  have hφ := sphereHeight_pos hx1
  have hφ' : sphereHeight x ≤ 1 := by
    nlinarith [sphereHeight_sq hx1]
  have hlow : Real.sqrt (1 - r ^ 2) ≤ sphereHeight x := by
    apply Real.sqrt_le_sqrt
    linarith [(sq_le_sq₀ (norm_nonneg x) hr₀).2 hxr]
  exact ⟨by simpa [sphereDensity, Specs.AN06.Restriction.sphereDensity] using
      (one_le_inv₀ hφ).2 hφ',
    by
      have h := inv_anti₀ (show 0 < Real.sqrt (1 - r ^ 2) by
        exact Real.sqrt_pos.2 (by nlinarith)) hlow
      exact h⟩

private theorem hasFDerivAt_sphereHeight {x : Euclidean d} (hx : ‖x‖ < 1) :
    HasFDerivAt sphereHeight (-(sphereHeight x)⁻¹ • innerSL ℝ x) x := by
  have h := ((hasFDerivAt_const (1 : ℝ) x).sub
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt
      (show 1 - ‖x‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg x])
  change HasFDerivAt sphereHeight _ x at h
  convert h using 1
  ext v
  simp only [smul_apply, sub_apply, zero_apply, innerSL_apply_apply, smul_eq_mul, two_smul]
  change -((sphereHeight x)⁻¹) * ⟪x, v⟫_ℝ =
    1 / (2 * sphereHeight x) * (0 - (⟪x, v⟫_ℝ + ⟪x, v⟫_ℝ))
  field_simp [(sphereHeight_pos hx).ne']
  ring

theorem sphere_height_hessian : Specs.AN06.Restriction.sphereHeightHessianType := by
  intro d x hx u v
  change -iteratedFDeriv ℝ 2 sphereHeight x ![u, v] =
    ⟪u, v⟫_ℝ / sphereHeight x + ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / sphereHeight x ^ 3
  rw [iteratedFDeriv_two_apply]
  change -fderiv ℝ (fderiv ℝ sphereHeight) x u v = _
  have hEq : fderiv ℝ sphereHeight =ᶠ[𝓝 x]
      (fun y : Euclidean d => -(sphereHeight y)⁻¹ • innerSL ℝ y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    exact (hasFDerivAt_sphereHeight (mem_ball_zero_iff.1 hy)).fderiv
  rw [hEq.fderiv_eq]
  have hφ := (sphereHeight_pos hx).ne'
  have hInv := (hasDerivAt_inv hφ).neg.comp_hasFDerivAt x (hasFDerivAt_sphereHeight hx)
  have hLin := (innerSL ℝ (E := Euclidean d)).hasFDerivAt (x := x)
  have h := (hInv.smul hLin).fderiv
  change fderiv ℝ (fun y : Euclidean d => -(sphereHeight y)⁻¹ • innerSL ℝ y) x = _ at h
  rw [h]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, Pi.neg_apply, smul_eq_mul]
  change -(-(sphereHeight x)⁻¹ * ⟪u, v⟫_ℝ +
    (- -(sphereHeight x ^ 2)⁻¹ * (-(sphereHeight x)⁻¹ * ⟪x, u⟫_ℝ)) * ⟪x, v⟫_ℝ) = _
  field_simp
  ring

theorem sphere_height_curvature : Specs.AN06.Restriction.sphereHeightCurvatureType := by
  intro d x hx u
  change ‖u‖ ^ 2 ≤ -iteratedFDeriv ℝ 2 sphereHeight x ![u, u]
  rw [sphere_height_hessian hx, real_inner_self_eq_norm_sq]
  have hφ := sphereHeight_pos hx
  have hφ' : sphereHeight x ≤ 1 := by nlinarith [sphereHeight_sq hx]
  exact le_add_of_nonneg_right (div_nonneg (mul_self_nonneg _) (pow_nonneg hφ.le _)) |>.trans'
    ((le_div_iff₀ hφ).2 (mul_le_of_le_one_right (sq_nonneg _) hφ'))

private theorem hasFDerivAt_radialGraph {p : Euclidean d × ℝ} (hp : ‖p.1‖ < 1) :
    HasFDerivAt radialGraph
      (p.2 • ((ContinuousLinearMap.fst ℝ _ _).prod
        ((-(sphereHeight p.1)⁻¹ • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (ContinuousLinearMap.snd ℝ _ _).smulRight (p.1, sphereHeight p.1)) p :=
  hasFDerivAt_snd.smul (hasFDerivAt_fst.prodMk
    ((hasFDerivAt_sphereHeight hp).comp p hasFDerivAt_fst))

private def upperRadial (x : Euclidean d) (ρ : ℝ) :
    (Euclidean d × ℝ) →ₗ[ℝ] Euclidean d × ℝ :=
  (ρ • LinearMap.fst ℝ (Euclidean d) ℝ +
    (LinearMap.snd ℝ (Euclidean d) ℝ).smulRight x).prod (LinearMap.snd ℝ _ _)

private def lowerRadial (x : Euclidean d) :
    (Euclidean d × ℝ) →ₗ[ℝ] Euclidean d × ℝ :=
  (LinearMap.fst ℝ (Euclidean d) ℝ).prod
    ((sphereHeight x)⁻¹ •
      (LinearMap.snd ℝ _ _ - (innerSL ℝ x).toLinearMap.comp (LinearMap.fst ℝ _ _)))

private theorem det_upperRadial (x : Euclidean d) (ρ : ℝ) :
    (upperRadial x ρ).det = ρ ^ d := by
  let b := (coordinateBasis d).toBasis
  let c := Basis.singleton Unit ℝ
  let M := (upperRadial x ρ).toMatrix (b.prod c) (b.prod c)
  have h₁ : M.toBlocks₁₁ = ρ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [M, Matrix.toBlocks₁₁, upperRadial, LinearMap.toMatrix_apply, Basis.repr_self,
      Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have h₂ : M.toBlocks₂₁ = 0 := by
    ext i j
    simp [M, Matrix.toBlocks₂₁, upperRadial, LinearMap.toMatrix_apply]
  have h₃ : M.toBlocks₂₂ = 1 := by
    ext i j
    simp [M, Matrix.toBlocks₂₂, upperRadial, LinearMap.toMatrix_apply, Basis.repr_self]
  rw [← LinearMap.det_toMatrix (b.prod c)]
  change M.det = _
  rw [← Matrix.fromBlocks_toBlocks M, h₁, h₂, h₃, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_one, Matrix.det_one, Fintype.card_fin, mul_one, mul_one]

private theorem det_lowerRadial (x : Euclidean d) :
    (lowerRadial x).det = (sphereHeight x)⁻¹ := by
  let b := (coordinateBasis d).toBasis
  let c := Basis.singleton Unit ℝ
  let M := (lowerRadial x).toMatrix (b.prod c) (b.prod c)
  have h₁ : M.toBlocks₁₁ = 1 := by
    ext i j
    simp [M, Matrix.toBlocks₁₁, lowerRadial, LinearMap.toMatrix_apply, Basis.repr_self,
      Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have h₂ : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [M, Matrix.toBlocks₁₂, lowerRadial, LinearMap.toMatrix_apply]
  have h₃ : M.toBlocks₂₂ = (sphereHeight x)⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    ext i j
    simp [M, c, Matrix.toBlocks₂₂, lowerRadial, LinearMap.toMatrix_apply]
  rw [← LinearMap.det_toMatrix (b.prod c)]
  change M.det = _
  rw [← Matrix.fromBlocks_toBlocks M, h₁, h₂, h₃, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one, Matrix.det_one, Fintype.card_unit, pow_one, mul_one, one_mul]

theorem radial_graph_jacobian : Specs.AN06.Restriction.radialGraphJacobianType := by
  intro d p hp hρ
  have hD := hasFDerivAt_radialGraph hp
  refine ⟨hD.differentiableAt, ?_⟩
  change |(fderiv ℝ radialGraph p).det| = _
  rw [hD.fderiv]
  have hφ := sphereHeight_pos hp
  have he :
      (p.2 • ((ContinuousLinearMap.fst ℝ _ _).prod
        ((-(sphereHeight p.1)⁻¹ • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (ContinuousLinearMap.snd ℝ _ _).smulRight (p.1, sphereHeight p.1)).toLinearMap =
      (lowerRadial p.1).comp (upperRadial p.1 p.2) := by
    apply LinearMap.ext
    intro q
    have hφsq := sphereHeight_sq hp
    apply Prod.ext
    · simp [lowerRadial, upperRadial, add_comm]
    · simp [lowerRadial, upperRadial, inner_add_right, real_inner_smul_right,
        smul_eq_mul]
      field_simp [hφ.ne']
      linear_combination q.2 * hφsq
  change |LinearMap.det _| = _
  rw [he, LinearMap.det_comp, det_lowerRadial, det_upperRadial, abs_of_nonneg (by positivity)]
  ring

private theorem radialGraph_injOn (K : Set (Euclidean d)) (hK : K ⊆ ball 0 1) :
    InjOn radialGraph (K ×ˢ Ioo (0 : ℝ) 1) := by
  have hnorm (p : Euclidean d × ℝ) (hp : p.1 ∈ K) :
      ‖(radialGraph p).1‖ ^ 2 + (radialGraph p).2 ^ 2 = p.2 ^ 2 := by
    change ‖p.2 • p.1‖ ^ 2 + (p.2 * sphereHeight p.1) ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← mul_add,
      sphereHeight_sq (mem_ball_zero_iff.1 (hK hp))]
    ring
  intro p hp q hq He
  have hp' : p.1 ∈ K ∧ p.2 ∈ Ioo (0 : ℝ) 1 := hp
  have hq' : q.1 ∈ K ∧ q.2 ∈ Ioo (0 : ℝ) 1 := hq
  have hρ : p.2 = q.2 := (sq_eq_sq₀ hp'.2.1.le hq'.2.1.le).1
    ((hnorm p hp'.1).symm.trans (He ▸ hnorm q hq'.1))
  have hξ := congrArg Prod.fst He
  change p.2 • p.1 = q.2 • q.1 at hξ
  rw [← hρ] at hξ
  exact Prod.ext (smul_right_injective _ hp'.2.1.ne' hξ) hρ

private theorem radialGraph_image (r : ℝ) (hr : r ≤ 1) (s : Set (UnitSphere (d + 1))) :
    coordinatesEquiv d '' (Ioo (0 : ℝ) 1 • (Subtype.val '' (s ∩ northCap r))) =
      radialGraph '' ((sphereGraph ⁻¹' s ∩ ball (0 : Euclidean d) r) ×ˢ Ioo (0 : ℝ) 1) := by
  have hcoord (x : Euclidean d) (hx : x ∈ ball 0 r) :
      coordinatesEquiv d (sphereGraph x).val = (x, sphereHeight x) := by
    change WithLp.ofLp (splitCoordinates d (sphereGraph x).val) = _
    rw [sphereGraph_coord ((mem_ball_zero_iff.1 hx).trans_le hr)]
  ext z
  constructor
  · rintro ⟨_, ⟨ρ, hρ, _, ⟨p, ⟨hps, hpc⟩, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨x, hx, he⟩ : p ∈ sphereGraph '' ball (0 : Euclidean d) r := by
      have h := (sphere_graph_chart (d := d) (r := r) hr).2
      exact h ▸ hpc
    subst p
    refine ⟨(x, ρ), ⟨⟨hps, hx⟩, hρ⟩, ?_⟩
    change ρ • (x, sphereHeight x) = coordinatesEquiv d (ρ • (sphereGraph x).val)
    rw [(coordinatesEquiv d).map_smul, hcoord x hx]
  · rintro ⟨⟨x, ρ⟩, ⟨⟨hxs, hx⟩, hρ⟩, rfl⟩
    refine ⟨ρ • (sphereGraph x).val, ⟨ρ, hρ, _, ⟨sphereGraph x, ⟨hxs, ?_⟩, rfl⟩, rfl⟩, ?_⟩
    · have h := (sphere_graph_chart (d := d) (r := r) hr).2
      have hp : sphereGraph x ∈ sphereGraph '' ball (0 : Euclidean d) r :=
        mem_image_of_mem sphereGraph hx
      change sphereGraph x ∈ Specs.AN06.Restriction.northCap r
      rw [← h]
      exact hp
    · change coordinatesEquiv d (ρ • (sphereGraph x).val) = ρ • (x, sphereHeight x)
      rw [(coordinatesEquiv d).map_smul, hcoord x hx]

private theorem radial_power_integral (d : ℕ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ d) =
      ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    (intervalIntegral.intervalIntegrable_pow (a := 0) (b := 1) (μ := volume) d).1,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  · simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_div]
    rw [← Nat.cast_add_one, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg ht.1.le _

private theorem sphereDensity_measurable : Measurable (sphereDensity (d := d)) :=
  (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable.inv

private theorem radialGraph_volume {K : Set (Euclidean d)} (hK : MeasurableSet K)
    (hK' : K ⊆ ball 0 1) :
    volume (radialGraph '' (K ×ˢ Ioo (0 : ℝ) 1)) =
      (∫⁻ x in K, ENNReal.ofReal (sphereDensity x)) * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let U := K ×ˢ Ioo (0 : ℝ) 1
  have hU : MeasurableSet U := hK.prod measurableSet_Ioo
  have hDiff (p : Euclidean d × ℝ) (hp : p ∈ U) :
      HasFDerivWithinAt radialGraph (fderiv ℝ radialGraph p) U p :=
    ((hasFDerivAt_radialGraph (mem_ball_zero_iff.1 (hK' hp.1))).congr_fderiv
      (hasFDerivAt_radialGraph (mem_ball_zero_iff.1 (hK' hp.1))).fderiv.symm).hasFDerivWithinAt
  have : (volume : Measure (Euclidean d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure (Euclidean d × ℝ)) hU hDiff
    (radialGraph_injOn K hK')]
  calc
    _ = ∫⁻ p in U, ENNReal.ofReal (sphereDensity p.1) * ENNReal.ofReal (p.2 ^ d) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hU] with p hp
      have hp' := mem_ball_zero_iff.1 (hK' hp.1)
      rw [(radial_graph_jacobian p hp' hp.2.1).2]
      change ENNReal.ofReal (p.2 ^ d / sphereHeight p.1) =
        ENNReal.ofReal (sphereHeight p.1)⁻¹ * ENNReal.ofReal (p.2 ^ d)
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (sphereHeight_pos hp').le)]
    _ = _ := by
      rw [show (volume : Measure (Euclidean d × ℝ)).restrict U =
        ((volume : Measure (Euclidean d)).restrict K).prod
          ((volume : Measure ℝ).restrict (Ioo 0 1)) by
        exact (Measure.prod_restrict K (Ioo (0 : ℝ) 1)).symm]
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ d)) := by fun_prop
      calc
        _ = (∫⁻ x in K, ENNReal.ofReal (sphereDensity x)) *
            ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ d) :=
          lintegral_prod_mul sphereDensity_measurable.ennreal_ofReal.aemeasurable hm.aemeasurable
        _ = _ := by rw [radial_power_integral]

theorem sphere_graph_measure : Specs.AN06.Restriction.sphereGraphMeasureType := by
  intro d r hr
  change (surfaceMeasure (d + 1)).restrict (northCap r) =
    Measure.map sphereGraph
      (((volume : Measure (Euclidean d)).restrict (ball 0 r)).withDensity
        (fun x => ENNReal.ofReal (sphereDensity x)))
  refine Measure.ext fun s hs => ?_
  let K := sphereGraph ⁻¹' s ∩ ball (0 : Euclidean d) r
  have hpre := sphereGraph_measurable hs
  have hK : MeasurableSet K := hpre.inter measurableSet_ball
  have hK' : K ⊆ ball 0 1 := fun _ hx =>
    mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx.2).trans_le hr)
  rw [Measure.restrict_apply hs, Measure.map_apply sphereGraph_measurable hs,
    withDensity_apply _ hpre, Measure.restrict_restrict hpre]
  change (volume : Measure (Euclidean (d + 1))).toSphere (s ∩ northCap r) =
    ∫⁻ x in K, ENNReal.ofReal (sphereDensity x)
  rw [Measure.toSphere_apply' _ (hs.inter (isOpen_northCap r).measurableSet),
    finrank_euclideanSpace_fin]
  let cone := Ioo (0 : ℝ) 1 • (Subtype.val '' (s ∩ northCap r))
  let e := (coordinatesEquiv d).toHomeomorph
  have he : MeasurePreserving e := split_coordinates_measure_preserving d
  have hcv : volume cone = volume (e '' cone) := by
    calc
      volume cone = (Measure.map e volume) (e '' cone) := by
        rw [e.measurableEmbedding.map_apply, preimage_image_eq _ e.injective]
      _ = volume (e '' cone) := by rw [he.map_eq]
  change ((d + 1 : ℕ) : ℝ≥0∞) * volume cone = _
  rw [hcv, show e '' cone = radialGraph '' (K ×ˢ Ioo (0 : ℝ) 1) from radialGraph_image r hr s,
    radialGraph_volume hK hK']
  rw [mul_left_comm, ENNReal.mul_inv_cancel, mul_one]
  · positivity
  · simp

private theorem measurableSet_closedNorthCap (r : ℝ) :
    MeasurableSet (closedNorthCap (d := d) r) := by
  have h : Continuous (fun x : UnitSphere (d + 1) =>
      WithLp.ofLp (splitCoordinates d x.val)) :=
    (coordinatesEquiv d).continuous.comp continuous_subtype_val
  exact (isClosed_le h.fst.norm continuous_const).measurableSet.inter
    (isOpen_lt continuous_const h.snd).measurableSet

private theorem closedCap_apply {δ : ℝ} (hδ : δ < 1) :
    surfaceMeasure (d + 1) (closedNorthCap δ) =
      ∫⁻ x in closedBall (0 : Euclidean d) δ, ENNReal.ofReal (sphereDensity x) := by
  have hc : closedNorthCap (d := d) δ ⊆ northCap 1 := fun _ hx =>
    ⟨hx.1.trans_lt hδ, hx.2⟩
  have he := congrArg (fun μ : Measure (UnitSphere (d + 1)) => μ (closedNorthCap δ))
    (sphere_graph_measure (d := d) (r := 1) le_rfl)
  change (surfaceMeasure (d + 1)).restrict (northCap 1) (closedNorthCap δ) =
    (Measure.map sphereGraph (((volume : Measure (Euclidean d)).restrict (ball 0 1)).withDensity
      (fun x => ENNReal.ofReal (sphereDensity x)))) (closedNorthCap δ) at he
  have hm := measurableSet_closedNorthCap (d := d) δ
  rw [Measure.restrict_apply hm, inter_eq_left.2 hc, Measure.map_apply sphereGraph_measurable hm,
    withDensity_apply _ (sphereGraph_measurable hm), Measure.restrict_restrict (sphereGraph_measurable hm)] at he
  have hpre : sphereGraph ⁻¹' closedNorthCap δ ∩ ball (0 : Euclidean d) 1 = closedBall 0 δ := by
    ext x
    change (sphereGraph x ∈ closedNorthCap δ ∧ x ∈ ball (0 : Euclidean d) 1) ↔
      x ∈ closedBall (0 : Euclidean d) δ
    constructor
    · rintro ⟨hxc, hx⟩
      change ‖(splitCoordinates d (sphereGraph x).val).fst‖ ≤ δ ∧
        0 < (splitCoordinates d (sphereGraph x).val).snd at hxc
      rw [sphereGraph_coord_fst (mem_ball_zero_iff.1 hx)] at hxc
      exact mem_closedBall_zero_iff.2 hxc.1
    · intro hx
      have hx1 := (mem_closedBall_zero_iff.1 hx).trans_lt hδ
      refine ⟨?_, mem_ball_zero_iff.2 hx1⟩
      change ‖(splitCoordinates d (sphereGraph x).val).fst‖ ≤ δ ∧
        0 < (splitCoordinates d (sphereGraph x).val).snd
      rw [sphereGraph_coord_fst hx1, sphereGraph_coord_snd hx1]
      exact ⟨mem_closedBall_zero_iff.1 hx, sphereHeight_pos hx1⟩
  rw [hpre] at he
  exact he

theorem closed_cap_mass : Specs.AN06.Restriction.closedCapMassType := by
  intro d
  let v := (volume : Measure (Euclidean d)).real (ball 0 1)
  let M := (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹
  have hv : 0 < v := ENNReal.toReal_pos
    (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self zero_lt_one⟩) measure_ball_lt_top.ne
  have hM : 0 < M := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
  refine ⟨v, M * v, hv, mul_pos hM hv, ?_⟩
  intro δ hδ hδ'
  have hδ1 : δ < 1 := hδ'.trans_lt (by norm_num)
  let B := closedBall (0 : Euclidean d) δ
  have hB : MeasurableSet B := measurableSet_closedBall
  have hvol : (volume : Measure (Euclidean d)).real B = δ ^ d * v := by
    change (volume : Measure (Euclidean d)).real (closedBall 0 δ) = _
    rw [Measure.addHaar_real_closedBall _ _ hδ.le, finrank_euclideanSpace_fin]
  have hcap : surfaceMeasure (d + 1) (closedNorthCap δ) =
      ∫⁻ x in B, ENNReal.ofReal (sphereDensity x) := closedCap_apply hδ1
  have hl : (volume : Measure (Euclidean d)) B ≤
      surfaceMeasure (d + 1) (closedNorthCap δ) := by
    rw [hcap, ← Measure.restrict_apply_univ, ← lintegral_one]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with x hx
    have h := (sphere_density_bounds hδ1 x hx).1
    simpa using ENNReal.ofReal_le_ofReal h
  have hu : surfaceMeasure (d + 1) (closedNorthCap δ) ≤
      ENNReal.ofReal M * (volume : Measure (Euclidean d)) B := by
    rw [hcap, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with x hx
    have hx' : x ∈ closedBall (0 : Euclidean d) (1 / 2) :=
      mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans hδ')
    exact ENNReal.ofReal_le_ofReal ((sphere_density_bounds (by norm_num) x hx').2)
  have hcapfin : surfaceMeasure (d + 1) (closedNorthCap δ) ≠ ⊤ :=
    (measure_lt_top ((volume : Measure (Euclidean (d + 1))).toSphere) _).ne
  have hBfin : (volume : Measure (Euclidean d)) B ≠ ⊤ := measure_closedBall_lt_top.ne
  have h₁ := ENNReal.toReal_mono hcapfin hl
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) hu
  change (volume : Measure (Euclidean d)).real B ≤
    (surfaceMeasure (d + 1)).real (closedNorthCap δ) at h₁
  change (surfaceMeasure (d + 1)).real (closedNorthCap δ) ≤
    (ENNReal.ofReal M * (volume : Measure (Euclidean d)) B).toReal at h₂
  rw [hvol, mul_comm] at h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le, ← measureReal_def, hvol] at h₂
  exact ⟨h₁, by convert h₂ using 1; ring⟩

end
end AN06.Restriction
