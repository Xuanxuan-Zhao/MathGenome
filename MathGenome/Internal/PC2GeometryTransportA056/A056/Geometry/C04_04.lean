import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetDerivative
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
open Filter Topology MeasureTheory Module Metric
open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry.C04_04
open private normal_iff full_dir normal_orth dir_le diff_dir from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
open private areaAt coordinateBound from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetDerivative
open private other_row_ae_ne from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetStability

theorem planes : C04_04Spec.planes.{u} := offsetDerivative

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma slice_eq (P : ConvexBody V) (w : V) (hw : ‖w‖ = 1) :
    {y : (ℝ ∙ w)ᗮ | (y : V) + bodySupport P w • w ∈ P} = translatedFace P w hw := by
  ext y
  constructor
  · intro h
    refine ⟨(y : V) + bodySupport P w • w, ⟨h, ?_⟩, add_sub_cancel_right _ _⟩
    rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
    simp
  · rintro ⟨x,hx,e⟩
    change x - bodySupport P w • w = (y : V) at e
    change (y : V) + bodySupport P w • w ∈ P
    rw [← e, sub_add_cancel]
    exact hx.1

omit [MeasurableSpace V] [BorelSpace V] in
private lemma perp_dim (w : V) (hw : ‖w‖ = 1) :
    finrank ℝ (ℝ ∙ w)ᗮ + 1 = finrank ℝ V := by
  rw [add_comm, ← finrank_span_singleton (K := ℝ)
    (show w ≠ 0 from norm_ne_zero_iff.mp (by rw [hw]; norm_num))]
  exact Submodule.finrank_add_finrank_orthogonal _

private lemma nonfacet (P : ConvexBody V) (hi : (interior (P : Set V)).Nonempty)
    (w : V) (hw : ‖w‖ = 1) (hn : w ∉ facetNormals P) :
    volume.real (translatedFace P w hw) = 0 := by
  let S := translatedFace P w hw
  let D := affineDirection (supportFace P w)
  have proper : affineSpan ℝ S ≠ ⊤ := by
    intro he
    have h : affineDirection S ≤ D.comap (ℝ ∙ w)ᗮ.subtype := by
      apply dir_le
      intro x hx y hy
      obtain ⟨a,ha,ea⟩ := hx
      obtain ⟨b,hb,eb⟩ := hy
      change (x : V) - (y : V) ∈ D
      change a - bodySupport P w • w = (x : V) at ea
      change b - bodySupport P w • w = (y : V) at eb
      rw [← ea, ← eb, sub_sub_sub_cancel_right]
      exact diff_dir ha hb
    rw [affineDirection, he, AffineSubspace.direction_top] at h
    have eq : D = (ℝ ∙ w)ᗮ := by
      apply le_antisymm
      · intro x hx
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (normal_orth P w x hx)
      · exact fun x hx => h (show (⟨x,hx⟩ : (ℝ ∙ w)ᗮ) ∈ ⊤ from trivial)
    apply hn
    apply (normal_iff P w).mpr
    refine ⟨hw, ?_⟩
    rw [full_dir hi, finrank_top, show affineDirection (supportFace P w) = _ from eq]
    exact perp_dim w hw
  have hz : volume S = 0 :=
    measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace volume _ proper)
  exact congrArg ENNReal.toReal hz

omit [MeasurableSpace V] [BorelSpace V] in
private lemma nearbyBounded (u : ι → V) (a : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hc : IsCompact (rowPolyhedron u a)) (hi : (interior (rowPolyhedron u a)).Nonempty) :
    ∀ᶠ b in 𝓝 a, Bornology.IsBounded (rowPolyhedron u b) := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have strict (i : ι) : ⟪u i,p⟫ < a i := by
    have h := hball (show p + (r/2) • u i ∈ ball p r by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith) i
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h
    linarith
  have ev : ∀ᶠ b in 𝓝 a, ∀ i, b i < 2 * a i - ⟪u i,p⟫ := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually (gt_mem_nhds (by linarith [strict i]))
  filter_upwards [ev] with b hb
  apply (hc.image (show Continuous (fun x : V => (2 : ℝ) • x - p) by fun_prop)).isBounded.subset
  intro x hx
  refine ⟨(1/2 : ℝ) • (x + p), ?_, by dsimp; module⟩
  intro i
  rw [real_inner_smul_right, inner_add_right]
  linarith [hx i, hb i]

private lemma lowArea (u : ι → V) (a : ι → ℝ) (hd : finrank ℝ V < 2)
    (hinj : Function.Injective u) (hu : ∀ i, ‖u i‖ = 1)
    (hi : (interior (rowPolyhedron u a)).Nonempty) (i : ι) :
    ∀ᶠ b in 𝓝 a, areaAt u b i = areaAt u a i := by
  haveI : Subsingleton (ℝ ∙ u i)ᗮ :=
    Module.finrank_zero_iff.mp (by have := perp_dim _ (hu i); omega : finrank ℝ (ℝ ∙ u i)ᗮ = 0)
  have ev : ∀ᶠ b in 𝓝 a, ∀ j, ⟪u j, b i • u i⟫ ≤ b j ↔ ⟪u j, a i • u i⟫ ≤ a j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp [real_inner_smul_right, hu]
    obtain ⟨y,hy⟩ := (other_row_ae_ne u a hinj hu hi hj).exists
    rw [Subsingleton.elim y 0, Submodule.coe_zero, zero_add] at hy
    have h : Continuous (fun b : ι → ℝ => ⟪u j, b i • u i⟫) :=
      continuous_const.inner ((continuous_apply i).smul continuous_const)
    rcases hy.lt_or_gt with hl | hl
    · filter_upwards [(isOpen_lt h (continuous_apply j)).mem_nhds hl] with b hb
      exact iff_of_true (le_of_lt hb) hl.le
    · filter_upwards [(isOpen_lt (continuous_apply j) h).mem_nhds hl] with b hb
      exact iff_of_false (not_le_of_gt hb) hl.not_ge
  filter_upwards [ev] with b hb
  unfold areaAt
  congr 1
  ext y
  rw [Subsingleton.elim y 0]
  simp only [Submodule.coe_zero, zero_add, Set.mem_ofPred_eq, rowPolyhedron]
  exact forall_congr' hb

/-- In dimension at most one each section is locally constant, so the
coordinate change formula is exact. This also handles an empty family. -/
private lemma differential (u : ι → V) (a : ι → ℝ)
    (hinj : Function.Injective u) (hu : ∀ i, ‖u i‖ = 1)
    (hc : IsCompact (rowPolyhedron u a)) (hi : (interior (rowPolyhedron u a)).Nonempty) :
    HasFDerivAt (fun b => volume.real (rowPolyhedron u b))
      (∑ i, areaAt u a i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) a := by
  classical
  rcases le_or_gt 2 (finrank ℝ V) with hd | hd
  · exact (offsetDerivative u a hd hinj hu hc.isBounded hi).1
  let L := ∑ i, areaAt u a i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  let F (b : ι → ℝ) := volume.real (rowPolyhedron u b)
  have ev := (nearbyBounded u a hu hc hi).and
    (eventually_all.mpr (lowArea u a hd hinj hu hi))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ev
  have lin : HasFDerivAt (fun b => L b + (F a - L a)) L a :=
    L.hasFDerivAt.add_const _
  apply lin.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds a hr] with b hb
  let mix (s : Finset ι) : ι → ℝ := fun j => if j ∈ s then b j else a j
  have near (s : Finset ι) : ‖mix s - a‖ < r := by
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr] at hb
    rw [pi_norm_lt_iff hr]
    intro j
    by_cases h : j ∈ s
    · simpa [mix,h] using hb j
    simp [mix,h,hr]
  have exactChange (s : Finset ι) :
      F (mix s) = F a + ∑ i ∈ s, areaAt u a i * (b i - a i) := by
    induction s using Finset.induction_on with
    | empty => simp [show mix ∅ = a by ext; simp [mix]]
    | @insert i s h ih =>
      have step := coordinateBound u a i (hu i) (ε := 0) hr (by
        intro d hd'
        have hd'' := hs (show d ∈ ball a r by rwa [mem_ball, dist_eq_norm])
        exact ⟨hd''.1, by simp [hd''.2 i]⟩)
        (mix s) (mix (insert i s)) (near _) (near _) (fun j hj => by simp [mix,hj])
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, show mix (insert i s) i = b i by simp [mix],
        show mix s i = a i by simp [mix,h]] at step
      rw [Finset.sum_insert h]
      change F (mix (insert i s)) - F (mix s) = _ at step
      linarith
  have e := exactChange Finset.univ
  rw [show mix Finset.univ = b by ext; simp [mix]] at e
  change F b = L b + (F a - L a)
  rw [e, show L b + (F a - L a) = F a + L (b - a) by rw [map_sub]; ring]
  simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]

theorem minkowski : C04_04Spec.minkowski.{u} := by
  classical
  intro V _ _ _ _ _ P Q hp hq hi
  obtain ⟨hf,sub,_,rep⟩ := pair_sum_facets P Q hp hq hi
  have fp := hf.subset sub
  refine ⟨fp, ?_⟩
  let := hf.fintype
  let := fp.fintype
  let e := (Fintype.equivFin (facetNormals (P + Q))).symm
  let I := Fin (Fintype.card (facetNormals (P + Q)))
  let u : I → V := fun i => e i
  let a : I → ℝ := fun i => bodySupport P (u i)
  let v : I → ℝ := fun i => bodySupport Q (u i)
  have hu (i : I) : ‖u i‖ = 1 := (e i).property.1
  have inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have rows (t : ℝ) (ht : 0 ≤ t) :
      ((P + t • Q : ConvexBody V) : Set V) = rowPolyhedron u (a + t • v) := by
    rw [rep t ht]
    ext x
    constructor
    · intro hx i
      rw [real_inner_comm]
      exact hx _ (e i).property
    · intro hx w hw
      obtain ⟨i,he⟩ := e.surjective ⟨w,hw⟩
      have hei : u i = w := congrArg Subtype.val he
      rw [← hei, real_inner_comm]
      exact hx i
  have base : rowPolyhedron u a = (P : Set V) := by
    simpa [Set.zero_smul_set Q.nonempty] using (rows 0 le_rfl).symm
  let L := ∑ i, areaAt u a i • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)
  have diff : HasFDerivAt (fun b => volume.real (rowPolyhedron u b)) L
      ((fun t : ℝ => a + t • v) 0) := by
    simp only [zero_smul, add_zero]
    exact differential u a inj hu (by rw [base]; exact P.isCompact) (by rwa [base])
  have line := diff.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a)
  rw [one_smul] at line
  have area (i : I) : areaAt u a i = volume.real (translatedFace P (u i) (hu i)) := by
    unfold areaAt
    rw [base]
    exact congrArg volume.real (slice_eq P (u i) (hu i))
  have total : (∑ᶠ w : facetNormals P, bodySupport Q w *
      volume.real (translatedFace P w w.property.1)) = L v := by
    rw [finsum_eq_sum_of_fintype]
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    let j : facetNormals P → I := fun w => e.symm ⟨w, sub w.property⟩
    have uj (w : facetNormals P) : u (j w) = w := by simp [u,j]
    have hj : Function.Injective j := by
      intro x y h
      exact Subtype.ext ((uj x).symm.trans ((congrArg u h).trans (uj y)))
    apply Fintype.sum_of_injective j hj
    · intro i h
      have hn : u i ∉ facetNormals P := by
        intro hmem
        exact h ⟨⟨u i,hmem⟩, e.symm_apply_apply i⟩
      rw [area, nonfacet P hi _ _ hn, zero_mul]
    · intro w
      rw [area, mul_comm]
      unfold v
      simp only [uj]
      have same (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x = y) :
          volume.real (translatedFace P x hx) = volume.real (translatedFace P y hy) := by
        subst y
        rfl
      exact congrArg (· * bodySupport Q w) (same _ _ _ _ (uj w).symm)
  rw [total]
  apply line.hasDerivWithinAt.congr
  · intro t ht
    exact congrArg volume.real (rows t ht)
  · exact congrArg volume.real (rows 0 le_rfl)

end A056.Geometry.C04_04
