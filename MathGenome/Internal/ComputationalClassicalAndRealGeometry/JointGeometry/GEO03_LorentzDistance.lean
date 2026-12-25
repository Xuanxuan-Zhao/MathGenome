import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_LorentzDistance
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The complete geodesic sections and distance of the induced unit hyperboloid. -/
set_option autoImplicit false

namespace JointGeometry.LorentzDistance

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData P202.MetricData
open P202.LeviCivitaData P202.ModelPolarData
open P202.HyperboloidData (Ambient ambientDifferential tangentPlane unitCurve spatialDot)
open P202.Geometry Set
open SpaceFormSpecs

abbrev IsLorentzPlane := @LorentzDistanceSpecs.IsLorentzPlane

private theorem lorentz_self {n : ℕ} (p : Hyperboloid n) : lorentz p.val p.val = -1 := by
  simpa only [lorentz, one_pow] using p.property.1

private theorem lorentz_smul_add_self {n : ℕ} (p : Hyperboloid n) (e : Ambient n)
    (he : lorentz p.val e = 0) (he₁ : lorentz e e = 1) (a b : ℝ) :
    lorentz (a • p.val + b • e) (a • p.val + b • e) = b ^ 2 - a ^ 2 := by
  simp only [lorentz, HyperboloidModel.lorentz_add_left, HyperboloidModel.lorentz_add_right,
    HyperboloidModel.lorentz_smul_left, HyperboloidModel.lorentz_smul_right,
    show P202.HyperboloidData.lorentz p.val p.val = -1 from lorentz_self p,
    show P202.HyperboloidData.lorentz p.val e = 0 from he,
    show P202.HyperboloidData.lorentz e p.val = 0 from
      (HyperboloidModel.lorentz_comm e p.val).trans he,
    show P202.HyperboloidData.lorentz e e = 1 from he₁]
  ring

/-- The unit-speed hyperbolic parametrization covers the entire upper-sheet section. -/
private theorem range_eq_section {n : ℕ} (p : Hyperboloid n) (e : Ambient n)
    (he : lorentz p.val e = 0) (he₁ : lorentz e e = 1)
    (γ : ℝ → Hyperboloid n) (hγ : ∀ t, (γ t).val = Real.cosh t • p.val + Real.sinh t • e) :
    range γ = {q | q.val ∈ Submodule.span ℝ ({p.val, e} : Set (Ambient n))} := by
  ext q
  change q ∈ range γ ↔ q.val ∈ Submodule.span ℝ ({p.val, e} : Set (Ambient n))
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Real.cosh t, Real.sinh t, (hγ t).symm⟩
  · rintro ⟨a, b, hq⟩
    have hsq : a ^ 2 = 1 + b ^ 2 := by
      have h := lorentz_smul_add_self p e he he₁ a b
      rw [hq, lorentz_self] at h
      linarith
    have hc : Real.cosh (Real.arsinh b) ^ 2 = a ^ 2 := by
      rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity), hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with ha | ha
    · refine ⟨Real.arsinh b, Subtype.ext ?_⟩
      rw [hγ, ha, Real.sinh_arsinh, hq]
    · have hc' : Real.cosh (Real.arsinh (-b)) = -a := by
        rw [Real.cosh_arsinh, neg_sq, ← Real.cosh_arsinh, ha]
      have hneg : (γ (Real.arsinh (-b))).val = -q.val := by
        rw [hγ, hc', Real.sinh_arsinh, ← hq, neg_add, neg_smul, neg_smul]
      have hfuture := (γ (Real.arsinh (-b))).property.2
      rw [hneg] at hfuture
      change 0 < -q.val.2 at hfuture
      exact (not_lt_of_ge (neg_nonpos.mpr q.property.2.le) hfuture).elim

private theorem future_basis {n : ℕ} (W : Submodule ℝ (Ambient n))
    (hW : IsLorentzPlane W) :
    ∃ (p : Hyperboloid n) (e : Ambient n), lorentz p.val e = 0 ∧ lorentz e e = 1 ∧
      W = Submodule.span ℝ ({p.val, e} : Set (Ambient n)) := by
  obtain ⟨x, e, hx, he, he₁, rfl⟩ := hW
  have hx₂ : x.2 ≠ 0 := by
    intro hz
    unfold lorentz P202.HyperboloidData.lorentz at hx
    rw [hz, zero_mul, sub_zero] at hx
    exact (not_le_of_gt (by linarith : (-1 : ℝ) < 0))
      (hx ▸ HyperboloidModel.spatialDot_self_nonneg x.1)
  rcases lt_or_gt_of_ne hx₂ with hneg | hpos
  · have hn : HyperboloidModel.lorentz (-x) (-x) = -1 := by
      rw [← neg_one_smul ℝ x, HyperboloidModel.lorentz_smul_left,
        HyperboloidModel.lorentz_smul_right, show HyperboloidModel.lorentz x x = -1 from hx]
      norm_num
    let p : Hyperboloid n := ⟨-x, by simpa only [HyperboloidModel.lorentz, one_pow] using hn, neg_pos.mpr hneg⟩
    refine ⟨p, e, ?_, he₁, ?_⟩
    · change HyperboloidModel.lorentz (-x) e = 0
      rw [← neg_one_smul ℝ x, HyperboloidModel.lorentz_smul_left,
        show HyperboloidModel.lorentz x e = 0 from he, mul_zero]
    · change Submodule.span ℝ ({x, e} : Set (Ambient n)) =
        Submodule.span ℝ ({-x, e} : Set (Ambient n))
      apply le_antisymm <;> rw [Submodule.span_le] <;> intro y hy
      · rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact Submodule.mem_span_pair.mpr ⟨-1, 0, by simp⟩
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ hy)
      · rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact Submodule.mem_span_pair.mpr ⟨-1, 0, by simp⟩
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ hy)
  · exact ⟨⟨x, by simpa only [lorentz, one_pow] using hx, hpos⟩, e, he, he₁, rfl⟩

set_option maxHeartbeats 1000000 in
theorem geodesicLine_iff : LorentzDistanceSpecs.geodesicLine_iffType := by
  intro n S g C hS hg hC L
  obtain ⟨c, hc, hs, _, hproj⟩ := hS
  have hcoord := HyperboloidModel.hyperboloid_coordinateAcceleration
    zero_lt_one S c hc hs hproj g hg C hC
  have htangent := HyperboloidModel.tangent_identification n 1 zero_lt_one S c hc hs hproj
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    let p := (γ 0).1
    let u := (γ 0).2
    let e := ambientDifferential S p u
    have he : lorentz p.val e = 0 := by
      change e ∈ tangentPlane p.val
      rw [← (htangent p).2]
      exact ⟨u, rfl⟩
    have hu : pairing g p u u = 1 := hγ.2.2 0 (mem_univ 0)
    have he₁ : lorentz e e = 1 := (hg p u u).symm.trans hu
    obtain ⟨q, _, _, huniq, hq⟩ :=
      HyperboloidModel.unit_global_geodesic zero_lt_one S c hc hs hproj g hg C hcoord p u hu
    have hgq : γ = q := huniq γ rfl hγ.2.1
    refine ⟨Submodule.span ℝ {p.val, e}, ⟨p.val, e, lorentz_self p, he, he₁, rfl⟩,
      range_eq_section p e he he₁ (fun t => (γ t).1) ?_⟩
    intro t
    simpa only [hgq, unitCurve, div_one, one_mul, e] using (hq t).1
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨p, e, he, he₁, rfl⟩ := future_basis W hW
    have heRange : e ∈ range (ambientDifferential S p) := by
      rw [(htangent p).2]
      exact he
    obtain ⟨u, hu⟩ := heRange
    have hu₁ : pairing g p u u = 1 := by rw [hg p u u, hu]; exact he₁
    obtain ⟨γ, _, hγ, _, hformula⟩ :=
      HyperboloidModel.unit_global_geodesic zero_lt_one S c hc hs hproj g hg C hcoord p u hu₁
    refine ⟨γ, ⟨hC, hγ, fun t _ => (hformula t).2.2⟩,
      (range_eq_section p e he he₁ (fun t => (γ t).1) ?_).symm⟩
    intro t
    simpa only [unitCurve, div_one, one_mul, hu] using (hformula t).1

private theorem exponential_surjective {n : ℕ}
    {S : SmoothManifold n .euclidean (Hyperboloid n)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}
    (hS : HasProjectionChart S) (hg : IsInducedHyperboloidMetric g) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (p : Hyperboloid n) :
    Function.Surjective (fiberExponential F p) := by
  let : ConnectedSpace (Hyperboloid n) := (HyperboloidModel.topology n 1 zero_lt_one).1
  intro q
  obtain ⟨v, hv, _⟩ := CompleteExponentialMinimizers.attaining_vectors g C hC F hF p
    (ModelPolarDomains.hyperbolic_exponential_domain zero_lt_one S g C hS hg hC F hF p) q
  exact ⟨v, hv⟩

theorem distance_eq : LorentzDistanceSpecs.distance_eqType := by
  intro n S g C hS hg hC p q
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  obtain ⟨v, rfl⟩ := exponential_surjective hS hg hC F hF p q
  have hd := ModelPolarDomains.hyperbolic_distance zero_lt_one S g C hS hg hC F hF p v
  have hr := ModelPolarDomains.hyperbolicRadius_exponential zero_lt_one S g C hS hg hC F hF p v
  simpa only [lengthDistance, ModelPolarDomains.hyperbolicRadius, one_pow, one_mul, div_one,
    lorentz] using hd.trans hr.symm

set_option maxHeartbeats 1000000 in
theorem radial_direction : LorentzDistanceSpecs.radial_directionType := by
  intro n p q hqp
  obtain ⟨S, ⟨c, hc, hs, ht, hproj, _⟩, g, hg, htangent, C, hC, _⟩ :=
    HyperboloidModel.induced_leviCivita n 1 zero_lt_one
  have hS : HasProjectionChart S := ⟨c, hc, hs, ht, hproj⟩
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  obtain ⟨v, hv⟩ := exponential_surjective hS hg hC F hF p q
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact hqp (hv.symm.trans (ExponentialNormalCoordinates.zero_section S C F hF p).2)
  have hvpos : 0 < tangentNorm g p v := lt_of_le_of_ne
    (SmoothMetrics.tangentNorm_nonneg g p v)
    (Ne.symm (mt (SmoothMetrics.tangentNorm_eq_zero_iff g p v).mp hv₀))
  have hr := ModelPolarDomains.hyperbolicRadius_exponential zero_lt_one S g C hS hg hC F hF p v
  rw [hv] at hr
  have hr' : Real.arcosh (-lorentz p.val q.val) = tangentNorm g p v := by
    simpa only [ModelPolarDomains.hyperbolicRadius, one_pow, div_one, one_mul, lorentz] using hr
  let u := (tangentNorm g p v)⁻¹ • v
  let e := ambientDifferential S p u
  have hu : tangentNorm g p u = 1 := by
    dsimp only [u]
    rw [SmoothMetrics.tangentNorm_smul, abs_inv, abs_of_pos hvpos,
      inv_mul_cancel₀ (ne_of_gt hvpos)]
  have hu₁ : pairing g p u u = 1 := by
    have h := SmoothMetrics.tangentNorm_sq g p u
    simpa only [hu, one_pow] using h.symm
  have he : lorentz p.val e = 0 := by
    change e ∈ tangentPlane p.val
    rw [← (htangent p).2]
    exact ⟨u, rfl⟩
  have hformula := ModelPolarDomains.hyperbolic_radial_formula
    zero_lt_one S g C hS hg hC F hF p v
  rw [hv] at hformula
  change 0 < Real.arcosh (-lorentz p.val q.val) ∧ _
  rw [hr']
  refine ⟨hvpos, e, ⟨he, (hg p u u).symm.trans hu₁, ?_⟩, ?_⟩
  · simpa only [unitCurve, div_one, one_mul] using hformula
  · intro e' he'
    have hq' := hformula
    change q.val = unitCurve 1 p.val e (tangentNorm g p v) at hq'
    simp only [unitCurve, div_one, one_mul] at hq'
    exact (smul_right_inj (ne_of_gt (Real.sinh_pos_iff.mpr hvpos))).mp
      (add_left_cancel (he'.2.2.symm.trans hq'))

end JointGeometry.LorentzDistance
