import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LevelTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ChartDifferential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_COAREA

open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal
namespace A056

theorem finitePatch : LevelTangentSpec.finitePatch := by
  intro m q hq hqm A f L hb hl
  have h := slicing_bound hq (m-q) hl
  rw [Nat.add_sub_of_le hqm, H_eq_euclideanVolume] at h
  have ht := h.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.div_ne_top
      (ENNReal.mul_ne_top (ω_lt_top q).ne (ω_lt_top _).ne) (ω_pos m).ne')
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (hb.measure_lt_top.ne)))
  simp only [upperIntegral, iInf_lt_iff] at ht
  obtain ⟨g, hg, hle, hfin⟩ := ht
  have hh : ∀ᵐ y ∂lebesgueVolume q, H (↑(m-q) : ℝ) (fiber A f y) < ∞ := by
    filter_upwards [ae_lt_top hg hfin.ne] with y hy using lt_of_le_of_lt (hle y) hy
  exact hh

namespace LevelProof
variable {m q d : ℕ} {S U : Set (E m)} {x : E m} {f : E m → E q}

/-- Compose with a right inverse followed by normal projection. The resulting
derivative is the normal projection, while the composition is constant on the fiber. -/
lemma secants (hf : DifferentiableAt ℝ f x) (hs : Function.Surjective (fderiv ℝ f x))
    {P : G m d} (hp : planeSubspace P = (fderiv ℝ f x).ker)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ z in 𝓝 x, f z = f x → z ∈ X x P a ∪ {x} := by
  let A := fderiv ℝ f x
  obtain ⟨B, hB⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let C := (perpProj P).comp B.toContinuousLinearMap
  have he : C.comp A = perpProj P := by
    ext1 v
    have h : v - B (A v) ∈ planeSubspace P := by
      rw [hp]
      change A (v - B (A v)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hB (A v)).symm
    have hz : perpProj P (v - B (A v)) = 0 := by
      simp only [perpProj, sub_apply, one_apply_eq_self,
        sub_eq_zero, plane_projection P, Submodule.starProjection_eq_self_iff.mpr h]
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  have hd : HasFDerivAt (C ∘ f) (perpProj P) x := he ▸
    C.hasFDerivAt.comp x hf.hasFDerivAt
  filter_upwards [hd.isLittleO.def (half_pos ha)] with z hz h
  by_cases e : z = x
  · exact Or.inr e
  simp only [Function.comp_apply, h, sub_self, zero_sub, norm_neg] at hz
  exact Or.inl ⟨e, hz.trans_lt (mul_lt_mul_of_pos_right (half_lt_self ha)
    (norm_sub_pos_iff.mpr e))⟩

lemma local_iff {V : Set (E m)} (hv : V ∈ 𝓝 x) (P : G m d) :
    HasApproxTangent (S ∩ V) x P ↔ HasApproxTangent S x P := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hv
  have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), (S ∩ V) ∩ ball x r = S ∩ ball x r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
    rw [inter_assoc, inter_eq_self_of_subset_right ((ball_subset_ball
      (show r < δ from hr).le).trans hb)]
  have he : setUpperDensity d (S ∩ V) x = setUpperDensity d S x := by
    apply limsup_congr
    filter_upwards [e] with r hr
    simp only [setDensityRatio, hr]
  unfold HasApproxTangent
  rw [he]
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun _ => ?_
  apply tendsto_congr'
  filter_upwards [e] with r hr
  rw [hr]

open private rectSubset from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY

/-- Use the flat blow-up consequence on finite windows, then use locality of the cone test. -/
lemma unique_local (hd : 1 ≤ d) (hdm : d ≤ m) (hr : CountablyRectifiable d S)
    (hl : ∀ x ∈ U, ∃ V ∈ 𝓝 x, H d (S ∩ V) < ∞) :
    ∀ᵐ x ∂H d, x ∈ U → x ∈ S → ∃! P : G m d, HasApproxTangent S x P := by
  let p := fun T : Set (E m) =>
    ∀ᵐ x ∂H d, x ∈ T → x ∈ S → ∃! P : G m d, HasApproxTangent S x P
  apply (HereditarilyLindelofSpace.isLindelof U).induction_on (p := p)
  · intro A B hab hb
    filter_upwards [hb] with x hx h using hx (hab h)
  · intro C hc hC
    filter_upwards [(ae_ball_iff hc).mpr hC] with x hx h
    obtain ⟨T,ht,hm⟩ := mem_sUnion.mp h
    exact hx T ht hm
  · intro z hz
    obtain ⟨V,hv,hfin⟩ := hl z hz
    have : IsFiniteMeasure ((H d).restrict (S ∩ V)) := isFiniteMeasure_restrict.mpr hfin.ne
    refine ⟨interior V, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hv), ?_⟩
    filter_upwards [ae_uniqueApproxTangent hd hdm
      (rectSubset (inter_subset_left (t := V)) hr) inferInstance] with x hx hi hs
    obtain ⟨P,hp,hu⟩ := hx ⟨hs, interior_subset hi⟩
    have hvx := mem_interior_iff_mem_nhds.mp hi
    exact ⟨P,(local_iff hvx _).mp hp, fun Q hQ => hu Q ((local_iff hvx _).mpr hQ)⟩

/-- A countable subcover makes the exceptional set independent of the domain point. -/
lemma local_mass (hq : 1 ≤ q) (hqm : q ≤ m) (ho : IsOpen U) (hf : LocallyLipschitzOn U f) :
    ∀ᵐ y ∂euclideanVolume q, ∀ x ∈ U,
      ∃ V ∈ 𝓝 x, H (↑(m-q) : ℝ) (fiber U f y ∩ V) < ∞ := by
  let p := fun T : Set (E m) => ∀ᵐ y ∂euclideanVolume q, ∀ x ∈ T,
    ∃ V ∈ 𝓝 x, H (↑(m-q) : ℝ) (fiber U f y ∩ V) < ∞
  apply (HereditarilyLindelofSpace.isLindelof U).induction_on (p := p)
  · intro A B hab hb
    filter_upwards [hb] with y hy x h using hy x (hab h)
  · intro C hc hC
    filter_upwards [(ae_ball_iff hc).mpr hC] with y hy x h
    obtain ⟨T,ht,hm⟩ := mem_sUnion.mp h
    exact hy T ht x hm
  · intro x hx
    obtain ⟨L,V,hv,hl⟩ := hf hx
    rw [ho.nhdsWithin_eq hx] at hv
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ?_⟩
    filter_upwards [finitePatch hq hqm isBounded_ball (hl.mono hb)] with y hy z hz
    exact ⟨ball x r, isOpen_ball.mem_nhds hz,
      lt_of_le_of_lt (measure_mono (s := fiber U f y ∩ ball x r) (t := fiber (ball x r) f y) fun _ hw => ⟨hw.2,hw.1.2⟩) hy⟩

lemma kernel_tangent {y : E q} (hx : x ∈ fiber U f y)
    (hf : DifferentiableAt ℝ f x) (hs : Function.Surjective (fderiv ℝ f x))
    (hd : Module.finrank ℝ (fderiv ℝ f x).ker = d)
    (hu : 1 ≤ d → ∃! P : G m d, HasApproxTangent (fiber U f y) x P) :
    ∃ P : G m d, HasApproxTangent (fiber U f y) x P ∧
      planeSubspace P = (fderiv ℝ f x).ker ∧
      ∀ Q : G m d, HasApproxTangent (fiber U f y) x Q → Q = P := by
  cases d with
  | zero =>
    let P := HasApproxTangent.zeroPlane m
    have hb (Q : G m 0) : planeSubspace Q = ⊥ := Submodule.finrank_eq_zero.mp Q.property.2
    have hp : planeSubspace P = (fderiv ℝ f x).ker :=
      (hb P).trans (Submodule.finrank_eq_zero.mp hd).symm
    refine ⟨P, ?_, hp, fun Q _ => Subtype.ext ?_⟩
    · obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (secants hf hs hp one_pos)
      apply hasApproxTangent_isolated hr
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hx,mem_ball_self hr⟩)
      intro z hz
      rcases h hz.2 (hz.1.2.trans hx.2.symm) with he|he
      · have hh := he.2
        rw [perpProj, plane_projection P, hb P] at hh
        simp at hh
      · exact he
    · rw [plane_projection Q, plane_projection P, hb Q, hb P]
  | succ d =>
    obtain ⟨P,hp⟩ := plane_exists _ hd
    obtain ⟨T,ht,ht'⟩ := hu (Nat.succ_pos _)
    have h : HasApproxTangent (fiber U f y) x P := by
      refine ⟨ht.1, fun a ha => ?_⟩
      obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (secants hf hs hp ha)
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
      have sub : fiber U f y ∩ ball x r ⊆ X x P a ∪ {x} := fun z hz =>
        hb (ball_subset_ball (show r < δ from hr).le hz.2) (hz.1.2.trans hx.2.symm)
      rw [Set.sdiff_eq_empty.mpr sub,measure_empty,mul_zero]
    exact ⟨P,h,hp, fun Q hQ => (ht' Q hQ).trans (ht' P h).symm⟩

end LevelProof

open LevelProof

theorem levelTangent : LevelTangentSpec.levelTangent := by
  intro m q hq hqm U f ho hf
  filter_upwards [(coarea hq hqm ho hf).2.1, criticalSlices hq hqm ho hf,
    local_mass hq hqm ho hf] with y hr hc hl
  obtain ⟨D,p,hp,_,hz⟩ := hr
  have hrect : CountablyRectifiable (m-q) (fiber U f y) :=
    ⟨D,p,fun i => ⟨2,hp i⟩,hz⟩
  refine ⟨hrect,hl,?_⟩
  have hm : MeasurableSet (fiber U f y) := by
    have h := ho.measurableSet.diff (hf.continuousOn.isOpen_inter_preimage ho
      (isClosed_singleton (x := y)).isOpen_compl).measurableSet
    convert h using 1
    ext z
    simp [fiber]
  apply (ae_restrict_iff' hm).mpr
  have hu : ∀ᵐ x ∂H (↑(m-q) : ℝ), 1 ≤ m-q → x ∈ U → x ∈ fiber U f y →
      ∃! P : G m (m-q), HasApproxTangent (fiber U f y) x P :=
    ae_all_iff.mpr fun hd => unique_local hd (Nat.sub_le _ _) hrect hl
  filter_upwards [hu, measure_eq_zero_iff_ae_notMem.mp hc.2,
    measure_eq_zero_iff_ae_notMem.mp hc.1] with x ht hd hs hx
  have hdx : DifferentiableAt ℝ f x := by
    by_contra h
    exact hd ⟨⟨hx.1,h⟩,hx.2⟩
  have hsx : Function.Surjective (fderiv ℝ f x) := by
    by_contra h
    exact hs ⟨⟨hx.1,hdx,h⟩,hx.2⟩
  refine ⟨hdx,hsx,kernel_tangent hx hdx hsx ?_ (fun h => ht h hx.1 hx)⟩
  have t := (fderiv ℝ f x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsx, finrank_top, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at t
  change Module.finrank ℝ (fderiv ℝ f x).toLinearMap.ker = m-q
  omega

end A056
