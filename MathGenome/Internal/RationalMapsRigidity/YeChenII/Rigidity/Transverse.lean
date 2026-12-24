import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Transverse
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRank
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRecorddefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamGeneric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Tangent

noncomputable section

open Set Filter Metric
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec (S)
open DegreeDefsSpec (degreeCoordinate)
open private coordinate_open coordinate_inverse_continuous degreeCoordinate_source
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

local instance (d : ℕ) : TopologicalSpace (RatdefsSpec.Rat d) := RatdefsSpec.ratTopology d

private theorem exists_generic_in_ball {d : ℕ} {B : ClBallSpec.ParameterBall d}
    {a : ParameterSpace (2 * d + 1)} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ball a ρ ⊆ ClParamdefsSpec.rationalChartDomain B.chart) :
    ∃ u : ClParamdefsSpec.rationalChartDomain B.chart,
      u.val ∈ ball a ρ ∧
        ClHyperSpec.Generic (ClParamdefsSpec.ratInCoefficientChart
          (by have := B.degree_ge_two; omega) B.chart u) := by
  let e := ClParamdefsSpec.ratInCoefficientChart (by have := B.degree_ge_two; omega) B.chart
  have he : Topology.IsOpenEmbedding e := (rat_coefficient_charts B.degree_ge_two).2.1 B.chart
  let U : Set (ClParamdefsSpec.rationalChartDomain B.chart) := Subtype.val ⁻¹' ball a ρ
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have ha : a ∈ ball a ρ := mem_ball_self hρ
  have hne : U.Nonempty := ⟨⟨a, hsub ha⟩, ha⟩
  obtain ⟨f, ⟨u, hu, rfl⟩, hf⟩ := (generic_dense_gdelta B.degree_ge_two).1.inter_open_nonempty
    (e '' U) (he.isOpenMap U hU) (hne.image e)
  exact ⟨u, hu, hf⟩

/-- Total evaluation in a coefficient chart, used only locally at admissible parameters. -/
private def chartEvaluation {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    (b : ParameterSpace (2 * d + 1)) (p : S) : S := by
  classical
  exact if hb : b ∈ ClParamdefsSpec.rationalChartDomain i then
    (ClParamdefsSpec.ratInCoefficientChart hd i ⟨b, hb⟩).val p else DiskSpec.sphereInfty

private theorem chartEvaluation_apply {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    (b : ClParamdefsSpec.rationalChartDomain i) (p : S) :
    chartEvaluation hd i b.val p = (ClParamdefsSpec.ratInCoefficientChart hd i b).val p := by
  simp [chartEvaluation, b.property]

private theorem chartEvaluation_regular {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    {b : ParameterSpace (2 * d + 1)} (hb : b ∈ ClParamdefsSpec.rationalChartDomain i)
    (p : S) :
    ContinuousAt (fun u => chartEvaluation hd i u p) b ∧
      ∀ c : SphereCoordinate, chartEvaluation hd i b p ∈ (sphereCoordinate c).source →
        DifferentiableAt ℂ (fun u => sphereCoordinate c (chartEvaluation hd i u p)) b := by
  let c := degreeCoordinate p
  let z := sphereCoordinate c p
  let L : ParameterSpace (2 * d + 1) → ParameterSpace (2 * d + 1) × ℂ := fun u => (u, z)
  have hL : Differentiable ℂ L := by dsimp [L]; fun_prop
  have hpinv : (sphereCoordinate c).symm z = p :=
    (sphereCoordinate c).left_inv (degreeCoordinate_source p)
  obtain ⟨G, hG, hlocal⟩ := ratIterate_jointHolomorphic hd i 1 c
  obtain ⟨j, V, hVo, hbV, hsub, htarget, hdiff⟩ :=
    hlocal (L b) ⟨hb, (sphereCoordinate c).map_source (degreeCoordinate_source p)⟩
  have hneigh : ∀ᶠ u in 𝓝 b, L u ∈ V :=
    hL.continuous.continuousAt (hVo.mem_nhds hbV)
  have heq : (fun u => chartEvaluation hd i u p) =ᶠ[𝓝 b] G ∘ L := by
    filter_upwards [hneigh] with u hu
    have hu' := (hsub hu).1
    rw [Function.comp_apply, hG ⟨u, hu'⟩ z, hpinv,
      chartEvaluation_apply hd i ⟨u, hu'⟩ p]
    simp [RatdefsSpec.ratIterate]
  have hj : ∀ᶠ u in 𝓝 b, chartEvaluation hd i u p ∈ (sphereCoordinate j).source := by
    filter_upwards [hneigh, heq] with u hu he
    rw [he]
    exact htarget hu
  have hdiffj : DifferentiableAt ℂ (fun u => sphereCoordinate j (chartEvaluation hd i u p)) b :=
    (((hdiff (L b) hbV).differentiableAt (hVo.mem_nhds hbV)).comp b
      (hL b)).congr_of_eventuallyEq (heq.fun_comp (sphereCoordinate j))
  constructor
  · apply ((coordinate_inverse_continuous j).continuousAt.comp hdiffj.continuousAt).congr_of_eventuallyEq
    filter_upwards [hj] with u hu
    exact ((sphereCoordinate j).left_inv hu).symm
  · intro k hk
    have htrans := (D12Complex.sphereCoordinate_transition j k _ hj.self_of_nhds hk).differentiableAt
    apply (htrans.comp b hdiffj).congr_of_eventuallyEq
    filter_upwards [hj] with u hu
    exact (congrArg (sphereCoordinate k) ((sphereCoordinate j).left_inv hu)).symm

private theorem chartFamily_holomorphic {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    {γ : ℂ → ParameterSpace (2 * d + 1)} {U : Set ℂ} (hU : IsOpen U)
    (hγ : DifferentiableOn ℂ γ U) (hmap : MapsTo γ U (ClParamdefsSpec.rationalChartDomain i))
    {t : ℂ} (ht : t ∈ U) (p : S) :
    D12Complex.PlaneSphereHolomorphicAt (fun s => chartEvaluation hd i (γ s) p) t := by
  let F := fun s => chartEvaluation hd i (γ s) p
  have hcont : ContinuousAt F t :=
    (chartEvaluation_regular hd i (hmap ht) p).1.comp
      ((hγ t ht).differentiableAt (hU.mem_nhds ht)).continuousAt
  let c := degreeCoordinate (F t)
  have hc := degreeCoordinate_source (F t)
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ U ∧ F s ∈ (sphereCoordinate c).source := by
    filter_upwards [hU.mem_nhds ht, hcont ((coordinate_open c).mem_nhds hc)] with s hs hFs
    exact ⟨hs, hFs⟩
  obtain ⟨V, hV, hVo, htV⟩ := _root_.eventually_nhds_iff.mp hnear
  refine ⟨hcont, c, hc, V, htV, hVo, ?_⟩
  intro s hs
  exact ((chartEvaluation_regular hd i (hmap (hV s hs).1) p).2 c (hV s hs).2).comp s
    ((hγ s (hV s hs).1).differentiableAt (hU.mem_nhds (hV s hs).1))

private theorem exists_transverse_direction {f : S → S} {d : ℕ}
    (K : Submodule ℂ (ParameterSpace (2 * d + 1)))
    (E : ParameterSpace (2 * d + 1) ≃ₗ[ℂ] ClSectionSpec.holomorphicSections f)
    (hdim : 3 < Module.finrank ℂ K) :
    ∃ v : K, (E v.val).val ∉ ClSectionSpec.infinitesimalConjugacyDirections f := by
  by_contra! h
  let L := ((ClSectionSpec.holomorphicSections f).subtype.comp E.toLinearMap).comp K.subtype
  let J := L.codRestrict (ClSectionSpec.infinitesimalConjugacyDirections f) h
  have hinj : Function.Injective J := by
    intro v w hvw
    have hval := congrArg (fun z : ClSectionSpec.infinitesimalConjugacyDirections f => z.val) hvw
    exact Subtype.ext (E.injective (Subtype.ext hval))
  let := holomorphic_vector_fields_finrank.1
  let : Module.Finite ℂ (ClSectionSpec.infinitesimalConjugacyDirections f) :=
    inferInstanceAs (Module.Finite ℂ (ClSectionSpec.holomorphicVectorFields.map
      (ClSectionSpec.infinitesimalConjugacy f)))
  exact (not_lt_of_ge ((LinearMap.finrank_le_finrank_of_injective hinj).trans
    (infinitesimal_conjugacy_finrank_le f))) hdim

theorem transverseBasinDisk : TransverseSpec.transverseBasinDisk_type := by
  intro d B R _ hP hcard
  let C := R.toBasinCoordinates
  obtain ⟨a, ρ, r, hρ, hsub, hr, hmax, hrank⟩ := holomorphicMaxRankBall C.radius_pos hP
  have hchart : C.domain ⊆ ClParamdefsSpec.rationalChartDomain B.chart :=
    C.subset_ball.trans B.ball_subset_chart
  obtain ⟨u, hu, hg⟩ := exists_generic_in_ball (B := B) hρ (hsub.trans hchart)
  let base : C.domain := ⟨u.val, hsub hu⟩
  have hbase : ClHyperSpec.Generic (C.rat base) := hg
  have hrk : r ≤ B.attracted.card := by
    simpa [Module.finrank_pi, hcard] using hr
  have hgt : 3 < 2 * d + 1 - B.attracted.card := by
    have := B.attracted_lt
    have := B.degree_ge_two
    omega
  have hle : 2 * d + 1 - B.attracted.card ≤ 2 * d + 1 - r := Nat.sub_le_sub_left hrk _
  obtain ⟨hdim, e, he, hsube, hde, hdei, hlevel, _, hdisks⟩ :=
    holomorphicRankLevel isOpen_ball hu (hP.mono hsub) hrank
  rw [finrank_euclideanSpace_fin] at hdim
  obtain ⟨E, _, hlines⟩ := coefficient_chart_tangents B.degree_ge_two B.chart u
  obtain ⟨v, hv⟩ := exists_transverse_direction _ E (by rw [hdim]; exact hgt.trans_le hle)
  obtain ⟨ε, γ, hε, hzero, hdγ, hmap, hconst, hvel⟩ := hdisks v.val v.property
  let disk : ClRecorddefsSpec.ConstantBasinDataDisk R base :=
    ⟨ε, hε, γ, (fun _ hs => hsub (hsube (hmap hs))), hdγ, hzero, hbase, fun s hs =>
      (hconst s hs).trans (by
        change R.data base.val = R.dataAt base
        unfold ClRecorddefsSpec.BasinRecords.data
        rw [dite_eq_left base.property])⟩
  let hd : 1 ≤ d := by have := B.degree_ge_two; omega
  let F := fun s => chartEvaluation hd B.chart (γ s)
  have hF (s : ℂ) (hs : s ∈ ball 0 ε) :
      F s = (C.rat ⟨disk.parameter s, disk.mapsTo hs⟩).val :=
    funext (chartEvaluation_apply hd B.chart ⟨γ s, hchart (disk.mapsTo hs)⟩)
  have hF0 : F 0 = (C.rat base).val := by
    change chartEvaluation hd B.chart (γ 0) = _
    rw [hzero]
    exact funext (chartEvaluation_apply hd B.chart u)
  obtain ⟨η, hη, β, G, hβ, _, _, hG, _, hG0, hGderiv⟩ :=
    hlines (E v.val) univ univ_mem
  have hβvel : HasDerivAt β v.val 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v.val).const_add u.val
    simpa only [show β = (fun s : ℂ => u.val + s • v.val) by
      funext s; rw [hβ, E.symm_apply_apply], id_eq, one_smul] using h
  have hGeq : ∀ᶠ s in 𝓝 (0 : ℂ), G s = chartEvaluation hd B.chart (β s) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη)] with s hs
    obtain ⟨hs', hsG⟩ := hG ⟨s, hs⟩
    exact hsG.trans (funext (chartEvaluation_apply hd B.chart ⟨β s, hs'⟩)).symm
  have hvelF : ClSectionSpec.familyDerivative F 0 = (E v.val).val := by
    funext p
    let c := degreeCoordinate ((C.rat base).val p)
    let P := fun b => sphereCoordinate c (chartEvaluation hd B.chart b p)
    have hPu : DifferentiableAt ℂ P u.val :=
      (chartEvaluation_regular hd B.chart u.property p).2 c (by
        rw [chartEvaluation_apply hd B.chart u p]
        exact degreeCoordinate_source ((C.rat base).val p))
    have hγ' : HasDerivAt (P ∘ γ) (fderiv ℂ P u.val v.val) 0 :=
      (hPu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hvel hzero.symm)
    have hβ' : HasDerivAt (P ∘ β) (fderiv ℂ P u.val v.val) 0 :=
      (hPu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hβvel (by simp [hβ]))
    rw [← hGderiv p]
    simp only [ClSectionSpec.familyDerivative, hF0, hG0]
    change deriv (P ∘ γ) 0 = deriv (fun s => sphereCoordinate c (G s p)) 0
    have hscalar : (fun s => sphereCoordinate c (G s p)) =ᶠ[𝓝 0] P ∘ β :=
      Filter.EventuallyEq.fun_comp hGeq (fun f => sphereCoordinate c (f p))
    rw [hγ'.deriv, hscalar.deriv_eq, hβ'.deriv]
  refine ⟨a, ρ, r, hρ, hsub, hmax, hrank, base, hu, hbase, hdim, hle, hgt, e, he,
    hsube, hde, hdei, hlevel, disk, F, hmap, hF, ?_, hF0, ?_, ?_⟩
  · exact fun t ht p => chartFamily_holomorphic hd B.chart isOpen_ball hdγ
      (fun _ hs => hchart (disk.mapsTo hs)) ht p
  · rw [hvelF]
    exact (E v.val).property
  · rw [hvelF]
    exact hv

end YeChenII
