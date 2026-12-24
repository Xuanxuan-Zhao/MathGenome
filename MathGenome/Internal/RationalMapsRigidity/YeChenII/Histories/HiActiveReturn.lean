import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveReturn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndAccess
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOrbitAvoid
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveScales
open Set Filter MeasureTheory Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec
open HiActiveDefsSpec LimitSpec AngularSpec IndAccessSpec HiActiveReturnSpec
open private physical_holomorphic physical_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRotations
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private theorem localL1_subsequence (L : FreeUltrafilter) {f : ℕ → ℂ → ℂ}
    {U : Set ℂ} {ν : ℂ → ℂ} (hU : IsOpen U)
    (h : CoefficientTendstoLocallyL1 (freeFilter L) (fun _ => univ) f U ν) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      CoefficientTendstoLocallyL1 atTop (fun _ => univ) (f ∘ k) U ν := by
  obtain ⟨K, hmono, hK, hcofinal⟩ := cofinalCompactExhaustion U hU
  have htest (j : ℕ) : ∀ᶠ n in freeFilter L,
      IntegrableOn (f n) (K j) planeArea ∧
      (∫ z in K j, ‖f n z - ν z‖ ∂planeArea) < 1 / ((j : ℝ) + 1) := by
    obtain ⟨_, hi, hlim⟩ := h.2 (K j) (hK j).1 (hK j).2
    exact hi.and (hlim.eventually_lt_const (by positivity))
  obtain ⟨k, hk, hpass⟩ := subsequenceTests L _ htest
  refine ⟨k, hk, fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, ?_⟩
  intro C hC hCU
  obtain ⟨j, hj⟩ := hcofinal C hC hCU
  refine ⟨(h.2 C hC hCU).1, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop j] with n hn
    exact (hpass n j hn).1.mono_set hj
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun _ => ha.trans_le (integral_nonneg fun _ => norm_nonneg _)
    · intro a ha
      have hsmall := (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 a ha
      filter_upwards [eventually_ge_atTop j, hsmall] with n hn hsmalln
      have hsub : C ⊆ K n := hj.trans (hmono hn)
      have hInt := ((hpass n n le_rfl).1.sub (h.2 (K n) (hK n).1 (hK n).2).1).norm
      exact (setIntegral_mono_set hInt (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall hsub)).trans_lt ((hpass n n le_rfl).2.trans hsmalln)

private theorem restrict_regular_limit {f : ℕ → ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hVU : V ⊆ U) (ν : PlaneCoefficient U)
    (hreg : PlaneCoefficientRegular ν)
    (hlim : CoefficientTendstoLocallyL1 atTop (fun _ => univ) f U ν) :
    ∃ η : PlaneCoefficient V, PlaneCoefficientRegular η ∧
      CoefficientTendstoLocallyL1 atTop (fun _ => univ) f V η := by
  let hmeas := ν.aestronglyMeasurable.mono_measure (Measure.restrict_mono hVU le_rfl)
  let η : PlaneCoefficient V := AEEqFun.mk (ν : ℂ → ℂ) hmeas
  have hη : (η : ℂ → ℂ) =ᵐ[planeArea.restrict V] (ν : ℂ → ℂ) :=
    AEEqFun.coeFn_mk _ _
  refine ⟨η, ⟨hV, ?_⟩, fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, ?_⟩
  · intro z hz
    obtain ⟨W, g, u, hzW, hWU, hg, heq⟩ := hreg.2 z (hVU hz)
    have hWV : IsOpen (W ∩ V) := hg.1.1.inter hV
    refine ⟨W ∩ V, g, u, ⟨hzW, hz⟩, inter_subset_right, ?_, ?_⟩
    · exact ⟨⟨hWV, fun x hx => hg.1.2 x hx.1⟩, hg.2.mono inter_subset_left⟩
    · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_right hη)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left heq)
  · intro C hC hCV
    obtain ⟨hν, hf, hconv⟩ := hlim.2 C hC (hCV.trans hVU)
    have heq : (η : ℂ → ℂ) =ᵐ[planeArea.restrict C] (ν : ℂ → ℂ) :=
      ae_restrict_of_ae_restrict_of_subset hCV hη
    refine ⟨hν.congr (Filter.EventuallyEq.symm heq), hf, hconv.congr fun n => ?_⟩
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    rw [hz]

private theorem angular_patches {μ : SphereCoefficient univ} {z : S}
    (hang : ∀ (L : FreeUltrafilter) (c : SphereCoordinate) (u : UnitPhase) (t : ℕ → ℝ),
      z ∈ (sphereCoordinate c).source →
      (∀ᶠ n in freeFilter L, 0 < t n) → Tendsto t (freeFilter L) (𝓝 0) →
      AngularSingularity (freeFilter L) (fun _ => univ)
        (fun n => planeSphereBeltramiPull (A c u z (t n)) μ) 0) :
    HasPatchesAtEveryScale μ z := by
  intro c u hz t ht htlim
  obtain ⟨L⟩ := freeUltrafilterExists
  obtain ⟨θ, hθ, _, ν, _, _, hreg, _, hlim⟩ :=
    hang L c u t hz (Eventually.of_forall ht) (htlim.mono_left L.property)
  let U := disk (0 : ℂ) θ \ {(0 : ℂ)}
  have hU : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨k, hk, hsub⟩ := localL1_subsequence L hU
    (show CoefficientTendstoLocallyL1 (freeFilter L) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (A c u z (t n)) μ) U ν from
        ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _,
          fun K hK hKU => hlim.2 K hK (hKU.trans sdiff_subset)⟩)
  refine ⟨k, hk, ?_⟩
  intro r hr
  let a : ℝ := min θ r / 2
  have ha : 0 < a := half_pos (lt_min hθ hr)
  have haθ : a < θ := (half_lt_self (lt_min hθ hr)).trans_le (min_le_left ..)
  have har : a < r := (half_lt_self (lt_min hθ hr)).trans_le (min_le_right ..)
  have ha_mem : (a : ℂ) ∈ U ∩ disk 0 r := by
    have hnorm : dist (a : ℂ) 0 = a := by simp [Complex.norm_real, abs_of_pos ha]
    exact ⟨⟨by change dist (a : ℂ) 0 < θ; rwa [hnorm],
      fun h => ha.ne' (by exact_mod_cast (show (a : ℂ) = 0 from h))⟩,
      by change dist (a : ℂ) 0 < r; rwa [hnorm]⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp (hU.inter Metric.isOpen_ball) (a : ℂ) ha_mem
  let V := disk (a : ℂ) ρ
  obtain ⟨η, hη, hlimη⟩ := restrict_regular_limit (V := V) Metric.isOpen_ball
    (hρsub.trans inter_subset_left) ν hreg hsub
  refine ⟨V, hρsub.trans inter_subset_right, ⟨a, ρ, hρ, rfl⟩, ?_, η, hη, hlimη⟩
  exact Eventually.of_forall fun n =>
    ⟨⟨physical_holomorphic c u z (t (k n)),
      (physical_injective c u z (ht (k n))).injOn⟩, mapsTo_univ _ _⟩

private theorem some_sphere_coordinate (p : S) :
    ∃ c : SphereCoordinate, p ∈ (sphereCoordinate c).source := by
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨.reciprocal, (OnePoint.coe_ne_infty (0 : ℂ)).symm⟩
  | coe w => exact ⟨.finite, OnePoint.coe_ne_infty w⟩

theorem hi_active_return_conditional
    (scales : HiActiveScalesSpec.hi_active_scales_type) : hi_active_return_type := by
  intro d hd f μ xStar kStar vStar H hμ hμne hnoreg hx hleb hv havoid hH p hp
  obtain ⟨he, hconstant⟩ :=
    (scales hd f μ xStar kStar vStar H hμ hμne hnoreg hx hleb hv havoid hH).2 p hp
  have hang : ∀ (L : FreeUltrafilter) (k : SphereCoordinate) (u : UnitPhase) (t : ℕ → ℝ),
      f.val p ∈ (sphereCoordinate k).source →
      (∀ᶠ n in freeFilter L, 0 < t n) → Tendsto t (freeFilter L) (𝓝 0) →
      AngularSingularity (freeFilter L) (fun _ => univ)
        (fun n => planeSphereBeltramiPull (A k u (f.val p) (t n)) μ) 0 := by
    intro L k u t hchart ht htt
    let s : ℕ → ℝ := fun n => √(t n)
    have hs : ∀ᶠ n in freeFilter L, 0 < s n := ht.mono fun _ hn => Real.sqrt_pos.2 hn
    have hst : Tendsto s (freeFilter L) (𝓝 0) := by
      simpa [s, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp htt
    obtain ⟨c, hc⟩ := some_sphere_coordinate p
    obtain ⟨ω, hω⟩ := hconstant L c u s hc hs hst
    have hreg : NormalizedRegularLimit (freeFilter L) c u p s μ 1 := by
      refine ⟨hc, hs, zero_lt_one, ω, id, ?_, rfl, deriv_id 0, ?_⟩
      · exact ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩, injective_id.injOn⟩
      · have heq : CoefficientSpec.planeBeltramiPull id (fun _ => (ω : ℂ)) = fun _ => (ω : ℂ) := by
          funext z
          simp [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue]
        rw [heq]
        exact ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _,
          fun K hK _ => hω.2 K hK (subset_univ _)⟩
    have hcritical : 1 < DegreeDefsSpec.localDegree f.val p := he.symm ▸ Nat.one_lt_two
    apply trAngular_critical_value L.val hμ hcritical hst hreg hchart
    refine ⟨1, 1, zero_lt_one, ht.mono fun n hn => ?_⟩
    simp [s, Real.sq_sqrt hn.le]
  have hpatch := angular_patches hang
  refine ⟨hang, hpatch, ?_⟩
  have hdisj : Disjoint (forwardOrbit f xStar) (criticalSet univ f.val) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact (havoid n).1
  obtain ⟨hKcompact, hKmap, hKJulia, _⟩ := orbitAvoid hd f xStar hx hdisj
  have hvK := hKmap hp.1
  have hclose := inductionAccess f hd μ hμ hμne hnoreg (f.val p) (hKJulia hvK) hpatch
  let P := closure (range (fun n => ratIterate f (n + 1) p))
  have hPK : P ⊆ orbitOmegaLimit f xStar := by
    apply closure_minimal _ hKcompact.isClosed
    rintro _ ⟨n, rfl⟩
    exact hKmap.iterate (n + 1) hp.1
  by_contra! hmiss
  have hdj : Disjoint P (criticalSet univ f.val) :=
    disjoint_left.mpr fun q hq hcrit => hmiss q ⟨hPK hq, hcrit⟩ hq
  have hcritClosed : IsClosed (criticalSet univ f.val) := by
    obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
    have heq : (↑C : Set S) = criticalSet univ f.val := Set.ext hC
    rw [← heq]
    exact C.finite_toSet.isClosed
  let _ : MetricSpace S := sphericalSpace
  obtain ⟨δ, hδ, hsep⟩ := Metric.exists_pos_forall_lt_edist
    (isClosed_closure.isCompact (s := P)) hcritClosed hdj
  obtain ⟨j, q, hq, hnear⟩ := hclose (δ : ℝ) hδ
  have hstep : ratIterate f j (f.val p) = ratIterate f (j + 1) p :=
    (iterate_succ_apply f.val j p).symm
  have hy : ratIterate f j (f.val p) ∈ P := by
    rw [hstep]
    exact subset_closure (mem_range_self j)
  have hlower : (δ : ℝ) ≤ sphericalDist (ratIterate f j (f.val p)) q := by
    rw [← sphericalSpace_dist, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top _ _) (hsep _ hy _ hq).le
  exact (not_lt_of_ge hlower) hnear

end YeChenII

theorem _root_.«YeChenII».«hi_active_return» : _root_.«YeChenII».«HiActiveReturnSpec».«hi_active_return_type» :=
  @_root_.«YeChenII».«hi_active_return_conditional» (@_root_.«YeChenII».«hi_active_scales»)
