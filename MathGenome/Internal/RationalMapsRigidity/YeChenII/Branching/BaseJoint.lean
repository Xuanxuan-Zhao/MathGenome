import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.BaseJoint
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Isolate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolatedMin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolatedShrink

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Isolate
open Set Filter Metric Function
open scoped Topology
open D12Complex (sphereCoordinate)
open D12Complex.Mobius

noncomputable section

namespace YeChenII

open BaseJointSpec IsolationSpec LimitSpec
open private physical_hol physical_zero physical_deriv iterate_hol coord_hol coord_eq
  strict_prefix uniform_round_return transfer_compact_identity from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolatedMin
open private physicalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

theorem baseJoint_conditional (isolate : IsolateSpec.isolateJoint_type) :
    baseJoint_type := by
  intro d f outer inner h P M R r δ H
  obtain ⟨_, _, _, _, ⟨c, phase, R', δ', Hnorm⟩⟩ :=
    IsolatedShrink.jointShrink d f outer inner h P M R r δ H
  obtain ⟨t, c', phase', y', s', R'', δ'', _, Hmin, _, Htransfer⟩ :=
    isolatedMinJoint d f outer inner h c phase (fun a => P a 0)
      (fun a => planeSphericalDeriv (P a) 0) R' δ' Hnorm
  obtain ⟨_, _, ⟨_, _, hcharts, _⟩, hscale, _⟩ := Hnorm
  refine ⟨hscale, c, phase, hcharts.mono (fun _ ha => ⟨ha.1, ha.2.1⟩), ?_⟩
  exact Htransfer (isolate d f outer inner h c' phase' y' s' R'' δ'' Hmin)

private theorem similarity_holomorphic (C : Coefficients) (hC : Regular C) (p b : ℂ) :
    PlaneSphereHolomorphicOn univ (DiskSpec.mobiusSimilarityChart C p b) := by
  have hlin : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ => p + b * w) z :=
    fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hfin : PlaneSphereHolomorphicOn univ (fun z : ℂ => sphereFinite (p + b * z)) := by
    refine ⟨isOpen_univ, fun z _ => ?_⟩
    refine ⟨D12Complex.continuous_sphereFinite.continuousAt.comp (hlin z).continuousAt,
      .finite, OnePoint.coe_ne_infty _, ?_⟩
    simpa only [sphereCoordinate, D12Complex.finiteChart, Function.comp_apply,
      PartialEquiv.coe_mk, D12Complex.finiteCoordinate_sphereFinite] using
      (show D12Complex.HolomorphicGermAt (fun w : ℂ => p + b * w) z from
        ⟨univ, mem_univ _, isOpen_univ, fun w _ => (hlin w).differentiableAt⟩)
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    hfin (mobiusMap_holomorphic C hC) (mapsTo_univ _ _)

private theorem similarity_injective (C : Coefficients) (hC : Regular C) (p : ℂ)
    {b : ℂ} (hb : b ≠ 0) : Injective (DiskSpec.mobiusSimilarityChart C p b) := by
  intro z w he
  have he' := D12Complex.sphereFinite_injective ((mobiusMap_bijective C hC).1 he)
  exact mul_left_cancel₀ hb (add_left_cancel he')

private theorem mem_similarity_image (C : Coefficients) (hC : Regular C)
    (p : ℂ) {b : ℂ} (hb : b ≠ 0) {x : S} (hx : x ≠ mobiusMap C sphereInfty) :
    x ∈ DiskSpec.mobiusSimilarityChart C p b '' univ := by
  obtain ⟨q, hq⟩ := (mobiusMap_bijective C hC).2 x
  have hq' : q ≠ sphereInfty := fun e => hx (by rw [← hq, e])
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hq'
  refine ⟨(w - p) / b, mem_univ _, ?_⟩
  change mobiusMap C (sphereFinite (p + b * ((w - p) / b))) = x
  rw [show p + b * ((w - p) / b) = w by field_simp [hb]; ring]
  exact (congrArg (mobiusMap C) hw).trans hq

/-- Criticality of the omitted point makes each fixed spherical-coordinate disk
eventually lie in the affine chart. The transition has central derivative norm one. -/
theorem baseJointAffine_conditional (isolate : IsolateSpec.isolateJoint_type) :
    baseJointAffine_type := by
  intro d f outer inner h C p b M R r δ hC P H
  let l := jointFilter (freeFilter outer) (freeFilter inner)
  let F := fun a : ℕ × ℕ => (f a.1).val
  let s := fun a => planeSphericalDeriv (P a) 0
  obtain ⟨_, c, phase, hchart, hlim⟩ :=
    baseJoint_conditional isolate d f outer inner h P M R r δ H
  let Q := fun a => A (c a) (phase a) (P a 0) (s a)
  have hpos : ∀ᶠ a in l, 0 < s a := hchart.mono fun _ ha => ha.2
  have hb : ∀ᶠ a in l, b a ≠ 0 := by
    filter_upwards [hpos] with a ha
    intro hzero
    have he : P a = fun _ => mobiusMap (C a.1) (sphereFinite (p a)) := by
      funext z
      change mobiusMap (C a.1) (sphereFinite (p a + b a * z)) = _
      simp [hzero]
    change 0 < D12Complex.SphericalDerivative.sphericalDeriv (P a) 0 at ha
    rw [he, D12Complex.SphericalDerivative.sphericalDeriv_const] at ha
    exact (lt_irrefl _ ha)
  have hPi : ∀ᶠ a in l, Injective (P a) :=
    hb.mono fun a ha => similarity_injective _ (hC a.1).1 _ ha
  obtain ⟨_, _, _, _, _, hdata, _⟩ := H
  have htime : ∀ᶠ a in l, 0 < h a :=
    hdata.mono fun _ ha => ha.2.2.2.1
  refine transfer_compact_identity (P := P) (Q := Q) (k := fun _ => 0)
    (J := 0) le_rfl hPi ?_ hlim
  intro ρ hρ
  have hreturn := uniform_round_return (fun a : ℕ × ℕ => iterate_hol (f a.1))
    hpos hρ (lt_add_one ρ)
    (show ChartIdentityLimit l F h Q (fun _ => univ) (disk 0 (ρ + 1)) from
      ⟨fun K hK _ => hlim.1 K hK (subset_univ _),
       fun K hK _ => hlim.2 K hK (subset_univ _)⟩)
  filter_upwards [hreturn, htime, hPi, hb, hchart] with a hret hha hia hba hca
  have hp : PlaneSphereHolomorphicOn univ (P a) :=
    similarity_holomorphic _ (hC a.1).1 _ _
  have hq : PlaneSphereHolomorphicOn univ (Q a) := physical_hol hca.2
  have hqinj : Injective (Q a) := physicalChart_injective _ _ _ _ hca.2
  have hdis := (strict_prefix (f a.1) hha hq isOpen_ball hret).2
  have hm : MapsTo (Q a) (disk 0 ρ) (P a '' univ) := by
    intro z hz
    apply mem_similarity_image _ (hC a.1).1 _ hba
    intro he
    have hmem : mobiusMap (C a.1) sphereInfty ∈
        physicalPrefix (F a) (Q a) 0 '' disk 0 ρ :=
      ⟨z, hz, by simpa [physicalPrefix, IsolationSpec.physicalPrefix] using he⟩
    exact Set.disjoint_left.mp hdis hmem (hC a.1).2
  let T := LimitSpec.chartInverse univ (P a) ∘ Q a
  have ht : HolomorphicOn (disk 0 ρ) T := coord_hol hp hia hq isOpen_ball hm
  have he : EqOn (P a ∘ T) (Q a) (disk 0 ρ) := coord_eq hm
  have h0 : (0 : ℂ) ∈ disk 0 ρ := mem_ball_self hρ
  have hT0 : T 0 = 0 := by
    apply hia
    exact (he h0).trans (physical_zero hca.1 (s a))
  have hder := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
    ht hp (mapsTo_univ _ _) h0
  change planeSphericalDeriv (P a ∘ T) 0 = planeSphericalDeriv (P a) (T 0) *
    ‖deriv T 0‖ at hder
  have hcongr := D12Complex.SphericalDerivative.sphericalDeriv_congr
    (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0))
  change planeSphericalDeriv (P a ∘ T) 0 = planeSphericalDeriv (Q a) 0 at hcongr
  have hqder : planeSphericalDeriv (Q a) 0 = s a := by
    have hd := physical_deriv (c := c a) (u := phase a) (y := P a 0)
      (show 0 < s a from hca.2) 0
    simpa [Q] using hd
  rw [hcongr, hqder, hT0] at hder
  change s a = s a * ‖deriv T 0‖ at hder
  have hn : ‖deriv T 0‖ = 1 :=
    (mul_left_cancel₀ hca.2.ne' ((mul_one (s a)).trans hder)).symm
  have hi : InjOn T (disk 0 ρ) := by
    intro z hz w hw e
    exact hqinj ((he hz).symm.trans ((congrArg (P a) e).trans (he hw)))
  simpa only [physicalPrefix, IsolationSpec.physicalPrefix, iterate_zero, id_comp] using
    (show UnivalentOn (disk 0 ρ) T ∧ EqOn (P a ∘ T) (Q a) (disk 0 ρ) ∧
        ‖T 0‖ ≤ 0 ∧ 1 / 2 ≤ ‖deriv T 0‖ ∧ ‖deriv T 0‖ ≤ 2 from
      ⟨⟨ht, hi⟩, he, by simp [hT0], by rw [hn]; norm_num, by rw [hn]; norm_num⟩)

end YeChenII

theorem _root_.«YeChenII».«baseJoint» : _root_.«YeChenII».«BaseJointSpec».«baseJoint_type» :=
  @_root_.«YeChenII».«baseJoint_conditional» (@_root_.«YeChenII».«isolateJoint»)
theorem _root_.«YeChenII».«baseJointAffine» : _root_.«YeChenII».«BaseJointSpec».«baseJointAffine_type» :=
  @_root_.«YeChenII».«baseJointAffine_conditional» (@_root_.«YeChenII».«isolateJoint»)
