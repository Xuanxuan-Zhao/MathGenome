import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Fill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.CompatibleExhaustion
import Batteries.Tactic.OpenPrivate

open Set
open D12Complex (infinityParametrization continuous_infinityParametrization
  infinityParametrization_zero infinityParametrization_ne_zero)
open YeChenII.FillSpec (LargeComplementaryComponent)

noncomputable section

namespace YeChenII

open private sphericalDist_triangle sphericalDist_comm dist_zero_infty dist_zero_finite
  exists_rotation_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

open private mobius_continuous from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection

def fill : FillSpec.fill_type := FillSpec.fill

private theorem bounded_spherical_distances (U : Set S) :
    BddAbove {d | ∃ p ∈ U, ∃ q ∈ U, d = DiskSpec.sphericalDist p q} :=
  ⟨Real.pi / 2, by
    rintro _ ⟨p, -, q, -, rfl⟩
    exact Real.arcsin_le_pi_div_two _⟩

private theorem sphericalDist_le_diam {U : Set S} {p q : S} (hp : p ∈ U) (hq : q ∈ U) :
    DiskSpec.sphericalDist p q ≤ DiskSpec.sphericalDiam U :=
  le_csSup (bounded_spherical_distances U) ⟨p, hp, q, hq, rfl⟩

private theorem sphericalDiam_le {U : Set S} {r : ℝ} (hU : U.Nonempty)
    (h : ∀ p ∈ U, ∀ q ∈ U, DiskSpec.sphericalDist p q ≤ r) : DiskSpec.sphericalDiam U ≤ r := by
  obtain ⟨x, hx⟩ := hU
  exact csSup_le ⟨_, x, hx, x, hx, rfl⟩ (by rintro _ ⟨p, hp, q, hq, rfl⟩; exact h p hp q hq)

private theorem sphericalDiam_mono {U V : Set S} (hU : U.Nonempty) (hUV : U ⊆ V) :
    DiskSpec.sphericalDiam U ≤ DiskSpec.sphericalDiam V :=
  sphericalDiam_le hU fun _ hp _ hq => sphericalDist_le_diam (hUV hp) (hUV hq)

private theorem small_ball_exterior_zero {r : ℝ} (hr : 0 < r) (hr' : r < Real.pi / 4) :
    IsConnected {p : S | r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p} := by
  have hp := Real.pi_pos
  have htr : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr (by linarith)
  have hat : Real.arctan (Real.tan r) = r := Real.arctan_tan (by linarith) (by linarith)
  have heq : {p : S | r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p} =
      infinityParametrization '' Metric.ball 0 (Real.tan r)⁻¹ := by
    ext p
    constructor
    · intro h
      induction p using OnePoint.rec with
      | infty =>
        exact ⟨0, Metric.mem_ball_self (inv_pos.mpr htr), infinityParametrization_zero⟩
      | coe z =>
        change r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite z) at h
        rw [dist_zero_finite, ← hat, Real.arctan_strictMono.lt_iff_lt] at h
        have hz : z ≠ 0 := norm_pos_iff.mp (htr.trans h)
        refine ⟨z⁻¹, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_inv, inv_lt_inv₀ (htr.trans h) htr]
          exact h
        · rw [infinityParametrization_ne_zero _ (inv_ne_zero hz), inv_inv]
          rfl
    · rintro ⟨z, hz, rfl⟩
      change r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (infinityParametrization z)
      by_cases hz0 : z = 0
      · rw [hz0, infinityParametrization_zero, dist_zero_infty]
        linarith
      · rw [infinityParametrization_ne_zero _ hz0, dist_zero_finite, norm_inv, ← hat,
            Real.arctan_strictMono.lt_iff_lt]
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact (lt_inv_comm₀ htr (norm_pos_iff.mpr hz0)).mpr hz
  rw [heq]
  exact ((convex_ball (0 : ℂ) _).isConnected
    ⟨0, Metric.mem_ball_self (inv_pos.mpr htr)⟩).image _ continuous_infinityParametrization.continuousOn

private theorem small_ball_exterior (a : S) {r : ℝ} (hr : 0 < r) (hr' : r < Real.pi / 4) :
    IsConnected {p : S | r < DiskSpec.sphericalDist a p} ∧
      Real.pi / 3 ≤ DiskSpec.sphericalDiam {p : S | r < DiskSpec.sphericalDist a p} := by
  obtain ⟨c, u, -, ha⟩ := exists_rotation_center a
  let R := DiskSpec.rotationAt c u a
  have hR := rotationAt_isometry c u a
  obtain ⟨M, hM, hRM⟩ := rotationAt_mobius c u a
  have hcR : Continuous R := by
    change Continuous (DiskSpec.rotationAt c u a)
    rw [show DiskSpec.rotationAt c u a = _ from hRM]
    exact mobius_continuous M hM
  have him : R '' {p : S | r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p} =
      {p : S | r < DiskSpec.sphericalDist a p} := by
    ext p
    obtain ⟨q, rfl⟩ := hR.1.surjective p
    rw [hR.1.injective.mem_set_image]
    change (r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) q) ↔ r < DiskSpec.sphericalDist a (R q)
    have hd : DiskSpec.sphericalDist a (R q) = DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) q :=
      (congrArg (fun z => DiskSpec.sphericalDist z (R q)) ha.symm).trans (hR.2 _ _)
    rw [hd]
  refine ⟨him ▸ (small_ball_exterior_zero hr hr').image R hcR.continuousOn, ?_⟩
  have hpos : R (DiskSpec.sphereFinite 1) ∈ {p : S | r < DiskSpec.sphericalDist a p} := by
    rw [← him]
    apply mem_image_of_mem
    change r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite 1)
    simpa [dist_zero_finite, Real.arctan_one] using hr'
  have hneg : R (DiskSpec.sphereFinite (-1)) ∈ {p : S | r < DiskSpec.sphericalDist a p} := by
    rw [← him]
    apply mem_image_of_mem
    change r < DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite (-1))
    simpa [dist_zero_finite, Real.arctan_one] using hr'
  have hd := sphericalDist_le_diam hpos hneg
  change DiskSpec.sphericalDist (DiskSpec.rotationAt c u a (DiskSpec.sphereFinite 1))
    (DiskSpec.rotationAt c u a (DiskSpec.sphereFinite (-1))) ≤ _ at hd
  rw [hR.2] at hd
  have hone : DiskSpec.sphericalDist (DiskSpec.sphereFinite 1) (DiskSpec.sphereFinite (-1)) = Real.pi / 2 := by
    change Real.arcsin (D12Complex.Chordal.chordal (DiskSpec.sphereFinite 1) (DiskSpec.sphereFinite (-1))) = _
    rw [D12Complex.Chordal.chordal_finite]
    rw [show (1 : ℂ) - -1 = (2 : ℂ) by norm_num]
    simp only [norm_one, norm_neg]
    norm_num [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  rw [hone] at hd
  linarith [Real.pi_pos]

/-- For any radius slightly larger than the diameter of the continuum, the
exterior belongs to the same large component of its complement. -/
private theorem large_component {E : Set S} {a : S} {r : ℝ}
    (ha : a ∈ E) (hr : 0 < r) (hEr : DiskSpec.sphericalDiam E < r) (hr' : r < Real.pi / 4)
    (hr'' : 2 * r < Real.pi / 3) :
    ∃ C, LargeComplementaryComponent E C ∧
      (∀ D, LargeComplementaryComponent E D → D = C) ∧
      {p : S | r < DiskSpec.sphericalDist a p} ⊆ C := by
  let V := {p : S | r < DiskSpec.sphericalDist a p}
  obtain ⟨hV, hVdiam⟩ := small_ball_exterior a hr hr'
  have hVE : V ⊆ Eᶜ := fun p hp hpE =>
    (not_lt_of_ge ((sphericalDist_le_diam ha hpE).trans hEr.le)) hp
  obtain ⟨x, hx⟩ := hV.nonempty
  let C := connectedComponentIn Eᶜ x
  have hVC : V ⊆ C := hV.isPreconnected.subset_connectedComponentIn hx hVE
  refine ⟨C, ⟨⟨x, hVE hx, rfl⟩, hVdiam.trans (sphericalDiam_mono hV.nonempty hVC)⟩,
    ?_, hVC⟩
  rintro D ⟨⟨y, hy, rfl⟩, hDdiam⟩
  by_contra hn
  have hbound : ∀ p ∈ connectedComponentIn Eᶜ y, DiskSpec.sphericalDist a p ≤ r := by
    intro p hp
    by_contra! hlt
    exact hn ((connectedComponentIn_eq hp).trans ((connectedComponentIn_eq (hVC hlt)).symm))
  have hdiam := sphericalDiam_le (⟨y, mem_connectedComponentIn hy⟩ :
      (connectedComponentIn Eᶜ y).Nonempty) (r := 2 * r) ?_
  · exact (not_lt_of_ge (hDdiam.trans hdiam)) hr''
  · intro p hp q hq
    rw [two_mul]
    exact (sphericalDist_triangle p a q).trans
      (add_le_add ((sphericalDist_comm p a).trans_le (hbound p hp)) (hbound q hq))

theorem fill_omitted_component : FillSpec.fill_omitted_component_type := by
  intro E _ hE hd
  obtain ⟨a, ha⟩ := hE.nonempty
  obtain ⟨C, hC, huniq, -⟩ := large_component ha (r := Real.pi / 10)
    (by positivity) hd (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine ⟨⟨C, hC, huniq⟩, ?_⟩
  simpa only [fill, FillSpec.fill, compl_compl] using
    (Classical.epsilon_spec (show ∃ D, LargeComplementaryComponent E D from ⟨C, hC⟩))


private theorem closure_component_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (x : X) :
    closure (connectedComponentIn U x) ⊆ Uᶜ ∪ connectedComponentIn U x := by
  intro y hy
  by_cases hyU : y ∈ U
  · obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.mp hy _ hU.connectedComponentIn
      (mem_connectedComponentIn hyU)
    have heq := (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hzx).symm
    exact Or.inr (heq ▸ mem_connectedComponentIn hyU)
  · exact Or.inl hyU

/-- A component of an open set with connected nonempty complement also has
connected complement. Each other component attaches to the original complement. -/
private theorem connected_compl_component {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U)
    (hK : IsConnected Uᶜ) (x : X) : IsConnected (connectedComponentIn U x)ᶜ := by
  have hsub : Uᶜ ⊆ (connectedComponentIn U x)ᶜ :=
    compl_subset_compl.mpr (connectedComponentIn_subset _ _)
  obtain ⟨a, ha⟩ := hK.nonempty
  refine ⟨⟨a, hsub ha⟩, isPreconnected_of_forall a ?_⟩
  intro y hy
  by_cases hyU : y ∈ U
  · let V := connectedComponentIn U y
    have hyV : y ∈ V := mem_connectedComponentIn hyU
    have hvsub : V ⊆ (connectedComponentIn U x)ᶜ := by
      intro z hz hz'
      have heq := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
      exact hy (heq ▸ hyV)
    have hinter : (Uᶜ ∩ closure V).Nonempty := by
      by_contra! hn
      have hclosed : IsClosed V := closure_subset_iff_isClosed.mp (by
        intro z hz
        rcases closure_component_subset hU y hz with hzK | hzV
        · have hne : (Uᶜ ∩ closure V).Nonempty := ⟨z, hzK, hz⟩
          rw [hn] at hne
          exact False.elim (not_nonempty_empty hne)
        · exact hzV)
      have huniv : V = univ := IsClopen.eq_univ ⟨hclosed, hU.connectedComponentIn⟩ ⟨y, hyV⟩
      have haz : a ∈ V := huniv.symm ▸ mem_univ a
      exact ha (connectedComponentIn_subset U y haz)
    exact ⟨Uᶜ ∪ closure V,
      union_subset hsub ((closure_component_subset hU y).trans (union_subset hsub hvsub)),
      Or.inl ha, Or.inr (subset_closure hyV),
      hK.isPreconnected.union' hinter isPreconnected_connectedComponentIn.closure⟩
  · exact ⟨Uᶜ, hsub, ha, hyU, hK.isPreconnected⟩

theorem fill_properties : FillSpec.fill_properties_type := by
  intro E hEc hE hd
  let : LocallyConnectedSpace DiskSpec.S := D12Complex.Ch15.sphere_locallyConnected
  have hlarge := fill_omitted_component E hEc hE hd
  obtain ⟨⟨x, hx, hxC⟩, _⟩ := hlarge.2
  have hf : FillSpec.fill E = (connectedComponentIn Eᶜ x)ᶜ := by rw [← hxC, compl_compl]
  have ho : IsOpen (connectedComponentIn Eᶜ x) := hEc.isClosed.isOpen_compl.connectedComponentIn
  have hsub : E ⊆ FillSpec.fill E := by
    rw [hf]
    exact fun _ hp hC => connectedComponentIn_subset _ _ hC hp
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    exact ho.isClosed_compl.isCompact
  · rw [hf]
    exact connected_compl_component hEc.isClosed.isOpen_compl
      (by simpa only [compl_compl] using hE) x
  · rw [hf, frontier_compl, frontier, ho.interior_eq]
    intro z hz
    rcases closure_component_subset hEc.isClosed.isOpen_compl x hz.1 with hzE | hzC
    · simpa only [compl_compl] using hzE
    · exact False.elim (hz.2 hzC)
  · obtain ⟨a, ha⟩ := hE.nonempty
    have hnonneg : 0 ≤ DiskSpec.sphericalDiam E :=
      (Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg a a)).trans
        (sphericalDist_le_diam ha ha)
    apply sphericalDiam_le (hE.nonempty.mono hsub)
    intro p hp q hq
    by_contra! hlt
    obtain ⟨r, hdr, hr⟩ := exists_between
      (show DiskSpec.sphericalDiam E <
        min (Real.pi / 10) (DiskSpec.sphericalDist p q / 2) from lt_min hd (by linarith))
    have hr₁ := (lt_min_iff.mp hr).1
    have hr₂ := (lt_min_iff.mp hr).2
    obtain ⟨C, _, huniq, houter⟩ := large_component ha (hnonneg.trans_lt hdr) hdr
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← huniq _ hlarge.2] at houter
    have hp' : DiskSpec.sphericalDist a p ≤ r := le_of_not_gt fun h => houter h hp
    have hq' : DiskSpec.sphericalDist a q ≤ r := le_of_not_gt fun h => houter h hq
    have htri := (sphericalDist_triangle p a q).trans
      (add_le_add ((sphericalDist_comm p a).trans_le hp') hq')
    linarith

theorem fill_subset : FillSpec.fill_subset_type := by
  intro E U hEc hE hd hEU hU hdiam
  have hlarge := fill_omitted_component E hEc hE hd
  obtain ⟨x, hx⟩ := hU.nonempty
  have hUC := hU.isPreconnected.subset_connectedComponentIn hx (compl_subset_compl.mpr hEU)
  have hC : LargeComplementaryComponent E (connectedComponentIn Eᶜ x) :=
    ⟨⟨x, (compl_subset_compl.mpr hEU) hx, rfl⟩,
      hdiam.trans (sphericalDiam_mono hU.nonempty hUC)⟩
  have heq := hlarge.1.unique hC hlarge.2
  rw [heq] at hUC
  simpa only [compl_compl] using (compl_subset_compl.mpr hUC)

theorem fill_subset_jordan_disk : FillSpec.fill_subset_jordan_disk_type := by
  intro E U hEc hE hd hEU ho ⟨e⟩ hdiam
  have hproper : U ≠ univ := by
    intro heq
    have hempty : DiskSpec.sphericalDiam (∅ : Set DiskSpec.S) = 0 := by
      simp [DiskSpec.sphericalDiam]
    rw [heq, compl_univ, hempty] at hdiam
    linarith [Real.pi_pos]
  let : ContractibleSpace ↥DiskSpec.unitDisk :=
    Metric.contractibleSpace_ball (x := (0 : ℂ)) (r := 1) one_pos
  have hs : IsSimplyConnected U := e.toHomotopyEquiv.simplyConnectedSpace
  exact fill_subset E U hEc hE hd hEU
    ((sphere_simply_connected_iff U ho hs.isPathConnected.isConnected hproper).mp hs) hdiam

theorem fill_interior_components : FillSpec.fill_interior_components_type := by
  intro E hEc hE hd x hx
  let : LocallyConnectedSpace DiskSpec.S := D12Complex.Ch15.sphere_locallyConnected
  have hK : IsConnected (interior (FillSpec.fill E))ᶜ := by
    obtain ⟨⟨y, hy, heq⟩, _⟩ := (fill_omitted_component E hEc hE hd).2
    rw [← closure_compl, heq]
    exact (isConnected_connectedComponentIn_iff.mpr hy).closure
  have hcomp := connected_compl_component isOpen_interior hK x
  apply (sphere_simply_connected_iff _ isOpen_interior.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx) ?_).mpr hcomp
  intro heq
  rw [heq, compl_univ] at hcomp
  exact not_nonempty_empty hcomp.nonempty

end YeChenII
