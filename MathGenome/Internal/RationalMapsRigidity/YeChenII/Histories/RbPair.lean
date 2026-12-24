import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbPair
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Greenpart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Charge
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open RbPairSpec (signedHarmonicMeasure)
open private sphere_locallyConnected sphereContinuousOn sphere_harmonic_sub
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open private green_tendsto_pole superlevel_closure_bound
  closure_component_inter_subset from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels
open private harmonic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
open private hyperbolic_of_triple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

private theorem thick_boundaryVanishingGreen {𝒳 : Set (Set S)}
    (hthick : CoverdefsSpec.IsUniformlyThick 𝒳) {X : Set S} (hX : X ∈ 𝒳)
    {z : S} (hz : z ∈ X) : HasBoundaryVanishingGreen X z := by
  obtain ⟨⟨a, c, C, ha, hc, hC, hlocal⟩, _, _, hboundary, _⟩ :=
    uniformlyThick_green hthick
  have hG := (hlocal X hX z hz).1
  refine ⟨hG, ?_⟩
  intro y hy
  let D := connectedComponentIn X z
  by_cases hyD : y ∈ D
  · exact sphereContinuousOn (sphereGreen_isLeast hG).1.2.2.1 y ⟨hyD, hy⟩ |>.continuousAt
      ((sphereGreen_isLeast hG).1.2.2.1.1.mem_nhds ⟨hyD, hy⟩) |>.continuousWithinAt
  have hzero : sphereGreen X z y = 0 := sphereGreen_eq_zero (fun h => hyD h.1)
  suffices hcont : ContinuousAt (sphereGreen X z) y from hcont.continuousWithinAt
  change Tendsto (sphereGreen X z) (𝓝 y) (𝓝 (sphereGreen X z y))
  rw [hzero]
  by_cases hyfront : y ∈ frontier X
  · exact hboundary X hX z hz y hyfront
  have hycl : y ∉ closure D := by
    intro hcl
    have hclX := closure_mono (connectedComponentIn_subset X z) hcl
    have hyX : y ∈ X := by
      by_contra h
      exact hyfront ⟨hclX, fun hi => h (interior_subset hi)⟩
    exact hyD (closure_component_inter_subset hz ⟨hcl, hyX⟩)
  apply (tendsto_const_nhds : Tendsto (fun _ : S => (0 : ℝ)) (𝓝 y) (𝓝 0)).congr'
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hycl] with p hp
  exact (sphereGreen_eq_zero (fun h => hp (subset_closure h.1))).symm

private theorem continuous_truncation {X : Set S} {z : S} {M : ℝ}
    (hG : HasBoundaryVanishingGreen X z) : Continuous (truncatedGreen X z M) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = z
  · subst y
    rw [continuousAt_iff_punctured_nhds, truncatedGreen_pole]
    apply (tendsto_const_nhds : Tendsto (fun _ : S => M) (𝓝[≠] z) (𝓝 M)).congr'
    filter_upwards [(green_tendsto_pole hG.1).eventually_ge_atTop M, self_mem_nhdsWithin]
      with p hp hne
    rw [truncatedGreen_of_ne X M hne, min_eq_left hp]
  · have hcont := (hG.2 y hy).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hy)
    have hconst : ContinuousAt (fun _ : S => M) y := continuousAt_const
    apply (hconst.inf hcont).congr
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hy] with p hp
    exact (truncatedGreen_of_ne X M hp).symm

private theorem tendsto_greenDifference {X Y : Set S} {z : S}
    (hX : Tendsto (fun y => sphereGreen X z y + Real.log (sphericalDist z y))
      (𝓝[≠] z) (𝓝 (greenRegularPart X z)))
    (hY : Tendsto (fun y => sphereGreen Y z y + Real.log (sphericalDist z y))
      (𝓝[≠] z) (𝓝 (greenRegularPart Y z))) :
    Tendsto (greenDifference X Y z) (𝓝[≠] z) (𝓝 (greenDifference X Y z z)) := by
  rw [greenDifference_pole]
  apply (hX.sub hY).congr'
  filter_upwards [@self_mem_nhdsWithin S _ z ({z}ᶜ : Set S)] with y hy
  rw [greenDifference_of_ne X Y hy]
  ring

private theorem continuous_greenDifference {X Y : Set S} {z : S}
    (hX : HasBoundaryVanishingGreen X z) (hY : HasBoundaryVanishingGreen Y z)
    (hp : Tendsto (greenDifference X Y z) (𝓝[≠] z) (𝓝 (greenDifference X Y z z))) :
    Continuous (greenDifference X Y z) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = z
  · rw [hy, continuousAt_iff_punctured_nhds]
    exact hp
  · apply ((hX.2.sub hY.2) y hy).continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds hy) |>.congr
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hy] with p hp
    exact (greenDifference_of_ne X Y hp).symm

private theorem harmonic_congr_on {D : Set S} {u v : S → ℝ}
    (hu : SphereHarmonicOn D u) (he : EqOn u v D) : SphereHarmonicOn D v := by
  refine ⟨hu.1, fun c => ?_⟩
  apply D12Complex.HarmonicRemovable.harmonicOn_congr (hu.2 c)
  exact fun _ hp => he hp.2

private theorem harmonic_greenDifference {X Y : Set S} {z : S}
    (hX : HasSphereGreen X z) (hY : HasSphereGreen Y z) (hYX : Y ⊆ X)
    (hu : Continuous (greenDifference X Y z)) :
    SphereHarmonicOn (connectedComponentIn Y z) (greenDifference X Y z) := by
  let : LocallyConnectedSpace S := sphere_locallyConnected
  let D := connectedComponentIn Y z
  let u := greenDifference X Y z
  have hD : IsOpen D := hY.1.connectedComponentIn
  have hzD : z ∈ D := mem_connectedComponentIn hY.2.1
  have hYharm := (sphereGreen_isLeast hY).1.2.2.1
  have hXharm := harmonic_restrict (sphereGreen_isLeast hX).1.2.2.1 hYharm.1
    (fun _ h => ⟨connectedComponentIn_mono z hYX h.1, h.2⟩)
  have hpunct : SphereHarmonicOn (D \ {z}) u :=
    harmonic_congr_on (sphere_harmonic_sub hXharm hYharm) fun _ h =>
      (greenDifference_of_ne X Y h.2).symm
  obtain ⟨w, hw, he, _⟩ := Harmonic.sphereRemovable D z u hD hzD hpunct
    ⟨|u z| + 1, (hu.continuousAt.abs.eventually
      (gt_mem_nhds (show |u z| < |u z| + 1 by linarith))).filter_mono
        nhdsWithin_le_nhds |>.mono (fun _ h => le_of_lt h)⟩
  have hwz : w z = u z := by
    have hlim := (sphereContinuousOn hw z hzD).continuousAt (hD.mem_nhds hzD)
    apply tendsto_nhds_unique (hlim.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    apply (hu.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hzD), self_mem_nhdsWithin]
      with y hy hne
    exact (he ⟨hy, hne⟩).symm
  exact harmonic_congr_on hw fun y hy => by
    by_cases h : y = z
    · simpa only [h] using hwz
    · exact he ⟨hy, h⟩

private theorem charge_of_cutoff_sub {X Y : Set S} {z : S} {A B : ℝ}
    {u : S → ℝ} (hX : HasBoundaryVanishingGreen X z) (hY : HasBoundaryVanishingGreen Y z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : Continuous u)
    (he : ∀ y ≠ z, u y = greenAboveHeight X z A y - greenAboveHeight Y z B y) :
    HasSphereCharge u (greenCutoffCharge X z A - greenCutoffCharge Y z B) := by
  let U : Fin 2 → Set S := ![X, Y]
  let H : Fin 2 → ℝ := ![A, B]
  let a : Fin 2 → ℝ := ![1, -1]
  have h := greenCutoffSum_charge U (fun _ => z) H a u
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hu (by
      intro y hy
      have hyz : y ≠ z := fun e => hy ⟨(0 : Fin 2), e.symm⟩
      simpa [Fin.sum_univ_two, U, H, a, sub_eq_add_neg] using he y hyz)
  have hneg : (-1 : ℝ) • ChargeSpec.greenCutoffCharge Y z B =
      -ChargeSpec.greenCutoffCharge Y z B := by
    ext E hE
    simp
  simpa [Fin.sum_univ_two, U, H, a, sub_eq_add_neg, hneg] using h

private theorem cutoffCharge_eq {X D : Set S} {z : S} {M : ℝ}
    (hm : greenHarmonicMeasure X z M = harmonicMeasure D z) :
    greenCutoffCharge X z M = (Measure.dirac z).toSignedMeasure - signedHarmonicMeasure D z := by
  ext E hE
  simp [greenCutoffCharge, ChargeSpec.greenCutoffCharge, signedHarmonicMeasure,
    Measure.toSignedMeasure_apply_measurable hE, hm]

private theorem pairing_boundaryDifference {u : S → ℝ} {X Y : Set S} {z : S}
    (hu : Continuous u)
    [IsProbabilityMeasure (harmonicMeasure X z)] [IsProbabilityMeasure (harmonicMeasure Y z)]
    (hcharge : HasSphereCharge u (signedHarmonicMeasure Y z - signedHarmonicMeasure X z)) :
    HasFiniteDirichletEnergy u ∧ ∀ v : S → ℝ, HasFiniteDirichletEnergy v →
      dirichletPairing u v =
        (∫ p, v p ∂harmonicMeasure Y z) - ∫ p, v p ∂harmonicMeasure X z := by
  refine ⟨finiteEnergy_of_charge hu hcharge, fun v hv => ?_⟩
  have hvint (D : Set S) [IsFiniteMeasure (harmonicMeasure D z)] :
      (signedHarmonicMeasure D z).Integrable v := by
    change Integrable v ((harmonicMeasure D z).toSignedMeasure.variation)
    rw [Measure.variation_toSignedMeasure]
    exact hv.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  change EnergySpec.dirichletPairing u v = _
  rw [dirichletPairing_charge hu hcharge hv,
    VectorMeasure.integral_sub_vectorMeasure (hvint Y) (hvint X)]
  change (∫ᵛ p, v p ∂<•(harmonicMeasure Y z).toSignedMeasure) -
    (∫ᵛ p, v p ∂<•(harmonicMeasure X z).toSignedMeasure) = _
  simp only [VectorMeasure.integral_toSignedMeasure]

private theorem frontier_component_green_zero {X : Set S} {z y : S}
    (hX : IsOpen X) (hy : y ∈ frontier (connectedComponentIn X z)) :
    sphereGreen X z y = 0 := by
  let : LocallyConnectedSpace S := sphere_locallyConnected
  rw [hX.connectedComponentIn.frontier_eq] at hy
  exact sphereGreen_eq_zero (fun h => hy.2 h.1)

private theorem integral_frontier_constant {X : Set S} {z : S} {M k : ℝ}
    (hμ : IsGreenHarmonicMeasure X z M (greenHarmonicMeasure X z M))
    {f : S → ℝ} (hf : ∀ y ∈ frontier (greenSuperlevel X z M), f y = k) :
    (∫ y, f y ∂greenHarmonicMeasure X z M) = k := by
  let : IsProbabilityMeasure (greenHarmonicMeasure X z M) := hμ.1
  have hae : ∀ᵐ y ∂greenHarmonicMeasure X z M, y ∈ frontier (greenSuperlevel X z M) := by
    rw [ae_iff]
    exact hμ.2.1
  rw [integral_congr_ae (hae.mono hf), integral_const, probReal_univ, one_smul]

theorem truncatedGreen_pair : RbPairSpec.truncatedGreen_pair_type := by
  intro 𝒳 hthick X hX z hz M hM
  let g := truncatedGreen X z M
  let D := greenSuperlevel X z M
  have hG := thick_boundaryVanishingGreen hthick hX hz
  have hg : Continuous g := continuous_truncation hG
  have hμ₀ := (greenHarmonicMeasure_limit X z 0 hG le_rfl).1
  obtain ⟨hμM, _, hμeq, _⟩ := greenHarmonicMeasure_limit X z M hG hM.le
  have hμeq' : greenHarmonicMeasure X z M = harmonicMeasure D z := hμeq
  have hc := charge_of_cutoff_sub hG hG le_rfl hM.le hg (by
    intro y hy
    change truncatedGreen X z M y = EnergySpec.greenAboveHeight X z 0 y - _
    rw [truncatedGreen_of_ne X M hy, greenAboveHeight_zero X z hG.1 hy]
    change min M (sphereGreen X z y) =
      sphereGreen X z y - max (sphereGreen X z y - M) 0
    rw [min_def, max_def]
    split_ifs <;> linarith)
  rw [cutoffCharge_eq (D := X) rfl, cutoffCharge_eq hμeq'] at hc
  have hcharge : HasSphereCharge g (signedHarmonicMeasure D z - signedHarmonicMeasure X z) := by
    convert hc using 1
    abel
  let : IsProbabilityMeasure (harmonicMeasure X z) := hμ₀.1
  let : IsProbabilityMeasure (harmonicMeasure D z) := hμeq' ▸ hμM.1
  obtain ⟨henergy, hpair⟩ := pairing_boundaryDifference hg hcharge
  have hintD : (∫ y, g y ∂harmonicMeasure D z) = M := by
    rw [← hμeq']
    apply integral_frontier_constant hμM
    intro y hy
    have hyz : y ≠ z := by
      intro he
      subst y
      obtain ⟨hzD, hD, _, _⟩ := greenSuperlevel_domain X z M hG hM
      rw [hD.frontier_eq] at hy
      exact hy.2 hzD
    change truncatedGreen X z M y = _
    rw [truncatedGreen_of_ne X M hyz,
      min_eq_left (superlevel_closure_bound hG hM.le (frontier_subset_closure hy) hyz)]
  have hintX : (∫ y, g y ∂harmonicMeasure X z) = 0 := by
    change (∫ y, g y ∂greenHarmonicMeasure X z 0) = _
    apply integral_frontier_constant hμ₀
    intro y hy
    change y ∈ frontier (EnergySpec.greenSuperlevel X z 0) at hy
    rw [greenSuperlevel_zero X z hG.1] at hy
    have hyz : y ≠ z := by
      let : LocallyConnectedSpace S := sphere_locallyConnected
      intro he
      subst y
      rw [hG.1.1.connectedComponentIn.frontier_eq] at hy
      exact hy.2 (mem_connectedComponentIn hz)
    change truncatedGreen X z M y = _
    rw [truncatedGreen_of_ne X M hyz, frontier_component_green_zero hG.1.1 hy,
      min_eq_right hM.le]
  exact ⟨hg, henergy, hcharge, by
    change dirichletPairing g g = M
    rw [hpair g henergy, hintD, hintX, sub_zero], hpair⟩

theorem greenDifference_pair : RbPairSpec.greenDifference_pair_type := by
  intro 𝒳 hthick X Y hX hY hYX z hz
  let u := greenDifference X Y z
  have hGX := thick_boundaryVanishingGreen hthick hX (hYX hz)
  have hGY := thick_boundaryVanishingGreen hthick hY hz
  obtain ⟨_, _, hparts⟩ := uniformlyThick_greenRegularPart hthick
  have huLim := tendsto_greenDifference (hparts X hX z (hYX hz)).2.2.1 (hparts Y hY z hz).2.2.1
  have hu : Continuous u := continuous_greenDifference hGX hGY huLim
  have huharm := harmonic_greenDifference hGX.1 hGY.1 hYX hu
  obtain ⟨σ, hσ, htrip⟩ := hthick.1
  have hmono := (sphereGreenMonotone (hyperbolic_of_triple hGY.1.1 hσ (htrip Y hY))
    hYX hz hGX.1).2
  have hnonnegOff (y : S) (hy : y ≠ z) : 0 ≤ u y := by
    change 0 ≤ greenDifference X Y z y
    rw [greenDifference_of_ne X Y hy]
    exact sub_nonneg.mpr (hmono y)
  have hnonneg (y : S) : 0 ≤ u y := by
    by_cases hy : y = z
    · subst y
      apply ge_of_tendsto huLim
      filter_upwards [@self_mem_nhdsWithin S _ z ({z}ᶜ : Set S)] with p hp
      exact hnonnegOff p hp
    · exact hnonnegOff y hy
  have hμX := (greenHarmonicMeasure_limit X z 0 hGX le_rfl).1
  have hμY := (greenHarmonicMeasure_limit Y z 0 hGY le_rfl).1
  have hc := charge_of_cutoff_sub hGX hGY le_rfl le_rfl hu (by
    intro y hy
    change greenDifference X Y z y = EnergySpec.greenAboveHeight X z 0 y -
      EnergySpec.greenAboveHeight Y z 0 y
    rw [greenDifference_of_ne X Y hy, greenAboveHeight_zero X z hGX.1 hy,
      greenAboveHeight_zero Y z hGY.1 hy])
  rw [cutoffCharge_eq (D := X) rfl, cutoffCharge_eq (D := Y) rfl] at hc
  have hcharge : HasSphereCharge u (signedHarmonicMeasure Y z - signedHarmonicMeasure X z) := by
    convert hc using 1
    abel
  let : IsProbabilityMeasure (harmonicMeasure X z) := hμX.1
  let : IsProbabilityMeasure (harmonicMeasure Y z) := hμY.1
  obtain ⟨henergy, hpair⟩ := pairing_boundaryDifference hu hcharge
  have hintY : (∫ y, u y ∂harmonicMeasure Y z) = u z := by
    apply greenHarmonicMeasure_average Y z 0 hGY le_rfl u hu.continuousOn
    rwa [greenSuperlevel_zero Y z hGY.1]
  have hintX : (∫ y, u y ∂harmonicMeasure X z) = 0 := by
    change (∫ y, u y ∂greenHarmonicMeasure X z 0) = _
    apply integral_frontier_constant hμX
    intro y hy
    change y ∈ frontier (EnergySpec.greenSuperlevel X z 0) at hy
    rw [greenSuperlevel_zero X z hGX.1] at hy
    let : LocallyConnectedSpace S := sphere_locallyConnected
    have hyn : y ∉ connectedComponentIn X z := by
      rw [hGX.1.1.connectedComponentIn.frontier_eq] at hy
      exact hy.2
    have hyz : y ≠ z := by
      rintro rfl
      exact hyn (mem_connectedComponentIn (hYX hz))
    change greenDifference X Y z y = 0
    rw [greenDifference_of_ne X Y hyz, frontier_component_green_zero hGX.1.1 hy,
      sphereGreen_eq_zero (fun h => hyn (connectedComponentIn_mono z hYX h.1)), sub_zero]
  exact ⟨hu, hnonneg, huharm, henergy, hcharge, by
    change dirichletPairing u u = u z
    rw [hpair u henergy, hintY, hintX, sub_zero], greenDifference_pole X Y z, hpair⟩

end YeChenII
