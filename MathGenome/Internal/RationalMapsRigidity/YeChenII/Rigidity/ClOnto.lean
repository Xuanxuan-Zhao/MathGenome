import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClOnto
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia

noncomputable section

namespace YeChenII

open Set Filter MeasureTheory
open ClOntoSpec (HasContinuousNonvanishingRepresentative)
open scoped ENNReal

private theorem finite_chart_ae_of_spherical_ae {p : S → Prop}
    (h : ∀ᵐ x ∂sphericalArea, p x) :
    ∀ᵐ z ∂planeArea, p (sphereFinite z) := by
  let ρ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ((sphericalDensity z) ^ 2)
  have hρ : Measurable ρ :=
    ((continuous_const.add (continuous_norm.pow 2)).measurable.inv.pow_const 2).ennreal_ofReal
  have hρpos (z : ℂ) : ρ z ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    unfold sphericalDensity DiskSpec.sphericalDensity
    positivity
  change ∀ᵐ x ∂Measure.map sphereFinite (planeArea.withDensity ρ), p x at h
  exact (withDensity_absolutelyContinuous' hρ.aemeasurable (Eventually.of_forall hρpos)).ae_le
    (ae_of_ae_map D12Complex.continuous_sphereFinite.measurable.aemeasurable h)

private theorem patch_subset_juliaSet {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {ν : SphereCoefficient univ} {U : Set S} (hν : JuliaField hd f ν) (hU : IsOpen U)
    (hrep : HasContinuousNonvanishingRepresentative ν U) : U ⊆ juliaSet f := by
  by_contra hsub
  obtain ⟨x, hxU, hxJ⟩ := not_subset.mp hsub
  have hxF : x ∈ fatouSet f := by
    change ¬ (x ∉ fatouSet f) at hxJ
    exact not_not.mp hxJ
  let W := sphereFinite ⁻¹' (U ∩ fatouSet f)
  have hW : IsOpen W := (hU.inter (fatouSet_open f)).preimage D12Complex.continuous_sphereFinite
  have hnW : W.Nonempty := by
    obtain ⟨_, hz, ⟨z, rfl⟩⟩ :=
      (dense_iff_inter_open.mp D12Complex.sphereFinite_denseRange) (U ∩ fatouSet f)
        (hU.inter (fatouSet_open f)) ⟨x, hxU, hxF⟩
    exact ⟨z, hz⟩
  obtain ⟨g, -, hgne, heq⟩ := hrep .finite
  change ∀ z ∈ (univ ∩ sphereFinite ⁻¹' U), g z ≠ 0 at hgne
  change (fun z => ν (sphereFinite z)) =ᵐ[planeArea.restrict (univ ∩ sphereFinite ⁻¹' U)] g at heq
  simp only [univ_inter] at hgne heq
  have hF : ∀ᵐ y ∂sphericalArea, y ∈ fatouSet f → ν y = 0 :=
    (ae_restrict_iff' (fatouSet_open f).measurableSet).mp hν.2.2
  have hFplane : ∀ᵐ z ∂planeArea, sphereFinite z ∈ fatouSet f → ν (sphereFinite z) = 0 :=
    finite_chart_ae_of_spherical_ae hF
  have hzero : ∀ᵐ z ∂planeArea.restrict W, ν (sphereFinite z) = 0 := by
    filter_upwards [ae_restrict_of_ae hFplane, ae_restrict_mem hW.measurableSet] with z hz hzW
    exact hz hzW.2
  have hne : ∀ᵐ z ∂planeArea.restrict W, g z ≠ 0 :=
    (ae_restrict_mem hW.measurableSet).mono fun _ hz => hgne _ hz.1
  have hfalse : ∀ᵐ _ ∂planeArea.restrict W, False := by
    filter_upwards [hzero, hne, heq.filter_mono (ae_mono (Measure.restrict_mono
      (show W ⊆ sphereFinite ⁻¹' U from fun _ hz => hz.1) le_rfl))] with z h0 hn he
    exact hn (he.symm.trans h0)
  have hmass : (planeArea.restrict W) univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
  rw [Measure.restrict_apply_univ] at hmass
  exact (hW.measure_pos (volume : Measure ℂ) hnW).ne' hmass

theorem cl_onto : ClOntoSpec.cl_onto_type := by
  intro d hd f ν U hν hU hnU hrep
  have hUJ := patch_subset_juliaSet hν hU hrep
  have hJ : juliaSet f = univ := by
    by_contra hne
    have hnF : (fatouSet f).Nonempty := by
      by_contra hF
      apply hne
      change (fatouSet f)ᶜ = univ
      rw [not_nonempty_iff_eq_empty.mp hF, compl_empty]
    obtain ⟨_, hxU, hxF⟩ := (dense_iff_inter_open.mp (fatouSet_dense f hd hnF)) U hU hnU
    exact hUJ hxU hxF
  refine ⟨hUJ, hJ, fun V hV hnV => eq_univ_of_forall fun y => ?_⟩
  have hyJ : y ∈ juliaSet f := by rw [hJ]; exact mem_univ y
  have hD : Dense (backwardOrbit f y) :=
    dense_iff_closure_eq.mpr ((julia_backwardOrbit_closure f hd hyJ).trans hJ)
  obtain ⟨x, hxV, ⟨n, hn⟩⟩ := (dense_iff_inter_open.mp hD) V hV hnV
  exact mem_iUnion.mpr ⟨n, x, hxV, hn⟩

end YeChenII
