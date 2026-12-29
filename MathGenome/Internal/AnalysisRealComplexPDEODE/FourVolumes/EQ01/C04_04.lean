import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_05

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace FourVolumes.EQ01.C04_04
open P201Specs P201Specs.GreenConstruction P201.GreenConstruction

/-- A continuous representative inherits a zero limit from an a.e. equal
function. In each open ball the bound with half the tolerance extends
from a full-measure subset by continuity. -/
private lemma zeroExtension {n : ℕ} (Ω : Domain n) (u f : Space n → ℝ)
    (hc : ContinuousOn u Ω) (he : u =ᵐ[domainMeasure Ω] f)
    (hb : ∀ z ∈ frontier (Ω : Set _), Tendsto f (𝓝[↑Ω] z) (𝓝 0)) :
    ContinuousOn ((Ω : Set _).indicator u) (closure (Ω : Set _)) := by
  intro z hz
  by_cases h : z ∈ Ω
  · apply ContinuousAt.continuousWithinAt
    apply (hc.continuousAt (Ω.isOpen.mem_nhds h)).congr_of_eventuallyEq
    filter_upwards [Ω.isOpen.mem_nhds h] with y hy using indicator_of_mem hy u
  have hz' : z ∈ frontier (Ω : Set _) := ⟨hz, fun hi => h (interior_subset hi)⟩
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff, indicator_of_notMem h]
  intro ε hε
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hb z hz').eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)))
  refine ⟨r, hr, fun y hy => ?_⟩
  by_cases hyΩ : y ∈ Ω
  · rw [indicator_of_mem hyΩ]
    let U := ball z r ∩ (Ω : Set _)
    have hU : IsOpen U := isOpen_ball.inter Ω.isOpen
    have he' : u =ᵐ[volume.restrict U] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right he
    have heq : EqOn (fun t => max (dist (u t) 0) (ε/2)) (fun _ => ε/2) U := by
      apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hU
        (fun t ht => (((hc.mono (show U ⊆ (Ω : Set _) from inter_subset_right) t ht).tendsto.dist tendsto_const_nhds).max tendsto_const_nhds))
        continuousOn_const
      filter_upwards [he', ae_restrict_mem hU.measurableSet] with t ht htU
      rw [ht]
      exact max_eq_right (le_of_lt (show dist (f t) 0 < ε/2 from hsub htU))
    exact lt_of_le_of_lt ((le_max_left _ _).trans_eq (heq ⟨hy, hyΩ⟩)) (half_lt_self hε)
  · simpa [indicator_of_notMem hyΩ] using hε

private lemma harmonic_zero {n : ℕ} (hn : 1 ≤ n) (Ω : Domain n)
    (hb : Bornology.IsBounded (Ω : Set (Space n))) (u f : Space n → ℝ)
    (hu : MeanValues.IsHarmonic Ω u) (he : u =ᵐ[domainMeasure Ω] f)
    (hf : ∀ z ∈ frontier (Ω : Set _), Tendsto f (𝓝[↑Ω] z) (𝓝 0)) :
    EqOn u (fun _ => 0) Ω := by
  let F := (Ω : Set _).indicator u
  have hFc := zeroExtension Ω u f hu.1.continuousOn he hf
  have hF : MeanValues.IsHarmonic Ω F := by
    refine ⟨hu.1.congr (fun y hy => indicator_of_mem hy u), fun y hy => ?_⟩
    have hloc : F =ᶠ[𝓝 y] u := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with t ht using indicator_of_mem ht u
    exact (P201.Weyl.laplacian_eq_of_eventuallyEq hloc).trans (hu.2 y hy)
  have hz (z : Space n) (hz : z ∈ frontier (Ω : Set _)) : F z = 0 :=
    indicator_of_notMem (fun h => hz.2 (Ω.isOpen.interior_eq.symm ▸ h)) u
  have hneg : MeanValues.IsHarmonic Ω (fun z => -F z) :=
    (P201.MeanValues.harmonic_bridge Ω _).mpr
      (((P201.MeanValues.harmonic_bridge Ω F).mp hF).neg)
  intro y hy
  have h₁ := harmonic_boundary_nonpos hn Ω hb F hF hFc
    (fun z h => (hz z h).le) y (subset_closure hy)
  have h₂ := harmonic_boundary_nonpos hn Ω hb _ hneg hFc.neg
    (fun z h => neg_nonpos.mpr (hz z h).ge) y (subset_closure hy)
  exact (indicator_of_mem hy u).symm.trans (le_antisymm h₁ (neg_nonpos.mp h₂))

theorem dirichletGreen : Spec.DirichletGreenStatement := by
  refine ⟨P201.GreenRepresentation.full, ?_⟩
  intro n hn Ω hb x hx g hg v hv hvΔ hvb
  obtain ⟨hgl, hgΔ, _, _, hgc, hgb⟩ := hg
  let f := fun y => v y - g y
  have hfl : LocallyIntegrableOn f Ω volume := hv.sub hgl
  have hΔ : distributionLaplacian (regularDistribution Ω f) = 0 := by
    have h := neg_injective (hvΔ.trans hgΔ.symm)
    exact (congrArg (fun T : Distribution ℝ Ω => distributionLaplacian T)
      (regular_sub Ω v g hv hgl)).trans
      ((distributionLaplacian_sub _ _).trans (sub_eq_zero.mpr h))
  obtain ⟨u, hcu, hu, hrep, _⟩ := C02_05.weyl hn Ω _ hΔ
  have hae := (P102.U4.regular_injectivity n ℝ Ω u f
    (hcu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) hfl).mp hrep
  have hfb (z : Space n) (hz : z ∈ frontier (Ω : Set _)) :
      Tendsto f (𝓝[↑Ω] z) (𝓝 0) := by
    have hzx : z ≠ x := fun h => hz.2 (mem_interior_iff_mem_nhds.mpr
      (Ω.isOpen.mem_nhds (h.symm ▸ hx)))
    have hgz := (hgc z ⟨hz.1, hzx⟩).tendsto
    rw [hgb z hz] at hgz
    have hlim : Tendsto g (𝓝[↑Ω] z) (𝓝 0) := by
      apply hgz.mono_left
      apply nhdsWithin_le_of_mem
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({x} : Set _)ᶜ from hzx))]
        with y hy hyx using ⟨subset_closure hy, hyx⟩
    simpa only [sub_zero, f] using (hvb z hz).sub hlim
  have hzero := harmonic_zero hn Ω hb u f ⟨hcu.of_le (by simp), hu⟩ hae hfb
  have he : v =ᵐ[domainMeasure Ω] g := by
    filter_upwards [hae, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    exact sub_eq_zero.mp (hy.symm.trans (hzero hyΩ))
  refine ⟨(P102.U4.regular_injectivity n ℝ Ω v g hv hgl).mpr he, fun hc => ?_⟩
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (fun _ hy => hy.1) he)
    (punctured Ω x).isOpen hc (hgc.mono (fun _ hy => ⟨subset_closure hy.1, hy.2⟩))

end FourVolumes.EQ01.C04_04
