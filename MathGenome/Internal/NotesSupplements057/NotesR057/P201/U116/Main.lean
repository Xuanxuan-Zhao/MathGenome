import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U116.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U116.Smooth
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U116.Approximation

/-! R057-P2-01-116. Weak Green evaluation and boundary shift. -/
open MeasureTheory Set Filter P201Specs
open scoped Topology
namespace NotesR057.P201.U116
set_option maxHeartbeats 1000000
variable {n : ℕ} {Ω : Domain n} {x : Space n} {𝕜 𝕝 : Type} [RCLike 𝕜] [RCLike 𝕝]

private lemma project (L : 𝕜 →L[ℝ] 𝕝) {φ : Space n → 𝕜}
    (h : ContDiffOn ℝ 2 φ (Ω : Set _)) {y : Space n} (hy : y ∈ Ω) :
    laplacian (L ∘ φ) y = L (laplacian φ y) := by
  simp only [laplacian, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [multiPartial, P102.U4.multiPartial, Multiset.sort_cons, P102.U4.partialWord]
  have he : (fun z => fderiv ℝ (L ∘ φ) z (coordinate n i)) =ᶠ[𝓝 y]
      L ∘ (fun z => fderiv ℝ φ z (coordinate n i)) := by
    filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
    rw [fderiv_comp z L.differentiableAt
      ((h.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt (by decide))]
    simp
  have hd := (h.contDiffAt (Ω.isOpen.mem_nhds hy)).fderiv_right (m := 1) (by decide)
  rw [he.fderiv_eq, fderiv_comp y L.differentiableAt
    ((hd.clm_apply contDiffAt_const).differentiableAt (by decide))]
  simp

private lemma extendReal (hn : 1 ≤ n) (hx : x ∈ Ω) {g : Space n → 𝕜}
    (hg : LocallyIntegrableOn g (Ω : Set _) volume)
    (hs : ∀ ψ : Test 𝕜 Ω, Specs.evaluation Ω x g ψ)
    (φ : Space n → ℝ) (hφ : Specs.localTest Ω φ) :
    IntegrableOn (fun y => g y * (-RCLike.ofReal (laplacian φ y))) (Ω : Set _) volume ∧
    (∫ y in (Ω : Set _), g y * (-RCLike.ofReal (laplacian φ y))) = RCLike.ofReal (φ x) := by
  obtain ⟨_, _, _, he, K, ψ, C, hc, hK, _, _, hv, hl, hb, hz⟩ :=
    approximation hn Ω φ hφ.1 hφ.2
  let F := fun (k : ℕ) y => g y * (-RCLike.ofReal (laplacian (ψ k) y))
  let f := fun y => g y * (-RCLike.ofReal (laplacian φ y))
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  let μ := (volume : Measure (Space n)).restrict Ω
  have hF (k : ℕ) : Integrable (F k) μ ∧ (∫ y, F k y ∂μ) = L (ψ k x) := by
    let u : Test 𝕜 Ω := TestFunction.postcompCLM L (ψ k)
    have hu : EqOn (fun y => g y * (-laplacian u y)) (F k) (Ω : Set _) := by
      intro y hy
      change g y * (-laplacian (L ∘ (ψ k)) y) = _
      rw [project L ((ψ k).contDiff.of_le (by simp)).contDiffOn hy]
      rfl
    exact ⟨(hs u).2.1.congr_fun hu Ω.isOpen.measurableSet,
      (setIntegral_congr_fun Ω.isOpen.measurableSet hu.symm).trans (hs u).2.2.1⟩
  let B := K.indicator (fun y => ‖g y‖ * C)
  have hB : Integrable B μ :=
    (integrable_indicator_iff hc.measurableSet |>.mpr
      ((hg.integrableOn_compact_subset hK hc).norm.mul_const C)).restrict
  have bound (k : ℕ) (y : Space n) : ‖F k y‖ ≤ B y := by
    by_cases hy : y ∈ K
    · simp only [F, B, indicator_of_mem hy, norm_mul, norm_neg, RCLike.norm_ofReal]
      exact mul_le_mul_of_nonneg_left (hb k y hy) (norm_nonneg _)
    · simp only [F, B, indicator_of_notMem hy, (hz y hy).2 k]
      simp
  have ht : ∀ᵐ y ∂μ, Tendsto (fun k => F k y) atTop (𝓝 (f y)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have ht' := hl y
    rw [(he y hy).2.2] at ht'
    exact tendsto_const_nhds.mul ((L.continuous.tendsto _).comp ht').neg
  have hm := fun k => (hF k).1.aestronglyMeasurable
  refine ⟨hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht) ?_, ?_⟩
  · filter_upwards [ht] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun k => bound k y)
  · apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence B hm hB
      (fun k => Eventually.of_forall (bound k)) ht)
    have hv' := hv x
    rw [(he x hx).1] at hv'
    exact ((L.continuous.tendsto _).comp hv').congr'
      (Eventually.of_forall fun k => (hF k).2.symm)

private lemma extendComplex (hn : 1 ≤ n) (hx : x ∈ Ω) {g : Space n → ℂ}
    (hg : LocallyIntegrableOn g (Ω : Set _) volume)
    (hs : ∀ ψ : Test ℂ Ω, Specs.evaluation Ω x g ψ) : Specs.testing Ω x g := by
  intro φ h
  let F := fun (L : ℂ →L[ℝ] ℝ) y => g y * (-Complex.ofReal (laplacian (L ∘ φ) y))
  have part (L : ℂ →L[ℝ] ℝ) : IntegrableOn (F L) (Ω : Set _) volume ∧
      (∫ y in (Ω : Set _), F L y) = Complex.ofReal (L (φ x)) := by
    apply extendReal hn hx hg hs (L ∘ φ)
    obtain ⟨hd, S, hc, ho, hv⟩ := h
    refine ⟨L.contDiff.comp_contDiffOn hd, S, hc, ho, ?_⟩
    intro y hy hy'
    simp [hv y hy hy']
  obtain ⟨hr, er⟩ := part Complex.reCLM
  obtain ⟨hi, ei⟩ := part Complex.imCLM
  have eq : EqOn (fun y => F Complex.reCLM y + F Complex.imCLM y * Complex.I)
      (fun y => g y * (-laplacian φ y)) (Ω : Set _) := by
    intro y hy
    dsimp only [F]
    rw [project _ h.1 hy, project _ h.1 hy, mul_assoc, ← mul_add, neg_mul, ← neg_add]
    rw [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im]
  refine ⟨(hr.add (hi.mul_const Complex.I)).congr_fun eq Ω.isOpen.measurableSet, ?_⟩
  rw [setIntegral_congr_fun Ω.isOpen.measurableSet eq.symm,
    integral_add hr (hi.mul_const Complex.I), integral_mul_const, er, ei]
  simp

theorem realRow : Specs.realRow := by
  intro n hn Ω x hx g hg h
  have hc : LocallyIntegrableOn (fun y => (g y : ℂ)) (Ω : Set _) volume := by
    intro y hy
    obtain ⟨s, hs, hi⟩ := hg y hy
    exact ⟨s, hs, Integrable.ofReal (𝕜 := ℂ) hi⟩
  exact ⟨extendReal hn hx hg (smoothReal hn Ω x hx g hg h),
    extendComplex hn hx hc (smoothMixed hn Ω x hx g hg h)⟩

theorem complexRow : Specs.complexRow := by
  intro n hn Ω x hx g hg h
  have hs := smoothComplex hn Ω x hx g hg h
  exact ⟨extendComplex hn hx hg hs, extendReal hn hx hg hs⟩

theorem dirichlet : Specs.dirichlet := by
  intro n hn Ω x hx g hg φ hφ hc hs
  exact (realRow hn Ω x hx g hg.1 hg.2.1).1 φ
    ⟨hφ.contDiffOn, tsupport φ, hc, hs, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩

open P201.GreenConstruction in
theorem shift : Specs.shift := by
  intro n _ Ω x _ hb g hg
  let c := fun _ : Space n => (-1 : ℝ)
  have hi : LocallyIntegrableOn c (Ω : Set _) volume :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have hh : MeanValues.IsHarmonic Ω c := by
    refine ⟨contDiffOn_const, fun y _ => ?_⟩
    rw [P201.GreenCompactC2.laplacian_eq_sum_coordinate]
    simp [c]
  have he : (fun y => g y + 1) = fun y => g y - c y := by simp [c]
  have hz (z : Space n) (h : z ∈ frontier (Ω : Set (Space n))) : g z + 1 = 1 := by
    rw [hg.2.2.2.2.2 z h, zero_add]
  refine ⟨?_, ?_, hg.2.2.2.2.1.add continuousOn_const, hz, ?_⟩
  · rw [he]
    exact hg.1.sub hi
  · rw [he]
    change -P201.distributionLaplacian (P201.regularDistribution Ω (fun y => g y - c y)) = GreenConstruction.poleDirac Ω x
    erw [regular_sub Ω g c hg.1 hi, distributionLaplacian_sub,
      harmonic_distribution_zero Ω c hh, sub_zero]
    exact hg.2.1
  · intro hf
    obtain ⟨z, h⟩ := hb
    exact one_ne_zero ((hz z h).symm.trans (hf.2.2.2.2.2 z h))

end NotesR057.P201.U116
