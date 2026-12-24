import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Normal
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.FiniteSphericalLimits
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.HolomorphicCompactness
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Marty
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicOmittedNormality

noncomputable section

open D12Complex Filter Metric Set
open D12Complex.SphericalCompleteness D12Complex.SphericalLimits

namespace YeChenExp

abbrev NormalOn := Specs.YeChenExp.Normal.NormalOn

private theorem scalarMeromorphicOn_lift {U : Set ℂ} {f : ℂ → ℂ}
    (hf : HolomorphicOn U f) : ScalarMeromorphicOn U (sphereFinite ∘ f) :=
  plane_scalarMeromorphic_of_no_infty_germ (FiniteSphericalLimits.finite_holomorphic_lift hf)
    (fun z _ h => (OnePoint.coe_ne_infty (f z)) h.self_of_nhds)

private theorem scalarMeromorphicOn_family {U : Set ℂ} {𝓕 : Set (ℂ → ℂ)}
    (hf : ∀ f ∈ 𝓕, HolomorphicOn U f) :
    ∀ F ∈ ((fun f => sphereFinite ∘ f) '' 𝓕), ScalarMeromorphicOn U F := by
  rintro _ ⟨f, hmem, rfl⟩
  exact scalarMeromorphicOn_lift (hf f hmem)

private theorem lifted_sphericalDeriv (f : ℂ → ℂ) (z : ℂ) :
    SphericalDerivative.sphericalDeriv (sphereFinite ∘ f) z =
      sphericalLineElement (f z) (deriv f z) :=
  SphericalDerivative.sphericalDeriv_scalar f z

theorem normal_iff_sphericalDeriv_bounded :
    Specs.YeChenExp.Normal.normal_iff_sphericalDeriv_bounded_type := by
  intro U 𝓕 hU hf
  refine (Marty.marty U _ hU (scalarMeromorphicOn_family hf)).trans ?_
  constructor
  · intro h K hK hKU
    obtain ⟨M, hM⟩ := h K hK hKU
    exact ⟨M, fun f hf z hz => by
      simpa only [lifted_sphericalDeriv] using
        hM (sphereFinite ∘ f) (mem_image_of_mem _ hf) z hz⟩
  · intro h K hK hKU
    obtain ⟨M, hM⟩ := h K hK hKU
    refine ⟨M, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ z hz
    rw [lifted_sphericalDeriv]
    exact hM f hf z hz

theorem normal_iff_locally_normal : Specs.YeChenExp.Normal.normal_iff_locally_normal_type := by
  classical
  intro U 𝓕 hU hf
  have onBall (z : ℂ) {r : ℝ} (hr : 0 < r) (hsub : Metric.ball z r ⊆ U) :=
    normal_iff_sphericalDeriv_bounded (Metric.ball z r) 𝓕
      ⟨⟨z, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, isPreconnected_ball⟩
      (fun f hf' => ⟨Metric.isOpen_ball, fun w hw => (hf f hf').2 w (hsub hw)⟩)
  rw [normal_iff_sphericalDeriv_bounded U 𝓕 hU hf]
  constructor
  · intro hb z hz
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU.2.1 z hz
    exact ⟨r, hr, hsub, (onBall z hr hsub).mpr fun K hK hKr => hb K hK (hKr.trans hsub)⟩
  · intro h K hK hKU
    have localBound (z : K) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ f ∈ 𝓕,
        ∀ w ∈ Metric.ball (z : ℂ) r, sphericalLineElement (f w) (deriv f w) ≤ M := by
      obtain ⟨r, hr, hsub, hn⟩ := h z (hKU z.property)
      have hhalf : Metric.closedBall (z : ℂ) (r / 2) ⊆ Metric.ball (z : ℂ) r :=
        Metric.closedBall_subset_ball (half_lt_self hr)
      obtain ⟨M, hM⟩ := (onBall z hr hsub).mp hn _ (isCompact_closedBall _ _) hhalf
      exact ⟨r / 2, half_pos hr, M, fun f hf' w hw => hM f hf' w (Metric.ball_subset_closedBall hw)⟩
    choose r hr M hM using localBound
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => Metric.ball (z : ℂ) (r z))
      (fun _ => Metric.isOpen_ball) (fun w hw => mem_iUnion.mpr
        ⟨⟨w, hw⟩, Metric.mem_ball_self (hr ⟨w, hw⟩)⟩)
    obtain ⟨B, hB⟩ := (t.finite_toSet.image M).bddAbove
    refine ⟨B, fun f hf' w hw => ?_⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (ht hw)
    exact (hM z f hf' w hwz).trans (hB (mem_image_of_mem M hz))

theorem normal_of_omits_two : Specs.YeChenExp.Normal.normal_of_omits_two_type := by
  intro U 𝓕 a b hU hab hf homit
  have hn := MeromorphicOmittedNormality.spherically_normal U (sphereFinite a)
    (sphereFinite b) sphereInfty hU (fun h => hab (sphereFinite_injective h))
    (OnePoint.coe_ne_infty a) (OnePoint.coe_ne_infty b)
  have hsub : ((fun f => sphereFinite ∘ f) '' 𝓕) ⊆
      {F | ScalarMeromorphicOn U F ∧ (∀ z ∈ U, F z ≠ sphereFinite a) ∧
        (∀ z ∈ U, F z ≠ sphereFinite b) ∧ (∀ z ∈ U, F z ≠ sphereInfty)} := by
    rintro _ ⟨f, hmem, rfl⟩
    exact ⟨scalarMeromorphicOn_lift (hf f hmem),
      fun z hz heq => (homit f hmem z hz).1 (sphereFinite_injective heq),
      fun z hz heq => (homit f hmem z hz).2 (sphereFinite_injective heq),
      fun z _ => OnePoint.coe_ne_infty (f z)⟩
  exact ⟨fun F hF => hn.1 F (hsub hF), fun g hg => hn.2 g (fun n => hsub (hg n))⟩

private theorem chordal_finite_le_dist (v w : ℂ) :
    Chordal.chordal (sphereFinite v) (sphereFinite w) ≤ dist v w := by
  rw [Chordal.chordal_finite, dist_eq_norm]
  have hs (z : ℂ) : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖z‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (hs v) (hs w))

theorem normal_of_locally_bounded : Specs.YeChenExp.Normal.normal_of_locally_bounded_type := by
  classical
  intro U 𝓕 hU hf hb
  refine ⟨fun F hF => Or.inl (scalarMeromorphicOn_family hf F hF), ?_⟩
  intro g hg
  have lifts : ∀ n, ∃ f ∈ 𝓕, sphereFinite ∘ f = g n := fun n => hg n
  choose f hfmem heq using lifts
  obtain ⟨φ, F, hφ, hF, hconv⟩ :=
    HolomorphicCompactness.subsequence_holomorphic_limit U 𝓕 hU.2.1 hf hb f hfmem
  refine ⟨φ, sphereFinite ∘ F, hφ, Or.inl (scalarMeromorphicOn_lift hF), ?_⟩
  intro K hK hKU ε hε
  have hc := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).mp hconv K hKU hK) ε hε
  filter_upwards [hc] with n hn z hz
  change Chordal.chordal (sphereFinite (F z)) (g (φ n) z) < ε
  rw [← heq (φ n)]
  exact (chordal_finite_le_dist _ _).trans_lt (hn z hz)

theorem finite_spherical_limit : Specs.YeChenExp.Normal.finite_spherical_limit_type := by
  intro U f F hU hf hlim
  rcases FiniteSphericalLimits.finite_spherical_limit U f F hU hf hlim with
    ⟨hfin, hhol, hconv⟩ | hinfty
  · exact Or.inl ⟨hfin, hhol, (tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).mpr
      (fun K hKU hK => hconv K hK hKU)⟩
  · exact Or.inr hinfty

theorem normal_subsequence : Specs.YeChenExp.Normal.normal_subsequence_type := by
  intro U 𝓕 hU hf hn f hfmem
  obtain ⟨φ, F, hφ, _, hlim⟩ := hn.2 (fun n => sphereFinite ∘ f n)
    (fun n => mem_image_of_mem _ (hfmem n))
  exact ⟨φ, F, hφ, hlim, finite_spherical_limit U (f ∘ φ) F hU (fun n => hf _ (hfmem (φ n))) hlim⟩

theorem spherical_limit_omits : Specs.YeChenExp.Normal.spherical_limit_omits_type := by
  intro U f F a hU hf hlim ha
  rcases finite_spherical_limit U f F hU hf hlim with ⟨hfin, hhol, hconv⟩ | hinfty
  · have htranslate : TendstoLocallyUniformlyOn (fun n z => f n z - a)
        (fun z => scalarFinitePart F z - a) atTop U := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1] at hconv ⊢
      intro K hKU hK
      simpa only [Metric.tendstoUniformlyOn_iff, dist_eq_norm, sub_sub_sub_cancel_right]
        using hconv K hKU hK
    have hzero := Hurwitz.zero_free_or_identically_zero U (fun n z => f n z - a)
      (fun z => scalarFinitePart F z - a) hU
      (fun n => ⟨hU.2.1, fun z hz => ((hf n).2 z hz).sub_const a⟩)
      ⟨hU.2.1, fun z hz => (hhol.2 z hz).sub_const a⟩
      htranslate (fun n z hz => sub_ne_zero.mpr (ha n z hz))
    rcases hzero with h | h
    · left
      intro z hz heq
      exact h z hz (by simp [scalarFinitePart, heq])
    · right
      intro z hz
      have heq : scalarFinitePart F z - a = 0 := h hz
      exact (sphere_eq_finiteCoordinate_of_ne_infty (hfin z hz)).trans
        (congrArg sphereFinite (sub_eq_zero.mp heq))
  · exact Or.inl fun z hz heq => OnePoint.coe_ne_infty a (heq.symm.trans (hinfty hz))

end YeChenExp
