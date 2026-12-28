import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.FiniteVI
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WeakConvex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_04

open VariationalNotes.Existence.Specs Filter Topology
namespace FourVolumeAnalysis.AN17

theorem coerciveMonotoneVI :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsReflexive X → ∀
    (K : Set X), IsClosed K → Convex ℝ K → ∀ x₀ ∈ K,
    ∀ (A : X → X →L[ℝ] ℝ),
    (∀ u v : X, 0 ≤ (A v - A u) (v - u)) →
    (∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s)) →
    (∀ x y z : X, Continuous fun t : ℝ => A (x + t • y) z) →
    (∀ b : ℝ, ∃ r : ℝ, ∀ x ∈ K, r ≤ ‖x - x₀‖ → b ≤ A x (x - x₀) / ‖x - x₀‖) →
    ∀ ℓ : X →L[ℝ] ℝ, ∃ u ∈ K, (∀ v ∈ K, 0 ≤ (A u - ℓ) (v - u)) ∧
      ((∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < (A x - A y) (x - y)) →
        ∀ w ∈ K, (∀ v ∈ K, 0 ≤ (A w - ℓ) (v - w)) → w = u) := by
  intro X _ _ _ href K hc hv x₀ h₀ A hm hb hh hco ℓ
  obtain ⟨R, _, _, hfin⟩ := finiteVI K hc hv x₀ h₀ A hm hb hh hco ℓ
  let F : K → X →L[ℝ] ℝ := fun v => A v.val - ℓ
  have hmono (u v : K) : 0 ≤ (F v - F u) (v.val - u.val) := by
    simp only [F, sub_sub_sub_cancel_right]
    exact hm _ _
  let T : K → Set X := fun v => {x | F v x ≤ F v v.val}
  have hclosed (v : K) : @IsClosed X (weakTopology X) (T v) :=
    weakClosed_of_isClosed_convex _ (isClosed_le (F v).continuous continuous_const)
      (convex_halfSpace_le (F v).toLinearMap.isLinear _)
  have hcompact : @IsCompact X (weakTopology X) (Metric.closedBall x₀ R ∩ K) :=
    @IsCompact.inter_right X (weakTopology X) _ _ (weakCompact_closedBall href x₀ R)
      (weakClosed_of_isClosed_convex K hc hv)
  have htest (s : Finset K) :
      ((Metric.closedBall x₀ R ∩ K) ∩ ⋂ v ∈ s, T v).Nonempty := by
    obtain ⟨u, hu, hr, ht⟩ := hfin (Subtype.val '' (s : Set K))
      (s.finite_toSet.image _) (by rintro _ ⟨v, _, rfl⟩; exact v.property)
    refine ⟨u, ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hr.le), hu⟩,
      Set.mem_iInter₂.mpr ?_⟩
    intro v hv'
    have h : 0 ≤ F v (v.val - u) :=
      (ht v.val ⟨v, hv', rfl⟩).trans (sub_nonneg.mp (hmono ⟨u, hu⟩ v))
    rw [map_sub] at h
    exact sub_nonneg.mp h
  obtain ⟨u, ⟨_, hu⟩, hall⟩ :=
    @IsCompact.inter_iInter_nonempty X (weakTopology X) _ K hcompact T hclosed htest
  have hsol : ∀ v ∈ K, 0 ≤ (A u - ℓ) (v - u) := by
    have hdual (v : K) : 0 ≤ F v (v.val - u) := by
      rw [map_sub]
      exact sub_nonneg.mpr (Set.mem_iInter.mp hall v)
    intro v hv'
    refine (mintyTestingForm hv F hmono ?_ ⟨u, hu⟩).mpr hdual ⟨v, hv'⟩
    intro x y
    let d := y.val - x.val
    have hlim : Tendsto (fun t : ℝ => A (x.val + t • d) d - ℓ d)
        (𝓝[>] 0) (𝓝 (F x d)) := by
      simpa [F] using! ((hh x.val d d).sub continuous_const :
        Continuous fun t : ℝ => A (x.val + t • d) d - ℓ d).continuousWithinAt
          (x := 0) (s := Set.Ioi 0) |>.tendsto
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [dite_eq_left (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)]
    rfl
  refine ⟨u, hu, hsol, ?_⟩
  intro hs w hw hwsol
  by_contra hne
  have hp := hs w hw u hu hne
  have h₁ := hsol w hw
  have h₂ := hwsol u hu
  rw [← neg_sub w u, map_neg] at h₂
  simp only [sub_apply] at hp h₁ h₂
  linarith

end FourVolumeAnalysis.AN17
