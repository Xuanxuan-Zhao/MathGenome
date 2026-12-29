import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_GAMMA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GammaMoments

open Filter MeasureTheory Set Complex
open scoped Topology
namespace JointExpansions.AN14

private lemma regularGamma {z : ℂ} (h : Gamma z ≠ 0) : AnalyticAt ℂ Gamma z :=
  (meromorphicNFAt_iff_analyticAt_or.mp (MeromorphicNFOn.Gamma (mem_univ z))).resolve_right
    (fun hp => h hp.2.2)

theorem Gamma_continuation : Meromorphic Gamma ∧
    ∀ z : ℂ, (∀ n : ℕ, z ≠ -(n : ℂ)) → AnalyticAt ℂ Gamma z :=
  ⟨Meromorphic.Gamma, fun _ h => regularGamma (Gamma_ne_zero h)⟩

theorem Gamma_halfPlane (z : ℂ) (hz : 0 < z.re) :
    Gamma z = GammaIntegral z ∧ AnalyticAt ℂ Gamma z ∧
    ∀ k : ℕ, IntegrableOn (gammaMoment k z) (Ioi 0) ∧
      iteratedDeriv k Gamma z = ∫ t in Ioi (0 : ℝ), gammaMoment k z t :=
  ⟨Gamma_eq_integral hz, regularGamma (Gamma_ne_zero_of_re_pos hz),
    fun k => ⟨gammaMoment_integrable k z hz, iteratedDeriv_Gamma_eq_integral k z hz⟩⟩

theorem Gamma_normalization :
    Gamma 1 = 1 ∧ (∀ x : ℝ, Gamma x = (Real.Gamma x : ℂ)) ∧
    (∀ z : ℂ, z ≠ 0 → Gamma (z + 1) = z * Gamma z) ∧
    ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a, Gamma (z + 1) = z * Gamma z := by
  refine ⟨Gamma_one, Gamma_ofReal, Gamma_add_one, fun a => ?_⟩
  by_cases ha : a = 0
  · subst a
    exact eventually_mem_nhdsWithin.mono fun z hz => Gamma_add_one z hz
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds ha)] with z hz
    exact Gamma_add_one z hz

private lemma Gamma_cancel (n : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-↑n) ∧ g (-↑n) = (-1 : ℂ)^n / n.factorial ∧
      ∀ᶠ z in 𝓝 (-↑n : ℂ), z ≠ -↑n → g z = (z + n) * Gamma z := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, add_zero]
    refine ⟨fun z => Gamma (z + 1), ?_, by simp, Eventually.of_forall Gamma_add_one⟩
    exact (regularGamma (z := 0 + 1) (by simp)).comp (f := fun z : ℂ => z + 1) (by fun_prop)
  | succ n ih =>
    obtain ⟨g, hg, hv, he⟩ := ih
    have hs : -(↑(n+1) : ℂ) + 1 = -↑n := by push_cast; ring
    have hn : -(↑(n+1) : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have ht : Tendsto (fun z : ℂ => z + 1) (𝓝 (-↑(n+1))) (𝓝 (-↑n)) :=
      hs ▸ (continuous_add_const (1 : ℂ)).tendsto (-↑(n+1))
    refine ⟨fun z => g (z + 1) / z, ?_, ?_, ?_⟩
    · have ha : AnalyticAt ℂ g (-↑(n+1) + 1) := hs.symm ▸ hg
      exact (ha.comp (f := fun z : ℂ => z + 1) (by fun_prop)).div analyticAt_id hn
    · dsimp only
      rw [hs, hv, Nat.factorial_succ, pow_succ]
      push_cast
      rw [div_div, mul_neg, div_neg, mul_neg_one, neg_div, mul_comm (n.factorial : ℂ)]
    · filter_upwards [ht.eventually he, isOpen_ne.mem_nhds hn] with z h hz
      intro hne
      have hne' : z + 1 ≠ -↑n := by rw [← hs]; exact mt add_right_cancel hne
      rw [h hne', Gamma_add_one z hz, Nat.cast_succ]
      have h0 : z ≠ 0 := hz
      field_simp
      <;> ring

theorem Gamma_simplePole (n : ℕ) :
    meromorphicOrderAt Gamma (-(n : ℂ)) = -1 ∧
    Tendsto (fun z : ℂ => (z + n) * Gamma z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / n.factorial)) := by
  obtain ⟨g, hg, hv, he⟩ := Gamma_cancel n
  have he' : ∀ᶠ z in 𝓝[≠] (-↑n : ℂ), g z = (z + n) * Gamma z :=
    eventually_nhdsWithin_iff.mpr he
  constructor
  · change meromorphicOrderAt Gamma (-↑n) = ↑(-1 : ℤ)
    refine (meromorphicOrderAt_eq_int_iff (Meromorphic.Gamma _)).mpr ⟨g, hg, ?_, ?_⟩
    · rw [hv]
      exact div_ne_zero (pow_ne_zero _ (by simp)) (by exact_mod_cast n.factorial_ne_zero)
    · filter_upwards [he', self_mem_nhdsWithin] with z hz hne
      have h0 : z - -↑n ≠ 0 := sub_ne_zero.mpr hne
      rw [zpow_neg_one, smul_eq_mul, hz, ← sub_neg_eq_add z, inv_mul_cancel_left₀ h0]
  · rw [← hv]
    exact (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he'

end JointExpansions.AN14
