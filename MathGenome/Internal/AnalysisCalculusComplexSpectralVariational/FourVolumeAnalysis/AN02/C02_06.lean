import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.CompactModulus
import Batteries.Tactic.OpenPrivate

open Filter Set Topology Specs.D04.C03.HigherInterfaces.Model

namespace FourVolumeAnalysis.AN02

open private weightedNormBound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_05

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem centeredWeight (k : ℕ) (v : ℝ → F) (a : F) (C : ℝ)
    (hc : ContinuousOn v (Icc 0 1)) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t - a‖ ≤ C) :
    ‖(k.factorial : ℝ)⁻¹ • (∫ t in (0 : ℝ)..1, (1-t)^k • v t) -
      ((k+1).factorial : ℝ)⁻¹ • a‖ ≤ C / ((k+1).factorial : ℝ) := by
  have hw : ContinuousOn (fun t : ℝ => (1-t)^k) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).pow k
  have ha : ContinuousOn (fun t : ℝ => (1-t)^k • a) (Icc 0 1) :=
    hw.smul continuousOn_const
  have hv : ContinuousOn (fun t : ℝ => (1-t)^k • v t) (Icc 0 1) := hw.smul hc
  have h := weightedNormBound k (fun t => v t - a) C hb
  simp only [smul_sub] at h
  rw [intervalIntegral.integral_sub (hv.intervalIntegrable_of_Icc zero_le_one)
    (ha.intervalIntegrable_of_Icc zero_le_one), smul_sub,
    intervalIntegral.integral_smul_const, smul_smul,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^k) 1,
    sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, one_div] at h
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, Nat.cast_add, Nat.cast_one]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

private theorem norm_segment_step (h : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖t • h‖ ≤ ‖h‖ := by
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem compactTaylorNext :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (K U : Set E) (f : E → F),
    IsCompact K → IsOpen U → K ⊆ U → ContDiffOn ℝ (↑(k+1 : ℕ)) f U →
    ∀ r : ℝ, 0 < r → ∃ (ρ M : ℝ), 0 < ρ ∧ ρ ≤ r ∧ 0 ≤ M ∧
      ∀ x ∈ K, ∀ h : E, ‖h‖ ≤ ρ →
        (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) ∧
        ‖f (x+h) - taylorPolynomial k f x h‖ ≤ M * ‖h‖^(k+1) / ((k+1).factorial : ℝ) := by
  intro E F _ _ _ _ _ k K U f hK hU hKU hf r hr
  have hc := ((finite_regularity _ U f hU).mp hf).1 (k+1) le_rfl
  obtain ⟨δ, _, M, hδ, hM, _, _, hb⟩ := compactModulus hK hU hKU hc
  refine ⟨min r δ, M, lt_min hr hδ, min_le_left _ _, hM, ?_⟩
  intro x hx h hh
  have htube (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hb x hx (t • h) ‖h‖ (norm_segment_step h ht) (hh.trans (min_le_right _ _))
  have hs := fun t ht => (htube t ht).1
  exact ⟨hs, (segmentTaylor k U f x h hU hf hs).2 M (fun t ht => (htube t ht).2.2)⟩

theorem compactTaylor :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (K U : Set E) (f : E → F),
    IsCompact K → IsOpen U → K ⊆ U → ContDiffOn ℝ k f U →
    ∃ (ρ : ℝ) (ω : ℝ → ℝ), 0 < ρ ∧ (∀ s ∈ Icc 0 ρ, 0 ≤ ω s) ∧
      Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ K, ∀ h : E, ‖h‖ ≤ ρ →
        (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) ∧
        ‖f (x+h) - taylorPolynomial k f x h‖ ≤ ω ‖h‖ / (k.factorial : ℝ) * ‖h‖^k := by
  intro E F _ _ _ _ _ k K U f hK hU hKU hf
  have hc := ((finite_regularity k U f hU).mp hf).1 k le_rfl
  obtain ⟨ρ, ω, _, hρ, _, hw, hlim, hb⟩ := compactModulus hK hU hKU hc
  refine ⟨ρ, ω, hρ, hw, hlim, ?_⟩
  intro x hx h hh
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U :=
    fun t ht => (hb x hx (t • h) ‖h‖ (norm_segment_step h ht) hh).1
  have hd (v : E) (hv : ‖v‖ ≤ ‖h‖) :
      ‖differentialDiagonal (higherDifferential k f (x+v)) h -
        differentialDiagonal (higherDifferential k f x) h‖ ≤ ω ‖h‖ * ‖h‖^k :=
    (diagonal_bound (higherDifferential k f (x+v) - higherDifferential k f x) h).trans
      (mul_le_mul_of_nonneg_right (hb x hx v ‖h‖ hv hh).2.1 (by positivity))
  refine ⟨hs, ?_⟩
  cases k with
  | zero =>
    simpa [taylorPolynomial, differentialDiagonal, higher_zero] using hd h le_rfl
  | succ n =>
    have hp : taylorPolynomial (n+1) f x h = taylorPolynomial n f x h +
        ((n+1).factorial : ℝ)⁻¹ • differentialDiagonal (higherDifferential (n+1) f x) h :=
      Finset.sum_range_succ _ _
    rw [hp, ← sub_sub, (segmentTaylor n U f x h hU hf hs).1, div_mul_eq_mul_div]
    apply centeredWeight
    · let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n+1) => E) F (fun _ => h)
      have hl : Continuous (fun t : ℝ => x + t • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact ev.continuous.comp_continuousOn (hc.comp hl.continuousOn hs)
    · exact fun t ht => hd (t • h) (norm_segment_step h ht)

end FourVolumeAnalysis.AN02
