import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.WholeSobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.FourierSobolev.P102.Sobolev.GagliardoNirenberg

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open scoped ENNReal NNReal
namespace FourVolumeAnalysis.AN17.WholeSobolev
open P102.Sobolev.GagliardoNirenberg

private theorem two_eq : Exponent.two.ennreal = 2 := by
  norm_num [Exponent.two, Exponent.ennreal]

private theorem recip {b c : ℝ≥0∞} (hb : 2 ≤ b) (h : b ≤ c) :
    c.toReal⁻¹ ≤ b.toReal⁻¹ := by
  rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by have : 0 < b := by positivity
                                                        exact this.ne')) (ENNReal.inv_le_inv.mpr h)

theorem theta_critical {d : ℕ} (hd : 3 ≤ d) : theta d (critical d) = 1 := by
  have hd' : (2 : ℝ≥0) < d := by exact_mod_cast (show 2 < d by omega)
  have h : (critical d).toReal⁻¹ = (2 : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    simpa only [critical, ENNReal.coe_toReal, NNReal.coe_ofNat,
      P102.Sobolev.criticalExponent, ExpandedFA.Sobolev.Subcritical.criticalExponent] using
      ExpandedFA.Sobolev.Subcritical.criticalExponent_inv (by norm_num) hd'
  have hp : (0 : ℝ) < d := by positivity
  unfold theta
  rw [h]
  field_simp
  ring

theorem parameters {d : ℕ} (hd : 1 ≤ d) {b : ℝ≥0∞} (hb : admissible d b) :
    0 ≤ theta d b ∧ theta d b ≤ 1 ∧ AllowedRange d 2 2 b ∧ Scaling d 2 2 b (theta d b) := by
  have hp : (0 : ℝ) < d := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_nonneg hp.le
    exact sub_nonneg.mpr (by simpa [one_div] using recip (le_refl 2) hb.1)
  · by_cases h : 3 ≤ d
    · rw [← theta_critical h]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (recip hb.1 (hb.2.2 h)) _) hp.le
    · have hd2 : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
      unfold theta
      nlinarith [show 0 ≤ (d : ℝ) * b.toReal⁻¹ by positivity]
  · rcases lt_trichotomy d 2 with h | h | h
    · exact .inr (.inr ⟨.inl (by exact_mod_cast h), by simp, hb.1⟩)
    · subst d
      exact .inr (.inl ⟨by simp, le_rfl, hb.1, hb.2.1 rfl⟩)
    · refine .inl ⟨by exact_mod_cast h, .inl ⟨hb.1, ?_⟩⟩
      simpa only [sobolevExponent, ENNReal.toNNReal_ofNat, critical] using hb.2.2 h
  · simp only [Scaling, theta, ENNReal.toReal_ofNat]
    field_simp
    ring

private theorem topMeasure (d : ℕ) :
    domainMeasure (⊤ : Opens (Domain d)) = volume := by
  change volume.restrict Set.univ = _
  exact Measure.restrict_univ

private theorem topNorm {d : ℕ} {E : Type} [NormedAddCommGroup E]
    (u : Lp E Exponent.two.ennreal (domainMeasure (⊤ : Opens (Domain d)))) :
    (eLpNorm u Exponent.two.ennreal volume).toReal = ‖u‖ := by
  rw [Lp.norm_def]
  rw [← topMeasure d]

open P102.U4 in
theorem gradient_norm {d : ℕ} (u : Space d)
    (v : P102.U4.Sobolev ℝ (⊤ : Opens (Domain d)) 1 Exponent.two.ennreal)
    (hv : ∀ j, sobolevDerivative v ⟨{j}, by simp⟩ =
      coordinateLp ⊤ Exponent.two (0,j) (grad d u)) :
    (eLpNorm (P102.Sobolev.weakGradient v) Exponent.two.ennreal volume).toReal =
      ‖grad d u‖ := by
  refine Eq.trans ?_ (topNorm (grad d u))
  apply congrArg ENNReal.toReal
  have hg := Lp.memLp (grad d u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at hg
  apply eLpNorm_congr_norm_ae (P102.Sobolev.weakGradient_memLp v).aestronglyMeasurable hg.aestronglyMeasurable
  have he := Filter.eventually_all.mpr fun j =>
    coordinateLp_ae ⊤ Exponent.two (0,j) (grad d u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at he
  filter_upwards [he] with x hx
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
    Fin.sum_univ_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖sobolevDerivative v ⟨{i}, by simp⟩ x‖ ^ 2 = _
  rw [hv, hx i]

set_option maxHeartbeats 800000 in
theorem interpolation : Spec.Interpolation := by
  intro d hd b hb
  obtain ⟨ha, ha1, hr, hs⟩ := parameters hd hb
  rw [← two_eq] at hr hs
  have h2 : 1 ≤ Exponent.two.ennreal := Fact.out
  obtain ⟨C, hC⟩ := whole ℝ d hd Exponent.two.ennreal Exponent.two.ennreal b
    h2 (le_trans (by norm_num) hb.1) _ ha ha1 hr hs
  obtain ⟨e, he, he', _⟩ := Sobolev.scalar_identification
    (⊤ : Opens (Domain d)) Exponent.two
  refine ⟨C + 1, by positivity, fun u => ?_⟩
  have hu := Lp.memLp (scalar d u)
  simp only [Opens.coe_top, Measure.restrict_univ] at hu
  have hv : P102.U4.sobolevUnderlying (e u) = scalar d u := he u
  obtain ⟨hm, h⟩ := hC (e u) (hv.symm ▸ hu)
  rw [hv] at hm h
  refine ⟨hm, ?_⟩
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top (show (C : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg ha (P102.Sobolev.weakGradient_memLp (e u)).eLpNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ha1) hu.eLpNorm_ne_top)
  have hi := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, gradient_norm u (e u) (he' u),
    topNorm (scalar d u)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))

theorem embedding : Spec.Embedding := by
  intro d hd b hb
  obtain ⟨ha, ha1, _⟩ := parameters hd hb
  obtain ⟨C, hc, h⟩ := interpolation d hd b hb
  let K := ‖grad d‖ + ‖scalar d‖ + 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨C * K, by positivity, fun u => ?_⟩
  obtain ⟨hm, hi⟩ := h u
  have hg : ‖grad d u‖ ≤ K * ‖u‖ :=
    (grad d).le_of_opNorm_le (by unfold K; linarith [norm_nonneg (scalar d)]) _
  have hs : ‖scalar d u‖ ≤ K * ‖u‖ :=
    (scalar d).le_of_opNorm_le (by unfold K; linarith [norm_nonneg (grad d)]) _
  refine ⟨hm, hi.trans ?_⟩
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  calc
    _ ≤ (K * ‖u‖) ^ theta d b * (K * ‖u‖) ^ (1 - theta d b) :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hg ha)
        (Real.rpow_le_rpow (norm_nonneg _) hs (sub_nonneg.mpr ha1))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg (by positivity) ha (sub_nonneg.mpr ha1),
        add_sub_cancel, Real.rpow_one]

theorem critical_bound : Spec.Critical := by
  intro d hd
  have hb : admissible d (critical d) := by
    refine ⟨?_, fun h => by omega, fun _ => le_rfl⟩
    have hd' : (2 : ℝ≥0) < d := by exact_mod_cast (show 2 < d by omega)
    have hr : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
    have hh := ExpandedFA.Sobolev.Subcritical.criticalExponent_coe hd'
    simp only [ExpandedFA.Sobolev.Subcritical.criticalExponent, NNReal.coe_ofNat] at hh
    have hh' : (2 : ℝ) ≤ (P102.Sobolev.criticalExponent d 2 : ℝ) := by
      unfold P102.Sobolev.criticalExponent
      rw [hh]
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    unfold critical
    exact_mod_cast (show (2 : ℝ≥0) ≤ P102.Sobolev.criticalExponent d 2 by exact_mod_cast hh')
  obtain ⟨C, hc, h⟩ := interpolation d (by omega) _ hb
  refine ⟨(C ^ 2)⁻¹, by positivity, fun u => ?_⟩
  obtain ⟨hm, hi⟩ := h u
  rw [theta_critical hd, Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at hi
  refine ⟨hm, (inv_mul_le_iff₀ (by positivity)).mpr ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hi 2

end FourVolumeAnalysis.AN17.WholeSobolev
