import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U136.Main
import MathGenome.Internal.FourierSobolev.P102.Sobolev.ConcentrationScaling

/-! R057-P1-02-136. The positive finite Jacobian acts on the extended size
before any conversion to a real number. -/
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev.EndpointNoncompactness
open scoped ENNReal

namespace NotesR057.P102.U136

theorem scaling : Expected.scaling := by
  intro d 𝕜 _ φ hφ x₀ a r hr q
  have hmap : Measure.map (fun x : Space d => r⁻¹ • x) volume =
      ENNReal.ofReal (r ^ d) • volume := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
    simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hr d)]
  have ht : eLpNorm (fun x => φ (r⁻¹ • (x - x₀))) q volume =
      eLpNorm (φ ∘ (fun x : Space d => r⁻¹ • x)) q volume :=
    eLpNorm_comp_measurePreserving
      (hφ.comp (by fun_prop : Continuous (fun x : Space d => r⁻¹ • x))).aestronglyMeasurable
      (measurePreserving_sub_right volume x₀)
  have hj : ENNReal.ofReal (r ^ d) ^ (1 / q).toReal =
      ENNReal.ofReal (r ^ ((d : ℝ) / q.toReal)) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_nonneg
      (pow_nonneg hr.le d) (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ← Real.rpow_natCast_mul hr.le, div_eq_mul_inv]
  change eLpNorm ((r ^ a) • (fun x => φ (r⁻¹ • (x - x₀)))) q volume = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg hr.le _), ht,
    ← eLpNorm_map_measure hφ.aestronglyMeasurable (by fun_prop), hmap,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne',
    hj, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← Real.rpow_add hr]

theorem endpoints : Expected.endpoints := by
  intro d 𝕜 _ φ hφ x₀ a r hr
  have hz : eLpNorm φ 0 volume = 0 := eLpNorm_exponent_zero hφ.aestronglyMeasurable
  refine ⟨hz, ?_, ?_⟩
  · rw [scaling φ hφ x₀ a r hr 0, hz, mul_zero]
  simpa using scaling φ hφ x₀ a r hr ∞

theorem infinite_iff : Expected.infinite_iff := by
  intro d 𝕜 _ φ hφ x₀ a r hr q
  have hn := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr
    (a + (d : ℝ) / q.toReal))).ne'
  rw [scaling φ hφ x₀ a r hr q, ENNReal.mul_eq_top]
  simp [hn]

theorem constant_one : Expected.constant_one := by
  intro d hd 𝕜 _ x₀ a r hr q hq hfin φ
  let : NeZero d := ⟨hd.ne'⟩
  have h : eLpNorm φ q volume = ∞ := by
    unfold φ
    rw [eLpNorm_const' _ hq.ne' hfin.ne, measure_univ_of_isAddLeftInvariant,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq.ne' hfin.ne))]
    simp
  have hs := (infinite_iff φ continuous_const x₀ a r hr q).mpr h
  exact ⟨h, hs, by rw [hs, ENNReal.toReal_top], by rw [h, ENNReal.toReal_top, mul_zero]⟩

theorem restricted : Expected.restricted := by
  intro d 𝕜 _ Ω φ hφ hc hs x₀ ρ a r hb hr hρ q
  have hcont : Continuous (rescale φ x₀ a r) :=
    (hφ.comp ((continuous_id.sub continuous_const).const_smul r⁻¹)).const_smul _
  refine ⟨hφ.memLp_of_hasCompactSupport hc,
    hcont.memLp_of_hasCompactSupport (rescale_compact hc x₀ a hr.ne'), ?_⟩
  rw [eLpNorm_restrict_of_support Ω ((rescale_support
    (hs.trans Metric.ball_subset_closedBall) x₀ a hr hρ).trans hb)]
  exact rescale_eLpNorm hφ hc x₀ a hr q

theorem compatibility : Expected.compatibility := by
  refine ⟨?_, derivative_scaling, family_scalar_scaling⟩
  intro d 𝕜 _ φ hφ x₀ a r hr q
  rw [scaling φ hφ x₀ a r hr q, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

end NotesR057.P102.U136
