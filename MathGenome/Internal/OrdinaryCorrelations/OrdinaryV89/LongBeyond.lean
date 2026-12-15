import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongBeyond
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FarTwists
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughDensity
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FarTwists
namespace OrdinaryV89.LongBeyond

open Filter Set LocalUniformity LocalUniformity.ModelSpec

open private log_tendsto loglog_tendsto loglog_pow_le_rpow density_pos
  long_smooth_range smooth_convolution_bound same_character
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar

theorem longBeyond_conditional (hfar : OrdinaryV89.FarTwistsSpec.farTwistsStatement) :
    LongBeyondSpec.longBeyondStatement := by
  obtain ⟨γ, κ, _, _, _, hκ, hfar⟩ := hfar
  refine ⟨κ / 2, by positivity, ?_⟩
  intro A C D hA hC hD
  obtain ⟨B, hB, hfar⟩ := hfar A C hA hC
  obtain ⟨c, _, hc, _, hδ⟩ := OrdinaryV89.RoughDensity.density_scale
  obtain ⟨E, hE, htail⟩ := OrdinaryV89.RoughDensity.smooth_tail (κ / 2) (by positivity)
  refine ⟨B + E, by positivity, ?_⟩
  filter_upwards [hfar, hδ, htail, ModelData.cutoff_eventually_gt C,
    loglog_pow_le_rpow 2 hc (show 0 < κ / 2 by positivity), long_smooth_range D hD,
    log_tendsto.eventually_ge_atTop 1, loglog_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with X hfar hδ htail hcut hs hrange hL hl hX
  intro f a hf hm hn ha hbeyond
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hLp : 0 < modelLog X := zero_lt_one.trans_le hL
  have hfc := ModelData.completeExtension_one_bounded f hf
  have hfm := ModelData.completeExtension_multiplicative f
  have hden : (roughDensity (modelCutoff X))⁻¹ ≤ modelLog X ^ (κ / 2) := by
    have hp := density_pos (modelCutoff X)
    have hpow := Real.rpow_pos_of_pos hLp (κ / 2)
    have hlp : 0 < modelLogLog X := zero_lt_one.trans_le hl
    rw [modelCutoff, Real.log_exp] at hδ
    rw [inv_le_comm₀ hp hpow]
    calc
      (modelLog X ^ (κ / 2))⁻¹ ≤ c / modelLogLog X ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hpow (pow_pos hlp _), one_mul]
        exact hs
      _ ≤ _ := hδ.1
  intro Z v hZ₁ hZ₂ hv Q _ hQ χ
  have hZ : 0 ≤ Z := (mul_nonneg hXp.le (Real.rpow_nonneg hLp.le _)).trans hZ₁
  have hrough (ψ : ModelCharacter) (hψ : (ψ.character.conductor : ℝ) ≤ modelLog X ^ C)
      (d : ℕ) (hd : d ∈ smoothNumbers (modelCutoff X))
      (hd' : (d : ℝ) ≤ modelDivisorCutoff X) :
      ‖RoughSpec.twistedRoughSum (modelCutoff X) (Z / (d : ℝ)) (completeExtension f)
          ψ.character v‖ ≤ B * (Z / (d : ℝ) * modelLog X ^ (-κ)) := by
    have hsep :
        (⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
            ⟨(a.xi.level : ℕ), a.xi.character⟩ ∨
          2 * modelLog X ^ (1 / 50 : ℝ) < |v - a.tau| := by
      rcases hbeyond with hcond | htau
      · left
        intro he
        have he' := same_character he
        subst ψ
        exact (not_lt_of_ge hψ) hcond
      · right
        have htri := abs_add_le v (-(v - a.tau))
        rw [show v + -(v - a.tau) = a.tau by ring, abs_neg] at htri
        linarith
    have hZd := hrange Z hZ₁ hZ₂ d hd.1 hd'
    have hlo : modelLower X ≤ X * Real.exp (-(modelLogLog X ^ 5) / 2) := by
      unfold modelLower
      gcongr
      have hpow : 0 ≤ modelLogLog X ^ 5 := by positivity
      linarith
    have hp : 0 < Z / (d : ℝ) :=
      (mul_pos hXp (Real.exp_pos _)).trans_le hZd.1
    have hr := (hfar f a hf hm hn ha ψ hψ v hv hsep (completeExtension f) (.inl rfl)).2
      (Z / (d : ℝ)) ⟨hlo.trans hZd.1, hZd.2⟩
    rw [div_le_iff₀ hp] at hr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hr
  have hbound := smooth_convolution_bound χ (completeExtension f) (completeExtension f)
    hZ hLp.le hB.le zero_le_one hQ (hQ.trans hcut.le) hfc hfc
    (fun d hd m hm => hfm d m hd.1 hm) hrough htail.1 htail.2
  refine hbound.trans ?_
  calc
    _ ≤ B * (Z * modelLog X ^ (-κ)) * modelLog X ^ (κ / 2) +
        1 * Z * (E * modelLog X ^ (-(κ / 2))) := by gcongr
    _ = _ := by
      rw [mul_assoc B (Z * _), mul_assoc Z, ← Real.rpow_add hLp,
        show -κ + κ / 2 = -(κ / 2) by ring]
      unfold modelLog
      ring

end OrdinaryV89.LongBeyond

theorem _root_.«OrdinaryV89».«LongBeyond».«longBeyond» : _root_.«OrdinaryV89».«LongBeyondSpec».«longBeyondStatement» :=
  @_root_.«OrdinaryV89».«LongBeyond».«longBeyond_conditional» (@_root_.«OrdinaryV89».«FarTwists».«farTwists»)
