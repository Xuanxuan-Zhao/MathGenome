import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeightedLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWeightedMoment
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWeightedDensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace A056.OT

variable {d : ℕ} {μ : Measure (E d)} {F : Type} [NormedAddCommGroup F]

private lemma normTwo {f : E d → F} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp [Real.sqrt_eq_rpow, Real.rpow_two]

private lemma sqCauchy {u : ℕ → E d → F} {g : E d → F}
    (hu : ∀ n, MemLp (u n) 2 μ)
    (ht : Tendsto (fun n => eLpNorm (u n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, ‖(u p.1 - u p.2) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have h := (ht.comp h₁).add (ht.comp h₂)
  rw [zero_add] at h
  have t : Tendsto (fun p : ℕ × ℕ => eLpNorm (u p.1 - u p.2) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
    intro p
    dsimp only [Function.comp_apply]
    rw [← sub_sub_sub_cancel_right (u p.1) (u p.2) g]
    exact eLpNorm_sub_le (by norm_num)
  have s := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤) |>.comp t).pow 2
  simp only [Function.comp_def, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0)] at s
  refine s.congr fun p => ?_
  rw [normTwo ((hu _).sub (hu _)), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private lemma weightedConvergence [IsFiniteMeasure μ]
    {C : ℝ} (bound : ∀ h : E d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∫ x, ‖x‖ ^ 2 * h x ^ 2 ∂μ) ≤
        C * ((∫ x, h x ^ 2 ∂μ) + ∫ x, ‖gradient h x‖ ^ 2 ∂μ))
    {g : E d → ℝ} {G : E d → E d} (hg : MemLp g 2 μ)
    (u : ℕ → E d → ℝ) (hu : ∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n))
    (ht : Tendsto (fun n => eLpNorm (u n - g) 2 μ) atTop (𝓝 0))
    (hs : Tendsto (fun n => eLpNorm (gradient (u n) - G) 2 μ) atTop (𝓝 0)) :
    MemLp (fun x => ‖x‖ * g x) 2 μ ∧
    Tendsto (fun n => eLpNorm (fun x => ‖x‖ * u n x - ‖x‖ * g x) 2 μ) atTop (𝓝 0) := by
  have h₁ (n) : MemLp (u n) 2 μ :=
    (hu n).1.continuous.memLp_of_hasCompactSupport (hu n).2
  have h₂ (n) : MemLp (gradient (u n)) 2 μ := by
    let L := (InnerProductSpace.toDual ℝ (E d)).symm
    exact (L.continuous.comp ((hu n).1.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
      (((hu n).2.fderiv ℝ).comp_left (map_zero L))
  let w := fun n (x : E d) => ‖x‖ * u n x
  let v := fun x => ‖x‖ * g x
  have hw (n) : MemLp (w n) 2 μ :=
    (continuous_norm.mul (hu n).1.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun x => ‖x‖) (hu n).2)
  have hv : AEStronglyMeasurable v μ :=
    continuous_norm.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have t := ((sqCauchy h₁ ht).add (sqCauchy h₂ hs)).const_mul C
  rw [zero_add, mul_zero] at t
  have a : Tendsto (fun p : ℕ × ℕ => ∫ x, ‖(w p.1 - w p.2) x‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    rintro ⟨i,j⟩
    have he : gradient (u i - u j) = gradient (u i) - gradient (u j) := by
      funext x
      simp only [gradient, Pi.sub_apply, fderiv_sub ((hu i).1.differentiable (by simp) x)
        ((hu j).1.differentiable (by simp) x), map_sub]
    have b := bound (u i - u j) ((hu i).1.sub (hu j).1) ((hu i).2.sub (hu j).2)
    rw [he] at b
    simpa only [w, Pi.sub_apply, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow] using b
  have c : Tendsto (fun p : ℕ × ℕ => eLpNorm (w p.1 - w p.2) 2 μ) atTop (𝓝 0) := by
    simp only [normTwo ((hw _).sub (hw _))]
    simpa using ENNReal.tendsto_ofReal a.sqrt
  obtain ⟨r,hr,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simp) ht).exists_seq_tendsto_ae
  have lim : Tendsto (fun n => eLpNorm (w n - v) 2 μ) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨p,hp⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.mp c ε hε)
    filter_upwards [eventually_ge_atTop p.1] with n hn
    apply Lp.eLpNorm_le_of_ae_tendsto (f := fun k => w n - w (r k)) (u := atTop)
      _ (fun k => ((hw n).sub (hw (r k))).aestronglyMeasurable) ((hw n).aestronglyMeasurable.sub hv)
    · filter_upwards [ha] with x hx
      exact tendsto_const_nhds.sub (hx.const_mul ‖x‖)
    · filter_upwards [hr.tendsto_atTop.eventually (eventually_ge_atTop p.2)] with k hk
      exact hp (n,r k) ⟨hn,hk⟩
  obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp lim 1 one_pos).exists
  have hm : MemLp (w n - v) 2 μ :=
    hn.trans_lt ENNReal.one_lt_top
  exact ⟨by simpa using (hw n).sub hm, lim⟩

theorem weightedLimit : Spec.weightedLimit := by
  intro d hd K hK V hV hc h₀ hf γ g G hw hnorm hG
  have hi : Integrable (fun x => g x ^ 2) γ := by
    by_contra h
    rw [integral_undef h] at hnorm
    exact zero_ne_one hnorm
  have hl : LocallyIntegrable g volume := by
    refine locallyIntegrable_iff.mpr fun s hs => ?_
    letI : IsFiniteMeasure ((volume : Measure (E d)).restrict s) :=
      ⟨by simpa using hs.measure_lt_top (μ := volume)⟩
    exact (hw.1 s hs).1.integrable (by norm_num)
  have hm : AEStronglyMeasurable g γ :=
    (hl.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume
      (fun x => ENNReal.ofReal (Real.exp (-V x))))).smul_measure (gibbsMass V)⁻¹
  have hg := (memLp_two_iff_integrable_sq hm).mpr hi
  obtain ⟨C,_,bound⟩ := weightedMoment hd hK hV hc h₀ hf
  obtain ⟨u,hu,ht,hs⟩ := weightedDensity hK hV.continuous hc h₀ hf g G hw hg hG
  have hmem := (weightedConvergence bound hg u hu ht hs).1
  refine ⟨hmem, fun f h₁ h₂ h₃ => (weightedConvergence bound hg f h₁ h₂ h₃).2, ?_⟩
  let ν := γ.withDensity (fun x => ENNReal.ofReal (g x ^ 2))
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _),
      hnorm, ENNReal.ofReal_one]
  refine ⟨⟨ν,hν⟩, rfl, 0, ?_⟩
  change Integrable (fun x : E d => dist 0 x ^ (2 : ℝ)) ν
  unfold ν
  rw [integrable_withDensity_iff_integrable_smul₀'
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal (by simp)]
  simpa only [dist_zero_left, Real.rpow_two, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul, mul_pow, mul_comm] using hmem.integrable_sq

end A056.OT
