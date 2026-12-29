import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTConfiningConvexity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianTranslations

open Filter Topology
namespace A056.OT

private theorem chordLimit {K D H : ℝ} (hK : 0 < K)
    (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ t * H - K / 2 * t * (1 - t) * D) :
    D ≤ 2 / K * H := by
  have bound : K / 2 * (1 - (0 : ℝ)) * D ≤ H := by
    have lim : Tendsto (fun t : ℝ => K / 2 * (1 - t) * D) (𝓝[>] 0)
        (𝓝 (K / 2 * (1 - (0 : ℝ)) * D)) :=
      (continuous_const.mul (continuous_const.sub continuous_id) |>.mul continuous_const
        |>.continuousWithinAt)
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    apply le_of_mul_le_mul_left _ (show 0 < t from ht)
    linarith only [h t ht ht']
  rw [div_mul_eq_mul_div, le_div_iff₀ hK]
  linarith only [bound]

theorem confiningTransportEntropy : Spec.confiningTransportEntropy := by
  intro d hd K hK V hV hc
  obtain ⟨h₀, hf, hm, _⟩ := (confinement hd hK hV hc).2
  let γ : Pp (E d) 2 (by norm_num) := ⟨gibbsLaw V h₀ hf, hm⟩
  have conv := confiningConvexity hd hK hV hc h₀ hf
  refine ⟨h₀, hf, hm, conv, ?_⟩
  intro μ
  change ((Wp μ γ ^ 2 : ℝ) : EReal) ≤ ((2 / K : ℝ) : EReal) * relativeEntropy μ.law γ.law
  rcases eq_or_lt_of_le (le_top : relativeEntropy μ.law γ.law ≤ ⊤) with ht | ht
  · rw [ht, EReal.coe_mul_top_of_pos (by positivity)]
    exact le_top
  obtain ⟨π, hπ⟩ := exists_powerOptimal γ μ
  obtain ⟨c, _, hgeo⟩ := euclideanDisplacement γ μ π hπ
  have hs := relativeEntropy_self γ.law
  have hγ : relativeEntropy γ.law γ.law < ⊤ := by rw [hs]; exact EReal.zero_lt_top
  have hconv := conv γ μ c hγ ht hgeo
  have he := EReal.coe_toReal ht.ne (EReal.bot_lt_zero.trans_le
    (relativeEntropy_nonneg μ.law γ.law)).ne'
  rw [wp_symm μ γ, ← he, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  apply chordLimit hK
  intro t ht₀ ht₁
  let s : unitInterval := ⟨t, ht₀.le, ht₁.le⟩
  have h := (relativeEntropy_nonneg (c s).law γ.law).trans (hconv.2.2.2 s ht₀ ht₁)
  change (0 : EReal) ≤ ((1 - t : ℝ) : EReal) * relativeEntropy γ.law γ.law +
    (t : EReal) * relativeEntropy μ.law γ.law -
    ((K / 2 * t * (1 - t) * Wp γ μ ^ 2 : ℝ) : EReal) at h
  rwa [hs, mul_zero, zero_add, ← he, ← EReal.coe_mul, ← EReal.coe_sub,
    EReal.coe_nonneg] at h

theorem gaussianTransportEquality : Spec.gaussianTransportEquality := by
  intro d hd K hK a
  obtain ⟨h₀, hf, hμ, hγ, hw, he⟩ := gaussianTranslations hd hK a
  refine ⟨h₀, hf, hμ, hγ, ?_⟩
  rw [hw, he, ← EReal.coe_mul]
  congr 1
  field_simp

end A056.OT
