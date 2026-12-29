import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_A01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonicDecay
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCosineEigenvalues
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056.Geometry.C06_A01
open GHarmonicEstimates GHarmonicDecay GCosineEigenvaluesSpec
open private cts from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRotationDerivatives

variable {n : ℕ}
local instance : IsFiniteMeasure (σ n) := by unfold σ; infer_instance

private lemma transform_series (f : ℕ → UnitSphere n → ℝ)
    (hf : ∀ l, Continuous (f l)) (b : ℕ → ℝ) (s : Summable b)
    (bd : ∀ l v, ‖f l v‖ ≤ b l) (u : UnitSphere n) :
    cosineTransform (fun v => ∑' l, f l v) u = ∑' l, cosineTransform (f l) u := by
  let K := fun v : UnitSphere n => |⟪u.val, v.val⟫_ℝ|
  have hc : Continuous K := (continuous_const.inner continuous_subtype_val).abs
  have hk : Integrable K (σ n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi (l : ℕ) : Integrable (fun v => K v * f l v) (σ n) :=
    (hc.mul (hf l)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun l => ∫ v, ‖K v * f l v‖ ∂σ n) := by
    apply (s.mul_left (∫ v, ‖K v‖ ∂σ n)).of_norm_bounded
    intro l
    rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _), ← integral_mul_const]
    apply integral_mono (hi l).norm (hk.norm.mul_const _)
    intro v
    change ‖K v * f l v‖ ≤ ‖K v‖ * b l
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bd l v) (norm_nonneg _)
  simpa only [cosineTransform, K, tsum_mul_left] using (integral_tsum_of_summable_integral_norm hi hs).symm

theorem inversion : C06_A01Spec.inversion := by
  intro n hn h hh he
  choose Y hY using fun l => projection hn l hh
  obtain ⟨ev, _, nz, C, hC, bound⟩ := GCosineEigenvalues.eigenvalues hn
  let a := fun l : ℕ => (mu n (l / 2))⁻¹
  have ha (l : ℕ) : |a l| ≤ C * (1 + (l : ℝ))^n := by
    apply (bound (l / 2)).trans
    have e : 2 * ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast (show 2 * (l / 2) ≤ l by omega)
    gcongr
  let f := fun l => a l • Y l
  have hf (l) : f l ∈ sphericalHarmonics n l :=
    (sphericalHarmonics n l).smul_mem _ (hY l).2.1
  obtain ⟨smooth, sums⟩ := rescaled hn hh Y hY a ⟨C, n, ha⟩
  refine ⟨fun v => ∑' l, f l v, smooth, ?_, ?_⟩
  · intro u
    apply tsum_congr
    intro l
    rcases Nat.even_or_odd l with hl | hl
    · rw [GHarmonicBasis.parity hn (hf l), hl.neg_one_pow, one_mul]
    · simp [f, odd_zero hn hh he hl (hY l)]
  · intro u
    obtain ⟨b, s, bd⟩ := (sums []).1
    rw [transform_series f (fun l => cts (harmonicSmooth (hf l))) b s bd u,
      ← (expansion hn hh Y hY u).tsum_eq]
    apply tsum_congr
    intro l
    rcases Nat.even_or_odd l with hl | hl
    · obtain ⟨k, rfl⟩ := hl
      rw [← two_mul, ev k _ (hf _) u]
      simp only [f, a, Pi.smul_apply, smul_eq_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        ← mul_assoc, mul_inv_cancel₀ (nz k), one_mul]
    · rw [odd_zero hn hh he hl (hY l)]
      simp [f, odd_zero hn hh he hl (hY l), cosineTransform]

end A056.Geometry.C06_A01
