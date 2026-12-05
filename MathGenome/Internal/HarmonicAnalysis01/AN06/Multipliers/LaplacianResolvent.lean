import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.Mihlin
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.ResolventSymbol
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.TemperedAgreement
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.LaplacianResolvent

/-! Uniform Laplacian resolvents (AN06-D03-09). -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace AN06.Multipliers.Resolvent

open AN06.Fourier
open AN06.Fourier.Tempered (Distribution laplacian multiplier regularLp)
open Mihlin (Exponent StrongOperator HasL2Symbol Agrees PairwiseCompatible)

noncomputable section

private def quadratic {d : ℕ} (ξ : Euclidean d) : ℂ := Complex.ofReal (‖ξ‖ ^ 2)

private def denominator {d : ℕ} (s : ℝ) : Euclidean d → ℂ :=
  (fun _ => 1) + (s : ℂ) • quadratic

private def coefficient (s : ℝ) : ℂ := (s : ℂ) / (2 * (Real.pi : ℂ)) ^ 2

private theorem quadratic_growth (d : ℕ) :
    (quadratic (d := d)).HasTemperateGrowth := by
  unfold quadratic
  fun_prop

private theorem scaled_quadratic_growth (d : ℕ) (s : ℝ) :
    ((s : ℂ) • quadratic (d := d)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (s : ℂ)).smul (quadratic_growth d)

private theorem denominator_growth (d : ℕ) (s : ℝ) :
    (denominator (d := d) s).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const 1).add (scaled_quadratic_growth d s)

private theorem symbol_mul_denominator {d : ℕ} {s : ℝ} (hs : 0 < s) :
    symbol (d := d) s * denominator s = fun _ => 1 := by
  funext ξ
  have hpos : 0 < 1 + s * ‖ξ‖ ^ 2 := by positivity
  change Complex.ofReal ((1 + s * ‖ξ‖ ^ 2)⁻¹) *
    (1 + (s : ℂ) * Complex.ofReal (‖ξ‖ ^ 2)) = 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']

private theorem norm_symbol_le_one {d : ℕ} {s : ℝ} (hs : 0 < s) (ξ : Euclidean d) :
    ‖symbol s ξ‖ ≤ 1 := by
  have h : 1 ≤ 1 + s * ‖ξ‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  rw [symbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ h

private theorem denominator_action {d : ℕ} (s : ℝ) (u : Distribution d) :
    multiplier (denominator s) u = u - coefficient s • laplacian d u := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : coefficient s * (-(2 * (Real.pi : ℂ)) ^ 2) = -(s : ℂ) := by
    unfold coefficient
    field_simp
  rw [Tempered.laplacian_eq_multiplier, smul_smul, hc, neg_smul, sub_neg_eq_add]
  rw [Tempered.multiplier_apply]
  change (Tempered.fourier d).symm
    (TemperedDistribution.smulLeftCLM ℂ (denominator s) (Tempered.fourier d u)) = _
  rw [denominator, TemperedDistribution.smulLeftCLM_add (Function.HasTemperateGrowth.const 1)
    (scaled_quadratic_growth d s), add_apply, map_add]
  rw [TemperedDistribution.smulLeftCLM_const, one_smul,
    TemperedDistribution.smulLeftCLM_smul (quadratic_growth d),
    smul_apply, map_smul, ContinuousLinearEquiv.symm_apply_apply,
    Tempered.multiplier_apply]
  rfl

private theorem inverse_actions {d : ℕ} {s : ℝ} (hs : 0 < s) (u : Distribution d) :
    multiplier (denominator s) (multiplier (symbol s) u) = u ∧
      multiplier (symbol s) (multiplier (denominator s) u) = u := by
  change TemperedDistribution.fourierMultiplierCLM ℂ (denominator s)
      (TemperedDistribution.fourierMultiplierCLM ℂ (symbol s) u) = u ∧
    TemperedDistribution.fourierMultiplierCLM ℂ (symbol s)
      (TemperedDistribution.fourierMultiplierCLM ℂ (denominator s) u) = u
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth hs) (denominator_growth d s),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (denominator_growth d s) (hasTemperateGrowth hs),
    mul_comm (denominator (d := d) s), symbol_mul_denominator hs]
  simp

private theorem strong_convergence {d : ℕ} (p : Exponent)
    (J : ℝ → StrongOperator d p) (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ (s : ℝ), 0 < s → ‖J s‖ ≤ C)
    (hreg : ∀ (s : ℝ), 0 < s → ∀ f, regularLp (J s f) = multiplier (symbol s) (regularLp f))
    (f : Lp ℂ p.val (volume : Measure (Euclidean d))) :
    Tendsto (fun s : ℝ => ‖J s f - f‖) (𝓝[>] 0) (𝓝 0) := by
  have hSchwartz (φ : Schwartz d) :
      Tendsto (fun s : ℝ => ‖J s (φ.toLp p.val volume) - φ.toLp p.val volume‖)
        (𝓝[>] 0) (𝓝 0) := by
    let φp := φ.toLp p.val volume
    let ψ : Schwartz d := Laplacian.laplacian φ
    let ψp := ψ.toLp p.val volume
    have hψ : regularLp ψp = laplacian d (regularLp φp) := by
      simp only [ψp, φp, Tempered.regularLp_toLp]
      change (ψ : Distribution d) =
        LineDeriv.laplacianCLM ℂ (Euclidean d) (Distribution d) (φ : Distribution d)
      rw [TemperedDistribution.laplacianCLM_apply]
      exact (TemperedDistribution.laplacian_toTemperedDistributionCLM_eq φ).symm
    -- The right-inverse equation gives the error in terms of the Schwartz Laplacian.
    let B := ‖(2 * (Real.pi : ℂ)) ^ 2‖⁻¹ * (C * ‖ψp‖)
    have hbound (s : ℝ) (hs : 0 < s) : ‖J s φp - φp‖ ≤ s * B := by
      have hinv : J s (φp - coefficient s • ψp) = φp := by
        apply Tempered.regularLp_injective
        rw [hreg s hs, map_sub, map_smul, hψ, ← denominator_action]
        exact (inverse_actions hs (regularLp φp)).2
      rw [map_sub, map_smul, sub_eq_iff_eq_add] at hinv
      rw [hinv, add_sub_cancel_left, norm_smul, coefficient, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
      calc
        _ ≤ s / ‖(2 * (Real.pi : ℂ)) ^ 2‖ * (C * ‖ψp‖) := by
          gcongr
          exact (J s).le_of_opNorm_le (hJ s hs) ψp
        _ = s * B := by simp [B, div_eq_mul_inv, mul_assoc]
    have hlim : Tendsto (fun s : ℝ => s * B) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ht.mul (tendsto_const_nhds (x := B))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with s hs
      exact hbound s hs
  have hdense : DenseRange (fun φ : Schwartz d => φ.toLp p.val volume) :=
    SchwartzMap.denseRange_toLpCLM p.lt_top.ne
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hk : 0 < C + 1 := by linarith
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp hdense f (ε / (2 * (C + 1))) (by positivity)
  let g := φ.toLp p.val volume
  have hdist : ‖f - g‖ < ε / (2 * (C + 1)) := by simpa [g, dist_eq_norm] using hφ
  have herr : (C + 1) * ‖f - g‖ < ε / 2 := by
    have hh := (lt_div_iff₀ hk).mp (show ‖f - g‖ < (ε / 2) / (C + 1) by
      rwa [div_div])
    rwa [mul_comm]
  have hnear := (Metric.tendsto_nhds.mp (hSchwartz φ)) (ε / 2) (by positivity)
  filter_upwards [hnear, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with s hsg hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hsg ⊢
  have heq : J s f - f = (J s (f - g) - (f - g)) + (J s g - g) := by
    rw [map_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖J s (f - g) - (f - g)‖ + ‖J s g - g‖ := norm_add_le _ _
    _ ≤ (C + 1) * ‖f - g‖ + ‖J s g - g‖ := by
      apply add_le_add_left
      calc
        _ ≤ ‖J s (f - g)‖ + ‖f - g‖ := norm_sub_le _ _
        _ ≤ C * ‖f - g‖ + ‖f - g‖ :=
          add_le_add_left ((J s).le_of_opNorm_le (hJ s hs) _) _
        _ = _ := by rw [add_mul, one_mul]
    _ < ε := by change ‖J s g - g‖ < ε / 2 at hsg; linarith

/-- The positive-parameter Laplacian resolvents on all finite (L^p) spaces
with (1<p), with their canonical (L^2) action and distributional identity. -/
theorem uniform_laplacian_resolvents :
    Specs.AN06.Multipliers.Resolvent.uniformLaplacianResolventsType := by
  intro d hd
  obtain ⟨A, hA, hm⟩ := symbolBound d hd
  obtain ⟨C, hC⟩ := Mihlin.mihlin d hd
  have hex (s : ℝ) : ∃ (T : L2 d →L[ℂ] L2 d) (R : ∀ p : Exponent, StrongOperator d p),
      0 < s → HasL2Symbol T (symbol s) ∧ (∀ p, ‖R p‖ ≤ (C p : ℝ) * A) ∧
        (∀ p, Agrees T p (R p)) ∧ PairwiseCompatible R := by
    by_cases hs : 0 < s
    · obtain ⟨T, hT, _, R, hR, hagree, hcompat, _⟩ := hC (symbol s) A (hm s hs)
      exact ⟨T, R, fun _ => ⟨hT, hR, hagree, hcompat⟩⟩
    · exact ⟨0, fun _ => 0, fun hs' => (hs hs').elim⟩
  choose T J hTJ using hex
  let B (p : Exponent) : ℝ≥0 := C p * ⟨A, hA⟩
  have hJ (p : Exponent) (s : ℝ) (hs : 0 < s) : ‖J s p‖ ≤ (B p : ℝ) :=
    (hTJ s hs).2.1 p
  have hreg (p : Exponent) (s : ℝ) (hs : 0 < s) (f : Lp ℂ p.val volume) :
      regularLp (J s p f) = multiplier (symbol s) (regularLp f) :=
    TemperedAgreement.agreement hd p.one_lt p.lt_top (hasTemperateGrowth hs)
      ⟨1, norm_symbol_le_one hs⟩ (hTJ s hs).1 ((hTJ s hs).2.2.1 p) f
  refine ⟨B, T, J, fun s hs => ⟨(hTJ s hs).1, (hTJ s hs).2.2⟩, fun p => ⟨?_, ?_, ?_⟩⟩
  · intro s hs
    refine ⟨hJ p s hs, (norm_sub_le _ _).trans ?_⟩
    exact add_le_add ContinuousLinearMap.norm_id_le (hJ p s hs)
  · intro s hs f
    change regularLp (J s p f) - coefficient s • laplacian d (regularLp (J s p f)) =
      regularLp f
    rw [← denominator_action, hreg p s hs]
    exact (inverse_actions hs (regularLp f)).1
  · exact strong_convergence p (fun s => J s p) (B p) (B p).coe_nonneg (hJ p) (hreg p)

end
end AN06.Multipliers.Resolvent
