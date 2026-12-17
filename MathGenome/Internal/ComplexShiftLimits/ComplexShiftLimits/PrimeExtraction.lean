import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Approximation
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped Topology

namespace ComplexShiftLimits

open PrimeExtractionSpec

noncomputable section

private theorem delta_div_right (N : ℕ) (v u a : Phase) :
    delta N (v / a) (u / a) = delta N v u := by
  simp only [delta, ShiftSpec.delta, ShiftLimits.Phase.delta]
  apply Finset.sum_congr rfl
  intro p _
  change ‖(↑(v p / a p) : ℂ) - ↑(u p / a p)‖ ^ 2 / (p : ℝ) = _
  rw [Circle.coe_div, Circle.coe_div, ← sub_div, norm_div, Circle.norm_coe, div_one]

private theorem delta_mono_cutoff {M N : ℕ} (h : M ≤ N) (v u : Phase) :
    delta M v u ≤ delta N v u := by
  simp only [delta, ShiftSpec.delta, ShiftLimits.Phase.delta]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans h⟩, hp.2⟩
  · intro p _ _
    positivity

private theorem norm_arg_le_chord (z : Circle) :
    |Complex.arg (z : ℂ)| ≤ (Real.pi / 2) * ‖(z : ℂ) - 1‖ := by
  let a := Complex.arg (z : ℂ)
  have ha : |a / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have hsin := Real.mul_abs_le_abs_sin ha
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  have h := (div_le_iff₀ Real.pi_pos).mp
    (show |a| / Real.pi ≤ |Real.sin (a / 2)| by convert hsin using 1; ring)
  have hnorm : ‖(z : ℂ) - 1‖ = 2 * |Real.sin (a / 2)| := by
    rw [← Circle.exp_arg z, Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hnorm]
  linarith

private theorem admissible_of_delta_bound (w : Phase) {C : ℝ}
    (h : ∀ M, delta M w 1 ≤ C) : ResidueSpec.AdmissiblePhase w := by
  classical
  let K : ℝ := (Real.pi / 2) ^ 2
  apply summable_of_sum_le (c := K * C) (fun p : Nat.Primes => by positivity)
  intro S
  let val : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let M := S.sup (fun p : Nat.Primes => p.val)
  have hsub : S.map val ⊆ (Finset.Icc 1 M).filter Nat.Prime := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨q.property.one_lt.le, Finset.le_sup (f := Subtype.val) hq⟩,
        q.property⟩
  have hsum : (∑ p ∈ S, ‖(w p.val : ℂ) - 1‖ ^ 2 / (p.val : ℝ)) ≤ delta M w 1 := by
    have hmap :
        (∑ p ∈ S, ‖(w p.val : ℂ) - 1‖ ^ 2 / (p.val : ℝ)) =
          ∑ p ∈ S.map val, ‖(w p : ℂ) - 1‖ ^ 2 / (p : ℝ) :=
      (Finset.sum_map S val (fun p => ‖(w p : ℂ) - 1‖ ^ 2 / (p : ℝ))).symm
    rw [hmap]
    simp only [delta, ShiftSpec.delta, ShiftLimits.Phase.delta, ShiftLimits.Phase.one_eval,
      Circle.coe_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ p ∈ S, K * (‖(w p.val : ℂ) - 1‖ ^ 2 / (p.val : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      dsimp only [K]
      rw [← mul_div_assoc, ← mul_pow]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p.val)
      change Complex.arg (w p.val : ℂ) ^ 2 ≤ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_arg_le_chord (w p.val)) 2
    _ ≤ K * delta M w 1 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ K * C := mul_le_mul_of_nonneg_left (h M) (by positivity)

private theorem delta_bound_of_prime_limits (N : ℕ → Positive) (r : ℕ → Phase) (w : Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) {C : ℝ}
    (hC : ∀ᶠ j in atTop, delta (N j : ℕ) (r j) 1 ≤ C)
    (hw : ∀ p : ℕ, p.Prime → Tendsto (fun j => r j p) atTop (𝓝 (w p))) :
    ∀ M, delta M w 1 ≤ C := by
  intro M
  have hs : Tendsto (fun j => delta M (r j) 1) atTop (𝓝 (delta M w 1)) := by
    simp only [delta, ShiftSpec.delta, ShiftLimits.Phase.delta]
    apply tendsto_finsetSum
    intro p hp
    have hcont : Continuous (fun z : Circle => ‖(z : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2 / (p : ℝ)) :=
      ((continuous_subtype_val.sub continuous_const).norm.pow 2).div_const _
    exact hcont.continuousAt.tendsto.comp (hw p (Finset.mem_filter.mp hp).2)
  apply le_of_tendsto hs
  filter_upwards [hC, (tendsto_atTop.mp hN) M] with j hj hM
  exact (delta_mono_cutoff hM (r j) 1).trans hj

private def ratio (v : Phase) (χ : ModelCharacter) (s : ℝ) : Phase :=
  v / (characterStar χ * twist s)

private theorem ratio_delta (N : ℕ) (v : Phase) (χ : ModelCharacter) (s : ℝ) :
    delta N (ratio v χ s) 1 = delta N v (characterStar χ * twist s) := by
  simpa only [div_self', ratio] using
    delta_div_right N v (characterStar χ * twist s) (characterStar χ * twist s)

private theorem approximation_subseq {v : Phase} {N : ℕ → Positive} {χ : ModelCharacter}
    {t : ℕ → ℝ} (h : IsFixedCharacterApproximation v N χ t) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : IsFixedCharacterApproximation v (N ∘ σ) χ (t ∘ σ) := by
  obtain ⟨hN, C, hC⟩ := h
  exact ⟨hN.comp hσ.tendsto_atTop, C, hσ.tendsto_atTop.eventually hC⟩

theorem extractFixedPrimeData : fixedStatement := by
  intro v N χ t s h ht
  let w := ratio v χ s
  obtain ⟨hN, C, hC⟩ := h
  have hw (p : ℕ) : Tendsto (fun j => ratio v χ (t j) p) atTop (𝓝 (w p)) := by
    have hc : Continuous (fun a : ℝ =>
        v p / (characterStar χ p * Circle.exp (a * Real.log (p : ℝ)))) :=
      continuous_const.div' (continuous_const.mul (Circle.exp.continuous.comp
        (continuous_id.mul continuous_const)))
    exact hc.continuousAt.tendsto.comp ht
  have hbound : ∀ᶠ j in atTop, delta (N j : ℕ) (ratio v χ (t j)) 1 ≤ C := by
    exact hC.mono fun j hj => (ratio_delta _ _ _ _).trans_le hj.1
  have hadm := admissible_of_delta_bound w
    (delta_bound_of_prime_limits N _ w hN hbound (fun p _ => hw p))
  obtain ⟨η, σ, hσ, hη⟩ := CompactSpace.tendsto_subseq
    (fun j => centreRotation w (N j : ℕ) * twist s (N j : ℕ))
  refine ⟨w, η, σ, hσ, ⟨hadm, ?_⟩, hη⟩
  symm
  change characterStar χ * (v / (characterStar χ * twist s)) * twist s = v
  rw [mul_right_comm, mul_div_cancel]

private theorem residual_delta_bound (N : ℕ) (v w : Phase) (χ : ModelCharacter) (s : ℝ)
    {C : ℝ} (hr : delta N (ratio v χ s) 1 ≤ C) (hw : delta N w 1 ≤ C) :
    delta N (movingResidual v χ w (fun _ => s) 0) 1 ≤ 4 * C := by
  have heq : movingResidual v χ w (fun _ => s) 0 = ratio v χ s / w := by
    change v / (characterStar χ * w * twist s) = v / (characterStar χ * twist s) / w
    rw [div_div, mul_right_comm (characterStar χ) w]
  rw [heq, ← div_self' w, delta_div_right]
  have hs := ShiftLimits.Phase.sqrt_delta_triangle N (ratio v χ s) 1 w
  have hsym : ShiftLimits.Phase.delta N 1 w = ShiftLimits.Phase.delta N w 1 := by
    unfold ShiftLimits.Phase.delta
    simp_rw [norm_sub_rev (↑((1 : Phase) _) : ℂ)]
  rw [hsym] at hs
  have hb := hs.trans (add_le_add (Real.sqrt_le_sqrt hr) (Real.sqrt_le_sqrt hw))
  have hn : 0 ≤ delta N (ratio v χ s) w := by simp only [delta, ShiftSpec.delta, ShiftLimits.Phase.delta]; positivity
  have hC : 0 ≤ C := (show 0 ≤ delta N w 1 by simp only [delta, ShiftSpec.delta, ShiftLimits.Phase.delta]; positivity).trans hw
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt hn, ← two_mul, mul_pow, Real.sq_sqrt hC] at hsq
  norm_num at hsq
  exact hsq

theorem extractPrimeRatios : ratioStatement := by
  intro v N χ t h
  obtain ⟨a, σ, hσ, ha⟩ := CompactSpace.tendsto_subseq
    (fun j (p : ℕ) => ratio v χ (t j) p)
  let w := ofPrimeValues a
  have hw (p : ℕ) (hp : p.Prime) :
      Tendsto (fun j => ratio v χ (t (σ j)) p) atTop (𝓝 (w p)) := by
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime a p hp]
    exact tendsto_pi_nhds.mp ha p
  obtain ⟨hN, C, hC⟩ := approximation_subseq h hσ
  have hbound : ∀ᶠ j in atTop, delta (N (σ j) : ℕ) (ratio v χ (t (σ j))) 1 ≤ C :=
    hC.mono fun j hj => (ratio_delta _ _ _ _).trans_le hj.1
  have hδ := delta_bound_of_prime_limits (N ∘ σ) _ w hN hbound hw
  obtain ⟨η, τ, hτ, hη⟩ := CompactSpace.tendsto_subseq
    (fun j => centreRotation w (N (σ j) : ℕ))
  refine ⟨w, η, σ ∘ τ, hσ.comp hτ, admissible_of_delta_bound w hδ,
    fun p => (hw p.val p.property).comp hτ.tendsto_atTop,
    ⟨fun j => (N (σ (τ j))).property, hN.comp hτ.tendsto_atTop, ?_, ?_⟩, hη⟩
  · intro p hp
    have heq (j : ℕ) : movingResidual v χ w (t ∘ (σ ∘ τ)) j p =
        ratio v χ (t (σ (τ j))) p / w p := by
      change v p / (characterStar χ p * w p * twist (t (σ (τ j))) p) =
        v p / (characterStar χ p * twist (t (σ (τ j))) p) / w p
      rw [div_div, mul_right_comm (characterStar χ p) (w p)]
    simp_rw [heq]
    simpa only [div_self', Function.comp_apply] using ((hw p hp).comp hτ.tendsto_atTop).div_const (w p)
  · have hb := hτ.tendsto_atTop.eventually hbound
    have hres : ∀ᶠ j in atTop, delta (N (σ (τ j)) : ℕ)
        (movingResidual v χ w (t ∘ (σ ∘ τ)) j) 1 ≤ 4 * C :=
      hb.mono fun j hj => residual_delta_bound _ v w χ _ hj (hδ _)
    obtain ⟨k, hk⟩ := eventually_atTop.mp hres
    let cost (j : ℕ) : ℝ :=
      delta (N (σ (τ j)) : ℕ) (movingResidual v χ w (t ∘ (σ ∘ τ)) j) 1
    let D := max (4 * C) ((Finset.range (k + 1)).sup' (by simp) cost)
    refine ⟨D, fun j => ?_⟩
    change cost j ≤ D
    by_cases hj : k ≤ j
    · exact (hk j hj).trans (le_max_left _ _)
    · exact (Finset.le_sup' cost (Finset.mem_range.mpr (by omega : j < k + 1))).trans
        (le_max_right _ _)

theorem extractPrimeData : extractionStatement := by
  intro v N χ t h
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨k, hk⟩ := eventually_atTop.mp hC
  let ι : ℕ → ℕ := fun j => j + k
  have hι : StrictMono ι := fun _ _ hab => Nat.add_lt_add_right hab k
  obtain ⟨σ, hσ, hscale | hscale⟩ := extractTwistScale (N ∘ ι) (t ∘ ι) C
    (h.1.comp hι.tendsto_atTop) (fun j => (hk (j + k) (by omega)).2)
  · obtain ⟨s, _, hs, _⟩ := hscale
    obtain ⟨w, η, τ, hτ, hw, hη⟩ :=
      extractFixedPrimeData v (N ∘ (ι ∘ σ)) χ (t ∘ (ι ∘ σ)) s
        (approximation_subseq h (hι.comp hσ)) hs
    exact ⟨ι ∘ σ ∘ τ, hι.comp (hσ.comp hτ),
      approximation_subseq h (hι.comp (hσ.comp hτ)),
      Or.inl ⟨s, w, η, hs.comp hτ.tendsto_atTop, hw, hη⟩⟩
  · obtain ⟨d, β, hd₁, hd₂⟩ := hscale
    obtain ⟨w, η, τ, hτ, hw, hp, hr, hη⟩ :=
      extractPrimeRatios v (N ∘ (ι ∘ σ)) χ (t ∘ (ι ∘ σ))
        (approximation_subseq h (hι.comp hσ))
    exact ⟨ι ∘ σ ∘ τ, hι.comp (hσ.comp hτ),
      approximation_subseq h (hι.comp (hσ.comp hτ)),
      Or.inr ⟨d, β, w, η, ⟨hd₁.comp hτ.tendsto_atTop, hd₂.comp hτ.tendsto_atTop⟩,
        hw, hp, hr, hη⟩⟩

end
end ComplexShiftLimits
