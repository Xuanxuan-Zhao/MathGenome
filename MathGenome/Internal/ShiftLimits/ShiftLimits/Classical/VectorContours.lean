import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.VectorContours
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApHilbert
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApNeumann
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApRiesz
import Mathlib.Analysis.Complex.RemovableSingularity

open Complex Filter Metric Set MeasureTheory
open scoped Topology NNReal ENNReal Interval

namespace ShiftLimits.Classical.VectorContours

open OrdinaryV89 ApHilbertSpec

theorem circleSums : Specs.CircleSums := by
  intro H _ _ _ F U a r hr hcircle hF
  exact ApHilbert.circleRiemannSums H hr (hF.mono hcircle)

theorem circleChordSums : Specs.CircleChordSums := by
  intro H _ _ _ F a r hr hF ε hε
  let γ := circleMap a r
  let f := F ∘ γ
  have hf : Continuous f := hF.comp_continuous (continuous_circleMap a r)
    (circleMap_mem_sphere a hr)
  have hγ : Continuous (deriv γ) := by
    rw [show deriv γ = fun t ↦ circleMap 0 r t * I from funext (deriv_circleMap a r)]
    exact (continuous_circleMap 0 r).mul continuous_const
  let T := 2 * Real.pi
  let C := ε / (2 * T)
  have hT : 0 < T := by dsimp [T]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Icc 0 T)))
      (C / (r + 1)) (by positivity)
  refine ⟨δ, hδ, fun n t τ ht hstart hend hmesh ↦ ?_⟩
  change t n = T at hend
  let g := fun x ↦ deriv γ x • f x
  have hg : Continuous g := hγ.smul hf
  have hpiece (j : ℕ) (hj : j < n) :
      ‖(γ (t (j+1)) - γ (t j)) • f (τ j) - (∫ x in t j..t (j+1), g x)‖ ≤
        C * (t (j+1) - t j) := by
    have hmono := ht (Nat.le_succ j)
    have hsub : Icc (t j) (t (j+1)) ⊆ Icc 0 T :=
      Icc_subset_Icc (hstart ▸ ht (Nat.zero_le j)) (hend ▸ ht (Nat.succ_le_of_lt hj))
    have hInt :
        ∫ x in t j..t (j+1), deriv γ x = γ (t (j+1)) - γ (t j) :=
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hasDerivAt_circleMap a r x).differentiableAt)
        (hγ.intervalIntegrable ..)
    have hconst : IntervalIntegrable (fun x ↦ deriv γ x • f (τ j)) volume (t j) (t (j+1)) :=
      (hγ.smul continuous_const).intervalIntegrable ..
    rw [← hInt, ← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_sub hconst (hg.intervalIntegrable ..)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hmono)])
    intro x hx
    rw [uIoc_of_le hmono] at hx
    have hx' : x ∈ Icc (t j) (t (j+1)) := ⟨hx.1.le, hx.2⟩
    obtain ⟨hτ, hlen⟩ := hmesh j hj
    have hdist : dist (τ j) x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2, hx'.1, hx'.2]
    have hb := (hclose _ (hsub hτ) _ (hsub hx') hdist).le
    rw [dist_eq_norm] at hb
    change ‖deriv γ x • f (τ j) - deriv γ x • f x‖ ≤ C
    rw [← smul_sub, norm_smul]
    have hd : ‖deriv γ x‖ = r := by
      simp [γ, deriv_circleMap, abs_of_nonneg hr]
    rw [hd]
    calc
      r * ‖f (τ j) - f x‖ ≤ (r + 1) * (C / (r + 1)) := by gcongr; linarith
      _ = C := by field_simp
  change ‖(∑ j ∈ Finset.range n, (γ (t (j+1)) - γ (t j)) • f (τ j)) -
    (∫ x in 0..T, g x)‖ < ε
  rw [← hstart, ← hend, ← intervalIntegral.sum_integral_adjacent_intervals
    (fun j _ ↦ hg.intervalIntegrable (t j) (t (j+1))), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        ‖(γ (t (j+1)) - γ (t j)) • f (τ j) - (∫ x in t j..t (j+1), g x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, C * (t (j+1) - t j) :=
      Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.mp hj)
    _ = ε / 2 := by
      rw [← Finset.mul_sum, Finset.sum_range_sub t n, hstart, hend, sub_zero]
      change C * T = ε / 2
      dsimp [C]
      field_simp
    _ < ε := by linarith

theorem cauchyTaylor : Specs.CauchyTaylor :=
  ApHilbert.vectorTaylor

theorem laurent : Specs.Laurent := by
  intro H _ _ _ F G U a m hU ha hG hF hclear r hr hdisc
  have hweak : WeakHolomorphic G U := by
    intro h
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds ha)).mp
    refine ⟨?_, ((innerSL ℂ h).continuous.comp_continuousOn hG).continuousAt (hU.mem_nhds ha)⟩
    have htest := ((differentiableOn_id.sub_const a).pow m).mul (hF h)
    apply htest.congr
    intro z hz
    change innerSL ℂ h (G z) = (z - a)^m * innerSL ℂ h (F z)
    rw [hclear hz, map_smul, smul_eq_mul]
  exact ApHilbert.vectorLaurent H hU ha hG hweak hclear r hr hdisc

theorem boundedLinearImages : Specs.BoundedLinearImages :=
  ApHilbert.boundedLinearImages

theorem mappedWeakHolomorphic : Specs.MappedWeakHolomorphic := by
  intro H K _ _ _ _ _ _ L F U hU hF hw
  refine ⟨L.continuous.comp_continuousOn hF, fun k ↦ ?_⟩
  exact (innerSL ℂ k).differentiable.comp_differentiableOn
    (L.differentiable.comp_differentiableOn (cauchyTaylor H hU hF hw).1)

theorem companionPairing : Specs.CompanionPairing :=
  ApRiesz.companionInnerProduct

theorem analyticHeightStrip : Specs.AnalyticHeightStrip :=
  ApHilbert.analyticHeightStrip

theorem cutoffJetValues : Specs.CutoffJetValues :=
  ApHilbert.cutoffJetValues

theorem forcingSupport : Specs.ForcingSupport :=
  ApHilbert.forcingSupport

private theorem localLaurent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℂ → H} {a : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ (fun z ↦ (z - a)^m • F z) a) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      Specs.LaurentExpansion F (fun z ↦ (z - a)^m • F z) a r m := by
  obtain ⟨R, hR, hG⟩ := hF.exists_ball_analyticOnNhd
  have hDiff := hG.differentiableOn
  refine ⟨R / 2, by positivity, fun r hr hrR ↦ ?_⟩
  have hrlt : r < R := by linarith
  exact ApHilbert.vectorLaurent H isOpen_ball (mem_ball_self hR) hDiff.continuousOn
    (fun h ↦ (innerSL ℂ h).differentiable.comp_differentiableOn hDiff)
    (fun _ _ ↦ rfl) ⟨r, hr.le⟩ hr (closedBall_subset_ball hrlt)

theorem finiteHeightStrip : Specs.FiniteHeightStrip := by
  intro X _ _ _ _ μ _ y hy N w A e s₀ hA he
  let V := fun s ↦ ∑ i, A i s • (w i * heightPower y hy (e i s))
  have hV : MeromorphicAt V s₀ := by
    apply MeromorphicAt.fun_sum
    intro i _
    have hw := ((analyticHeightStrip X y hy (w i)).2.1 (e i s₀)).comp (he i)
    exact (hA i).fun_smul hw.meromorphicAt
  obtain ⟨m, hm⟩ := hV
  have hLp : AnalyticAt ℂ (fun s ↦ (s - s₀)^m • ContinuousMap.toLp 2 μ ℂ (V s)) s₀ := by
    simpa only [Function.comp_def, map_smul] using
      ((ContinuousMap.toLp 2 μ ℂ).analyticAt _).comp hm
  exact ⟨m, hm, localLaurent hLp⟩

theorem stripLaurent : Specs.StripLaurent := by
  intro X _ _ _ _ μ _ y hy χ hχ A B s₀ hA hB
  obtain ⟨m, hJ, hB₀, hp⟩ := ApHilbert.meromorphicForcing X μ y hy χ hχ A B s₀ hA hB
  let V := fun s ↦ ContinuousMap.toLp 2 μ ℂ (meanJet y hy χ hχ A B s 0)
  have hV : AnalyticAt ℂ (fun s ↦ (s - s₀)^m • V s) s₀ := by
    have h0 := analyticAt_pi_iff.mp hJ 0
    simpa only [V, Pi.smul_apply, Function.comp_def, map_smul] using
      ((ContinuousMap.toLp 2 μ ℂ).analyticAt _).comp h0
  obtain ⟨RV, hRV, hLV⟩ := localLaurent hV
  obtain ⟨RB, hRB, hLB⟩ := localLaurent hB₀
  refine ⟨m, hp, hV, hB₀, min RV RB, lt_min hRV hRB, fun r hr hle ↦ ?_⟩
  exact ⟨hLV r hr (hle.trans (min_le_left ..)), hLB r hr (hle.trans (min_le_right ..))⟩

theorem operatorComplete : Specs.OperatorComplete :=
  ApNeumann.operatorComplete

theorem neumannSeries : Specs.NeumannSeries := by
  intro H _ _ _ A c hAc hc
  obtain ⟨S, hS, hl, hr, htail⟩ := ApNeumann.neumannSeries A c hAc hc
  exact hS.tsum_eq.symm ▸ (show HasSum (fun j : ℕ ↦ A ^ j) S ∧
    (1 - A) * S = 1 ∧ S * (1 - A) = 1 ∧
    ∀ n : ℕ, ‖S - ∑ j ∈ Finset.range n, A ^ j‖ ≤ c ^ n / (1 - c) from
    ⟨hS, hl, hr, htail⟩)

end ShiftLimits.Classical.VectorContours
