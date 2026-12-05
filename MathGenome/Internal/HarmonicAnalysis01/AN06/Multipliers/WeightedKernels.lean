import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.MihlinData
import MathGenome.Internal.FourierSobolev.P102.U3.MihlinDyadicKernels

/-! Weighted Plancherel estimates for the dyadic kernels of AN06-D03-07. -/

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform

namespace AN06.Multipliers.Mihlin

open AN06.Fourier (Euclidean)

noncomputable section

private theorem norm_two_smul {d : ℕ} (x : Euclidean d) :
    ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem annulus_zero_of_small {d : ℕ} {χ : Euclidean d → ℝ}
    (hχ : IsCutoff χ) {x : Euclidean d} (hx : ‖x‖ ≤ (1 / 2 : ℝ)) :
    annulus χ x = 0 := by
  have hsmall : ‖x‖ ≤ 1 := by linarith
  have hsmall' : ‖(2 : ℝ) • x‖ ≤ 1 := by rw [norm_two_smul]; linarith
  change χ x - χ ((2 : ℝ) • x) = 0
  rw [hχ.2.2.1 x hsmall, hχ.2.2.1 _ hsmall', sub_self]

private theorem annulus_zero_of_large {d : ℕ} {χ : Euclidean d → ℝ}
    (hχ : IsCutoff χ) {x : Euclidean d} (hx : 2 ≤ ‖x‖) :
    annulus χ x = 0 := by
  have hlarge : 2 ≤ ‖(2 : ℝ) • x‖ := by rw [norm_two_smul]; linarith
  change χ x - χ ((2 : ℝ) • x) = 0
  rw [hχ.2.2.2 x hx, hχ.2.2.2 _ hlarge, sub_self]

private theorem annulus_complex_contDiff {d : ℕ} {χ : Euclidean d → ℝ}
    (hχ : IsCutoff χ) : ContDiff ℝ ∞ (fun ξ => (annulus χ ξ : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (hχ.1.sub (hχ.1.comp (contDiff_id.const_smul (2 : ℝ))))

private theorem annulus_complex_tsupport {d : ℕ} {χ : Euclidean d → ℝ}
    (hχ : IsCutoff χ) :
    tsupport (fun ξ => (annulus χ ξ : ℂ)) ⊆ Metric.closedBall 0 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlarge
  exact hξ (by simp [annulus_zero_of_large hχ hlarge.le])

private theorem hasCompactSupport_of_tsupport_in_ball {d : ℕ} {E : Type*} [Zero E]
    {f : Euclidean d → E} (hf : tsupport f ⊆ Metric.closedBall 0 2) :
    HasCompactSupport f :=
  (isCompact_closedBall (0 : Euclidean d) 2).of_isClosed_subset isClosed_closure hf

/-- The annular cutoff removes the singularity of the dilated symbol at zero. -/
theorem annularSymbol_regularity {d : ℕ} {χ : Euclidean d → ℝ} (hχ : IsCutoff χ)
    {m : Euclidean d → ℂ} {A : ℝ} (hm : SymbolBound m A) (j : ℤ) :
    (∀ ξ : Euclidean d, ‖ξ‖ ≤ (1 / 2 : ℝ) → annularSymbol χ m j ξ = 0) ∧
      ContDiff ℝ (order d) (annularSymbol χ m j) ∧
      tsupport (annularSymbol χ m j) ⊆ Metric.closedBall 0 2 := by
  have hzero (ξ : Euclidean d) (hξ : ‖ξ‖ ≤ (1 / 2 : ℝ)) : annularSymbol χ m j ξ = 0 := by
    change m (scale j • ξ) * (annulus χ ξ : ℂ) = 0
    simp [annulus_zero_of_small hχ hξ]
  refine ⟨hzero, ?_, tsupport_mul_subset_right.trans (annulus_complex_tsupport hχ)⟩
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Euclidean d) (by norm_num : (0 : ℝ) < 1 / 2)]
      with x hx
    exact hzero x (le_of_lt (by simpa using hx))
  · have hξ' : scale j • ξ ≠ 0 := smul_ne_zero (P102.U3.Mihlin.scale_ne_zero j) hξ
    have hmξ := hm.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')
    have hj : ContDiffAt ℝ (order d) (fun x : Euclidean d => scale j • x) ξ :=
      (contDiff_id.const_smul (scale j)).contDiffAt
    exact (hmξ.comp ξ hj).mul ((annulus_complex_contDiff hχ).of_le (by simp)).contDiffAt

private theorem scaledSymbol_all_derivative_bounds {d : ℕ} (hd : 1 ≤ d)
    {g : Euclidean d → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (hgz : ∀ ξ, ‖ξ‖ ≤ (1 / 2 : ℝ) → g ξ = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A →
      ∀ (j : ℤ) (n : ℕ), n ≤ order d → ∀ ξ,
        ‖iteratedFDeriv ℝ n (fun x => m (scale j • x) * g x) ξ‖ ≤ D * A := by
  choose c hc0 hc using fun n : Fin (order d + 1) =>
    P102.U3.Mihlin.scaledSymbol_mul_derivative_bound hd hg hgs hgz
      (Nat.le_of_lt_succ n.isLt)
  refine ⟨∑ n, c n, Finset.sum_nonneg (fun n _ => hc0 n), ?_⟩
  intro m A hm j n hn ξ
  let i : Fin (order d + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  exact (hc i m A hm j ξ).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => hc0 k) (Finset.mem_univ i))
      (P102.U3.Mihlin.symbol_bound_nonneg hd hm))

private theorem annularSymbol_frequency_bounds {d : ℕ} (hd : 1 ≤ d)
    {χ : Euclidean d → ℝ} (hχ : IsCutoff χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A →
      ∀ (j : ℤ) (n : ℕ), n ≤ order d → ∀ ξ,
        ‖iteratedFDeriv ℝ n (annularSymbol χ m j) ξ‖ ≤ D * A ∧
        ∀ k : Fin d,
          ‖iteratedFDeriv ℝ n
            (fun y => (2 * (Real.pi : ℂ) * Complex.I) •
              (inner ℝ y (P102.U3.coordinateVector k)) • annularSymbol χ m j y) ξ‖ ≤ D * A := by
  let η : Euclidean d → ℂ := fun ξ => (annulus χ ξ : ℂ)
  have hη : ContDiff ℝ ∞ η := annulus_complex_contDiff hχ
  have hηs : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_in_ball (annulus_complex_tsupport hχ)
  have hηz (ξ : Euclidean d) (hξ : ‖ξ‖ ≤ (1 / 2 : ℝ)) : η ξ = 0 := by
    simp [η, annulus_zero_of_small hχ hξ]
  let g (k : Fin d) (ξ : Euclidean d) : ℂ :=
    (2 * (Real.pi : ℂ) * Complex.I) • (inner ℝ ξ (P102.U3.coordinateVector k)) • η ξ
  have hg (k : Fin d) : ContDiff ℝ ∞ (g k) :=
    ((contDiff_id.inner ℝ contDiff_const).smul hη).const_smul _
  have hgs (k : Fin d) : HasCompactSupport (g k) := by
    have hinner : HasCompactSupport (fun ξ => inner ℝ ξ (P102.U3.coordinateVector k) • η ξ) :=
      HasCompactSupport.smul_left (f := fun ξ => inner ℝ ξ (P102.U3.coordinateVector k)) hηs
    exact HasCompactSupport.smul_left (f := fun _ => 2 * (Real.pi : ℂ) * Complex.I) hinner
  have hgz (k : Fin d) (ξ : Euclidean d) (hξ : ‖ξ‖ ≤ (1 / 2 : ℝ)) : g k ξ = 0 := by
    simp [g, hηz ξ hξ]
  obtain ⟨c, hc0, hc⟩ := scaledSymbol_all_derivative_bounds hd hη hηs hηz
  choose b hb0 hb using fun k => scaledSymbol_all_derivative_bounds hd (hg k) (hgs k) (hgz k)
  have hbSum : 0 ≤ ∑ k, b k := Finset.sum_nonneg (fun k _ => hb0 k)
  refine ⟨c + ∑ k, b k, add_nonneg hc0 hbSum, ?_⟩
  intro m A hm j n hn ξ
  have hA := P102.U3.Mihlin.symbol_bound_nonneg hd hm
  constructor
  · exact (hc m A hm j n hn ξ).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hbSum) hA)
  · intro k
    have he : (fun y => m (scale j • y) * g k y) =
        (fun y => (2 * (Real.pi : ℂ) * Complex.I) •
          (inner ℝ y (P102.U3.coordinateVector k)) • annularSymbol χ m j y) := by
      funext y
      simp only [g, η, P102.U3.Mihlin.annularSymbol, smul_eq_mul, Complex.real_smul]
      ring
    rw [← he]
    exact (hb k m A hm j n hn ξ).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun l _ => hb0 l) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left hc0)) hA)

private theorem compactSymbol_inverse_contDiff {d : ℕ} {a : Euclidean d → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) : ContDiff ℝ ∞ (𝓕⁻ a) := by
  have hF : ContDiff ℝ ∞ (𝓕 a) := by
    apply Real.contDiff_fourier
    intro n _
    exact ((continuous_norm.pow n).mul ha.norm).integrable_of_hasCompactSupport hs.norm.mul_left
  have he : 𝓕⁻ a = fun x => 𝓕 a (-x) := funext (Real.fourierInv_eq_fourier_neg a)
  rw [he]
  exact hF.comp contDiff_neg

/-- The inverse blocks are smooth, with their weighted (L^2) norms and
weighted gradient norms bounded uniformly over the scale. -/
theorem inverseKernel_weighted_bounds {d : ℕ} (hd : 1 ≤ d)
    {χ : Euclidean d → ℝ} (hχ : IsCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A → ∀ j : ℤ,
        ContDiff ℝ ∞ (inverseKernel χ m j) ∧
        MemLp (fun x => ((1 + ‖x‖) ^ order d : ℝ) • inverseKernel χ m j x) 2 volume ∧
        MemLp (fun x => ((1 + ‖x‖) ^ order d : ℝ) • gradient (inverseKernel χ m j) x) 2 volume ∧
        lpNorm (fun x => ((1 + ‖x‖) ^ order d : ℝ) • inverseKernel χ m j x) 2 volume +
          lpNorm (fun x => ((1 + ‖x‖) ^ order d : ℝ) • gradient (inverseKernel χ m j) x) 2 volume
          ≤ C * A := by
  obtain ⟨D, hD0, hD⟩ := annularSymbol_frequency_bounds hd hχ
  let V := lpNorm ((Metric.closedBall (0 : Euclidean d) 2).indicator (fun _ => (1 : ℝ))) 2 volume
  let H : ℝ := 2 ^ (order d - 1) * (1 + (d : ℝ) ^ order d)
  have hV : 0 ≤ V := lpNorm_nonneg
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨(1 + d) * H * V * D, by positivity, ?_⟩
  intro m A hm j
  obtain ⟨_, ha, has⟩ := annularSymbol_regularity hχ hm j
  have hcs := hasCompactSupport_of_tsupport_in_ball has
  have hDA := mul_nonneg hD0 (P102.U3.Mihlin.symbol_bound_nonneg hd hm)
  refine ⟨compactSymbol_inverse_contDiff ha.continuous hcs,
    P102.U3.Mihlin.compactSymbol_inverse_weighted_memLp ha hcs, ?_, ?_⟩
  · apply MemLp.of_eval_piLp
    intro k
    simpa only [P102.U3.Mihlin.gradient, P102.U3.Mihlin.inverseKernel, PiLp.smul_apply,
      PiLp.toLp_apply] using
      P102.U3.Mihlin.compactSymbol_inverse_fderiv_weighted_memLp ha hcs (P102.U3.coordinateVector k)
  · have hkernel := P102.U3.Mihlin.compactSymbol_inverse_weighted_lpNorm_le_of_opNorm_bound
      ha has hDA (fun n hn ξ => (hD m A hm j n hn ξ).1)
    have hgrad := P102.U3.Mihlin.compactSymbol_inverse_gradient_weighted_lpNorm_le_of_opNorm_bound
      ha has hDA (fun k n hn ξ => (hD m A hm j n hn ξ).2 k)
    calc
      _ ≤ H * (D * A * V) + d * (H * (D * A * V)) := add_le_add hkernel hgrad
      _ = _ := by ring

end

end AN06.Multipliers.Mihlin
