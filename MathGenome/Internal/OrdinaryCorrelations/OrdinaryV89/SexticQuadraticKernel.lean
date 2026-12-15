import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticQuadraticKernel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdeals
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticLargeSieve
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZGamma
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate

namespace OrdinaryV89.SexticQuadraticKernel

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec SieveNormSpec SeparationSpec
open Set
open scoped ContDiff

noncomputable section

private def logWindow : Window ℝ where
  core := Icc (-2 * Real.log 2) 0
  outer := Ioi (-2 * Real.log 2 - 1)
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioi
  core_subset := fun _ hx => (sub_lt_self _ zero_lt_one).trans_le hx.1

private theorem normRatio_mem {S : Set (Ideal Integer)} {M : ℝ} (hM : 1 ≤ M)
    (m : Band S M) : (idealNorm m.val : ℝ) / M ∈ Icc (1 : ℝ) 2 := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  exact ⟨(le_div_iff₀ hp).2 (by simpa using m.property.2.2.1),
    (div_le_iff₀ hp).2 m.property.2.2.2.le⟩

private theorem logRatio_mem {S : Set (Ideal Integer)} {M : ℝ} (hM : 1 ≤ M)
    (m : Band S M) : -2 * Real.log ((idealNorm m.val : ℝ) / M) ∈ logWindow.core := by
  obtain ⟨hl, hu⟩ := normRatio_mem hM m
  have hp := zero_lt_one.trans_le hl
  exact ⟨by linarith [Real.log_le_log hp hu], by linarith [Real.log_nonneg hl]⟩

private theorem exp_logRatio {q : ℝ} (hq : 0 < q) :
    Real.exp (-2 * Real.log q) = 1 / q ^ 2 := by
  rw [show -2 * Real.log q = -(Real.log q + Real.log q) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log hq, pow_two, one_div]

private def euler (f : ℝ → ℂ) (y : ℝ) : ℂ := y • deriv f y

private theorem deriv_exp_comp {f : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    deriv (fun x => f (b * Real.exp x)) = fun x => euler f (b * Real.exp x) := by
  funext x
  have hy : b * Real.exp x ∈ Ioi (0 : ℝ) := mul_pos hb (Real.exp_pos x)
  have hfd := ((hf.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  exact (hfd.scomp x ((Real.hasDerivAt_exp x).const_mul b)).deriv

private theorem sharp_log_bound {I : CompactRatios} :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : Test I), SexticRows.Spec.testBoundValue V →
      ∀ T b : ℝ, 0 < T → T ≤ b →
        HasCjBound 2 logWindow.outer (fun x => ZGammaSpec.sharp V.val (b * Real.exp x))
          (D * (1 + T)⁻¹ ^ (6 : ℕ)) := by
  obtain ⟨C, hC, hsharp⟩ := ZGamma.sharpEstimate I.lower I.upper I.lower_pos I.lower_le_upper
  let d := min 1 (Real.exp (-2 * Real.log 2 - 1))
  have hd : 0 < d := lt_min zero_lt_one (Real.exp_pos _)
  refine ⟨C / d ^ 6, by positivity, ?_⟩
  intro V hV T b hT hb x hx
  have hsupp : tsupport V.val ⊆ Icc I.lower I.upper :=
    closure_minimal V.property.2 isClosed_Icc
  have hm : GinvSpec.IsMellinTest V.val :=
    ⟨V.property.1, isCompact_Icc.of_isClosed_subset isClosed_closure hsupp,
      fun y hy => I.lower_pos.trans_le (hsupp hy).1⟩
  have hV' (j : ℕ) (hj : j ≤ 40) (y : ℝ) : ‖iteratedDeriv j V.val y‖ ≤ 1 := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hV y (mem_univ y)).2 j hj
  obtain ⟨hsmooth, hdecay⟩ := hsharp V.val hm hsupp 1 zero_le_one hV'
  let f := ZGammaSpec.sharp V.val
  change ContDiffOn ℝ 6 f (Ioi 0) at hsmooth
  have hb' := hT.trans_le hb
  have hy : b * Real.exp x ∈ Ioi (0 : ℝ) := mul_pos hb' (Real.exp_pos x)
  have h₁ : ContDiffOn ℝ 1 f (Ioi 0) := hsmooth.of_le (by norm_num)
  have he : ContDiffOn ℝ 1 (euler f) (Ioi 0) := by
    exact contDiff_id.contDiffOn.smul (hsmooth.deriv_of_isOpen isOpen_Ioi (by norm_num))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdx : d ≤ Real.exp x :=
    (min_le_right _ _).trans (Real.exp_le_exp.mpr hx.le)
  have hden : d * (1 + T) ≤ 1 + b * Real.exp x := by
    rw [mul_add, mul_one]
    exact add_le_add hd₁ (by
      calc
        d * T ≤ Real.exp x * T := mul_le_mul_of_nonneg_right hdx hT.le
        _ ≤ b * Real.exp x := by
          rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hb (Real.exp_pos x).le)
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ 2 (fun y => f (b * Real.exp y)) x
    have hf : ContDiffAt ℝ 2 f (b * Real.exp x) :=
      (hsmooth.of_le (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds hy)
    have hg : ContDiffAt ℝ 2 (fun y => b * Real.exp y) x :=
      (contDiff_const.mul Real.contDiff_exp).contDiffAt
    exact ContDiffAt.comp (f := fun y => b * Real.exp y) (g := f) x hf hg
  · intro j hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have heq : iteratedDeriv j (fun x => f (b * Real.exp x)) x =
        (euler^[j] f) (b * Real.exp x) := by
      interval_cases j
      · rfl
      · rw [iteratedDeriv_succ, iteratedDeriv_zero, deriv_exp_comp hb' h₁]
        rfl
      · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
          deriv_exp_comp hb' h₁, deriv_exp_comp hb' he]
        rfl
    rw [heq]
    calc
      _ ≤ C * 1 / (1 + b * Real.exp x) ^ 6 := hdecay j (by omega) _ hy
      _ ≤ C / (d * (1 + T)) ^ 6 := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left hC.le (by positivity)
          (pow_le_pow_left₀ (by positivity) hden _)
      _ = _ := by rw [mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv (C / d ^ 6)]

private theorem sum_with_zero_extension {α : Type} {R : Type} [AddCommMonoid R]
    (s : Finset α) (f g : α → R) (h : ∀ i ∈ s, f i = g i)
    (hz : ∀ i ∉ s, f i = 0) :
    ∑ᶠ i, f i = ∑ i ∈ s, g i := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · exact Finset.sum_congr rfl h
  · intro i hi
    by_contra hn
    exact hi (hz i hn)

private theorem smooth_rows_of_sieve
    {S : Set (Ideal Integer)} {M N B : ℝ} (hB : 0 ≤ B)
    (hsieve : ∀ z : Band S M → ℂ, outputMass (M := N) z ≤ B * mass z)
    (ms : Finset (Band S M)) (ns : Finset (Band S N))
    (r : Band S M → ℂ) (x : Band S M → ℝ) :
    SmoothRows logWindow 0 ns ms (fun n m => r m * entry n m) x
      (Real.sqrt B * rowNorm ms r) := by
  classical
  let : Finite (Band S N) := ZSieveNorm.finite_band S N
  let := Fintype.ofFinite (Band S N)
  refine ⟨by unfold rowNorm; positivity, ?_⟩
  intro test _ _ htest
  let z : Band S M → ℂ := fun m => if m ∈ ms then r m * test (x m) else 0
  have htest₀ (v : ℝ) : ‖test v‖ ≤ 1 := by
    simpa using (htest v (mem_univ v)).2 0 (le_refl 0)
  have hm : mass z ≤ ∑ m ∈ ms, ‖r m‖ ^ 2 := by
    unfold mass
    rw [sum_with_zero_extension ms _ (fun m => ‖r m * test (x m)‖ ^ 2)
      (by intro m hm; simp [z, hm]) (by intro m hm; simp [z, hm])]
    exact Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left (htest₀ (x m)) (norm_nonneg (r m))) _
  have he (n : Band S N) :
      columnSum ms (fun n m => r m * entry n m) x test n =
        ∑ᶠ m, z m * entry n m := by
    unfold columnSum
    symm
    apply sum_with_zero_extension ms
    · intro m hh
      simp [z, hh, mul_right_comm]
    · intro m hh
      simp [z, hh]
  unfold rowNorm
  simp_rw [he]
  rw [← Real.sqrt_mul hB]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ outputMass (M := N) z := by
      rw [outputMass, finsum_eq_sum_of_fintype]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ns)
        (by intros; positivity)
    _ ≤ B * mass z := hsieve z
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hB

private theorem pairing_bound {ι : Type} (s : Finset ι) (a f : ι → ℂ) :
    ‖∑ n ∈ s, a n * f n‖ ≤ rowNorm s a * rowNorm s f := by
  calc
    _ ≤ ∑ n ∈ s, ‖a n * f n‖ := norm_sum_le _ _
    _ = ∑ n ∈ s, ‖a n‖ * ‖f n‖ := by simp only [norm_mul]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem estimate : Spec.estimate := by
  intro moduli S hS I ε hε
  obtain ⟨C, hC, hsieve⟩ := QuadraticLargeSieve.large_sieve moduli S hS (ε + ε) (by positivity)
  obtain ⟨D, hD, hsharp⟩ := sharp_log_bound (I := I)
  obtain ⟨E, hE, hsep⟩ := Separation.linear ℝ logWindow 0 2 (by simp [Module.finrank_self])
  refine ⟨E * D * Real.sqrt C, by positivity, ?_⟩
  intro M N T hM hN hT V hV ms ns r a
  let x (m : Band S M) := -2 * Real.log ((idealNorm m.val : ℝ) / M)
  let b (n : Band S N) := T * ((idealNorm n.val : ℝ) / N)
  let K (n : Band S N) (y : ℝ) := ZGammaSpec.sharp V.val (b n * Real.exp y)
  let A (n : Band S N) (m : Band S M) := r m * entry n m
  let B := C * ((2 * M * N) ^ ε) ^ 2 * (M + N)
  have hMN : 0 < 2 * M * N :=
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hM)) (zero_lt_one.trans_le hN)
  have hp : 0 ≤ (2 * M * N) ^ ε := Real.rpow_nonneg hMN.le _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : ∀ z : Band S M → ℂ, outputMass (M := N) z ≤ B * mass z := by
    intro z
    have h := hsieve N M hN hM z
    rwa [show 2 * N * M = 2 * M * N by ring, add_comm N M,
      Real.rpow_add hMN, ← pow_two] at h
  have hK (n : Band S N) : HasCjBound 2 logWindow.outer (K n)
      (D * (1 + T)⁻¹ ^ (6 : ℕ)) := by
    apply hsharp V hV T (b n) hT
    simpa only [b, mul_one] using
      mul_le_mul_of_nonneg_left (normRatio_mem hN n).1 hT.le
  have hnorm := hsep ns ms A x K (D * (1 + T)⁻¹ ^ (6 : ℕ))
    (Real.sqrt B * rowNorm ms r) (by positivity) (fun m _ => logRatio_mem hM m)
    (fun n _ => hK n) (smooth_rows_of_sieve hB hs ms ns r x)
  let f (n : Band S N) := ∑ m ∈ ms, A n m * K n (x m)
  change rowNorm ns f ≤ _ at hnorm
  have he :
      (∑ m ∈ ms, ∑ n ∈ ns, r m * a n *
        residueSymbolPower 6 m.val 3 (normalizedGenerator n.val) *
        ZGammaSpec.sharp V.val (T * ((idealNorm n.val : ℝ) / N) /
          ((idealNorm m.val : ℝ) / M) ^ 2)) = ∑ n ∈ ns, a n * f n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    simp only [f, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hm : 0 < (idealNorm m.val : ℝ) / M := zero_lt_one.trans_le (normRatio_mem hM m).1
    simp only [A, K, b, x, exp_logRatio hm, entry, ← div_eq_mul_one_div]
    rw [(SexticIdeals.sextic_good_powers moduli S m.val hS m.property.1 _).2]
    ring
  rw [he]
  have hsa : 0 ≤ rowNorm ns a := Real.sqrt_nonneg _
  have hBS : Real.sqrt B = Real.sqrt C * (2 * M * N) ^ ε * Real.sqrt (M + N) := by
    dsimp [B]
    rw [Real.sqrt_mul (mul_nonneg hC.le (sq_nonneg _)), Real.sqrt_mul hC.le, Real.sqrt_sq hp]
  refine (pairing_bound ns a f).trans ((mul_le_mul_of_nonneg_left hnorm hsa).trans_eq ?_)
  rw [hBS]
  unfold rowNorm
  ring

end

end OrdinaryV89.SexticQuadraticKernel
