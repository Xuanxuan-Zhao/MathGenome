import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SmallPrimeCube
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm

open Filter OrdinaryV89 ShiftLimits
open scoped Topology BigOperators

namespace ComplexShiftLimits.Companion.SmallPrimeCube

open SmallPrimeCubeSpec

noncomputable section

private theorem norm_dyadicAverage_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℝ) (f : ℕ → E) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B) :
    ‖dyadicAverage X f‖ ≤ B := by
  unfold dyadicAverage
  let S := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  change ‖(S.card : ℝ)⁻¹ • ∑ n ∈ S, f n‖ ≤ B
  by_cases hS : S.card = 0
  · simpa [hS] using hB
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (S.card : ℝ)⁻¹)]
  have hpos : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS
  calc
    _ ≤ (S.card : ℝ)⁻¹ * (∑ _ ∈ S, B) := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private theorem dyadicAverage_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℝ) (f g : ℕ → E) :
    dyadicAverage X f - dyadicAverage X g = dyadicAverage X (fun n ↦ f n - g n) := by
  simp only [dyadicAverage, Finset.sum_sub_distrib, smul_sub]

/-- Rounding up changes the two ends by at most one and two integers respectively. -/
private theorem norm_dyadicAverage_sub_ceil_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℝ) (hX : 1 ≤ X) (f : ℕ → E) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B) :
    ‖dyadicAverage X f - dyadicAverage (⌈X⌉₊ : ℝ) f‖ ≤ 6 * B / (⌈X⌉₊ : ℝ) := by
  let a := ⌊X⌋₊
  let b := ⌊2 * X⌋₊
  let N := ⌈X⌉₊
  let S := Finset.Ioc a b
  let T := Finset.Ioc N (2 * N)
  have ha : (a : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hN : X ≤ (N : ℝ) := Nat.le_ceil X
  have hNa : a ≤ N := Nat.floor_le_ceil X
  have hNa' : N ≤ a + 1 := Nat.ceil_le_floor_add_one X
  have hNb : N ≤ b := (Nat.le_floor_iff (by linarith : 0 ≤ 2 * X)).2
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)])
  have hbN : b ≤ 2 * N := by
    have he : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by norm_cast
    simpa only [he, Nat.floor_natCast] using Nat.floor_mono (show 2 * X ≤ 2 * (N : ℝ) by linarith)
  have hab : 2 * a ≤ b := (Nat.le_floor_iff (by linarith : 0 ≤ 2 * X)).2
    (by push_cast; linarith)
  have ha' : 1 ≤ a := (Nat.le_floor_iff (by linarith : 0 ≤ X)).2 (by simpa using hX)
  have hS : S.card = b - a := Nat.card_Ioc a b
  have hT : T.card = N := by
    simp only [T, Nat.card_Ioc]
    omega
  have hSpos : (S.card : ℝ) ≠ 0 := by
    rw [hS]
    exact_mod_cast (show b - a ≠ 0 by omega)
  have hNpos : 0 < (N : ℝ) := by linarith
  have hcard : |(N : ℝ) - (S.card : ℝ)| ≤ 3 := by
    have h₁ : N ≤ S.card + 1 := by omega
    have h₂ : S.card ≤ N + 1 := by omega
    have h₁' : (N : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast h₁
    have h₂' : (S.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit : (∑ n ∈ S, f n) - (∑ n ∈ T, f n) =
      (∑ n ∈ Finset.Ioc a N, f n) - (∑ n ∈ Finset.Ioc b (2 * N), f n) := by
    unfold S T
    rw [← Finset.sum_Ioc_consecutive f hNa hNb, ← Finset.sum_Ioc_consecutive f hNb hbN]
    abel
  have hsum (c d : ℕ) : ‖∑ n ∈ Finset.Ioc c d, f n‖ ≤ ((d - c : ℕ) : ℝ) * B := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc c d, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Ioc c d, B := Finset.sum_le_sum fun n _ ↦ hf n
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have hends : ‖(∑ n ∈ S, f n) - (∑ n ∈ T, f n)‖ ≤ 3 * B := by
    rw [hsplit]
    have hl : ((N - a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show N - a ≤ 1 by omega)
    have hr : ((2 * N - b : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show 2 * N - b ≤ 2 by omega)
    refine (norm_sub_le _ _).trans ?_
    linarith [hsum a N, hsum b (2 * N), mul_le_mul_of_nonneg_right hl hB,
      mul_le_mul_of_nonneg_right hr hB]
  have hsmulS : (S.card : ℝ) • dyadicAverage X f = ∑ n ∈ S, f n := by
    change (S.card : ℝ) • ((S.card : ℝ)⁻¹ • ∑ n ∈ S, f n) = _
    rw [smul_smul, mul_inv_cancel₀ hSpos, one_smul]
  have hsmulT : (N : ℝ) • dyadicAverage (N : ℝ) f = ∑ n ∈ T, f n := by
    have he : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by norm_cast
    simp only [dyadicAverage, he, Nat.floor_natCast]
    change (N : ℝ) • ((T.card : ℝ)⁻¹ • ∑ n ∈ T, f n) = _
    rw [hT, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  have heq : (N : ℝ) • (dyadicAverage X f - dyadicAverage (N : ℝ) f) =
      ((∑ n ∈ S, f n) - (∑ n ∈ T, f n)) + ((N : ℝ) - S.card) • dyadicAverage X f := by
    rw [smul_sub, hsmulT, sub_smul, ← hsmulS]
    abel
  have hscaled : (N : ℝ) * ‖dyadicAverage X f - dyadicAverage (N : ℝ) f‖ ≤ 6 * B := by
    have hh := congrArg norm heq
    rw [norm_smul, Real.norm_of_nonneg hNpos.le] at hh
    rw [hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [hends, mul_le_mul hcard (norm_dyadicAverage_le X f hB hf) (norm_nonneg _) (by norm_num)]
  exact (le_div_iff₀ hNpos).mpr (by rwa [mul_comm])

private theorem dyadicAverage_nat (N : ℕ) :
    dyadicAverage (N : ℝ) (E := ℝ) =
      fun f ↦ (∑ n ∈ Finset.Ioc N (2 * N), f n) / (N : ℝ) := by
  have he : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by norm_cast
  have hc : 2 * N - N = N := by omega
  funext f
  simp only [dyadicAverage, he, Nat.floor_natCast, Nat.card_Ioc, hc, smul_eq_mul, div_eq_inv_mul]

private theorem dyadicAverage_phase_nat (N : ℕ) (f : ℕ → ℂ) :
    dyadicAverage (N : ℝ) f = SmallPrimeModel.intervalMean (N : ℝ) f := by
  have he : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by norm_cast
  have hc : 2 * N - N = N := by omega
  simp only [dyadicAverage, SmallPrimeModel.intervalMean, he, Nat.floor_natCast, Nat.card_Ioc, hc,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

private theorem cutoff_mono {X Y : ℝ} (hX : Real.exp 1 ≤ X) (hXY : X ≤ Y) :
    SmallPrimeModel.cutoff X ≤ SmallPrimeModel.cutoff Y := by
  have hpos : 0 < X := (Real.exp_pos 1).trans_le hX
  have hlog : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hX
  have hlogs := Real.log_le_log hpos hXY
  unfold SmallPrimeModel.cutoff
  apply Real.exp_le_exp.mpr
  exact pow_le_pow_left₀ (Real.log_nonneg hlog)
    (Real.log_le_log (by linarith : 0 < Real.log X) hlogs) 2

private theorem norm_phase_le (w : Phase) (n : ℕ) : ‖w.toArithmeticSequence n‖ ≤ 1 := by
  simp [Phase.toArithmeticSequence]

private theorem norm_zeroExtend_le (f : ArithmeticSequence) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B) (i : ℤ) : ‖zeroExtend f i‖ ≤ B := by
  by_cases hi : 0 < i
  · rw [zeroExtend_positive f i hi]
    exact hf _
  · simpa [zeroExtend_nonpositive f i (le_of_not_gt hi)] using hB

private theorem block_le {s m : ℕ} (hs : 0 < s) (f : ℤ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) : blockGowers s m f ≤ B := by
  obtain ⟨_, hzero, hscale, _, _⟩ := (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1
  by_cases h : B = 0
  · have he : f = 0 := by
      funext i
      exact norm_eq_zero.mp (le_antisymm (h ▸ hf i) (norm_nonneg _))
    simpa [he, h, blockGowers] using hzero.le
  have hpos : 0 < B := lt_of_le_of_ne hB (Ne.symm h)
  let g : ℤ → ℂ := (B : ℂ)⁻¹ • f
  have hg : ∀ i, ‖g i‖ ≤ 1 := by
    intro i
    simp only [g, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hB, ← div_eq_inv_mul]
    exact (div_le_one₀ hpos).2 (hf i)
  have hrecover : (B : ℂ) • g = f := by
    have hc : (B : ℂ) ≠ 0 := by exact_mod_cast h
    simp only [g, smul_smul, mul_inv_cancel₀ hc, one_smul]
  calc
    blockGowers s m f = B * blockGowers s m g := by
      conv_lhs => rw [← hrecover]
      simpa only [blockGowers, Complex.norm_real, Real.norm_of_nonneg hB] using hscale (B : ℂ) g
    _ ≤ B := by
      simpa only [mul_one, blockGowers] using mul_le_mul_of_nonneg_left
        (AffineCubeCs.intervalGowers_bounds (blockInterval m) g hs (fun i _ ↦ hg i)).2 hB

private theorem centred_word_bounds {s m : ℕ} (hs : 0 < s) (w : Phase)
    {β : ℂ} (hβ : ‖β‖ ≤ 1) (n : ℕ) :
    0 ≤ A s m (fun t ↦ w.toArithmeticSequence t - β) n ∧
      A s m (fun t ↦ w.toArithmeticSequence t - β) n ≤ 2 := by
  let f := fun i : ℤ ↦ zeroExtend (fun t ↦ w.toArithmeticSequence t - β) ((n : ℤ) + i)
  change 0 ≤ blockGowers s m f ∧ blockGowers s m f ≤ 2
  refine ⟨(AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.1 _, block_le hs f (by norm_num) ?_⟩
  exact fun i ↦ norm_zeroExtend_le _ (by norm_num)
    (fun t ↦ (norm_sub_le _ _).trans (by linarith [norm_phase_le w t])) _

private theorem norm_centred_word_sub_le {s m : ℕ} (hs : 0 < s) (w : Phase) (β γ : ℂ) (n : ℕ) :
    ‖A s m (fun t ↦ w.toArithmeticSequence t - β) n -
      A s m (fun t ↦ w.toArithmeticSequence t - γ) n‖ ≤ ‖β - γ‖ := by
  have h (a b : ℂ) :
      A s m (fun t ↦ w.toArithmeticSequence t - a) n ≤
        A s m (fun t ↦ w.toArithmeticSequence t - b) n + ‖a - b‖ := by
    let f : ℤ → ℂ := fun i ↦ zeroExtend (fun t ↦ w.toArithmeticSequence t - a) ((n : ℤ) + i)
    let g : ℤ → ℂ := fun i ↦ zeroExtend (fun t ↦ w.toArithmeticSequence t - b) ((n : ℤ) + i)
    have hdiff : ∀ i, ‖(f - g) i‖ ≤ ‖a - b‖ := by
      intro i
      change ‖f i - g i‖ ≤ _
      by_cases hi : 0 < (n : ℤ) + i
      · simp only [f, g, zeroExtend_positive _ _ hi]
        rw [show w.toArithmeticSequence ((n : ℤ) + i).toNat - a -
            (w.toArithmeticSequence ((n : ℤ) + i).toNat - b) = b - a by abel, norm_sub_rev]
      · simp [f, g, zeroExtend_nonpositive _ _ (le_of_not_gt hi)]
    change blockGowers s m f ≤ blockGowers s m g + _
    calc
      blockGowers s m f = blockGowers s m (g + (f - g)) := by rw [add_sub_cancel]
      _ ≤ blockGowers s m g + blockGowers s m (f - g) :=
        (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.2.2.2.1 _ _
      _ ≤ _ := by
        have hbnd : blockGowers s m (f - g) ≤ ‖a - b‖ :=
          block_le hs (f - g) (norm_nonneg _) hdiff
        exact add_le_add_right hbnd _
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h γ β, norm_sub_rev γ β], by linarith [h β γ]⟩

private theorem dyadic_centred_word_bounds {s m : ℕ} (hs : 0 < s) (X : ℝ) (w : Phase) :
    let F := dyadicAverage X
      (A s m (fun t ↦ w.toArithmeticSequence t - dyadicAverage X w.toArithmeticSequence))
    0 ≤ F ∧ F ≤ 2 := by
  let β := dyadicAverage X w.toArithmeticSequence
  let a := A s m (fun t ↦ w.toArithmeticSequence t - β)
  have hβ : ‖β‖ ≤ 1 := norm_dyadicAverage_le X _ zero_le_one (norm_phase_le w)
  have ha n : 0 ≤ a n ∧ a n ≤ 2 := centred_word_bounds hs w hβ n
  have hnonneg : 0 ≤ dyadicAverage X a := by
    simp only [dyadicAverage, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ (ha n).1)
  refine ⟨hnonneg, ?_⟩
  have hnorm := norm_dyadicAverage_le X a (by norm_num : (0 : ℝ) ≤ 2) (fun n ↦ by
    rw [Real.norm_of_nonneg (ha n).1]
    exact (ha n).2)
  rwa [Real.norm_of_nonneg hnonneg] at hnorm

/-- The centred small-prime estimate holds along every diverging sequence
of real cutoffs. -/
theorem centred_bound : centredBoundStatement := by
  intro s hs
  obtain ⟨C, hC, hCbound⟩ := ShiftLimits.SmallCube.centred_bound s hs
  refine ⟨C, hC, ?_⟩
  intro X w hX hcut hw m hm
  have hs' : 0 < s := by omega
  let N (k : ℕ) := ⌈X k⌉₊
  let v (k : ℕ) : Phase := if Real.exp 1 ≤ X k then w k else 1
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hX.eventually_ge_atTop (n : ℝ)] with k hk
    exact_mod_cast hk.trans (Nat.le_ceil (X k))
  have hlarge := hX.eventually_ge_atTop (Real.exp 1)
  have hv : ∀ᶠ k in atTop, v k = w k := hlarge.mono fun k hk ↦ ite_eq_left hk
  have hvcut k p (hp : Nat.Prime p)
      (hR : SmallPrimeModel.cutoff (N k : ℝ) < (p : ℝ)) : v k p = 1 := by
    by_cases hk : Real.exp 1 ≤ X k
    · rw [show v k = w k from ite_eq_left hk]
      exact hcut k p hp ((cutoff_mono hk (Nat.le_ceil (X k))).trans_lt hR)
    · simp [v, hk]
  have hvconv : Phase.PrimeConvergence v := by
    intro p hp
    exact (hw p hp).congr' (hv.mono fun k hk ↦ congrArg (fun z : Phase ↦ z p) hk.symm)
  let F (k : ℕ) := dyadicAverage (X k)
    (A s m (fun t ↦ (w k).toArithmeticSequence t -
      dyadicAverage (X k) (w k).toArithmeticSequence))
  let G (k : ℕ) := dyadicAverage (N k : ℝ)
    (A s m (fun t ↦ (v k).toArithmeticSequence t -
      dyadicAverage (N k : ℝ) (v k).toArithmeticSequence))
  have hG := hCbound N v hN hvcut hvconv m hm
  have hcast (k : ℕ) : 2 * (N k : ℝ) = ((2 * N k : ℕ) : ℝ) := by norm_cast
  have hGlim : limsup G atTop ≤ C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹) := by
    simpa only [G, dyadicAverage_nat, dyadicAverage_phase_nat, dyadicCubeAverage, hcast, Nat.floor_natCast] using hG
  have hβ (x : ℝ) (z : Phase) : ‖dyadicAverage x z.toArithmeticSequence‖ ≤ 1 :=
    norm_dyadicAverage_le x _ zero_le_one (norm_phase_le z)
  have hclose : ∀ᶠ k in atTop, ‖F k - G k‖ ≤ 18 / (N k : ℝ) := by
    filter_upwards [hX.eventually_ge_atTop (1 : ℝ), hv] with k hk hkv
    let a := A s m (fun t ↦ (w k).toArithmeticSequence t -
      dyadicAverage (X k) (w k).toArithmeticSequence)
    let b := A s m (fun t ↦ (w k).toArithmeticSequence t -
      dyadicAverage (N k : ℝ) (w k).toArithmeticSequence)
    have hGk : G k = dyadicAverage (N k : ℝ) b := by simp only [G, hkv, b]
    rw [hGk]
    change ‖dyadicAverage (X k) a - dyadicAverage (N k : ℝ) b‖ ≤ _
    have hround : ‖dyadicAverage (X k) a - dyadicAverage (N k : ℝ) a‖ ≤
        6 * 2 / (N k : ℝ) := norm_dyadicAverage_sub_ceil_le (X k) hk a (by norm_num)
      (fun n ↦ by
        obtain ⟨hn, hn'⟩ := centred_word_bounds hs' (w k) (hβ (X k) (w k)) n
        change ‖a n‖ ≤ _
        rwa [Real.norm_of_nonneg hn])
    have hmean : ‖dyadicAverage (N k : ℝ) a - dyadicAverage (N k : ℝ) b‖ ≤
        6 * 1 / (N k : ℝ) := by
      rw [dyadicAverage_sub]
      refine (norm_dyadicAverage_le _ _ (norm_nonneg _) (fun n ↦
        norm_centred_word_sub_le hs' (w k) _ _ n)).trans ?_
      exact norm_dyadicAverage_sub_ceil_le (X k) hk (w k).toArithmeticSequence zero_le_one
        (norm_phase_le (w k))
    have htriangle := dist_triangle (dyadicAverage (X k) a) (dyadicAverage (N k : ℝ) a)
      (dyadicAverage (N k : ℝ) b)
    simp only [dist_eq_norm] at htriangle
    refine htriangle.trans ((add_le_add hround hmean).trans_eq ?_)
    rw [← add_div]
    norm_num
  have hGupper : IsBoundedUnder (· ≤ ·) atTop G :=
    isBoundedUnder_of ⟨2, fun k ↦ (dyadic_centred_word_bounds hs' (N k : ℝ) (v k)).2⟩
  have hFupper : IsBoundedUnder (· ≤ ·) atTop F :=
    isBoundedUnder_of ⟨2, fun k ↦ (dyadic_centred_word_bounds hs' (X k) (w k)).2⟩
  have herror : Tendsto (fun k ↦ (18 : ℝ) / (N k : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 18).comp hN
  change limsup F atTop ≤ _
  refine (limsup_le_iff (isCoboundedUnder_le_of_le atTop
    (fun k ↦ (dyadic_centred_word_bounds hs' (X k) (w k)).1)) hFupper).2 fun y hy ↦ ?_
  let z := (C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹) + y) / 2
  have hz : limsup G atTop < z := hGlim.trans_lt (by dsimp [z]; linarith)
  have hyz : 0 < y - z := by dsimp [z]; linarith
  filter_upwards [eventually_lt_of_limsup_lt hz hGupper, herror.eventually_lt_const hyz, hclose] with k hg he hc
  have hle := (le_abs_self (F k - G k)).trans hc
  linarith

/-- The same estimate for the upper limit over real cutoffs. -/
theorem centred_bound_atTop : centredBoundAtTopStatement := by
  intro s hs
  obtain ⟨C, hC, hbound⟩ := centred_bound s hs
  refine ⟨C, hC, ?_⟩
  intro w hcut hw m hm
  let F (X : ℝ) := dyadicAverage X
    (A s m (fun t ↦ (w X).toArithmeticSequence t - dyadicAverage X (w X).toArithmeticSequence))
  let L := C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)
  change limsup F atTop ≤ L
  by_contra! h
  obtain ⟨z, hLz, hz⟩ := exists_between h
  have hs' : 0 < s := by omega
  have hfreq := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (fun X ↦ (dyadic_centred_word_bounds hs' X (w X)).1)) hz
  have hex (k : ℕ) : ∃ X : ℝ, (k : ℝ) ≤ X ∧ z < F X :=
    frequently_atTop.mp hfreq (k : ℝ)
  choose X hX hzX using hex
  have hXtop : Tendsto X atTop atTop :=
    tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hseq := hbound X (fun k ↦ w (X k)) hXtop (fun k p hp ↦ hcut (X k) p hp)
    (fun p hp ↦ (hw p hp).comp hXtop) m hm
  change limsup (fun k ↦ F (X k)) atTop ≤ L at hseq
  have hupper : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ F (X k)) :=
    isBoundedUnder_of ⟨2, fun k ↦ (dyadic_centred_word_bounds hs' (X k) (w (X k))).2⟩
  obtain ⟨k, hk⟩ := (eventually_lt_of_limsup_lt (hseq.trans_lt hLz) hupper).exists
  exact (not_lt_of_ge (hzX k).le) hk

end

end ComplexShiftLimits.Companion.SmallPrimeCube
