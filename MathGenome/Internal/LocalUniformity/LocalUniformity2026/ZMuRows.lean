import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMuRows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RowEstimate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ReduceZ

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RowEstimate
namespace LocalUniformity.Eisenstein.ZMuRows

open Set RowsSpec FixedSpec ZMuRowsSpec RowEstimateSpec ReduceZSpec
open FirstPoissonSpec
open scoped BigOperators ContDiff

noncomputable section
open Classical

open private unitIdeal generator_unitIdeal sextic_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private unitIdeal_goodSquarefree outerPairs_finite norm_columnFactor_le
  columnTestSum weightedColumnTestSummable inclusionDivisors_finite poissonFactor_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoisson
open private rows_finite idealNorm_ge_one bound_zero sum_columns_enlarge card_set_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ReduceZ

private lemma unit_norm : idealNorm unitIdeal = 1 := by
  change Nat.card (Integer ⧸ (⊤ : Ideal Integer)) = 1
  letI : Subsingleton (Integer ⧸ (⊤ : Ideal Integer)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

private lemma unit_column_factor {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hv : ValidExclusions moduli S)
    (ξ : Character M hm) (z : Integer) (n : NonzeroIdeal) (hn : IsGood S n.val) :
    columnFactorValue ξ unitIdeal unitIdeal unitIdeal z n =
      (idealMobius n : ℂ) * fixedValue ξ n * star (sexticSymbol n z) := by
  have hc : CoeffSpec.Coprime n unitIdeal := sup_top_eq _
  have hs : sexticSymbol n 1 = 1 := sextic_one n ⟨hv, hn⟩ 1
  simp [columnFactorValue, FirstPoissonGroupedSpec.columnFactorValue, hc, generator_unitIdeal, hs]

private lemma unit_column_test {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hv : ValidExclusions moduli S)
    (ξ : Character M hm) (W : ℝ → ℂ) {v D : ℝ} (hv₀ : 0 ≤ v) (hD : 0 < D)
    (hs : Function.support W ⊆ Iic v) (z : Integer) :
    columnTestSum S ξ W v D unitIdeal unitIdeal unitIdeal z = mobiusRowSum S ξ W v D z := by
  have hscale : columnScale D unitIdeal unitIdeal = D := by
    simp [columnScale, FirstPoissonGroupedSpec.columnScale, unit_norm]
  unfold columnTestSum mobiusRowSum
  rw [hscale]
  trans ∑ᶠ n : columnIndices S (2 * v * D) (fun _ => True),
    (idealMobius n.val : ℂ) * fixedValue ξ n.val * star (sexticSymbol n.val z) *
      W ((idealNorm n.val : ℝ) / D)
  · apply finsum_congr
    intro n
    rw [unit_column_factor hv ξ z n.val n.property.1.1]
  · symm
    refine sum_columns_enlarge S (by nlinarith) (fun n =>
      (idealMobius n : ℂ) * fixedValue ξ n * star (sexticSymbol n z) *
        W ((idealNorm n : ℝ) / D)) ?_
    intro n hn
    have hz : W ((idealNorm n : ℝ) / D) = 0 := by
      by_contra h
      exact hn.not_ge ((div_le_iff₀ hD).mp (hs h))
    simp [hz]

/-- The unit pair of outer ideals in the nonnegative quadratic form
contains the original Möbius mean square. -/
private lemma unit_block_lower_bound {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hv : ValidExclusions moduli S)
    (hM : AdmissibleModulus moduli S M) (ξ : Character M hm)
    (W : ℝ → ℂ) {v D H P c : ℝ} (hv₀ : 0 ≤ v) (hD : 0 < D) (hH : 0 < H)
    (hP : 0 < P) (hc : 0 < c) (hscale : P * H = c * D ^ 2)
    (hs : Function.support W ⊆ Iic v)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ} (hΦ : BandlimitedMajorant Φ f CΦ) :
    (P / D ^ 2) * (∑ᶠ z : rowIndices H, ‖mobiusRowSum S ξ W v D z.val‖ ^ 2) ≤
      quadraticFormValue S ξ Φ W v c D P D 1 := by
  have hnonneg (s : ℝ) (h : 0 ≤ s) : 0 ≤ Φ s := hΦ.2.2.1 _ h
  let term (Ct : outerPairs S v D) (d : inclusionDivisors Ct.val.1) : ℝ :=
    poissonFactor P D 1 Ct.val.1 d.val * ∑' y : Integer,
      Φ (PairSpec.integralNorm y / dualScale c D P D 1 Ct.val.1 d.val) *
        ‖columnTestSum S ξ W v D Ct.val.1 Ct.val.2 d.val y‖ ^ 2
  have ht (Ct) (d) : 0 ≤ term Ct d := by
    dsimp [term]
    refine mul_nonneg (poissonFactor_nonneg hP.le zero_le_one _ _)
      (tsum_nonneg fun y => mul_nonneg (hnonneg _ ?_) (sq_nonneg _))
    unfold PairSpec.integralNorm normSquared dualScale
    positivity
  have hq : quadraticFormValue S ξ Φ W v c D P D 1 =
      ∑ᶠ Ct : outerPairs S v D, ∑ᶠ d : inclusionDivisors Ct.val.1, term Ct d := rfl
  by_cases hcut : 1 ≤ 2 * v * D
  · have hu : GoodSquarefree S unitIdeal := unitIdeal_goodSquarefree hv
    let Ct : outerPairs S v D :=
      ⟨(unitIdeal, unitIdeal), hu, hu, sup_top_eq _, by simpa [unit_norm] using hcut⟩
    let d : inclusionDivisors Ct.val.1 := ⟨unitIdeal, by change unitIdeal.val ≤ unitIdeal.val; exact le_rfl⟩
    have hterm : term Ct d ≤ quadraticFormValue S ξ Φ W v c D P D 1 := by
      rw [hq]
      letI : Finite (outerPairs S v D) := (outerPairs_finite S v D).to_subtype
      letI : Finite (inclusionDivisors Ct.val.1) := (inclusionDivisors_finite Ct.val.1).to_subtype
      exact (single_le_finsum d (Set.toFinite _) (ht Ct)).trans
        (single_le_finsum Ct (Set.toFinite _)
          (fun i => finsum_nonneg (ht i)))
    refine le_trans ?_ hterm
    have hdual : dualScale c D P D 1 unitIdeal unitIdeal = H := by
      simp only [dualScale, unit_norm, Nat.cast_one, mul_one, one_pow]
      apply (div_eq_iff hP.ne').2
      rw [mul_comm H P, hscale]
      ring
    have hfactor : poissonFactor P D 1 unitIdeal unitIdeal = P / D ^ 2 := by
      simp [FirstPoissonGroupedSpec.poissonFactor, unit_norm]
    change _ ≤ poissonFactor P D 1 unitIdeal unitIdeal * _
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change _ ≤ ∑' y : Integer,
      Φ (PairSpec.integralNorm y / dualScale c D P D 1 unitIdeal unitIdeal) *
        ‖columnTestSum S ξ W v D unitIdeal unitIdeal unitIdeal y‖ ^ 2
    rw [hdual]
    letI := (rows_finite H hH.le).fintype
    let A : Finset Integer := Finset.univ.map (⟨Subtype.val, Subtype.val_injective⟩ :
      rowIndices H ↪ Integer)
    rw [finsum_eq_sum_of_fintype]
    calc
      _ ≤ ∑ z : rowIndices H, Φ (PairSpec.integralNorm z.val / H) *
          ‖columnTestSum S ξ W v D unitIdeal unitIdeal unitIdeal z.val‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro z _
        rw [unit_column_test hv ξ W hv₀ hD hs]
        have hz : PairSpec.integralNorm z.val / H ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg z.property.1.le hH.le, (div_le_iff₀ hH).2 (by simpa only [one_mul, PairSpec.integralNorm] using z.property.2)⟩
        exact le_mul_of_one_le_left (sq_nonneg _) (hΦ.2.2.2.1 _ hz)
      _ = ∑ z ∈ A, Φ (PairSpec.integralNorm z / H) *
          ‖columnTestSum S ξ W v D unitIdeal unitIdeal unitIdeal z‖ ^ 2 :=
        by simp [A, Finset.sum_map]
      _ ≤ _ := by
        have hsum := weightedColumnTestSummable hv hM ξ W v D unitIdeal unitIdeal unitIdeal hΦ hH
        exact hsum.sum_le_tsum A fun y _ =>
          mul_nonneg (hnonneg _ (div_nonneg (sq_nonneg _) hH.le)) (sq_nonneg _)
  · haveI : IsEmpty (columnIndices S (v * D) (fun _ => True)) :=
      ⟨fun n => hcut ((idealNorm_ge_one n.val).trans (n.property.2.1.trans (by nlinarith)))⟩
    rw [hq]
    have hzero (z : Integer) : mobiusRowSum S ξ W v D z = 0 := by simp only [mobiusRowSum, finsum_of_isEmpty]
    simp only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), finsum_zero, mul_zero]
    exact finsum_nonneg fun i => finsum_nonneg (ht i)

private lemma bounded_mean_square {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hv : ValidExclusions moduli S)
    (hM : AdmissibleModulus moduli S M) (v T J : ℝ) (hv₀ : 0 ≤ v) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Character M hm) (W : ℝ → ℂ) (B D H : ℝ),
      0 ≤ B → (∀ x, ‖W x‖ ≤ B) → D ≤ T → 0 ≤ H → H ≤ J →
      (∑ᶠ z : rowIndices H, ‖mobiusRowSum S ξ W v D z.val‖ ^ 2) ≤ C * B ^ 2 := by
  let N : ℝ := Nat.card (idealsUpTo (v * T))
  let R : ℝ := Nat.card (rowIndices J)
  refine ⟨1 + R * N ^ 2, by positivity, ?_⟩
  intro ξ W B D H hB hW hD hH hHJ
  let cols := columnIndices S (v * D) (fun _ => True)
  have hsub : cols ⊆ idealsUpTo (v * T) :=
    fun _ hn => hn.2.1.trans (mul_le_mul_of_nonneg_left hD hv₀)
  letI : Fintype cols := ((ZCount.ideals_up_to_finite _).subset hsub).fintype
  letI := (rows_finite H hH).fintype
  have hrow (z : Integer) : ‖mobiusRowSum S ξ W v D z‖ ≤ N * B := by
    unfold mobiusRowSum
    change ‖∑ᶠ n : cols, _‖ ≤ _
    rw [finsum_eq_sum_of_fintype]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B) fun n _ => ?_).trans ?_)
    · rw [← unit_column_factor hv ξ z n.val n.property.1.1, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_columnFactor_le
        hv hM ξ unitIdeal unitIdeal unitIdeal n.val z n.property.1.1)).trans (hW _)
    · simpa [N, Finset.sum_const, ← Nat.card_eq_fintype_card] using
        mul_le_mul_of_nonneg_right (card_set_le (ZCount.ideals_up_to_finite _) hsub) hB
  rw [finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ _z : rowIndices H, (N * B) ^ 2 :=
      Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hrow z.val) 2
    _ = (Nat.card (rowIndices H) : ℝ) * (N * B) ^ 2 := by
      simp [← Nat.card_eq_fintype_card]
    _ ≤ R * (N * B) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (card_set_le (rows_finite J hJ) (fun _ hk => ⟨hk.1, hk.2.trans hHJ⟩)) (sq_nonneg _)
    _ ≤ (1 + R * N ^ 2) * B ^ 2 := by nlinarith [sq_nonneg B]

private lemma shorter_supremum_bound {m : ℕ}
    (hmEst : ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer))
      (S : Set (Ideal Integer)) (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      ValidExclusions moduli S → AdmissibleModulus moduli S M →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ (ξ : Character M hm) (W : ℝ → ℂ), smoothSupported I W →
        ∀ (B D H X F : ℝ), 0 ≤ B → HasCjBound m univ W B →
          2 ≤ D → 1 ≤ H → 1 ≤ X → 1 ≤ F →
          X * F ≤ D ^ (1 : ℝ) → H ≤ X * F * D ^ (-(1 / 64 : ℝ)) →
          energyValue S ξ W I.upper H X F ≤ C * D ^ δ * (X * F) * B ^ 2)
    (I : CompactRatios) (moduli : Finset (Ideal Integer))
    (S : Set (Ideal Integer)) (M : NonzeroIdeal) (hm : M.val ≤ principal 3)
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D P : ℝ), 2 ≤ D → P / D ≤ D ^ (-(1 / 64 : ℝ)) →
      shorterSupremumValue (M := M) (hm := hm) I S m P D 1 D ≤ C * D ^ δ := by
  obtain ⟨C, hC, hE⟩ := hmEst (shorterWindow I) moduli S M hm hv hM δ hδ
  refine ⟨C, hC, ?_⟩
  intro D P hD hgap
  unfold shorterSupremumValue
  by_cases he : (shorterEnergies (M := M) (hm := hm) I S m P D 1 D).Nonempty
  · apply csSup_le he
    rintro e ⟨ξ, W, H, X, F, hp, hs, hb, rfl⟩
    rcases hp with ⟨hH, hX, hF, _, hL, hratio⟩
    have hsig : 0 < X * F := by positivity
    have hh : H ≤ X * F * D ^ (-(1 / 64 : ℝ)) := by
      rw [mul_comm]
      exact (div_le_iff₀ hsig).mp (hratio.trans hgap)
    apply (div_le_iff₀ hsig).2
    simpa using hE ξ W hs 1 D H X F zero_le_one hb hD hH hX hF
      (by simpa using hL) hh
  · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
    positivity

/-- Conditional on the frozen row-energy estimate, the Möbius mean square
is bounded by the unit-ideal contribution to the second-Poisson form. -/
theorem mobiusRows_conditional (hEst : rowEstimateStatement) : mobiusRowsStatement := by
  obtain ⟨m, hmEst⟩ := hEst (1 / 64) 1 (by norm_num) (by rfl)
  refine ⟨2 * m + 4, ?_⟩
  intro I moduli S M hm hv hM ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Φ, f, CΦ, hΦ⟩ := Radial.majorant
  let c := max 1 (4 * CΦ * I.upper ^ 2)
  have hc₁ : 1 ≤ c := le_max_left _ _
  have hc : 0 < c := zero_lt_one.trans_le hc₁
  have hv₀ : 0 ≤ I.upper := I.lower_pos.le.trans I.lower_le_upper
  obtain ⟨K, hK, hQ⟩ := ReduceZ.quadratic_bound I moduli S M hm hv hM
    Φ f CΦ c 1 hΦ le_rfl le_rfl m δ hδ
  obtain ⟨K', hK', hSup⟩ := shorter_supremum_bound hmEst I moduli S M hm hv hM δ hδ
  let T := c ^ (64 : ℝ)
  let J := T ^ ((33 : ℝ) / 32)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨Ks, hKs, hsmall⟩ := bounded_mean_square hv hM I.upper T J hv₀ hJ
  refine ⟨Ks + K * (1 + K') / c, by positivity, ?_⟩
  intro ξ W hs B D hB hBW hD
  let H : ℝ := D ^ ((33 : ℝ) / 32)
  change (∑ᶠ z : rowIndices H, ‖mobiusRowSum S ξ W I.upper D z.val‖ ^ 2) ≤ _
  have hD₁ : 1 ≤ D := by linarith
  have hDp : 0 < D := by linarith
  have hH₁ : 1 ≤ H := Real.one_le_rpow hD₁ (by norm_num)
  have hHp : 0 < H := zero_lt_one.trans_le hH₁
  have hsp : Function.support W ⊆ Iic I.upper := fun x hx => (hs.2 hx).2
  have hDδ : 1 ≤ D ^ δ := Real.one_le_rpow hD₁ hδ.le
  have hDε : 1 ≤ D ^ ε := Real.one_le_rpow hD₁ hε.le
  by_cases hlarge : c ≤ D ^ (1 / 64 : ℝ)
  · let P := c * D ^ (31 / 32 : ℝ)
    have hP₁ : 1 ≤ P := one_le_mul_of_one_le_of_one_le hc₁
      (Real.one_le_rpow hD₁ (by norm_num))
    have hP : 0 < P := zero_lt_one.trans_le hP₁
    have hscale : P * H = c * D ^ 2 := by
      dsimp [P, H]
      rw [mul_assoc, ← Real.rpow_add hDp]
      norm_num
    have hgap : P / D ≤ D ^ (-(1 / 64 : ℝ)) := by
      dsimp [P]
      rw [mul_div_assoc]
      have hpow : D ^ (31 / 32 : ℝ) / D = D ^ (-(1 / 32 : ℝ)) := by
        calc
          _ = D ^ (31 / 32 - 1 : ℝ) := by
            simpa only [Real.rpow_one] using (Real.rpow_sub hDp (31 / 32) 1).symm
          _ = _ := by norm_num
      rw [hpow]
      refine (mul_le_mul_of_nonneg_right hlarge (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hDp]
      norm_num
    have hPT : P ≤ D := by
      have hle := hgap.trans (Real.rpow_le_one_of_one_le_of_nonpos hD₁ (by norm_num))
      simpa using (div_le_iff₀ hDp).1 hle
    have hs' : Function.support W ⊆ Icc (I.lower / 2) (2 * I.upper) :=
      fun _ hx => ⟨by linarith [(hs.2 hx).1, I.lower_pos], by linarith [(hs.2 hx).2]⟩
    have hquad := hQ D P D 1 D hD hP₁ hD₁ le_rfl hPT (by simp) (by simp)
      ξ W B hs.1 hs' hB hBW
    have hlower := unit_block_lower_bound hv hM ξ W hv₀ hDp hHp hP hc hscale hsp hΦ
    have hfactor : P / D ^ 2 = c / H := by
      apply (div_eq_div_iff (by positivity) hHp.ne').2
      linarith [hscale]
    rw [hfactor, div_mul_eq_mul_div] at hlower
    have hchain := hlower.trans hquad
    rw [div_le_iff₀ hHp] at hchain
    have hS := hSup D P hD hgap
    have hS' : 1 + shorterSupremumValue (M := M) (hm := hm) I S m P D 1 D ≤
        (1 + K') * D ^ δ := by
      linarith
    have hcalc :
        K * D ^ δ * D *
          (1 + shorterSupremumValue (M := M) (hm := hm) I S m P D 1 D) * B ^ 2 * H ≤
        K * (1 + K') * D ^ ε * H * D * B ^ 2 := by
      calc
        _ ≤ K * D ^ δ * D * ((1 + K') * D ^ δ) * B ^ 2 * H := by gcongr
        _ = K * (1 + K') * D ^ ε * H * D * B ^ 2 := by
          have he : D ^ δ * D ^ δ = D ^ ε := by
            rw [← Real.rpow_add hDp]
            congr 1
            dsimp [δ]
            ring
          rw [← he]
          ring
    have hfinal := (le_div_iff₀' hc).2 (hchain.trans hcalc)
    refine hfinal.trans ?_
    calc
      _ = (K * (1 + K') / c) * D ^ ε * H * D * B ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · have hDT : D ≤ T := by
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ D ^ (1 / 64 : ℝ))
        (le_of_not_ge hlarge) (by norm_num : (0 : ℝ) ≤ 64)
      rw [← Real.rpow_mul hDp.le] at h
      norm_num at h
      simpa [T] using h
    have hHJ : H ≤ J := Real.rpow_le_rpow hDp.le hDT (by norm_num)
    refine (hsmall ξ W B D H hB (bound_zero hBW) hDT hHp.le hHJ).trans ?_
    have hprod : 1 ≤ D ^ ε * H * D :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hDε hH₁) hD₁
    have hconst : Ks ≤ Ks + K * (1 + K') / c := le_add_of_nonneg_right (by positivity)
    calc
      Ks * B ^ 2 = Ks * 1 * B ^ 2 := by ring
      _ ≤ Ks * (D ^ ε * H * D) * B ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hKs.le) (sq_nonneg _)
      _ ≤ (Ks + K * (1 + K') / c) * (D ^ ε * H * D) * B ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (sq_nonneg _)
      _ = _ := by ring

end

end LocalUniformity.Eisenstein.ZMuRows

theorem _root_.«LocalUniformity».«Eisenstein».«ZMuRows».«mobiusRows» : _root_.«LocalUniformity».«Eisenstein».«ZMuRowsSpec».«mobiusRowsStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMuRows».«mobiusRows_conditional» (@_root_.«LocalUniformity».«Eisenstein».«RowEstimate».«rowEstimate»)
