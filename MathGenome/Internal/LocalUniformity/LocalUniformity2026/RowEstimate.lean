import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RowEstimate
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeZ
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ReduceZ

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeZ
namespace LocalUniformity.Eisenstein.RowEstimate

open Set RowsSpec FixedSpec CompletedSpec CubeZSpec ReduceZSpec RowEstimateSpec

private def derivativeOrder : ℕ → ℕ
  | 0 => 40
  | n + 1 => 4 * derivativeOrder n + 12

private lemma derivativeOrder_ge (n : ℕ) : 40 ≤ derivativeOrder n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 40 ≤ 4 * derivativeOrder n + 12
    omega

private lemma scaled_range (H : ℝ) (hH : 0 < H) (X : PositiveScale) (b : NonzeroIdeal)
    (hb : cutoffCube H X.val < q b ^ 3) (hL : 1 < (scaled X b).val) :
    (scaled X b).val ≤ X.val ∧ (scaled X b).val < H ^ 2 / X.val := by
  have hq : 1 ≤ q b := by
    unfold q
    exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos b)
  have hb₁ : 1 ≤ q b ^ 3 := one_le_pow₀ hq
  have hb₀ : 0 < q b ^ 3 := lt_of_lt_of_le zero_lt_one hb₁
  rw [show (scaled X b).val = X.val / q b ^ 3 by
    simp [scaled, max_eq_right hb₁]] at hL ⊢
  refine ⟨div_le_self X.property.le hb₁, ?_⟩
  have hxb : q b ^ 3 < X.val := by
    simpa using (lt_div_iff₀ hb₀).mp hL
  have hcut : X.val ^ 2 / H ^ 2 < q b ^ 3 := by
    rcases min_lt_iff.mp hb with h | h
    · exact False.elim ((not_lt_of_ge hxb.le) h)
    · exact h
  have h := (div_lt_iff₀ (sq_pos_of_ne_zero hH.ne')).mp hcut
  apply (div_lt_div_iff₀ hb₀ X.property).mpr
  simpa [pow_two, mul_comm] using h

private lemma shorter_admissible {κ D H X F L H' X' F' : ℝ} {n : ℕ}
    (hD : 2 ≤ D) (hH : 1 ≤ H) (hX : 1 ≤ X) (hF : 1 ≤ F)
    (hL : L < H ^ 2 / X)
    (hgap : H ≤ X * F * D ^ (-κ))
    (hbudget : H < D ^ (2 * κ * ((n + 1 : ℕ) : ℝ)))
    (hp : ShorterParameters H L F (X * F) H' X' F') :
    H' ≤ X' * F' * D ^ (-κ) ∧ H' < D ^ (2 * κ * (n : ℝ)) := by
  have hDp : 0 < D := by linarith
  have hXp : 0 < X := by linarith
  have hFp : 0 < F := by linarith
  have hHp : 0 < H := by linarith
  have hTotal : 0 < X * F := mul_pos hXp hFp
  have hTotal' : 0 < X' * F' := mul_pos (zero_lt_one.trans_le hp.2.1)
    (zero_lt_one.trans_le hp.2.2.1)
  have hratio : H / (X * F) ≤ D ^ (-κ) := (div_le_iff₀ hTotal).2 (by
    simpa [mul_comm] using hgap)
  have hratio' : H' / (X' * F') ≤ D ^ (-κ) := hp.2.2.2.2.2.trans hratio
  refine ⟨by simpa [mul_comm] using (div_le_iff₀ hTotal').mp hratio', ?_⟩
  have hcontract : H' < H * D ^ (-(2 * κ)) := calc
    H' ≤ H * L / (X * F * F) := hp.2.2.2.1
    _ < H * (H ^ 2 / X) / (X * F * F) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hL hHp) (mul_pos hTotal hFp)
    _ = H * (H / (X * F)) ^ 2 := by field_simp
    _ ≤ H * (D ^ (-κ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hHp.le
    _ = H * D ^ (-(2 * κ)) := by
      rw [show -(2 * κ) = -κ + -κ by ring, Real.rpow_add hDp, pow_two]
  refine hcontract.trans_le ?_
  calc
    H * D ^ (-(2 * κ)) ≤ D ^ (2 * κ * ((n + 1 : ℕ) : ℝ)) * D ^ (-(2 * κ)) :=
      mul_le_mul_of_nonneg_right hbudget.le (Real.rpow_nonneg hDp.le _)
    _ = D ^ (2 * κ * (n : ℝ)) := by
      rw [← Real.rpow_add hDp]
      push_cast
      congr 1
      ring

set_option maxHeartbeats 500000 in
private lemma boundedDepth (hcube : cubeBoundStatement) (κ C₀ : ℝ)
    (hκ : 0 < κ) (hC₀ : 1 ≤ C₀)
    (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (R : ResidueData moduli S) (n : ℕ) :
    ∀ (I : CompactRatios) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ : ResidueCharacter R) (W : ℝ → ℂ), smoothSupported I W →
        ∀ (B D H X F : ℝ), 0 ≤ B → HasCjBound (derivativeOrder n) univ W B →
          2 ≤ D → 1 ≤ H → 1 ≤ X → 1 ≤ F →
          X * F ≤ D ^ C₀ → H ≤ X * F * D ^ (-κ) →
          H < D ^ (2 * κ * (n : ℝ)) →
          energyValue S ξ W I.upper H X F ≤ C * D ^ ε * (X * F) * B ^ 2 := by
  induction n with
  | zero =>
    intro I ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro ξ W hW B D H X F hB hdW hD hH hX hF hscale hgap hbudget
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero] at hbudget
    exact False.elim ((not_lt_of_ge hH) hbudget)
  | succ n ih =>
    intro I ε hε
    let δ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨Ki, hKi, hi⟩ := ih (shorterWindow I) δ hδ
    obtain ⟨Kt, hKt, ht⟩ := ReduceZ.transfer I moduli S R.modulus R.three_dvd
      R.valid R.admissible C₀ hC₀ (derivativeOrder n) δ hδ
    have hconstants := fun ξ : ResidueCharacter R => hcube R ξ I C₀ δ hC₀ hδ
    choose c hc hc' using hconstants
    let : Finite (Additive (PrimaryResidues R.modulus R.three_dvd)) :=
      (ZFixed.representatives moduli S R.modulus R.three_dvd R.valid R.admissible).1
    let : Fintype (Additive (PrimaryResidues R.modulus R.three_dvd)) := Fintype.ofFinite _
    let : Fintype (ResidueCharacter R) := AddChar.instFintype (Additive (PrimaryResidues R.modulus R.three_dvd)) ℂ
    obtain ⟨Kc, hKc⟩ := Finite.bddAbove_range c
    have hcK (ξ : ResidueCharacter R) : c ξ ≤ Kc := hKc ⟨ξ, rfl⟩
    have hKc₀ : 0 < Kc := (hc 1).trans_le (hcK 1)
    refine ⟨Kc * (1 + Kt * (1 + Ki)), by positivity, ?_⟩
    intro ξ W hW B D H X F hB hdW hD hH hX hF hscale hgap hbudget
    have hDp : 0 < D := by linarith
    have hXp : 0 < X := by linarith
    have hFp : 0 < F := by linarith
    have hTotal : 0 < X * F := mul_pos hXp hFp
    have hD₁ : 1 ≤ D := by linarith
    let A := D ^ δ
    have hA : 1 ≤ A := Real.one_le_rpow hD₁ hδ.le
    have hA₀ : 0 ≤ A := zero_le_one.trans hA
    have hHtotal : H ≤ X * F :=
      hgap.trans (mul_le_of_le_one_right hTotal.le (Real.rpow_le_one_of_one_le_of_nonpos
        hD₁ (neg_nonpos.mpr hκ.le)))
    have hj : jetBound W B := by
      intro j hj x
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (hdW x (mem_univ x)).2 j (hj.trans (derivativeOrder_ge (n + 1)))
    let XP : PositiveScale := ⟨X, hXp⟩
    have hlarge :
        sSup (largeEnergies R ξ W I.upper H XP F) ≤
          Kt * A * (X * F) * (1 + Ki * A) * B ^ 2 := by
      apply Real.sSup_le _ (by positivity)
      rintro e ⟨b, hb, hL, rfl⟩
      let L := (scaled XP b.val).val
      obtain ⟨hLX, hLsmall⟩ := scaled_range H (zero_lt_one.trans_le hH) XP b.val hb hL
      have hLF : L * F ≤ X * F := mul_le_mul_of_nonneg_right hLX hFp.le
      have hshort :
          shorterSupremumValue (M := R.modulus) (hm := R.three_dvd)
              I S (derivativeOrder n) H L F (X * F) ≤ Ki * A := by
        apply Real.sSup_le _ (by positivity)
        rintro a ⟨ξ', W', H', X', F', hp, hW', hdW', rfl⟩
        have hTotal' : 0 < X' * F' := mul_pos (zero_lt_one.trans_le hp.2.1)
          (zero_lt_one.trans_le hp.2.2.1)
        obtain ⟨hgap', hbudget'⟩ :=
          shorter_admissible hD hH hX hF hLsmall hgap hbudget hp
        have hscale' : X' * F' ≤ D ^ C₀ :=
          hp.2.2.2.2.1.trans (hLX.trans ((le_mul_of_one_le_right hXp.le hF).trans hscale))
        apply (div_le_iff₀ hTotal').mpr
        simpa only [one_pow, mul_one] using
          hi ξ' W' hW' 1 D H' X' F' zero_le_one hdW' hD hp.1 hp.2.1 hp.2.2.1
            hscale' hgap' hbudget'
      exact (ht D H L F (X * F) hD hH hL.le hF hHtotal hLF hscale ξ W B
        hW hB hdW).trans (by gcongr)
    have hbase : X * F * B ^ 2 ≤ A * (A * (X * F * B ^ 2)) := by
      have h := le_mul_of_one_le_left (show 0 ≤ X * F * B ^ 2 by positivity) hA
      exact h.trans (le_mul_of_one_le_left (by positivity) hA)
    have htransfer : Kt * A * (X * F) * (1 + Ki * A) * B ^ 2 ≤
        Kt * (1 + Ki) * (A * (A * (X * F * B ^ 2))) := by
      have h₁ : 1 + Ki * A ≤ (1 + Ki) * A := by linarith only [hA]
      calc
        _ ≤ Kt * A * (X * F) * ((1 + Ki) * A) * B ^ 2 := by gcongr
        _ = _ := by ring
    have hsum : X * F * B ^ 2 + sSup (largeEnergies R ξ W I.upper H XP F) ≤
        (1 + Kt * (1 + Ki)) * (A * (A * (X * F * B ^ 2))) := by
      calc
        _ ≤ A * (A * (X * F * B ^ 2)) +
            Kt * (1 + Ki) * (A * (A * (X * F * B ^ 2))) :=
          add_le_add hbase (hlarge.trans htransfer)
        _ = _ := by ring
    calc
      _ ≤ c ξ * A * (X * F * B ^ 2 + sSup (largeEnergies R ξ W I.upper H XP F)) :=
        hc' ξ W hW B D H F XP hB hj hD hH hX hF hHtotal hscale
      _ ≤ c ξ * A * ((1 + Kt * (1 + Ki)) * (A * (A * (X * F * B ^ 2)))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (hc ξ).le hA₀)
      _ ≤ Kc * A * ((1 + Kt * (1 + Ki)) * (A * (A * (X * F * B ^ 2)))) := by
        gcongr
        exact hcK ξ
      _ = _ := by
        rw [show ε = δ + (δ + δ) by dsimp [δ]; ring, Real.rpow_add hDp,
          Real.rpow_add hDp]
        dsimp only [A]
        ring

/-- Conditional on the cube-variable estimate, iterate the shorter-row transfer. -/
theorem rowEstimate_conditional (hcube : cubeBoundStatement) : rowEstimateStatement := by
  intro κ C₀ hκ hC₀
  obtain ⟨n, hn⟩ := exists_nat_gt (C₀ / (2 * κ))
  have hexp : C₀ < 2 * κ * (n : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ (show 0 < 2 * κ by positivity)).mp hn
  refine ⟨derivativeOrder n, ?_⟩
  intro I moduli S M hm hS hM ε hε
  let R : ResidueData moduli S := ⟨M, hm, hS, hM⟩
  obtain ⟨C, hC, h⟩ := boundedDepth hcube κ C₀ hκ hC₀ moduli S R n I ε hε
  refine ⟨C, hC, ?_⟩
  intro ξ W hW B D H X F hB hdW hD hH hX hF hscale hgap
  have hD₁ : 1 < D := by linarith
  have hgap₁ : D ^ (-κ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hD₁.le (neg_nonpos.mpr hκ.le)
  have hTotal : 0 ≤ X * F := mul_nonneg (zero_le_one.trans hX) (zero_le_one.trans hF)
  have hbudget : H < D ^ (2 * κ * (n : ℝ)) :=
    (hgap.trans ((mul_le_of_le_one_right hTotal hgap₁).trans hscale)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hD₁ hexp)
  exact h ξ W hW B D H X F hB hdW hD hH hX hF hscale hgap hbudget

end LocalUniformity.Eisenstein.RowEstimate

theorem _root_.«LocalUniformity».«Eisenstein».«RowEstimate».«rowEstimate» : _root_.«LocalUniformity».«Eisenstein».«RowEstimateSpec».«rowEstimateStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«RowEstimate».«rowEstimate_conditional» (@_root_.«LocalUniformity».«Eisenstein».«CubeZ».«cubeBound»)
