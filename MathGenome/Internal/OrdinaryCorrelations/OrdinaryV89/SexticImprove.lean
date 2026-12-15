import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticImprove
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticDualCost
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticInitial
import Mathlib.Algebra.Order.Chebyshev
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticImprove

open LocalUniformity.Eisenstein SexticSieveDefs.Spec
open scoped BigOperators
noncomputable section

private def residualScale (β A B : ℝ) : ℝ :=
  A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) + A ^ (1 - β) * B ^ (2 * β - 1)

/-- Bound a single residual scale in the range of (cut-improve). -/
private theorem dual_scale_bound {β A B X Z : ℝ} (hβ : 1 ≤ β)
    (hB : 1 ≤ B) (hBA : B ≤ A) (hX : 1 ≤ X) (hXB : X ≤ B)
    (hZ : 0 ≤ Z) (hZX : Z ≤ X * B / A) :
    (A / X) * dualBoundValue β Z X ≤ 3 * residualScale β A B := by
  have hA : 1 ≤ A := hB.trans hBA
  have ha : 0 < A := by positivity
  have hb : 0 < B := by positivity
  have hx : 0 < X := by positivity
  have hcombine (p r : ℝ) :
      A / X * ((X * B / A) ^ p * X ^ r) =
        A ^ (1 - p) * B ^ p * X ^ (p + r - 1) := by
    rw [Real.div_rpow (by positivity) ha.le, Real.mul_rpow hx.le hb.le,
      Real.rpow_sub ha, Real.rpow_sub hx, Real.rpow_add hx, Real.rpow_one, Real.rpow_one]
    ring
  have hmono (p r : ℝ) (hp : 0 ≤ p) (hr : 1 ≤ p + r) :
      A / X * (Z ^ p * X ^ r) ≤ A ^ (1 - p) * B ^ (2 * p + r - 1) := by
    calc
      _ ≤ A / X * ((X * B / A) ^ p * X ^ r) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hZ hZX hp) (by positivity))
          (by positivity)
      _ = A ^ (1 - p) * B ^ p * X ^ (p + r - 1) := hcombine p r
      _ ≤ A ^ (1 - p) * B ^ p * B ^ (p + r - 1) := by
        gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hb]; congr 2; ring
  have h₁ := hmono (1 / 6) 1 (by norm_num) (by norm_num)
  have h₂ := hmono β 0 (by linarith) (by simpa using hβ)
  have h₃ := hmono (5 / 6) (1 / 3) (by norm_num) (by norm_num)
  have h₄ := hmono (1 / 3) (5 / 6) (by norm_num) (by norm_num)
  norm_num [show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num,
    show (2 * (1 / 6) + 1 - 1 : ℝ) = 1 / 3 by norm_num,
    show (1 - 5 / 6 : ℝ) = 1 / 6 by norm_num,
    show (2 * (5 / 6) + 1 / 3 - 1 : ℝ) = 1 by norm_num,
    show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
    show (2 * (1 / 3) + 5 / 6 - 1 : ℝ) = 1 / 2 by norm_num] at h₁ h₂ h₃ h₄
  have absorb (p : ℝ) (hp : 0 ≤ p) :
      A ^ (5 / 6 - p) * B ^ (1 / 3 + p) ≤ A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_sub ha, Real.rpow_add hb]
    have h := Real.rpow_le_rpow hb.le hBA hp
    have ha' : 0 < A ^ p := by positivity
    calc
      _ = (A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) * (B ^ p / A ^ p) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one ha').mpr h)
  have ha₃ := absorb (2 / 3) (by norm_num)
  have ha₄ := absorb (1 / 6) (by norm_num)
  norm_num [show (5 / 6 - 2 / 3 : ℝ) = 1 / 6 by norm_num,
    show (1 / 3 + 2 / 3 : ℝ) = 1 by norm_num] at ha₃
  norm_num [show (5 / 6 - 1 / 6 : ℝ) = 2 / 3 by norm_num,
    show (1 / 3 + 1 / 6 : ℝ) = 1 / 2 by norm_num] at ha₄
  rw [dualBoundValue]
  simp only [mul_add]
  rw [mul_comm X (Z ^ (1 / 6 : ℝ))]
  unfold residualScale
  have hlast : 0 ≤ A ^ (1 - β) * B ^ (2 * β - 1) := by positivity
  linarith

private theorem sum_sqrt_le {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) :
    (∑ i ∈ s, Real.sqrt (m i)) ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, m i) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg hm)]
  calc
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, (Real.sqrt (m i)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hm i hi))

/-- Cauchy–Schwarz in the two independently varying higher parts and then in
the shared data. The length factors from counting higher parts cancel the
normalization of the costs. -/
private theorem sum_higher_parts {ι α β : Type*} (s : Finset ι)
    (L : ι → Finset α) (R : ι → Finset β)
    (m₁ : ι → α → ℝ) (m₂ : ι → β → ℝ)
    (u v : ι → ℝ) (c : ι → α → β → ℂ) {K D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hm₁ : ∀ i ∈ s, ∀ y ∈ L i, 0 ≤ m₁ i y)
    (hm₂ : ∀ i ∈ s, ∀ y ∈ R i, 0 ≤ m₂ i y)
    (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ i ∈ s, 0 < v i)
    (hL : ∀ i ∈ s, (L i).card ≤ D * u i)
    (hR : ∀ i ∈ s, (R i).card ≤ D * v i)
    (hc : ∀ i ∈ s, ∀ y ∈ L i, ∀ y' ∈ R i,
      ‖c i y y'‖ ≤ K / (Real.sqrt (u i) * Real.sqrt (v i)) *
        Real.sqrt (m₁ i y) * Real.sqrt (m₂ i y')) :
    ‖∑ i ∈ s, ∑ y ∈ L i, ∑ y' ∈ R i, c i y y'‖ ≤
      K * D * Real.sqrt (∑ i ∈ s, ∑ y ∈ L i, m₁ i y) *
        Real.sqrt (∑ i ∈ s, ∑ y ∈ R i, m₂ i y) := by
  have inner i (hi : i ∈ s) :
      ‖∑ y ∈ L i, ∑ y' ∈ R i, c i y y'‖ ≤
        K * D * (Real.sqrt (∑ y ∈ L i, m₁ i y) * Real.sqrt (∑ y ∈ R i, m₂ i y)) := by
    let den := Real.sqrt (u i) * Real.sqrt (v i)
    have hd : 0 < den :=
      mul_pos (Real.sqrt_pos.2 (hu i hi)) (Real.sqrt_pos.2 (hv i hi))
    calc
      _ ≤ ∑ y ∈ L i, ∑ y' ∈ R i, ‖c i y y'‖ := by
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ y ∈ L i, ∑ y' ∈ R i, K / den * Real.sqrt (m₁ i y) * Real.sqrt (m₂ i y') :=
        Finset.sum_le_sum (fun y hy => Finset.sum_le_sum (fun y' hy' => hc i hi y hy y' hy'))
      _ = K / den * (∑ y ∈ L i, Real.sqrt (m₁ i y)) * (∑ y' ∈ R i, Real.sqrt (m₂ i y')) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
      _ ≤ K / den *
          (Real.sqrt (D * u i) * Real.sqrt (∑ y ∈ L i, m₁ i y)) *
          (Real.sqrt (D * v i) * Real.sqrt (∑ y ∈ R i, m₂ i y)) := by
        gcongr
        · exact (sum_sqrt_le _ _ (hm₁ i hi)).trans (by gcongr; exact hL i hi)
        · exact (sum_sqrt_le _ _ (hm₂ i hi)).trans (by gcongr; exact hR i hi)
      _ = _ := by
        rw [Real.sqrt_mul hD, Real.sqrt_mul hD]
        field_simp [ne_of_gt hd, den, ne_of_gt (Real.sqrt_pos.2 (hu i hi)),
          ne_of_gt (Real.sqrt_pos.2 (hv i hi))]
        linear_combination
          (K * Real.sqrt (u i) * Real.sqrt (v i) *
            Real.sqrt (∑ y ∈ L i, m₁ i y) * Real.sqrt (∑ y ∈ R i, m₂ i y)) *
            Real.sq_sqrt hD
  apply (norm_sum_le _ _).trans ((Finset.sum_le_sum inner).trans ?_)
  rw [← Finset.mul_sum, mul_assoc (K * D)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hD)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (hm₁ i hi))),
    Real.sq_sqrt (Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (hm₂ i hi)))]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i hi => Finset.sum_nonneg (hm₁ i hi)
  · exact fun i hi => Finset.sum_nonneg (hm₂ i hi)
  · intro i hi
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (hm₁ i hi)),
      Real.sq_sqrt (Finset.sum_nonneg (hm₂ i hi))]

private theorem normalize_cost {A U X₁ X₂ Y₁ Y₂ Z β M₁ M₂ : ℝ}
    (hA : 0 < A) (hU : 0 < U) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hZ : 0 ≤ Z)
    (h₁ : X₁ * Y₁ ≤ 32 * U) (h₂ : X₂ * Y₂ ≤ 32 * U)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {D : ℝ} (hD : 0 ≤ D)
    (hD₁ : A / X₁ * dualBoundValue β Z X₁ ≤ D)
    (hD₂ : A / X₂ * dualBoundValue β Z X₂ ≤ D) :
    A / U * Real.sqrt (M₁ * dualBoundValue β Z X₁) *
      Real.sqrt (M₂ * dualBoundValue β Z X₂) ≤
      32 * D / (Real.sqrt Y₁ * Real.sqrt Y₂) * Real.sqrt M₁ * Real.sqrt M₂ := by
  have side (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hXY : X * Y ≤ 32 * U)
      (hDX : A / X * dualBoundValue β Z X ≤ D) :
      Real.sqrt Y * Real.sqrt (dualBoundValue β Z X) ≤ Real.sqrt (32 * U / A * D) := by
    have hL : 0 ≤ dualBoundValue β Z X := by unfold dualBoundValue; positivity
    rw [← Real.sqrt_mul hY.le]
    apply Real.sqrt_le_sqrt
    calc
      _ = (X * Y / A) * (A / X * dualBoundValue β Z X) := by field_simp
      _ ≤ (32 * U / A) * D := by gcongr
  have hprod := mul_le_mul (side X₁ Y₁ hX₁ hY₁ h₁ hD₁)
    (side X₂ Y₂ hX₂ hY₂ h₂ hD₂) (by positivity) (by positivity)
  rw [← sq, Real.sq_sqrt (by positivity)] at hprod
  have hd : 0 < Real.sqrt Y₁ * Real.sqrt Y₂ :=
    mul_pos (Real.sqrt_pos.2 hY₁) (Real.sqrt_pos.2 hY₂)
  have hh : A / U * Real.sqrt (dualBoundValue β Z X₁) *
      Real.sqrt (dualBoundValue β Z X₂) ≤ 32 * D / (Real.sqrt Y₁ * Real.sqrt Y₂) := by
    apply (le_div_iff₀ hd).mpr
    calc
      _ = A / U * ((Real.sqrt Y₁ * Real.sqrt (dualBoundValue β Z X₁)) *
        (Real.sqrt Y₂ * Real.sqrt (dualBoundValue β Z X₂))) := by ring
      _ ≤ A / U * (32 * U / A * D) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by field_simp
  rw [Real.sqrt_mul hM₁, Real.sqrt_mul hM₂]
  calc
    _ = (A / U * Real.sqrt (dualBoundValue β Z X₁) *
      Real.sqrt (dualBoundValue β Z X₂)) * Real.sqrt M₁ * Real.sqrt M₂ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private theorem block_count_loss (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      (1 + Real.log B / Real.log 2) ^ 5 ≤ K * B ^ ε := by
  let η := ε / 5
  have hη : 0 < η := by dsimp [η]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + (η * Real.log 2)⁻¹) ^ 5, by positivity, ?_⟩
  intro B hB
  have hB₀ : 0 < B := by positivity
  have h₁ : 1 ≤ B ^ η := Real.one_le_rpow hB hη.le
  have h₂ : Real.log B / Real.log 2 ≤ (η * Real.log 2)⁻¹ * B ^ η := calc
    _ ≤ (B ^ η / η) / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_rpow_div hB₀.le hη) hlog.le
    _ = _ := by ring
  have h₃ : 1 + Real.log B / Real.log 2 ≤ (1 + (η * Real.log 2)⁻¹) * B ^ η := by
    rw [add_mul, one_mul]
    exact add_le_add h₁ h₂
  have hbase : 0 ≤ 1 + Real.log B / Real.log 2 :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hB) hlog.le)
  refine (pow_le_pow_left₀ hbase h₃ 5).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hB₀.le]
  congr 1
  congr 1
  dsimp [η]
  norm_num

open SexticSeparatePhases.Spec
open SexticDualCost.Spec (poissonContribution poissonWeight divFamily)
open SexticSieveSymbols.Spec (HasPrimitiveCharacter)
open SexticMixedGauss.Spec (normalizedTransformValue)

/-- On a fixed pair of residue classes, move the common-linear-divisor sum
outside the row sum. The rows and divisors can be taken in any finite windows
that contain their supports. -/
private theorem separate_poisson_rows {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (f : SchwartzMap ℂ ℂ) (A : ℝ) (c₀ e : NonzeroIdeal) (χ : Integer → ℂ)
    (hχ : HasPrimitiveCharacter c₀.val χ)
    (r₁ r₂ : QuadraticSpec.Residues 4) (L R : Finset NonzeroIdeal)
    (hL : ∀ x ∈ L, IsGood S x.val ∧ CoeffSpec.Squarefree x ∧ CoeffSpec.Coprime c₀ x ∧ res x = r₁)
    (hR : ∀ y ∈ R, IsGood S y.val ∧ CoeffSpec.Squarefree y ∧ CoeffSpec.Coprime c₀ y ∧ res y = r₂)
    (c : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal)
    (hc : ∀ x ∈ L, ∀ y ∈ R, (c x y).val = c₀.val * x.val * y.val)
    (z₁ z₂ : NonzeroIdeal → ℂ) (H : Finset Integer) (T : Finset NonzeroIdeal)
    (hH : ∀ h ∈ H, h ≠ 0)
    (hrows : ∀ h ∉ H, h ≠ 0 → ∀ x ∈ L, ∀ y ∈ R, poissonWeight f A c₀ e x y h = 0)
    (hT : ∀ x ∈ L, ∀ y ∈ R, ∀ t : NonzeroIdeal, x.val ≤ t.val → y.val ≤ t.val → t ∈ T) :
    ∃ (a₁ a₂ : NonzeroIdeal → ℂ) (w : Integer → ℂ),
      (∀ x, ‖a₁ x‖ ≤ ‖z₁ x‖) ∧ (∀ y, ‖a₂ y‖ ≤ ‖z₂ y‖) ∧ (∀ h, ‖w h‖ ≤ 1) ∧
      (idealMobius e : ℂ) * (∑ h ∈ H, ∑ x ∈ L, ∑ y ∈ R,
        if CoeffSpec.Coprime x y then
          poissonWeight f A c₀ e x y h * z₁ x * star (z₂ y) *
            phaseCharacter χ x y (gen e) * normalizedTransformValue (c x y) (phaseCharacter χ x y) h
        else 0) =
      ∑ t ∈ T, poissonContribution f A c₀ e t L R a₁ a₂ w := by
  classical
  obtain ⟨s, a₁, a₂, hs, ha₁, ha₂, hsep⟩ :=
    SexticSeparatePhases.separated_sum ∅ S c₀ e χ hS hχ r₁ r₂ z₁ z₂
  let w : Integer → ℂ := fun h => (idealMobius e : ℂ) * (commonPhase c₀ e χ h * s)
  refine ⟨a₁, a₂, w, ha₁, ha₂, ?_, ?_⟩
  · intro h
    simp only [w, norm_mul]
    have he : ‖(idealMobius e : ℂ)‖ ≤ 1 := by
      unfold idealMobius
      split <;> simp
    have hp := SexticSeparatePhases.common_phase_bound c₀ e χ hχ h
    exact (mul_le_of_le_one_left (by positivity) he).trans
      (mul_le_of_le_one_right (norm_nonneg _) hs |>.trans hp)
  let V (h : Integer) (x y : NonzeroIdeal) : ℂ :=
    (a₁ x * star (sexticSymbol x h)) * (a₂ y * sexticSymbol y h) * poissonWeight f A c₀ e x y h
  have hT' (x : NonzeroIdeal) (hx : x ∈ L) (y : NonzeroIdeal) (hy : y ∈ R) :
      (∑ᶠ t : NonzeroIdeal, if x.val ≤ t.val ∧ y.val ≤ t.val then (idealMobius t : ℂ) else 0) =
        ∑ t ∈ T, if x.val ≤ t.val ∧ y.val ≤ t.val then (idealMobius t : ℂ) else 0 := by
    apply finsum_eq_sum_of_support_subset
    intro t ht
    by_cases h : x.val ≤ t.val ∧ y.val ≤ t.val
    · exact hT x hx y hy t h.1 h.2
    · exact False.elim (ht (ite_eq_right h))
  have row (h : Integer) :
      (idealMobius e : ℂ) * (∑ x ∈ L, ∑ y ∈ R,
        if CoeffSpec.Coprime x y then
          poissonWeight f A c₀ e x y h * z₁ x * star (z₂ y) *
            phaseCharacter χ x y (gen e) * normalizedTransformValue (c x y) (phaseCharacter χ x y) h
        else 0) =
      ∑ t ∈ T, (idealMobius t : ℂ) * (w h * ∑ x ∈ divFamily t L, ∑ y ∈ divFamily t R, V h x y) := by
    have hh := hsep L R hL hR c hc false h (fun x y => poissonWeight f A c₀ e x y h)
    simp only [Bool.false_eq_true, false_and, not_false_eq_true, and_true, ite_false] at hh
    rw [hh, ← mul_assoc]
    change w h * _ = _
    have heq :
        (∑ x ∈ L, ∑ y ∈ R,
          (∑ᶠ t : NonzeroIdeal, if x.val ≤ t.val ∧ y.val ≤ t.val then (idealMobius t : ℂ) else 0) *
            (poissonWeight f A c₀ e x y h * (a₁ x * star (sexticSymbol x h)) *
              (a₂ y * sexticSymbol y h))) =
        ∑ x ∈ L, ∑ y ∈ R, ∑ t ∈ T,
          if x.val ≤ t.val ∧ y.val ≤ t.val then (idealMobius t : ℂ) * V h x y else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [hT' x hx y hy, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      by_cases hxy : x.val ≤ t.val ∧ y.val ≤ t.val
      · rw [ite_eq_left hxy, ite_eq_left hxy]
        dsimp [V]
        ring
      · rw [ite_eq_right hxy, ite_eq_right hxy, zero_mul]
    rw [heq]
    have hswap (F : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ) :
        (∑ x ∈ L, ∑ y ∈ R, ∑ t ∈ T, F x y t) =
          ∑ t ∈ T, ∑ x ∈ L, ∑ y ∈ R, F x y t := by
      calc
        _ = ∑ x ∈ L, ∑ t ∈ T, ∑ y ∈ R, F x y t :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [divFamily, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxt : x.val ≤ t.val
    · rw [ite_eq_left hxt]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hyt : y.val ≤ t.val
      · rw [ite_eq_left ⟨hxt, hyt⟩, ite_eq_left hyt]
        ring
      · rw [ite_eq_right (fun h => hyt h.2), ite_eq_right hyt, mul_zero]
    · rw [ite_eq_right hxt]
      exact Finset.sum_eq_zero fun y hy => by
        rw [ite_eq_right (fun h => hxt h.1), mul_zero]
  rw [Finset.mul_sum]
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [poissonContribution]
  rw [← Finset.mul_sum]
  congr 1
  rw [finsum_eq_sum_of_support_subset (s := H)]
  · exact Finset.sum_congr rfl (fun h hh => by rw [ite_eq_right (hH h hh)])
  · intro h hh
    by_contra hnot
    apply hh
    by_cases hzero : h = 0
    · simp [hzero]
    · simp only [ite_eq_right hzero]
      rw [Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => by
        simp [hrows h hnot hzero x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1])),
        mul_zero]

open SexticInitial.Spec (Columns columnSum coefficientMass weightedEnergy diagonal offDiagonal)
open SexticBlockSizes.Spec (blockIndices)

private theorem lift_block_bounds {S : Set (Ideal Integer)} {A B D : ℝ}
    (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hblock : ∀ (k : Fin 5 → ℕ) (z : Columns S B → ℂ),
      (∀ b, ¬inBlockValue k b.val → z b = 0) →
      (∑ᶠ m : Columns S A, ‖columnSum z (normalizedGenerator m.val)‖ ^ 2) ≤
        D * coefficientMass z) :
    sieveNormValue S A B ≤ (1 + Real.log B / Real.log 2) ^ 5 * D := by
  classical
  let F := Columns S B
  let G := Columns S A
  have : Finite F := (SexticSieveDefs.columns_finite S B).to_subtype
  have : Finite G := (SexticSieveDefs.columns_finite S A).to_subtype
  let := Fintype.ofFinite F
  let := Fintype.ofFinite G
  have hlog : 0 ≤ 1 + Real.log B / Real.log 2 :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hB) (Real.log_nonneg (by norm_num)))
  apply SexticInitial.sieve_norm_of_quadratic_bound (mul_nonneg (pow_nonneg hlog _) hD)
  intro z
  obtain ⟨hex, hfin, hcard⟩ := SexticBlockSizes.dyadic_partition S B hB
  let ks := hfin.toFinset
  let idx (b : F) : Fin 5 → ℕ := (hex b.val b.property).choose
  have hidx (b : F) : inBlockValue (idx b) b.val := (hex b.val b.property).choose_spec.1
  have hmem (b : F) : idx b ∈ ks := hfin.mem_toFinset.mpr ⟨b.val, b.property, hidx b⟩
  let piece (k : Fin 5 → ℕ) (b : F) : ℂ := if k = idx b then z b else 0
  have hpiece (k : Fin 5 → ℕ) (b : F) (hh : ¬inBlockValue k b.val) : piece k b = 0 := by
    apply ite_eq_right
    intro heq
    subst k
    exact hh (hidx b)
  have hsum (x : Integer) : columnSum z x = ∑ k ∈ ks, columnSum (piece k) x := by
    simp only [columnSum, finsum_eq_sum_of_fintype]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul]
    simp [piece, hmem b]
  have hmass : (∑ k ∈ ks, coefficientMass (piece k)) = coefficientMass z := by
    simp only [coefficientMass, finsum_eq_sum_of_fintype]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have hz (k) : ‖piece k b‖ ^ 2 = if k = idx b then ‖z b‖ ^ 2 else 0 := by
      by_cases hh : k = idx b <;> simp [piece, hh]
    simp [hz, hmem b]
  have hrow (m : G) :
      ‖columnSum z (gen m.val)‖ ^ 2 ≤
        (ks.card : ℝ) * ∑ k ∈ ks, ‖columnSum (piece k) (gen m.val)‖ ^ 2 := by
    rw [hsum]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      sq_sum_le_card_mul_sum_sq
  calc
    _ ≤ ∑ m : G, (ks.card : ℝ) * ∑ k ∈ ks, ‖columnSum (piece k) (gen m.val)‖ ^ 2 := by
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_le_sum fun m _ => hrow m
    _ = (ks.card : ℝ) * ∑ k ∈ ks, ∑ m : G, ‖columnSum (piece k) (gen m.val)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (ks.card : ℝ) * ∑ k ∈ ks, D * coefficientMass (piece k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k _
      simpa only [finsum_eq_sum_of_fintype] using hblock k (piece k) (hpiece k)
    _ = (ks.card : ℝ) * D * coefficientMass z := by
      rw [← Finset.mul_sum, hmass, mul_assoc]
    _ ≤ _ := by
      have hc : (ks.card : ℝ) ≤ (1 + Real.log B / Real.log 2) ^ 5 := by
        simpa [ks, ← Set.ncard_eq_toFinset_card _ hfin, Nat.card_coe_set_eq] using hcard
      have hm : 0 ≤ coefficientMass z := finsum_nonneg (fun _ => sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hD) hm

private def BlockOffDiagonalBound : Prop :=
  ∀ (S : Set (Ideal Integer)) (β : ℝ), ValidExclusions ∅ S →
    7 / 6 < β → β ≤ 2 → hypothesisValue S β →
    ∀ Φ f C, SexticIdeals.Spec.majorantValue Φ f C →
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ (A B : ℝ), 1 ≤ B → B ≤ A → ∀ (k : Fin 5 → ℕ) (z : Columns S B → ℂ),
      (∀ b, ¬inBlockValue k b.val → z b = 0) →
      ‖offDiagonal Φ A z‖ ≤ K * (2 * A * B) ^ δ * residualScale β A B * coefficientMass z

/-- Restore the diagonal and account for the loss in partitioning into dyadic blocks. -/
private theorem improve_of_block_bound (hblock : BlockOffDiagonalBound) : Spec.improveStatement := by
  intro S hS β hβ hβ₂ hH
  constructor
  · rintro ⟨⟨A, B⟩, hBA⟩ hA hB
    dsimp only at hA hB ⊢
    exact ⟨by unfold sieveNormValue; split <;> positivity, by positivity⟩
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Φ, f, C, hΦ⟩ := SexticIdeals.radial_majorant_exists
  obtain ⟨K₁, hk₁, h₁⟩ := SexticInitial.diagonal_bound ∅ S hS Φ f C hΦ
  obtain ⟨K₂, hk₂, h₂⟩ := hblock S β hS hβ hβ₂ hH Φ f C hΦ δ hδ
  obtain ⟨K₃, hk₃, h₃⟩ := block_count_loss δ hδ
  refine ⟨K₃ * (K₁ + K₂), by positivity, ?_⟩
  rintro ⟨⟨A, B⟩, hBA⟩ hA hB
  dsimp only at hBA hA hB ⊢
  let R := residualScale β A B
  let P := (2 * A * B) ^ δ
  have htwo : 1 ≤ 2 * A := by linarith
  have hbase : B ≤ 2 * A * B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htwo (zero_le_one.trans hB)
  have hbase' : 1 ≤ 2 * A * B := hB.trans hbase
  have hP : 1 ≤ P := Real.one_le_rpow hbase' hδ.le
  have hR : 0 ≤ R := by dsimp [R, residualScale]; positivity
  have hK : 0 ≤ K₁ + K₂ := by positivity
  have hAR : 0 ≤ A + R := by positivity
  have hbound : sieveNormValue S A B ≤
      (1 + Real.log B / Real.log 2) ^ 5 * ((K₁ + K₂) * P * (A + R)) := by
    apply lift_block_bounds hB (by positivity)
    intro k z hz
    obtain ⟨_, hrow, henergy⟩ := SexticInitial.weighted_expansion ∅ S hS Φ f C hΦ A B hA z
    have hm : 0 ≤ coefficientMass z := finsum_nonneg (fun _ => sq_nonneg _)
    calc
      _ ≤ weightedEnergy Φ A z := hrow
      _ ≤ ‖(weightedEnergy Φ A z : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
      _ ≤ ‖diagonal Φ A z‖ + ‖offDiagonal Φ A z‖ := by rw [henergy]; exact norm_add_le _ _
      _ ≤ K₁ * A * coefficientMass z + K₂ * P * R * coefficientMass z :=
        add_le_add (h₁ A B hA z) (h₂ A B hB hBA k z hz)
      _ = (K₁ * A + K₂ * P * R) * coefficientMass z := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hm
        have h₁' : K₁ * A ≤ (K₁ + K₂) * P * A := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (le_add_of_nonneg_right hk₂.le).trans (le_mul_of_one_le_right hK hP)
        have h₂' : K₂ * P * R ≤ (K₁ + K₂) * P * R := by gcongr; linarith
        rw [mul_add]
        exact add_le_add h₁' h₂'
  have hPB : B ^ δ ≤ P := Real.rpow_le_rpow (zero_le_one.trans hB) hbase hδ.le
  have hδε : δ + δ = ε := by dsimp [δ]; ring
  have hPP : P * P = (2 * A * B) ^ ε := by
    change (2 * A * B) ^ δ * (2 * A * B) ^ δ = (2 * A * B) ^ ε
    rw [← Real.rpow_add (by positivity), hδε]
  rw [add_assoc]
  change sieveNormValue S A B ≤ K₃ * (K₁ + K₂) * (2 * A * B) ^ ε * (A + R)
  calc
    _ ≤ (1 + Real.log B / Real.log 2) ^ 5 * ((K₁ + K₂) * P * (A + R)) := hbound
    _ ≤ K₃ * P * ((K₁ + K₂) * P * (A + R)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (h₃ B hB).trans (mul_le_mul_of_nonneg_left hPB hk₃.le)
    _ = _ := by rw [← hPP]; ring

open SexticBlockSizes.Spec (linearScale higherScale)

private theorem coefficient_mass_nonneg {family : Set NonzeroIdeal}
    (z : family → ℂ) (g d y t : Ideal Integer) :
    0 ≤ coefficientMassValue family z g d y t := by
  unfold coefficientMassValue
  exact finsum_nonneg (fun b => by split <;> positivity)

private theorem cut_cost_at_residual_scale
    (S : Set (Ideal Integer)) (β : ℝ) (hS : ValidExclusions ∅ S)
    (hβ : 7 / 6 < β) (hβ₂ : β ≤ 2) (hH : hypothesisValue S β)
    (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (C : ℝ)
    (hΦ : SexticIdeals.Spec.majorantValue Φ f C) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (A B : ℝ), 1 ≤ B → B ≤ A →
    ∀ (k : Fin 5 → ℕ) (b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e t : NonzeroIdeal),
      b₁ ∈ columnsValue S B → b₂ ∈ columnsValue S B →
      inBlockValue k b₁ → inBlockValue k b₂ →
      matchingRadicalValue b₁ b₂ ≤ e.val →
      ∀ g : Ideal Integer, g = commonRadicalValue b₁ b₂ →
      d₁.val = sharedPartValue b₁ g → d₂.val = sharedPartValue b₂ g →
      y₁.val = higherPartValue b₁ g → y₂.val = higherPartValue b₂ g →
      x₁.val = linearPartValue b₁ g → x₂.val = linearPartValue b₂ g →
      conductorValue b₁ b₂ = c₀.val * x₁.val * x₂.val →
      ∀ (L : SexticDualCost.Spec.BlockSide S B k g d₁ y₁)
        (R : SexticDualCost.Spec.BlockSide S B k g d₂ y₂)
        (a₁ a₂ : NonzeroIdeal → ℂ) (w : Integer → ℂ),
        (∀ x : L.retained, ‖a₁ x.val‖ ≤ ‖L.coeff (L.parent x)‖) →
        (∀ y : R.retained, ‖a₂ y.val‖ ≤ ‖R.coeff (R.parent y)‖) →
        (∀ h, ‖w h‖ ≤ 1) →
        let M₁ := coefficientMassValue L.family L.coeff g d₁.val y₁.val t.val
        let M₂ := coefficientMassValue R.family R.coeff g d₂.val y₂.val t.val
        ‖poissonContribution f A c₀ e t L.retained R.retained a₁ a₂ w‖ ≤
          K * (2 * A * B) ^ ε * residualScale β A B /
            (Real.sqrt (higherScale k d₁) * Real.sqrt (higherScale k d₂)) *
            Real.sqrt M₁ * Real.sqrt M₂ := by
  obtain ⟨K, hK, hcost⟩ := SexticDualCost.cut_cost S β hS hβ hβ₂ hH Φ f C hΦ ε hε
  refine ⟨96 * K, by positivity, ?_⟩
  intro A B hB hBA k b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e t hb₁ hb₂ hk₁ hk₂ he g hg
  subst g
  intro hd₁ hd₂ hy₁ hy₂ hx₁ hx₂ hc L R a₁ a₂ w ha₁ ha₂ hw
  have hA := hB.trans hBA
  let g := commonRadicalValue b₁ b₂
  let U := reducedScaleValue (blockScaleValue k) b₁ b₂
  let Z := dualScaleValue A (blockScaleValue k) b₁ b₂ e
  let X₁ := linearScale k d₁
  let X₂ := linearScale k d₂
  let Y₁ := higherScale k d₁
  let Y₂ := higherScale k d₂
  let M₁ := coefficientMassValue L.family L.coeff g d₁.val y₁.val t.val
  let M₂ := coefficientMassValue R.family R.coeff g d₂.val y₂.val t.val
  obtain ⟨hU, hZ, hX₁, hXB₁, hX₂, hXB₂, hZX₁, hZX₂, _, _⟩ :=
    SexticDualCost.block_scales S A B hA hB k b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e
      hb₁ hb₂ hk₁ hk₂ he hd₁ hd₂ hy₁ hy₂ hx₁ hx₂ hc
  have hsize := (SexticBlockSizes.block_sizes S B hB k b₁ b₂ hb₁ hb₂ hk₁ hk₂).2
  have hs₁ : X₁ * Y₁ ≤ 32 * U :=
    (hsize b₁ (by simp) d₁ y₁ x₁ hd₁ hy₁ hx₁).2.2.1.2
  have hs₂ : X₂ * Y₂ ≤ 32 * U :=
    (hsize b₂ (by simp) d₂ y₂ x₂ hd₂ hy₂ hx₂).2.2.1.2
  have hY₁ : 0 < Y₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hY₂ : 0 < Y₂ := zero_lt_one.trans_le (le_max_left _ _)
  have hβ' : 1 ≤ β := by linarith
  have hD₁ := dual_scale_bound hβ' hB hBA hX₁ hXB₁ hZ.le hZX₁
  have hD₂ := dual_scale_bound hβ' hB hBA hX₂ hXB₂ hZ.le hZX₂
  have hh := normalize_cost (zero_lt_one.trans_le hA) hU (zero_lt_one.trans_le hX₁)
    (zero_lt_one.trans_le hX₂) hY₁ hY₂ hZ.le hs₁ hs₂
    (coefficient_mass_nonneg L.coeff g d₁.val y₁.val t.val)
    (coefficient_mass_nonneg R.coeff g d₂.val y₂.val t.val)
    (show 0 ≤ 3 * residualScale β A B by unfold residualScale; positivity) hD₁ hD₂
  calc
    _ ≤ K * (2 * A * B) ^ ε * (A / U) * Real.sqrt (M₁ * dualBoundValue β Z X₁) *
            Real.sqrt (M₂ * dualBoundValue β Z X₂) :=
      hcost A B hA hB k b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e t hb₁ hb₂ hk₁ hk₂ he
        hd₁ hd₂ hy₁ hy₂ hx₁ hx₂ hc L R a₁ a₂ w ha₁ ha₂ hw
    _ = K * (2 * A * B) ^ ε * (A / U * Real.sqrt (M₁ * dualBoundValue β Z X₁) *
          Real.sqrt (M₂ * dualBoundValue β Z X₂)) := by ring
    _ ≤ K * (2 * A * B) ^ ε * (32 * (3 * residualScale β A B) /
          (Real.sqrt Y₁ * Real.sqrt Y₂) * Real.sqrt M₁ * Real.sqrt M₂) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      change _ = 96 * K * (2 * A * B) ^ ε * residualScale β A B /
        (Real.sqrt Y₁ * Real.sqrt Y₂) * Real.sqrt M₁ * Real.sqrt M₂
      ring

open SexticPoissonPair.Spec (divisorTerm dualRows pairSum)
open SexticDualCost.Spec (q qElement)
open private pair_formula_of_character matching_exists from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPoissonPair
open private normCard normCard_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private idealNorm_pos finite_divisors from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair

private theorem finite_poisson_window {Φ f C} (hΦ : SexticIdeals.Spec.majorantValue Φ f C)
    {A : ℝ} (hA : 0 < A) (c₀ e : NonzeroIdeal) (L R : Finset NonzeroIdeal) :
    ∃ H : Finset Integer, (∀ h ∈ H, h ≠ 0) ∧
      ∀ h ∉ H, h ≠ 0 → ∀ x ∈ L, ∀ y ∈ R, poissonWeight f A c₀ e x y h = 0 := by
  classical
  let D := fun x y : NonzeroIdeal => q c₀ * q x * q y * q e
  let cutoff (x y : NonzeroIdeal) := C * D x y / A
  have hfin (x y) := (SexticIdealSizes.element_count.1 (cutoff x y)).1
  let H := L.biUnion fun x => R.biUnion fun y => (hfin x y).toFinset
  refine ⟨H, ?_, ?_⟩
  · intro h hh
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hx
    exact ((hfin x y).mem_toFinset.mp hy).1
  · intro h hh hn x hx y hy
    have hlt : cutoff x y < qElement h := by
      apply lt_of_not_ge
      intro hle
      apply hh
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
        ⟨y, hy, (hfin x y).mem_toFinset.mpr ⟨hn, hle⟩⟩⟩
    have hd : 0 < D x y := by
      have := idealNorm_pos c₀
      have := idealNorm_pos x
      have := idealNorm_pos y
      have := idealNorm_pos e
      dsimp [D]
      positivity
    have harg : C < A * qElement h / D x y := by
      apply (lt_div_iff₀ hd).mpr
      have ht := (div_lt_iff₀ hA).mp hlt
      simpa only [mul_comm (qElement h) A] using ht
    have hz : RadialSpec.profile (fourier f) (A * qElement h / D x y) = 0 := by
      by_contra hn
      have hs := hΦ.2.2.2.2.2
        ⟨show 0 ≤ A * qElement h / D x y from hΦ.1.le.trans harg.le, subset_tsupport _ hn⟩
      exact (not_lt_of_ge hs.2) harg
    unfold poissonWeight
    exact mul_eq_zero_of_right _ hz

/-- Use a common row window for a single summand in the fixed-divisor
Poisson expansion. -/
private theorem divisor_term_as_rows (f : SchwartzMap ℂ ℂ) (A : ℝ)
    (c₀ c e x y : NonzeroIdeal) (χ : Integer → ℂ)
    (hχ : HasPrimitiveCharacter c.val χ) (hc : c.val = c₀.val * x.val * y.val)
    (H : Finset Integer) (hH : ∀ h ∈ H, h ≠ 0)
    (hrows : ∀ h ∉ H, h ≠ 0 → poissonWeight f A c₀ e x y h = 0) :
    divisorTerm f A c e χ = (idealMobius e : ℂ) *
      ∑ h ∈ H, poissonWeight f A c₀ e x y h * χ (gen e) * normalizedTransformValue c χ h := by
  classical
  have hnorm : q c = q c₀ * q x * q y := by
    change (normCard c.val : ℝ) = _
    rw [hc, normCard_mul (mul_ne_zero c₀.property x.property) y.property,
      normCard_mul c₀.property x.property, Nat.cast_mul, Nat.cast_mul]
    rfl
  let P : ℂ := ((A / (q e * Real.sqrt (q c)) : ℝ) : ℂ)
  let W (h : Integer) := RadialSpec.profile (fourier f) (A * qElement h / (q c * q e))
  have hweight (h : Integer) : poissonWeight f A c₀ e x y h = P * W h := by
    simp only [poissonWeight, P, W, hnorm]
  have heq (h : Integer) :
      poissonWeight f A c₀ e x y h * χ (gen e) * normalizedTransformValue c χ h =
        (P * χ (gen e) * SexticMixedGauss.Spec.gaussValue c χ) * (star (χ h) * W h) := by
    rw [hweight, SexticMixedGauss.gauss_frequency c χ hχ h]
    ring
  have hP (hA : A ≠ 0) : P ≠ 0 := by
    have he := idealNorm_pos e
    have hq := idealNorm_pos c
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero hA (by positivity))
  by_cases hAz : A = 0
  · simp [divisorTerm, poissonWeight, hAz]
  have hW (h : Integer) (hh : h ∉ H) (hn : h ≠ 0) : W h = 0 := by
    have hz := hrows h hh hn
    rw [hweight] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hP hAz)
  have hrow : dualRows f (q c * q e / A) χ =
      ∑ h ∈ H, star (χ h) * W h := by
    let G (h : Integer) := star (χ h) * W h
    have hnz (h : Integer) : h ∈ {h : Integer | h ≠ 0} ↔ h ≠ 0 := Iff.rfl
    have hfun (h : Integer) : qElement h / (q c * q e / A) = A * qElement h / (q c * q e) := by
      rw [div_div_eq_mul_div, mul_comm (qElement h) A]
    unfold dualRows
    simp_rw [hfun]
    change (∑' h : {h : Integer // h ≠ 0}, G h.val) = _
    have he : (∑' h : {h : Integer // h ≠ 0}, G h.val) =
        ∑' h : Integer, ({h : Integer | h ≠ 0} : Set Integer).indicator G h :=
      tsum_subtype {h : Integer | h ≠ 0} G
    rw [he, tsum_eq_sum (s := H)]
    · exact Finset.sum_congr rfl (fun h hh => by simp [Set.indicator_of_mem (hnz h |>.mpr (hH h hh)), G])
    · intro h hh
      by_cases hn : h ≠ 0
      · rw [Set.indicator_of_mem (hnz h |>.mpr hn)]
        simp [G, hW h hh hn]
      · exact Set.indicator_of_notMem (fun hm => hn (hnz h |>.mp hm)) _
  unfold divisorTerm
  rw [hrow]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  have hp : P = (A : ℂ) / ((idealNorm e : ℂ) * (Real.sqrt (q c) : ℂ)) := by simp [P]
  rw [hp]
  ring

open SexticBlockSizes.Spec (MassIndex groupedMass higherPartsUpTo)

private structure SharedData where
  g : NonzeroIdeal
  d₁ : NonzeroIdeal
  d₂ : NonzeroIdeal
  e : NonzeroIdeal
  t : NonzeroIdeal

private def SharedData.swap (p : SharedData) : SharedData := ⟨p.g, p.d₂, p.d₁, p.e, p.t⟩

private def SharedData.massIndex (p : SharedData) (y : NonzeroIdeal) : MassIndex :=
  (p.g, p.d₁, p.d₂, p.e, p.t, y)

private theorem mass_index_injective : Function.Injective
    (fun p : SharedData × NonzeroIdeal => p.1.massIndex p.2) := by
  rintro ⟨⟨g, d₁, d₂, e, t⟩, y⟩ ⟨⟨g', d₁', d₂', e', t'⟩, y'⟩ h
  simp only [SharedData.massIndex, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

private theorem swap_injective : Function.Injective SharedData.swap := fun a b h =>
  show a.swap.swap = b.swap.swap from congrArg SharedData.swap h

private theorem grouped_mass_nonneg {family : Set NonzeroIdeal}
    (z : family → ℂ) (p : MassIndex) : 0 ≤ groupedMass z p := by
  rcases p with ⟨g, d, d', e, t, y⟩
  unfold groupedMass
  dsimp only
  split
  · exact coefficient_mass_nonneg _ _ _ _ _
  · exact le_rfl

private theorem partial_grouped_mass {family : Set NonzeroIdeal} (z : family → ℂ)
    (hfin : (Function.support (groupedMass z)).Finite)
    (s : Finset SharedData) (L : SharedData → Finset NonzeroIdeal)
    (F : SharedData → SharedData) (hF : Function.Injective F) :
    (∑ p ∈ s, ∑ y ∈ L p, groupedMass z ((F p).massIndex y)) ≤
      ∑ᶠ a : MassIndex, groupedMass z a := by
  classical
  rw [Finset.sum_sigma' s L]
  let emb : (Σ _ : SharedData, NonzeroIdeal) ↪ MassIndex :=
    ⟨fun a => (F a.1).massIndex a.2, by
      rintro ⟨p, y⟩ ⟨p', y'⟩ h
      have hh := mass_index_injective (a₁ := (F p, y)) (a₂ := (F p', y')) h
      have hp := hF (congrArg Prod.fst hh)
      have hy := congrArg Prod.snd hh
      cases hp
      cases hy
      rfl⟩
  change (∑ a ∈ s.sigma L, groupedMass z (emb a)) ≤ _
  rw [← Finset.sum_map]
  let F₀ := (s.sigma L).map emb
  rw [finsum_eq_sum_of_support_subset (s := F₀ ∪ hfin.toFinset)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun i _ _ => grouped_mass_nonneg z i)
  · exact fun i hi => Finset.mem_union_right _ (hfin.mem_toFinset.mpr hi)

private theorem higher_count_loss (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B Y : ℝ, 1 ≤ Y → Y ≤ B →
      ∀ (F : Finset NonzeroIdeal), (↑F : Set NonzeroIdeal) ⊆ higherPartsUpTo (16 * Y) →
        (F.card : ℝ) ≤ (K * B ^ δ) * Y := by
  obtain ⟨K, hK, hcount⟩ := SexticBlockSizes.higher_part_count δ hδ
  refine ⟨K * 16 * (16 : ℝ) ^ δ, by positivity, ?_⟩
  intro B Y hY hYB F hF
  obtain ⟨hfin, h⟩ := hcount (16 * Y) (by linarith)
  have hc : F.card ≤ Nat.card (higherPartsUpTo (16 * Y)) := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    exact Finset.card_le_card (fun y hy => hfin.mem_toFinset.mpr (hF hy))
  calc
    _ ≤ _ := (Nat.cast_le.mpr hc).trans h
    _ = K * 16 * (16 : ℝ) ^ δ * Y * Y ^ δ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (zero_le_one.trans hY)]
      ring
    _ ≤ _ := by
      rw [mul_right_comm]
      gcongr

open CoeffSpec (Coprime Good Squarefree)
open private imul gpart g_eq dpart d_eq ypart y_eq xpart x_eq shared_sixth_free q_ge_one
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticBlockSizes

/-- The fixed character data of a column pair depend on its two fixed parts,
so the same choice is available throughout a group. -/
private theorem pair_fixed_character {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (b b' : NonzeroIdeal) (hb : b ∈ columnsValue S B) (hb' : b' ∈ columnsValue S B) :
    let g := gpart b b'
    let d₁ := dpart b g
    let d₂ := dpart b' g
    let y₁ := ypart b g
    let y₂ := ypart b' g
    let x₁ := xpart b g
    let x₂ := xpart b' g
    let u := imul d₁ y₁
    let v := imul d₂ y₂
    b.val = u.val * x₁.val ∧ b'.val = v.val * x₂.val ∧
    Good ∅ S u ∧ Good ∅ S v ∧ sixthPowerFreeValue u ∧ sixthPowerFreeValue v ∧
    Good ∅ S x₁ ∧ Good ∅ S x₂ ∧ Squarefree x₁ ∧ Squarefree x₂ ∧
    Coprime x₁ u ∧ Coprime x₁ v ∧ Coprime x₂ u ∧ Coprime x₂ v ∧ Coprime x₁ x₂ := by
  dsimp only
  obtain ⟨he₁, he₂, hu, hv, huf, hvf, hx₁, hx₂, hs₁, hs₂, _, _, _, h₁, h₂, h₃, h₄, h₅, _⟩ :=
    SexticSeparatePhases.column_data S b b' (gpart b b') (dpart b (gpart b b'))
      (dpart b' (gpart b b')) (ypart b (gpart b b')) (ypart b' (gpart b b'))
      (xpart b (gpart b b')) (xpart b' (gpart b b')) hb.1 hb'.1 hb.2.1 hb'.2.1
      (g_eq _ _) (d_eq _ _) (d_eq _ _) (y_eq _ _) (y_eq _ _) (x_eq _ _) (x_eq _ _)
      (imul (dpart b (gpart b b')) (ypart b (gpart b b')))
      (imul (dpart b' (gpart b b')) (ypart b' (gpart b b'))) rfl rfl
  exact ⟨he₁, he₂, ⟨hS, hu⟩, ⟨hS, hv⟩, huf, hvf, ⟨hS, hx₁⟩, ⟨hS, hx₂⟩,
    hs₁, hs₂, h₁, h₂, h₃, h₄, h₅⟩

open Classical in
private theorem pair_sum_fixed_character {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    {b b' c m : NonzeroIdeal} (hb : b ∈ columnsValue S B) (hb' : b' ∈ columnsValue S B)
    (hne : b ≠ b') (hc : c.val = conductorValue b b')
    (_hm : m.val = matchingRadicalValue b b') (χ : Integer → ℂ)
    (hχ : HasPrimitiveCharacter c.val χ)
    (hχ' : ∀ a : Integer, sexticSymbol b a * star (sexticSymbol b' a) =
      (if IsUnit (Ideal.Quotient.mk m.val a) then 1 else 0) * χ a)
    {Φ f C} (hΦ : SexticIdeals.Spec.majorantValue Φ f C) {A : ℝ} (hA : 1 ≤ A) :
    pairSum Φ A b b' =
      ∑ᶠ e : {e : NonzeroIdeal // m.val ≤ e.val}, divisorTerm f A c e.val χ := by
  obtain ⟨_, _, _, _, _, hnontrivial, _⟩ :=
    SexticSieveSymbols.column_product ∅ S b b' hS hb.1 hb'.1 hb.2.1 hb'.2.1
  exact pair_formula_of_character χ hχ (hc ▸ (hnontrivial hne).1) hχ' Φ f C hΦ A hA

private theorem common_divisor_window (F : Finset NonzeroIdeal) :
    ∃ E : Finset NonzeroIdeal, ∀ b ∈ F, ∀ e : NonzeroIdeal, b.val ≤ e.val → e ∈ E := by
  classical
  let ds (b : NonzeroIdeal) : Finset NonzeroIdeal :=
    (show {e : NonzeroIdeal | b.val ≤ e.val}.Finite from finite_divisors b).toFinset
  exact ⟨F.biUnion ds, fun b hb e he => Finset.mem_biUnion.mpr ⟨b, hb, (show {e : NonzeroIdeal | b.val ≤ e.val}.Finite from finite_divisors b).mem_toFinset.mpr he⟩⟩

open private separation from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticBlockSizes

private structure RetainedSide (family : Set NonzeroIdeal) (g d y : NonzeroIdeal)
    (P : family → Prop) where
  retained : Finset NonzeroIdeal
  parent : retained ↪ family
  shared : ∀ x : retained, sharedPartValue (parent x).val g.val = d.val
  higher : ∀ x : retained, higherPartValue (parent x).val g.val = y.val
  linear : ∀ x : retained, xpart (parent x).val g = x.val
  allowed : ∀ x : retained, P (parent x)
  complete : ∀ b : family, sharedPartValue b.val g.val = d.val →
    higherPartValue b.val g.val = y.val → P b → ∃ x : retained, parent x = b

private def RetainedSide.toBlockSide
    {S : Set (Ideal Integer)} {B : ℝ} {k : Fin 5 → ℕ}
    {family : Set NonzeroIdeal} {g d y : NonzeroIdeal} {P : family → Prop}
    (F : RetainedSide family g d y P)
    (hf : ∀ b ∈ family, b ∈ columnsValue S B ∧ inBlockValue k b) (z : family → ℂ) :
    SexticDualCost.Spec.BlockSide S B k g.val d y :=
  ⟨family, hf, z, F.retained, F.parent, fun x => ⟨F.shared x, F.higher x,
    (x_eq _ _).symm.trans (congrArg Subtype.val (F.linear x))⟩⟩

private def RetainedSide.coeff {family : Set NonzeroIdeal} {g d y : NonzeroIdeal} {P : family → Prop}
    (F : RetainedSide family g d y P) (z : family → ℂ) (x : NonzeroIdeal) : ℂ := by
  classical
  exact if hx : x ∈ F.retained then z (F.parent ⟨x, hx⟩) else 0

private theorem RetainedSide.coeff_on {family : Set NonzeroIdeal} {g d y : NonzeroIdeal}
    {P : family → Prop} (F : RetainedSide family g d y P) (z : family → ℂ) (x : F.retained) :
    F.coeff z x.val = z (F.parent x) := by classical simp [coeff, x.property]

/-- Parent columns satisfying the fixed one-column conditions give a finite
family of linear factors with an injective reconstruction map. -/
private def make_block_side {S : Set (Ideal Integer)} {B : ℝ} (family : Set NonzeroIdeal)
    (hf : family ⊆ columnsValue S B) (g d y : NonzeroIdeal) (P : family → Prop) :
    RetainedSide family g d y P := by
  classical
  have : Finite family :=
    ((SexticSieveDefs.columns_finite S B).subset hf).to_subtype
  let := Fintype.ofFinite family
  let cols : Finset family := Finset.univ
  let keep := cols.filter fun b =>
    sharedPartValue b.val g.val = d.val ∧ higherPartValue b.val g.val = y.val ∧ P b
  let linear (b : family) := xpart b.val g
  have hkeep (b : family) : b ∈ keep ↔
      sharedPartValue b.val g.val = d.val ∧ higherPartValue b.val g.val = y.val ∧ P b := by
    simp [keep, cols]
  have hinj : Set.InjOn linear keep := by
    intro b hb b' hb' hl
    obtain ⟨hd, hy, _⟩ := (hkeep b).mp hb
    obtain ⟨hd', hy', _⟩ := (hkeep b').mp hb'
    have reconstruct (v : family) (h₁ : sharedPartValue v.val g.val = d.val)
        (h₂ : higherPartValue v.val g.val = y.val) :
        v.val.val = d.val * y.val * (linear v).val := by
      rw [← h₁, ← h₂, ← d_eq, ← y_eq]
      exact congrArg Subtype.val (separation v.val g).symm
    exact Subtype.ext (Subtype.ext (by rw [reconstruct b hd hy, reconstruct b' hd' hy', hl]))
  let retained := keep.image linear
  have hx (x : retained) : ∃ b ∈ keep, linear b = x.val := Finset.mem_image.mp x.property
  let par (x : retained) := (hx x).choose
  have hpar (x : retained) : par x ∈ keep ∧ linear (par x) = x.val := (hx x).choose_spec
  have hp : Function.Injective par := by
    intro x x' h
    exact Subtype.ext ((hpar x).2.symm.trans (h ▸ (hpar x').2))
  refine ⟨retained, ⟨par, hp⟩, fun x => ((hkeep (par x)).mp (hpar x).1).1,
    fun x => ((hkeep (par x)).mp (hpar x).1).2.1, fun x => (hpar x).2,
    fun x => ((hkeep (par x)).mp (hpar x).1).2.2, ?_⟩
  intro b hd hy hb
  have hmem := (hkeep b).mpr ⟨hd, hy, hb⟩
  let x : retained := ⟨linear b, Finset.mem_image.mpr ⟨b, hmem, rfl⟩⟩
  exact ⟨x, hinj (hpar x).1 hmem (hpar x).2⟩

private structure FixedParts where
  g : NonzeroIdeal
  d₁ : NonzeroIdeal
  d₂ : NonzeroIdeal
  y₁ : NonzeroIdeal
  y₂ : NonzeroIdeal

private abbrev ResidueUnit := QuadraticSpec.Residues 4 × Bool

private noncomputable instance : Fintype ResidueUnit := by
  let J : NonzeroIdeal := ⟨principal 4, Ideal.span_singleton_eq_bot.not.mpr (by decide)⟩
  have : Finite (Integer ⧸ J.val) := Symbols.finite_residue J
  have : Finite (QuadraticSpec.Residues 4) := ‹Finite (Integer ⧸ J.val)›
  exact Fintype.ofFinite ResidueUnit

private def linearClass (x : NonzeroIdeal) : ResidueUnit := by
  classical
  exact (res x, decide (x.val = ⊤))

private def FixedParts.left (p : FixedParts) : NonzeroIdeal := imul p.d₁ p.y₁
private def FixedParts.right (p : FixedParts) : NonzeroIdeal := imul p.d₂ p.y₂

private def fixedParts (b b' : NonzeroIdeal) : FixedParts :=
  let g := gpart b b'
  ⟨g, dpart b g, dpart b' g, ypart b g, ypart b' g⟩

private theorem fixed_parts_iff (p : FixedParts) (b b' : NonzeroIdeal) :
    fixedParts b b' = p ↔
      p.g.val = commonRadicalValue b b' ∧
      p.d₁.val = sharedPartValue b p.g.val ∧ p.d₂.val = sharedPartValue b' p.g.val ∧
      p.y₁.val = higherPartValue b p.g.val ∧ p.y₂.val = higherPartValue b' p.g.val := by
  constructor
  · rintro rfl
    exact ⟨g_eq _ _, d_eq _ _, d_eq _ _, y_eq _ _, y_eq _ _⟩
  · rintro ⟨hg, hd₁, hd₂, hy₁, hy₂⟩
    rcases p with ⟨g, d₁, d₂, y₁, y₂⟩
    have h : g = gpart b b' := Subtype.ext (hg.trans (g_eq b b').symm)
    subst g
    have h₁ : d₁ = dpart b (gpart b b') := Subtype.ext (hd₁.trans (d_eq _ _).symm)
    have h₂ : d₂ = dpart b' (gpart b b') := Subtype.ext (hd₂.trans (d_eq _ _).symm)
    have h₃ : y₁ = ypart b (gpart b b') := Subtype.ext (hy₁.trans (y_eq _ _).symm)
    have h₄ : y₂ = ypart b' (gpart b b') := Subtype.ext (hy₂.trans (y_eq _ _).symm)
    subst d₁ d₂ y₁ y₂
    rfl

private theorem fixed_parts_product (g d y b : NonzeroIdeal)
    (hd : d.val = sharedPartValue b g.val) (hy : y.val = higherPartValue b g.val) :
    b.val = (imul d y).val * (xpart b g).val := by
  have h₁ : d = dpart b g := Subtype.ext (hd.trans (d_eq _ _).symm)
  have h₂ : y = ypart b g := Subtype.ext (hy.trans (y_eq _ _).symm)
  subst d y
  exact congrArg Subtype.val (separation b g).symm

/-- Once the shared and higher parts and the two unit flags are fixed,
coprimality of the linear factors is precisely the residual pair condition. -/
private theorem fiber_pair_iff {p : FixedParts} {b b' : NonzeroIdeal}
    (hg : p.g.val = commonRadicalValue p.left p.right)
    (hd₁ : p.d₁.val = sharedPartValue b p.g.val) (hd₂ : p.d₂.val = sharedPartValue b' p.g.val)
    (hy₁ : p.y₁.val = higherPartValue b p.g.val) (hy₂ : p.y₂.val = higherPartValue b' p.g.val)
    (r₁ r₂ : ResidueUnit)
    (hx₁ : linearClass (xpart b p.g) = r₁) (hx₂ : linearClass (xpart b' p.g) = r₂)
    (hs₁ : Squarefree (xpart b p.g)) (hs₂ : Squarefree (xpart b' p.g))
    (h₁ : Coprime (xpart b p.g) p.left) (h₂ : Coprime (xpart b p.g) p.right)
    (h₃ : Coprime (xpart b' p.g) p.left) (h₄ : Coprime (xpart b' p.g) p.right)
    (hne : ¬ (p.left = p.right ∧ r₁.2 = true ∧ r₂.2 = true)) :
    (fixedParts b b' = p ∧ b ≠ b') ↔ Coprime (xpart b p.g) (xpart b' p.g) := by
  have ⟨hcommon, hdiag⟩ := SexticSeparatePhases.common_radical p.left p.right
    (xpart b p.g) (xpart b' p.g) b b' hs₁ hs₂ h₁ h₂ h₃ h₄
    (fixed_parts_product p.g _ _ b hd₁ hy₁) (fixed_parts_product p.g _ _ b' hd₂ hy₂)
  constructor
  · intro h
    exact hcommon.mp (((fixed_parts_iff p b b').mp h.1).1.symm.trans hg)
  · intro h
    refine ⟨(fixed_parts_iff p b b').mpr ⟨hg.trans (hcommon.mpr h).symm, hd₁, hd₂, hy₁, hy₂⟩, ?_⟩
    intro hdiag'
    obtain ⟨huv, hu₁, hu₂⟩ := (hdiag h).mp hdiag'
    apply hne
    exact ⟨huv, (congrArg Prod.snd hx₁).symm.trans (by simp [linearClass, hu₁]),
      (congrArg Prod.snd hx₂).symm.trans (by simp [linearClass, hu₂])⟩

open Classical in
/-- Apply the phase separation directly to a sum of Poisson divisor terms. -/
private theorem separate_divisor_terms {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    {Φ f C} (hΦ : SexticIdeals.Spec.majorantValue Φ f C) {A : ℝ} (hA : 0 < A)
    (c₀ e : NonzeroIdeal) (χ : Integer → ℂ) (hχ : HasPrimitiveCharacter c₀.val χ)
    (r₁ r₂ : QuadraticSpec.Residues 4) (L R : Finset NonzeroIdeal)
    (hL : ∀ x ∈ L, IsGood S x.val ∧ Squarefree x ∧ Coprime c₀ x ∧ res x = r₁)
    (hR : ∀ y ∈ R, IsGood S y.val ∧ Squarefree y ∧ Coprime c₀ y ∧ res y = r₂)
    (hprim : ∀ x ∈ L, ∀ y ∈ R, Coprime x y →
      HasPrimitiveCharacter (imul (imul c₀ x) y).val (phaseCharacter χ x y))
    (T : Finset NonzeroIdeal)
    (hT : ∀ x ∈ L, ∀ y ∈ R, ∀ t : NonzeroIdeal, x.val ≤ t.val → y.val ≤ t.val → t ∈ T)
    (z₁ z₂ : NonzeroIdeal → ℂ) :
    ∃ (a₁ a₂ : NonzeroIdeal → ℂ) (w : Integer → ℂ),
      (∀ x, ‖a₁ x‖ ≤ ‖z₁ x‖) ∧ (∀ y, ‖a₂ y‖ ≤ ‖z₂ y‖) ∧ (∀ h, ‖w h‖ ≤ 1) ∧
      (∑ x ∈ L, ∑ y ∈ R, if Coprime x y then
        z₁ x * star (z₂ y) * divisorTerm f A (imul (imul c₀ x) y) e (phaseCharacter χ x y)
        else 0) = ∑ t ∈ T, poissonContribution f A c₀ e t L R a₁ a₂ w := by
  classical
  obtain ⟨H, hH, hrows⟩ := finite_poisson_window hΦ hA c₀ e L R
  obtain ⟨a₁, a₂, w, ha₁, ha₂, hw, heq⟩ :=
    separate_poisson_rows hS f A c₀ e χ hχ r₁ r₂ L R hL hR
      (fun x y => imul (imul c₀ x) y) (fun _ _ _ _ => rfl) z₁ z₂ H T hH hrows hT
  refine ⟨a₁, a₂, w, ha₁, ha₂, hw, ?_⟩
  rw [← heq]
  simp_rw [Finset.mul_sum]
  have hswap (F : Integer → NonzeroIdeal → NonzeroIdeal → ℂ) :
      (∑ h ∈ H, ∑ x ∈ L, ∑ y ∈ R, F h x y) =
        ∑ x ∈ L, ∑ y ∈ R, ∑ h ∈ H, F h x y := by
    calc
      _ = ∑ x ∈ L, ∑ h ∈ H, ∑ y ∈ R, F h x y := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
  rw [hswap]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : Coprime x y
  · simp only [ite_eq_left hxy]
    rw [divisor_term_as_rows f A c₀ _ e x y _ (hprim x hx y hy hxy) rfl H hH
      (fun h hh hn => hrows h hh hn x hx y hy)]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun h _ => by ring)
  · simp [hxy]

private def InFiber (p : FixedParts) (r₁ r₂ : ResidueUnit) (b b' : NonzeroIdeal) : Prop :=
  fixedParts b b' = p ∧ b ≠ b' ∧
    linearClass (xpart b p.g) = r₁ ∧ linearClass (xpart b' p.g) = r₂

private def AdmissibleLinear (S : Set (Ideal Integer)) (p : FixedParts)
    (c₀ : NonzeroIdeal) (r : ResidueUnit) (x : NonzeroIdeal) : Prop :=
  IsGood S x.val ∧ Squarefree x ∧ Coprime x p.left ∧ Coprime x p.right ∧
    Coprime c₀ x ∧ linearClass x = r

open Classical in
private theorem prepare_fiber {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    {B : ℝ} (family : Set NonzeroIdeal) (hfamily : family ⊆ columnsValue S B)
    (p : FixedParts) (r₁ r₂ : ResidueUnit)
    (b₀ b₀' : family) (h₀ : InFiber p r₁ r₂ b₀.val b₀'.val) :
    ∃ (c₀ m : NonzeroIdeal) (χ : Integer → ℂ),
      HasPrimitiveCharacter c₀.val χ ∧
      (∀ b b' : family, InFiber p r₁ r₂ b.val b'.val →
        AdmissibleLinear S p c₀ r₁ (xpart b.val p.g) ∧
        AdmissibleLinear S p c₀ r₂ (xpart b'.val p.g)) ∧
      ∀ b b' : family,
        p.d₁.val = sharedPartValue b.val p.g.val → p.d₂.val = sharedPartValue b'.val p.g.val →
        p.y₁.val = higherPartValue b.val p.g.val → p.y₂.val = higherPartValue b'.val p.g.val →
        AdmissibleLinear S p c₀ r₁ (xpart b.val p.g) →
        AdmissibleLinear S p c₀ r₂ (xpart b'.val p.g) →
        (InFiber p r₁ r₂ b.val b'.val ↔ Coprime (xpart b.val p.g) (xpart b'.val p.g)) ∧
        (Coprime (xpart b.val p.g) (xpart b'.val p.g) →
          m.val = matchingRadicalValue b.val b'.val ∧
          conductorValue b.val b'.val = c₀.val * (xpart b.val p.g).val * (xpart b'.val p.g).val ∧
          HasPrimitiveCharacter (conductorValue b.val b'.val)
            (phaseCharacter χ (xpart b.val p.g) (xpart b'.val p.g)) ∧
          ∀ a : Integer, sexticSymbol b.val a * star (sexticSymbol b'.val a) =
            (if IsUnit (Ideal.Quotient.mk m.val a) then 1 else 0) *
              phaseCharacter χ (xpart b.val p.g) (xpart b'.val p.g) a) := by
  have h₀' := h₀
  obtain ⟨hp₀, hne₀, hr₀, hr₀'⟩ := h₀
  have fixed (b b' : family) (hp : fixedParts b.val b'.val = p) :
      let x := xpart b.val p.g
      let y := xpart b'.val p.g
      b.val.val = p.left.val * x.val ∧ b'.val.val = p.right.val * y.val ∧
        Good ∅ S p.left ∧ Good ∅ S p.right ∧
        sixthPowerFreeValue p.left ∧ sixthPowerFreeValue p.right ∧
        Good ∅ S x ∧ Good ∅ S y ∧ Squarefree x ∧ Squarefree y ∧
        Coprime x p.left ∧ Coprime x p.right ∧ Coprime y p.left ∧ Coprime y p.right ∧ Coprime x y := by
    rw [← hp]
    exact pair_fixed_character hS b.val b'.val (hfamily b.property) (hfamily b'.property)
  obtain ⟨hb₀, hb₀', hu, hv, huf, hvf, hx₀, hy₀, hxs₀, hys₀, h₁₀, h₂₀, h₃₀, h₄₀, hxy₀⟩ :=
    fixed b₀ b₀' hp₀
  have hcommon := SexticSeparatePhases.common_radical p.left p.right
    (xpart b₀.val p.g) (xpart b₀'.val p.g) b₀.val b₀'.val
    hxs₀ hys₀ h₁₀ h₂₀ h₃₀ h₄₀ hb₀ hb₀'
  have hg := ((fixed_parts_iff p b₀.val b₀'.val).mp hp₀).1.trans (hcommon.1.mpr hxy₀)
  have nonunit : ¬ (p.left = p.right ∧ r₁.2 = true ∧ r₂.2 = true) := by
    rintro ⟨huv, hr₁, hr₂⟩
    have htop₁ : (xpart b₀.val p.g).val = ⊤ := by
      have h := (congrArg Prod.snd hr₀).trans hr₁
      simpa [linearClass] using h
    have htop₂ : (xpart b₀'.val p.g).val = ⊤ := by
      have h := (congrArg Prod.snd hr₀').trans hr₂
      simpa [linearClass] using h
    exact hne₀ ((hcommon.2 hxy₀).mpr ⟨huv, htop₁, htop₂⟩)
  obtain ⟨d, c₀, _, _, hχ, hphase⟩ :=
    SexticSeparatePhases.fixed_character ∅ S p.left p.right hu hv huf hvf
  obtain ⟨m, hm⟩ := matching_exists p.left p.right
  refine ⟨c₀, m, sexticSymbol d, hχ, ?_, ?_⟩
  · intro b b' h
    obtain ⟨hb, hb', _, _, _, _, hx, hy, hxs, hys, h₁, h₂, h₃, h₄, hxy⟩ := fixed b b' h.1
    obtain ⟨hc₁, hc₂, _⟩ := hphase _ _ b.val b'.val hx hy hxs hys h₁ h₂ h₃ h₄ hxy hb hb'
    exact ⟨⟨hx.2, hxs, h₁, h₂, hc₁, h.2.2.1⟩, ⟨hy.2, hys, h₃, h₄, hc₂, h.2.2.2⟩⟩
  · intro b b' hd₁ hd₂ hy₁ hy₂ hL hR
    obtain ⟨hx, hs₁, h₁, h₂, _, hr₁⟩ := hL
    obtain ⟨hy, hs₂, h₃, h₄, _, hr₂⟩ := hR
    have hiff := fiber_pair_iff hg hd₁ hd₂ hy₁ hy₂ r₁ r₂ hr₁ hr₂ hs₁ hs₂ h₁ h₂ h₃ h₄ nonunit
    refine ⟨⟨fun h => hiff.mp ⟨h.1, h.2.1⟩,
      fun h => ⟨(hiff.mpr h).1, (hiff.mpr h).2, hr₁, hr₂⟩⟩, ?_⟩
    intro hxy
    obtain ⟨_, _, hmatch, hcond, hprim, hprod⟩ := hphase _ _ b.val b'.val
      ⟨hS, hx⟩ ⟨hS, hy⟩ hs₁ hs₂ h₁ h₂ h₃ h₄ hxy
      (fixed_parts_product p.g _ _ b.val hd₁ hy₁) (fixed_parts_product p.g _ _ b'.val hd₂ hy₂)
    exact ⟨hm.trans hmatch.symm, hcond, hprim, fun a => by rw [hm]; exact hprod a⟩

open Classical in
private theorem sum_fiber_rectangle {family : Set NonzeroIdeal} [Fintype family]
    {p : FixedParts} {r₁ r₂ : ResidueUnit}
    {P Q : family → Prop}
    (L : RetainedSide family p.g p.d₁ p.y₁ P) (R : RetainedSide family p.g p.d₂ p.y₂ Q)
    (hactive : ∀ b b' : family, InFiber p r₁ r₂ b.val b'.val → P b ∧ Q b')
    (hc : ∀ (x : L.retained) (y : R.retained),
      (InFiber p r₁ r₂ (L.parent x).val (R.parent y).val ↔ Coprime x.val y.val))
    (term : family → family → ℂ) :
    (∑ b : family, ∑ b' : family, if InFiber p r₁ r₂ b.val b'.val then term b b' else 0) =
      ∑ x : L.retained, ∑ y : R.retained, if Coprime x.val y.val then term (L.parent x) (R.parent y) else 0 := by
  classical
  let F := (Finset.univ : Finset (family × family)).filter
    (fun b => InFiber p r₁ r₂ b.1.val b.2.val)
  let G := (Finset.univ : Finset (L.retained × R.retained)).filter
    (fun x => Coprime x.1.val x.2.val)
  simp only [← Fintype.sum_prod_type']
  change (∑ b : family × family, if InFiber p r₁ r₂ b.1.val b.2.val then term b.1 b.2 else 0) =
    ∑ x : L.retained × R.retained, if Coprime x.1.val x.2.val then term (L.parent x.1) (R.parent x.2) else 0
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ b ∈ F, term b.1 b.2) = ∑ x ∈ G, term (L.parent x.1) (R.parent x.2)
  symm
  apply Finset.sum_nbij (fun x : L.retained × R.retained => (L.parent x.1, R.parent x.2))
  · rintro ⟨x, y⟩ hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc x y).mpr (Finset.mem_filter.mp hxy).2⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ h
    exact Prod.ext (L.parent.injective (congrArg Prod.fst h)) (R.parent.injective (congrArg Prod.snd h))
  · rintro ⟨b,b'⟩ hb
    have h := (Finset.mem_filter.mp hb).2
    obtain ⟨_, hd₁, hd₂, hy₁, hy₂⟩ := (fixed_parts_iff p b.val b'.val).mp h.1
    obtain ⟨x, hx⟩ := L.complete b hd₁.symm hy₁.symm (hactive b b' h).1
    obtain ⟨y, hy⟩ := R.complete b' hd₂.symm hy₂.symm (hactive b b' h).2
    have hxy := (hc x y).mp (by simpa only [hx, hy] using h)
    exact ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, Prod.ext hx hy⟩
  · exact fun _ _ => rfl

open private common_kind_split matching_eq linear_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticBlockSizes
open private matching_contains_column from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPoissonPair

open Classical in
private theorem sum_over_divisor_window (m : NonzeroIdeal) (D : Finset NonzeroIdeal)
    (hD : ∀ e, m.val ≤ e.val → e ∈ D) (F : NonzeroIdeal → ℂ) :
    (∑ᶠ e : {e : NonzeroIdeal // m.val ≤ e.val}, F e.val) =
      ∑ e ∈ D, (if m.val ≤ e.val then F e else 0) := by
  classical
  have hmem : (∑ᶠ e : {e : NonzeroIdeal // m.val ≤ e.val}, F e.val) =
      (∑ᶠ e : NonzeroIdeal, ({e | m.val ≤ e.val} : Set NonzeroIdeal).indicator F e) :=
    (finsum_set_coe_eq_finsum_mem (f := F) {e | m.val ≤ e.val}).trans
      (finsum_mem_def {e | m.val ≤ e.val} F)
  rw [hmem]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_cases hm : m.val ≤ e.val
  · exact hD e hm
  · exact False.elim (he (ite_eq_right hm))

private def FixedParts.withDivisors (p : FixedParts) (e t : NonzeroIdeal) : SharedData :=
  ⟨p.g, p.d₁, p.d₂, e, t⟩

open Classical in
private theorem bound_fiber
    (S : Set (Ideal Integer)) (β : ℝ) (hS : ValidExclusions ∅ S)
    (hβ : 7 / 6 < β) (hβ₂ : β ≤ 2) (hH : hypothesisValue S β)
    (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (C : ℝ) (hΦ : SexticIdeals.Spec.majorantValue Φ f C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A B : ℝ), 1 ≤ B → B ≤ A → ∀ (k : Fin 5 → ℕ)
      (family : Set NonzeroIdeal), (∀ b ∈ family, b ∈ columnsValue S B ∧ inBlockValue k b) →
      ∀ (z : family → ℂ) (D : Finset NonzeroIdeal),
        (∀ b ∈ family, ∀ e : NonzeroIdeal, b.val ≤ e.val → e ∈ D) →
      ∀ (p : FixedParts) (r₁ r₂ : ResidueUnit),
        ∃ c : NonzeroIdeal → NonzeroIdeal → ℂ,
          (∑ᶠ b : family, ∑ᶠ b' : family, if InFiber p r₁ r₂ b.val b'.val then
            z b * star (z b') * pairSum Φ A b.val b'.val else 0) = ∑ e ∈ D, ∑ t ∈ D, c e t ∧
          ∀ e ∈ D, ∀ t ∈ D,
            ‖c e t‖ ≤ (K * (2 * A * B) ^ ε * residualScale β A B) /
                (Real.sqrt (higherScale k p.d₁) * Real.sqrt (higherScale k p.d₂)) *
              Real.sqrt (groupedMass z ((p.withDivisors e t).massIndex p.y₁)) *
              Real.sqrt (groupedMass z ((p.withDivisors e t).swap.massIndex p.y₂)) := by
  classical
  obtain ⟨K, hK, hcost⟩ := cut_cost_at_residual_scale S β hS hβ hβ₂ hH Φ f C hΦ ε hε
  refine ⟨K, hK, ?_⟩
  intro A B hB hBA k family hfamily z D hD p r₁ r₂
  have hA := hB.trans hBA
  have hf : family ⊆ columnsValue S B := fun b hb => (hfamily b hb).1
  by_cases hex : ∃ b b' : family, InFiber p r₁ r₂ b.val b'.val
  · obtain ⟨b₀, b₀', h₀⟩ := hex
    obtain ⟨c₀, m, χ, hχ, hactive, hphase⟩ := prepare_fiber hS family hf p r₁ r₂ b₀ b₀' h₀
    let L := make_block_side family hf p.g p.d₁ p.y₁
      (fun b => AdmissibleLinear S p c₀ r₁ (xpart b.val p.g))
    let R := make_block_side family hf p.g p.d₂ p.y₂
      (fun b => AdmissibleLinear S p c₀ r₂ (xpart b.val p.g))
    let c₁ (x y : NonzeroIdeal) := imul (imul c₀ x) y
    have hLR (x : L.retained) (y : R.retained) :=
      hphase (L.parent x) (R.parent y) (L.shared x).symm (R.shared y).symm
        (L.higher x).symm (R.higher y).symm (L.allowed x) (R.allowed y)
    have hLR' (x : L.retained) (y : R.retained) :
        Coprime x.val y.val →
        m.val = matchingRadicalValue (L.parent x).val (R.parent y).val ∧
        conductorValue (L.parent x).val (R.parent y).val = (c₁ x.val y.val).val ∧
        HasPrimitiveCharacter (conductorValue (L.parent x).val (R.parent y).val)
          (phaseCharacter χ x.val y.val) ∧
        ∀ a : Integer, sexticSymbol (L.parent x).val a * star (sexticSymbol (R.parent y).val a) =
          (if IsUnit (Ideal.Quotient.mk m.val a) then 1 else 0) * phaseCharacter χ x.val y.val a := by
      intro hh
      have hxy := hh
      rw [← L.linear x, ← R.linear y] at hxy
      obtain ⟨hmatch, hcond, hpr, hpt⟩ := (hLR x y).2 hxy
      rw [L.linear x, R.linear y] at hcond hpr hpt
      exact ⟨hmatch, hcond, hpr, hpt⟩
    have hrect (x : L.retained) (y : R.retained) :
        InFiber p r₁ r₂ (L.parent x).val (R.parent y).val ↔ Coprime x.val y.val := by
      simpa only [L.linear x, R.linear y] using (hLR x y).1
    obtain ⟨hg, hd₁, hd₂, hy₁, hy₂⟩ := (fixed_parts_iff p b₀.val b₀'.val).mp h₀.1
    obtain ⟨h₀L, h₀R⟩ := hactive b₀ b₀' h₀
    obtain ⟨h₀rect, h₀phase⟩ := hphase b₀ b₀' hd₁ hd₂ hy₁ hy₂ h₀L h₀R
    obtain ⟨hm, hc₀, _, _⟩ := h₀phase (h₀rect.mp h₀)
    have hDₘ (e : NonzeroIdeal) (he : m.val ≤ e.val) : e ∈ D :=
      hD b₀.val b₀.property e ((matching_contains_column _ _ _ hm).trans he)
    have hL (x) (hx : x ∈ L.retained) :
        IsGood S x.val ∧ Squarefree x ∧ Coprime c₀ x ∧ res x = r₁.1 := by
      have hh := L.allowed ⟨x, hx⟩
      rw [L.linear ⟨x, hx⟩] at hh
      exact ⟨hh.1, hh.2.1, hh.2.2.2.2.1, congrArg Prod.fst hh.2.2.2.2.2⟩
    have hR (y) (hy : y ∈ R.retained) :
        IsGood S y.val ∧ Squarefree y ∧ Coprime c₀ y ∧ res y = r₂.1 := by
      have hh := R.allowed ⟨y, hy⟩
      rw [R.linear ⟨y, hy⟩] at hh
      exact ⟨hh.1, hh.2.1, hh.2.2.2.2.1, congrArg Prod.fst hh.2.2.2.2.2⟩
    have hT (x) (hx : x ∈ L.retained) (y) (_ : y ∈ R.retained) (t : NonzeroIdeal)
        (hxt : x.val ≤ t.val) (_ : y.val ≤ t.val) : t ∈ D := by
      let b := L.parent ⟨x, hx⟩
      have hb := linear_le b.val p.g
      rw [L.linear ⟨x, hx⟩] at hb
      exact hD b.val b.property t (hb.trans hxt)
    have hprim (x) (hx : x ∈ L.retained) (y) (hy : y ∈ R.retained) (hxy : Coprime x y) :
        HasPrimitiveCharacter (c₁ x y).val (phaseCharacter χ x y) := by
      obtain ⟨_, hh, hp, _⟩ := hLR' ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact hh ▸ hp
    have hsep (e : NonzeroIdeal) := separate_divisor_terms hS hΦ (zero_lt_one.trans_le hA)
      c₀ e χ hχ r₁.1 r₂.1 L.retained R.retained hL hR hprim D hT (L.coeff z) (R.coeff z)
    choose a₁ a₂ w ha₁ ha₂ hw hsum using hsep
    let term (e t : NonzeroIdeal) : ℂ := if m.val ≤ e.val then
      poissonContribution f A c₀ e t L.retained R.retained (a₁ e) (a₂ e) (w e) else 0
    refine ⟨term, ?_, ?_⟩
    · have : Finite family := ((SexticSieveDefs.columns_finite S B).subset hf).to_subtype
      let := Fintype.ofFinite family
      simp_rw [finsum_eq_sum_of_fintype]
      rw [sum_fiber_rectangle L R hactive hrect]
      have row (x : L.retained) (y : R.retained) :
          (if Coprime x.val y.val then z (L.parent x) * star (z (R.parent y)) *
              pairSum Φ A (L.parent x).val (R.parent y).val else 0) =
          ∑ e ∈ D, if m.val ≤ e.val ∧ Coprime x.val y.val then
            L.coeff z x.val * star (R.coeff z y.val) *
              divisorTerm f A (c₁ x.val y.val) e (phaseCharacter χ x.val y.val) else 0 := by
        by_cases hh : Coprime x.val y.val
        · obtain ⟨hmatch, hcond, hpr, hpt⟩ := hLR' x y hh
          have hpair := pair_sum_fixed_character hS (hf (L.parent x).property) (hf (R.parent y).property)
            ((hrect x y).mpr hh).2.1 hcond.symm hmatch _ (hcond ▸ hpr) hpt hΦ hA
          rw [ite_eq_left hh, hpair, sum_over_divisor_window m D hDₘ
            (fun e => divisorTerm f A (c₁ x.val y.val) e (phaseCharacter χ x.val y.val)), Finset.mul_sum]
          exact Finset.sum_congr rfl (fun e _ => by
            by_cases hme : m.val ≤ e.val <;> simp [hh, hme, L.coeff_on z x, R.coeff_on z y])
        · simp [hh]
      simp_rw [row]
      have swap (F : L.retained → R.retained → NonzeroIdeal → ℂ) :
          (∑ x : L.retained, ∑ y : R.retained, ∑ e ∈ D, F x y e) =
            ∑ e ∈ D, ∑ x : L.retained, ∑ y : R.retained, F x y e := by
        calc
          _ = ∑ x : L.retained, ∑ e ∈ D, ∑ y : R.retained, F x y e :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [swap]
      apply Finset.sum_congr rfl
      intro e he
      by_cases hme : m.val ≤ e.val
      · simp only [hme, true_and, term, ite_true]
        let G (x y : NonzeroIdeal) := if Coprime x y then
          L.coeff z x * star (R.coeff z y) *
            divisorTerm f A (c₁ x y) e (phaseCharacter χ x y) else 0
        change (∑ x : L.retained, ∑ y : R.retained, G x.val y.val) = _
        calc
          _ = ∑ x : L.retained, ∑ y ∈ R.retained, G x.val y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort R.retained (G x.val)
          _ = ∑ x ∈ L.retained, ∑ y ∈ R.retained, G x y :=
            Finset.sum_coe_sort L.retained (fun x => ∑ y ∈ R.retained, G x y)
          _ = _ := hsum e
      · simp only [hme, false_and, ite_false, term, Finset.sum_const_zero]
    · intro e he t ht
      by_cases hme : m.val ≤ e.val
      · rw [show term e t = _ from ite_eq_left hme]
        have hge : p.g.val ≤ e.val := by
          rw [hg, ← g_eq, common_kind_split, show (imul _ _).val = _ * _ from rfl,
            matching_eq, ← hm]
          exact Ideal.mul_le_left.trans hme
        have hrd₁ := SexticBlockSizes.radical_shared_part b₀.val b₀'.val b₀.val p.d₁ (by simp)
          (by simpa only [hg] using hd₁)
        have hrd₂ := SexticBlockSizes.radical_shared_part b₀.val b₀'.val b₀'.val p.d₂ (by simp)
          (by simpa only [hg] using hd₂)
        have hs₁ : sixthPowerFreeValue p.d₁ := by
          have hh : p.d₁ = dpart b₀.val p.g := Subtype.ext (hd₁.trans (d_eq _ _).symm)
          rw [hh]
          exact shared_sixth_free _ _ (hf b₀.property).2.1
        have hs₂ : sixthPowerFreeValue p.d₂ := by
          have hh : p.d₂ = dpart b₀'.val p.g := Subtype.ext (hd₂.trans (d_eq _ _).symm)
          rw [hh]
          exact shared_sixth_free _ _ (hf b₀'.property).2.1
        simp only [FixedParts.withDivisors, SharedData.swap, SharedData.massIndex, groupedMass,
          hrd₁.trans hg.symm, hrd₂.trans hg.symm, hs₁, hs₂, hge, and_self, ite_true]
        let LS := L.toBlockSide hfamily z
        let RS := R.toBlockSide hfamily z
        have hLcoeff (x : LS.retained) : ‖a₁ e x.val‖ ≤ ‖LS.coeff (LS.parent x)‖ := by
          change ‖a₁ e x.val‖ ≤ ‖z (L.parent x)‖
          rw [← L.coeff_on z x]
          exact ha₁ e x.val
        have hRcoeff (y : RS.retained) : ‖a₂ e y.val‖ ≤ ‖RS.coeff (RS.parent y)‖ := by
          change ‖a₂ e y.val‖ ≤ ‖z (R.parent y)‖
          rw [← R.coeff_on z y]
          exact ha₂ e y.val
        exact hcost A B hB hBA k b₀.val b₀'.val p.d₁ p.d₂ p.y₁ p.y₂
          (xpart b₀.val p.g) (xpart b₀'.val p.g) c₀ e t
          (hf b₀.property) (hf b₀'.property) (hfamily _ b₀.property).2 (hfamily _ b₀'.property).2
          (hm ▸ hme) p.g.val hg hd₁ hd₂ hy₁ hy₂ (x_eq _ _) (x_eq _ _) hc₀ LS RS
          (a₁ e) (a₂ e) (w e) hLcoeff hRcoeff (hw e)
      · rw [show term e t = 0 from ite_eq_right hme, norm_zero]
        have hR : 0 ≤ residualScale β A B := by unfold residualScale; positivity
        positivity
  · refine ⟨fun _ _ => 0, ?_, ?_⟩
    · have hz (b b' : family) : ¬ InFiber p r₁ r₂ b.val b'.val := fun h => hex ⟨b,b',h⟩
      simp [hz]
    · intro e he t ht
      rw [norm_zero]
      have hR : 0 ≤ residualScale β A B := by unfold residualScale; positivity
      positivity

private abbrev Pattern := NonzeroIdeal × NonzeroIdeal × NonzeroIdeal

private def FixedParts.pattern (p : FixedParts) : Pattern := (p.g, p.d₁, p.d₂)

private def FixedParts.make (p : Pattern) (y₁ y₂ : NonzeroIdeal) : FixedParts :=
  ⟨p.1, p.2.1, p.2.2, y₁, y₂⟩

private def SharedData.pattern (p : SharedData) : Pattern := (p.g, p.d₁, p.d₂)

open Classical in
private theorem sum_pair_labels (I : Finset Pattern) (L R : Pattern → Finset NonzeroIdeal)
    (b b' : NonzeroIdeal) (F : ℂ)
    (hp : (fixedParts b b').pattern ∈ I)
    (hy₁ : (fixedParts b b').y₁ ∈ L (fixedParts b b').pattern)
    (hy₂ : (fixedParts b b').y₂ ∈ R (fixedParts b b').pattern) :
    (∑ p ∈ I, ∑ y₁ ∈ L p, ∑ y₂ ∈ R p, ∑ r₁ : ResidueUnit, ∑ r₂ : ResidueUnit,
      if InFiber (FixedParts.make p y₁ y₂) r₁ r₂ b b' then F else 0) =
      if b = b' then 0 else F := by
  classical
  by_cases hne : b = b'
  · simp [InFiber, hne]
  rw [ite_eq_right hne]
  let p₀ := fixedParts b b'
  have hc (p y₁ y₂ r₁ r₂)
      (h : InFiber (FixedParts.make p y₁ y₂) r₁ r₂ b b') :
      p = p₀.pattern ∧ y₁ = p₀.y₁ ∧ y₂ = p₀.y₂ := by
    exact ⟨(congrArg FixedParts.pattern h.1).symm, (congrArg FixedParts.y₁ h.1).symm,
      (congrArg FixedParts.y₂ h.1).symm⟩
  rw [Finset.sum_eq_single_of_mem p₀.pattern hp (fun p _ h => by
    refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ =>
      Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ?_
    exact ite_eq_right (fun hh => h (hc p y₁ y₂ r₁ r₂ hh).1))]
  rw [Finset.sum_eq_single_of_mem p₀.y₁ hy₁ (fun y₁ _ h => by
    refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ?_
    exact ite_eq_right (fun hh => h (hc _ y₁ y₂ r₁ r₂ hh).2.1))]
  rw [Finset.sum_eq_single_of_mem p₀.y₂ hy₂ (fun y₂ _ h => by
    refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ?_
    exact ite_eq_right (fun hh => h (hc _ _ y₂ r₁ r₂ hh).2.2))]
  have he : FixedParts.make p₀.pattern p₀.y₁ p₀.y₂ = p₀ := by cases p₀; rfl
  simp only [he, InFiber, show fixedParts b b' = p₀ from rfl, true_and,
    show (b ≠ b') = True from propext (iff_true_intro hne)]
  let a₁ := linearClass (xpart b p₀.g)
  let a₂ := linearClass (xpart b' p₀.g)
  change (∑ r₁ : ResidueUnit, ∑ r₂ : ResidueUnit,
    if a₁ = r₁ ∧ a₂ = r₂ then F else 0) = F
  simp_rw [show ∀ r₁ r₂, (if a₁ = r₁ ∧ a₂ = r₂ then F else 0) =
    if a₁ = r₁ then (if a₂ = r₂ then F else 0) else 0 from fun r₁ r₂ => by
      by_cases h : a₁ = r₁ <;> simp [h]]
  simp [Finset.sum_ite_irrel]

private theorem higher_parts_size_from_pair {S : Set (Ideal Integer)} {B : ℝ}
    (hB : 1 ≤ B) (k : Fin 5 → ℕ) (b b' : NonzeroIdeal)
    (hb : b ∈ columnsValue S B) (hb' : b' ∈ columnsValue S B)
    (hk : inBlockValue k b) (hk' : inBlockValue k b') :
    let p := fixedParts b b'
    let Y₁ := higherScale k p.d₁
    let Y₂ := higherScale k p.d₂
    (Y₁ ≤ B ∧ p.y₁ ∈ higherPartsUpTo (16 * Y₁)) ∧
      (Y₂ ≤ B ∧ p.y₂ ∈ higherPartsUpTo (16 * Y₂)) := by
  dsimp only
  have hs := (SexticBlockSizes.block_sizes S B hB k b b' hb hb' hk hk').2
  let p := fixedParts b b'
  have side (a : NonzeroIdeal) (ha : a ∈ ({b,b'} : Set NonzeroIdeal))
      (ha' : a ∈ columnsValue S B) :
      let Y := higherScale k (dpart a p.g)
      Y ≤ B ∧ ypart a p.g ∈ higherPartsUpTo (16 * Y) := by
    dsimp only
    have hg : 1 ≤ SexticBlockSizes.Spec.q p.g.val := q_ge_one p.g
    have hge : p.g.val = commonRadicalValue b b' := g_eq _ _
    have hδ := hs a ha (dpart a p.g) (ypart a p.g) (xpart a p.g)
      (by rw [d_eq, hge]) (by rw [y_eq, hge]) (by rw [x_eq, hge])
    let Y := higherScale k (dpart a p.g)
    have hY : 1 ≤ Y := le_max_left _ _
    have hX : 1 ≤ linearScale k (dpart a p.g) := le_max_left _ _
    refine ⟨?_, SexticBlockSizes.higher_part_mem_counting_range a p.g
      (ypart a p.g) (16 * Y) ha'.2.1 (y_eq _ _) hδ.2.1.2⟩
    apply le_trans _ hδ.2.2.2.1
    calc
      Y = 1 * 1 * (Y * 1) := by ring
      _ ≤ SexticBlockSizes.Spec.q (commonRadicalValue b b') * linearScale k (dpart a p.g) *
          (Y * Y) := by
        rw [← hge]
        gcongr
      _ = _ := by dsimp only [Y]; ring
  exact ⟨side b (by simp) hb, side b' (by simp) hb'⟩

private def sharedDataEmbedding : Pattern × NonzeroIdeal × NonzeroIdeal ↪ SharedData :=
  ⟨fun a => ⟨a.1.1, a.1.2.1, a.1.2.2, a.2.1, a.2.2⟩, by
    rintro ⟨⟨g,d₁,d₂⟩,e,t⟩ ⟨⟨g',d₁',d₂'⟩,e',t'⟩ h
    cases h
    rfl⟩

private theorem sum_fiber_indices (I : Finset Pattern) (D : Finset NonzeroIdeal)
    (L R : Pattern → Finset NonzeroIdeal) (c : FixedParts → NonzeroIdeal → NonzeroIdeal → ℂ) :
    (∑ p ∈ I, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ e ∈ D, ∑ t ∈ D, c (FixedParts.make p y y') e t) =
      ∑ p ∈ (I ×ˢ (D ×ˢ D)).map sharedDataEmbedding, ∑ y ∈ L p.pattern, ∑ y' ∈ R p.pattern,
        c (FixedParts.make p.pattern y y') p.e p.t := by
  rw [Finset.sum_map, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.sum_product]
  change (∑ y ∈ L p, ∑ y' ∈ R p, ∑ e ∈ D, ∑ t ∈ D, c (FixedParts.make p y y') e t) =
    ∑ e ∈ D, ∑ t ∈ D, ∑ y ∈ L p, ∑ y' ∈ R p, c (FixedParts.make p y y') e t
  have move (s : Finset NonzeroIdeal) (F : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ) :
      (∑ y ∈ s, ∑ e ∈ D, ∑ t ∈ D, F y e t) =
        ∑ e ∈ D, ∑ t ∈ D, ∑ y ∈ s, F y e t := by
    calc
      _ = ∑ e ∈ D, ∑ y ∈ s, ∑ t ∈ D, F y e t := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_comm
  calc
    _ = ∑ y ∈ L p, ∑ e ∈ D, ∑ t ∈ D, ∑ y' ∈ R p, c (FixedParts.make p y y') e t :=
      Finset.sum_congr rfl fun y _ => move (R p) _
    _ = _ := move (L p) _

open Classical in
private theorem bound_block_family
    (S : Set (Ideal Integer)) (β : ℝ) (hS : ValidExclusions ∅ S)
    (hβ : 7 / 6 < β) (hβ₂ : β ≤ 2) (hH : hypothesisValue S β)
    (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (C : ℝ) (hΦ : SexticIdeals.Spec.majorantValue Φ f C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A B : ℝ), 1 ≤ B → B ≤ A → ∀ (k : Fin 5 → ℕ)
      (family : Set NonzeroIdeal), (∀ b ∈ family, b ∈ columnsValue S B ∧ inBlockValue k b) →
      ∀ z : family → ℂ,
        ‖∑ᶠ b : family, ∑ᶠ b' : family, if b = b' then 0 else
          z b * star (z b') * pairSum Φ A b.val b'.val‖ ≤
        K * (2 * A * B) ^ ε * residualScale β A B * ∑ᶠ b : family, ‖z b‖ ^ 2 := by
  classical
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hfiber⟩ := bound_fiber S β hS hβ hβ₂ hH Φ f C hΦ δ hδ
  obtain ⟨J, hJ, hcount⟩ := higher_count_loss δ hδ
  obtain ⟨M, hM, hsum⟩ := SexticBlockSizes.mass_bound δ hδ
  let N : ℝ := Fintype.card ResidueUnit
  let K' := N * N * (K * J * M)
  have hN : 0 < N := by
    have : Nonempty ResidueUnit := ⟨linearClass ⟨⊤, top_ne_bot⟩⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card ResidueUnit)
  refine ⟨K', by dsimp [K']; positivity, ?_⟩
  intro A B hB hBA k family hfamily z
  have hA := hB.trans hBA
  have hf : family ⊆ columnsValue S B := fun b hb => (hfamily b hb).1
  have hfin := (SexticSieveDefs.columns_finite S B).subset hf
  have : Finite family := hfin.to_subtype
  let := Fintype.ofFinite family
  let P := (Finset.univ : Finset (family × family))
  let spec (a : family × family) := fixedParts a.1.val a.2.val
  let lbl (a : family × family) := (spec a).pattern
  let I := P.image lbl
  let L (p : Pattern) := (P.filter fun a => lbl a = p).image fun a => (spec a).y₁
  let R (p : Pattern) := (P.filter fun a => lbl a = p).image fun a => (spec a).y₂
  have hsize (a : family × family) := higher_parts_size_from_pair hB k a.1.val a.2.val
    (hf a.1.property) (hf a.2.property) (hfamily a.1.val a.1.property).2 (hfamily a.2.val a.2.property).2
  have hL (p : Pattern) (y : NonzeroIdeal) (hy : y ∈ L p) :
      higherScale k p.2.1 ≤ B ∧ y ∈ higherPartsUpTo (16 * higherScale k p.2.1) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have hpa := (Finset.mem_filter.mp ha).2
    rw [← hpa]
    exact (hsize a).1
  have hR (p : Pattern) (y : NonzeroIdeal) (hy : y ∈ R p) :
      higherScale k p.2.2 ≤ B ∧ y ∈ higherPartsUpTo (16 * higherScale k p.2.2) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have hpa := (Finset.mem_filter.mp ha).2
    rw [← hpa]
    exact (hsize a).2
  obtain ⟨D, hD⟩ := common_divisor_window hfin.toFinset
  have hD' (b : NonzeroIdeal) (hb : b ∈ family) (e : NonzeroIdeal) (he : b.val ≤ e.val) :=
    hD b (hfin.mem_toFinset.mpr hb) e he
  have fiber := hfiber A B hB hBA k family hfamily z D hD'
  choose c heq hc using fiber
  let T := (I ×ˢ (D ×ˢ D)).map sharedDataEmbedding
  let U (i : SharedData) := higherScale k i.d₁
  let V (i : SharedData) := higherScale k i.d₂
  have hU (i) : 1 ≤ U i := le_max_left _ _
  have hV (i) : 1 ≤ V i := le_max_left _ _
  have countL (i : SharedData) : (L i.pattern).card ≤ (J * B ^ δ) * U i := by
    by_cases h : (L i.pattern).Nonempty
    · obtain ⟨y, hy⟩ := h
      exact hcount B (U i) (hU i) (hL i.pattern y hy).1 (L i.pattern)
        (fun a ha => (hL i.pattern a ha).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp only [Finset.card_empty, Nat.cast_zero]
      have := hU i
      positivity
  have countR (i : SharedData) : (R i.pattern).card ≤ (J * B ^ δ) * V i := by
    by_cases h : (R i.pattern).Nonempty
    · obtain ⟨y, hy⟩ := h
      exact hcount B (V i) (hV i) (hR i.pattern y hy).1 (R i.pattern)
        (fun a ha => (hR i.pattern a ha).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp only [Finset.card_empty, Nat.cast_zero]
      have := hV i
      positivity
  let W := K * (2 * A * B) ^ δ * residualScale β A B
  let mass := ∑ᶠ b : family, ‖z b‖ ^ 2
  have hW : 0 ≤ W := by unfold W residualScale; positivity
  have hmass : 0 ≤ mass := finsum_nonneg fun _ => sq_nonneg _
  have hKδ (r₁ r₂ : ResidueUnit) :
      ‖∑ i ∈ T, ∑ y ∈ L i.pattern, ∑ y' ∈ R i.pattern,
          c (FixedParts.make i.pattern y y') r₁ r₂ i.e i.t‖ ≤
        (K * J * M) * (2 * A * B) ^ ε * residualScale β A B * mass := by
    have hterm (i) (hi : i ∈ T) (y) (_ : y ∈ L i.pattern) (y') (_ : y' ∈ R i.pattern) :
        ‖c (FixedParts.make i.pattern y y') r₁ r₂ i.e i.t‖ ≤
          W / (Real.sqrt (U i) * Real.sqrt (V i)) *
            Real.sqrt (groupedMass z (i.massIndex y)) *
            Real.sqrt (groupedMass z (i.swap.massIndex y')) := by
      obtain ⟨⟨p,e,t⟩, hh, rfl⟩ := Finset.mem_map.mp hi
      have hd := Finset.mem_product.mp (Finset.mem_product.mp hh).2
      exact hc (FixedParts.make p y y') r₁ r₂ e hd.1 t hd.2
    have sums := sum_higher_parts T (fun i => L i.pattern) (fun i => R i.pattern)
      (fun i y => groupedMass z (i.massIndex y)) (fun i y => groupedMass z (i.swap.massIndex y))
      U V (fun i y y' => c (FixedParts.make i.pattern y y') r₁ r₂ i.e i.t)
      hW (show 0 ≤ J * B ^ δ by positivity)
      (fun _ _ _ _ => grouped_mass_nonneg _ _) (fun _ _ _ _ => grouped_mass_nonneg _ _)
      (fun i _ => zero_lt_one.trans_le (hU i)) (fun i _ => zero_lt_one.trans_le (hV i))
      (fun i _ => countL i) (fun i _ => countR i) hterm
    obtain ⟨hsupp, hm⟩ := hsum S B hB family hf z
    have hML := (partial_grouped_mass z hsupp T (fun i => L i.pattern) id Function.injective_id).trans hm
    have hMR := (partial_grouped_mass z hsupp T (fun i => R i.pattern) SharedData.swap swap_injective).trans hm
    let E := M * (2 * B) ^ δ * mass
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hP : B ^ δ ≤ (2 * A * B) ^ δ := by
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ 2 * A by linarith)
        (zero_le_one.trans hB)
    have hQ : (2 * B) ^ δ ≤ (2 * A * B) ^ δ := by
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      gcongr
      linarith
    have hε' : δ + δ + δ = ε := by dsimp [δ]; ring
    calc
      _ ≤ _ := sums
      _ ≤ W * (J * B ^ δ) * Real.sqrt E * Real.sqrt E := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hML) (by positivity))
          (Real.sqrt_le_sqrt hMR) (Real.sqrt_nonneg _) (by positivity)
      _ = W * (J * B ^ δ) * E := by rw [mul_assoc, ← sq, Real.sq_sqrt hE]
      _ ≤ W * (J * (2 * A * B) ^ δ) * (M * (2 * A * B) ^ δ * mass) := by dsimp [E]; gcongr
      _ = _ := by
        unfold W
        rw [← hε', Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
        ring
  have eqAll :
      (∑ᶠ b : family, ∑ᶠ b' : family, if b = b' then 0 else
        z b * star (z b') * pairSum Φ A b.val b'.val) =
      ∑ p ∈ I, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r₁ : ResidueUnit, ∑ r₂ : ResidueUnit,
        ∑ e ∈ D, ∑ t ∈ D, c (FixedParts.make p y y') r₁ r₂ e t := by
    simp_rw [← heq, finsum_eq_sum_of_fintype]
    let F (b b' : family) := z b * star (z b') * pairSum Φ A b.val b'.val
    let term (p : FixedParts) (r₁ r₂ : ResidueUnit) (b b' : family) :=
      if InFiber p r₁ r₂ b.val b'.val then F b b' else 0
    have hcomm (i : Finset Pattern) (L R : Pattern → Finset NonzeroIdeal)
        (G : Pattern → NonzeroIdeal → NonzeroIdeal → ResidueUnit → ResidueUnit →
          family → family → ℂ) :
        (∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r₁ : ResidueUnit, ∑ r₂ : ResidueUnit,
          ∑ b : family, ∑ b' : family, G p y y' r₁ r₂ b b') =
        ∑ b : family, ∑ b' : family, ∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p,
          ∑ r₁ : ResidueUnit, ∑ r₂ : ResidueUnit, G p y y' r₁ r₂ b b' := by
      have move (s : Finset (family × family)) (G : Pattern → NonzeroIdeal → NonzeroIdeal →
          (ResidueUnit × ResidueUnit) → (family × family) → ℂ) :
          (∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r : ResidueUnit × ResidueUnit, ∑ b ∈ s, G p y y' r b) =
          ∑ b ∈ s, ∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r : ResidueUnit × ResidueUnit, G p y y' r b := by
        calc
          _ = ∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ b ∈ s, ∑ r : ResidueUnit × ResidueUnit, G p y y' r b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p ∈ i, ∑ y ∈ L p, ∑ b ∈ s, ∑ y' ∈ R p, ∑ r : ResidueUnit × ResidueUnit, G p y y' r b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p ∈ i, ∑ b ∈ s, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r : ResidueUnit × ResidueUnit, G p y y' r b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      calc
        _ = ∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r : ResidueUnit × ResidueUnit,
            ∑ b : family × family, G p y y' r.1 r.2 b.1 b.2 := by
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro y' _
          rw [Fintype.sum_prod_type' (fun (r₁ r₂ : ResidueUnit) =>
            ∑ b : family × family, G p y y' r₁ r₂ b.1 b.2)]
          apply Finset.sum_congr rfl
          intro r₁ _
          apply Finset.sum_congr rfl
          intro r₂ _
          exact (Fintype.sum_prod_type' (G p y y' r₁ r₂)).symm
        _ = ∑ b : family × family, ∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p,
            ∑ r : ResidueUnit × ResidueUnit, G p y y' r.1 r.2 b.1 b.2 :=
          move Finset.univ (fun p y y' r b => G p y y' r.1 r.2 b.1 b.2)
        _ = _ := by
          rw [Fintype.sum_prod_type' (fun (b b' : family) =>
            ∑ p ∈ i, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r : ResidueUnit × ResidueUnit, G p y y' r.1 r.2 b b')]
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro b' _
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro y' _
          exact Fintype.sum_prod_type' (fun r₁ r₂ : ResidueUnit => G p y y' r₁ r₂ b b')
    rw [hcomm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro b' _
    let a : family × family := (b,b')
    have hpa : a ∈ P := Finset.mem_univ _
    have hI : lbl a ∈ I := Finset.mem_image.mpr ⟨a,hpa,rfl⟩
    have hL' : (spec a).y₁ ∈ L (lbl a) :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hpa,rfl⟩,rfl⟩
    have hR' : (spec a).y₂ ∈ R (lbl a) :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hpa,rfl⟩,rfl⟩
    simpa only [Subtype.ext_iff] using (sum_pair_labels I L R b.val b'.val (F b b') hI hL' hR').symm
  rw [eqAll]
  have eqSwap :
      (∑ p ∈ I, ∑ y ∈ L p, ∑ y' ∈ R p, ∑ r₁ : ResidueUnit, ∑ r₂ : ResidueUnit,
        ∑ e ∈ D, ∑ t ∈ D, c (FixedParts.make p y y') r₁ r₂ e t) =
      ∑ r₁ : ResidueUnit, ∑ r₂ : ResidueUnit, ∑ i ∈ T, ∑ y ∈ L i.pattern, ∑ y' ∈ R i.pattern,
        c (FixedParts.make i.pattern y y') r₁ r₂ i.e i.t := by
    simp_rw [← Fintype.sum_prod_type']
    calc
      _ = ∑ p ∈ I, ∑ y ∈ L p, ∑ r : ResidueUnit × ResidueUnit, ∑ y' ∈ R p,
          ∑ e ∈ D, ∑ t ∈ D, c (FixedParts.make p y y') r.1 r.2 e t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ I, ∑ r : ResidueUnit × ResidueUnit, ∑ y ∈ L p, ∑ y' ∈ R p,
          ∑ e ∈ D, ∑ t ∈ D, c (FixedParts.make p y y') r.1 r.2 e t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : ResidueUnit × ResidueUnit, ∑ p ∈ I, ∑ y ∈ L p, ∑ y' ∈ R p,
          ∑ e ∈ D, ∑ t ∈ D, c (FixedParts.make p y y') r.1 r.2 e t := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => sum_fiber_indices I D L R (fun p e t => c p r.1 r.2 e t)
  rw [eqSwap]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r₁ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r₂ _ => hKδ r₁ r₂))) |>.trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold K' N mass
  apply le_of_eq
  ring

open Classical in
private theorem finsum_restrict_zero {α M : Type*} [AddCommMonoid M]
    (p : α → Prop) (F : α → M) (hF : ∀ x, ¬p x → F x = 0) :
    (∑ᶠ x : {x // p x}, F x.val) = ∑ᶠ x, F x := by
  classical
  have hmem : (∑ᶠ x : {x // p x}, F x.val) =
      ∑ᶠ x : α, ({x | p x} : Set α).indicator F x :=
    (finsum_set_coe_eq_finsum_mem (f := F) {x | p x}).trans (finsum_mem_def {x | p x} F)
  rw [hmem]
  apply finsum_congr
  intro x
  by_cases h : p x
  · exact Set.indicator_of_mem (show x ∈ {x | p x} from h) F
  · rw [Set.indicator_of_notMem (show x ∉ {x | p x} from h), hF x h]

private theorem block_off_diagonal_bound : BlockOffDiagonalBound := by
  classical
  intro S β hS hβ hβ₂ hH Φ f C hΦ ε hε
  obtain ⟨K, hK, hbound⟩ := bound_block_family S β hS hβ hβ₂ hH Φ f C hΦ ε hε
  refine ⟨K, hK, ?_⟩
  intro A B hB hBA k z hz
  let family := {b ∈ columnsValue S B | inBlockValue k b}
  let p (b : Columns S B) := inBlockValue k b.val
  let e : {b : Columns S B // p b} ≃ family :=
    ⟨fun b => ⟨b.val.val, b.val.property, b.property⟩,
      fun b => ⟨⟨b.val, b.property.1⟩, b.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  let F (b b' : Columns S B) : ℂ :=
    if b = b' then 0 else z b * star (z b') * pairSum Φ A b.val b'.val
  let z' (b : family) := z (e.symm b).val
  have hb := hbound A B hB hBA k family (fun _ hh => hh) z'
  have hmass : (∑ᶠ b : family, ‖z' b‖ ^ 2) = coefficientMass z := by
    exact (finsum_comp_equiv e.symm (f := fun b => ‖z b.val‖ ^ 2)).trans
      (finsum_restrict_zero p (fun b => ‖z b‖ ^ 2) (fun b hn => by simp [hz b hn]))
  have hrow (b : Columns S B) (hb : ¬ p b) (b' : Columns S B) : F b b' = 0 := by
    unfold F
    split <;> simp [hz b hb]
  have hcol (b : Columns S B) (b' : Columns S B) (hb' : ¬ p b') : F b b' = 0 := by
    unfold F
    split <;> simp [hz b' hb']
  have heq :
      (∑ᶠ b : family, ∑ᶠ b' : family, if b = b' then 0 else
          z' b * star (z' b') * pairSum Φ A b.val b'.val) = offDiagonal Φ A z := by
    have hterm (b b' : family) :
        (if b = b' then 0 else z' b * star (z' b') * pairSum Φ A b.val b'.val) =
        F (e.symm b).val (e.symm b').val := by
      by_cases hh : b = b'
      · subst b'; simp [F]
      · have he' : (e.symm b).val ≠ (e.symm b').val := by
          intro h
          exact hh (e.symm.injective (Subtype.ext h))
        simp only [hh, he', ite_false, z', F]
        rfl
    simp_rw [hterm]
    have hx (b : {b : Columns S B // p b}) :
        (∑ᶠ b' : {b : Columns S B // p b}, F b.val b'.val) =
          ∑ᶠ b' : Columns S B, F b.val b' :=
      finsum_restrict_zero p (F b.val) (hcol b.val)
    have hw (b : family) : (∑ᶠ b' : family, F (e.symm b).val (e.symm b').val) =
        ∑ᶠ b' : Columns S B, F (e.symm b).val b' :=
      (finsum_comp_equiv e.symm (f := fun b' => F (e.symm b).val b'.val)).trans (hx (e.symm b))
    simp_rw [hw]
    exact (finsum_comp_equiv e.symm (f := fun b => ∑ᶠ b', F b.val b')).trans
      (finsum_restrict_zero p (fun b => ∑ᶠ b', F b b') (fun b hh => by simp [hrow b hh]))
  simpa only [heq, hmass] using hb

/-- The sextic sieve improves from (H(β)) on the range (A \ge B \ge 1). -/
theorem improve : Spec.improveStatement :=
  improve_of_block_bound block_off_diagonal_bound

end

end OrdinaryV89.SexticImprove
