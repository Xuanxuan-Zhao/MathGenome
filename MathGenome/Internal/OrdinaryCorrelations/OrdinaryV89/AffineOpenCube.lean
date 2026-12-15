import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineOpenCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConvolutions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarked
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBlockMixed

open scoped BigOperators

namespace OrdinaryV89.AffineOpenCube

open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec (position conjugateAt cornerProduct intervalCubeMean intervalGowers)
open AffineConvolutions (oddPart reverseCoefficient unitPhase)
open AffineOpenCubeSpec (oddPartCubeStatement openCubeStatement openRowStatement)

noncomputable section

abbrev divisorTail := AffineOpenCubeSpec.divisorTail

private theorem oddPart_bounded {b : ArithmeticSequence} (hb : OneBounded b) :
    OneBounded (oddPart b) := by
  intro n hn
  unfold oddPart AffineConvolutionsSpec.oddPart
  split
  · simp
  · exact hb n hn

private theorem word_bounded {b : ArithmeticSequence} (hb : OneBounded b) (n : ℕ) (i : ℤ) :
    ‖zeroExtend b ((n : ℤ) + i)‖ ≤ 1 :=
  zeroExtend_mem_K b hb _

theorem oddPart_cube_le : oddPartCubeStatement := by
  intro s m n hs _ _ b _
  let I := blockInterval m
  let f : IntegerSequence := fun i => zeroExtend b ((n : ℤ) + i)
  let F : IntegerSequence := fun i => (-1 : ℂ) ^ ((n : ℤ) + i) * f i
  let N := intervalGowers s I
  have hs' : 0 < s := by omega
  obtain ⟨⟨_, _, hsmul, hadd, _⟩, _⟩ := AffineCubeNorm.intervalSeminorm I hs'
  change (∀ (c : ℂ) (g : IntegerSequence), N (c • g) = ‖c‖ * N g) at hsmul
  have hF : N F = N f := by
    have hEq : F = fun i => ((-1 : ℂ) ^ (n : ℤ)) * ((-1 : ℂ) ^ i * f i) := by
      funext i
      simp [F, zpow_add₀, mul_assoc]
    rw [hEq]
    change intervalGowers s I _ = intervalGowers s I f
    rw [AffineCubeNorm.intervalUnitPhase I _ _ hs' (by simp), AffineCubeNorm.intervalParity I f hs]
  have hneg : N ((-1 : ℂ) • F) = N f := by rw [hsmul, hF]; simp
  have hw : (fun i => zeroExtend (oddPart b) ((n : ℤ) + i)) =
      (1 / 2 : ℂ) • (f + (-1 : ℂ) • F) := by
    funext i
    change zeroExtend (oddPart b) ((n : ℤ) + i) =
      (1 / 2 : ℂ) * (f i + (-1 : ℂ) * F i)
    by_cases hz : 0 < (n : ℤ) + i
    · rw [zeroExtend_positive _ _ hz]
      simp only [f, F, f, zeroExtend_positive _ _ hz, neg_one_zpow_eq_ite,
        oddPart, AffineConvolutionsSpec.oddPart]
      have he : Even ((n : ℤ) + i) ↔ 2 ∣ ((n : ℤ) + i).toNat := by
        rw [even_iff_two_dvd, ← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz.le]
        rfl
      by_cases hd : 2 ∣ ((n : ℤ) + i).toNat
      · simp only [hd, he.mpr hd, ite_true]; ring
      · simp only [hd, mt he.mp hd, ite_false]; ring
    · simp [f, F, zeroExtend_nonpositive _ _ (le_of_not_gt hz)]
  change N (fun i => zeroExtend (oddPart b) ((n : ℤ) + i)) ≤ N f
  rw [hw, hsmul]
  calc
    ‖(1 / 2 : ℂ)‖ * N (f + (-1 : ℂ) • F) ≤ ‖(1 / 2 : ℂ)‖ * (N f + N ((-1 : ℂ) • F)) :=
      mul_le_mul_of_nonneg_left (hadd _ _) (norm_nonneg _)
    _ = N f := by rw [hneg, norm_div, norm_one, Complex.norm_ofNat]; ring

private def cubeFactors {s : ℕ} (f : IntegerSequence) (ω : CubeVertex s) (i : ℤ) : ℂ :=
  conjugateAt ω (f i)

private theorem norm_cubeFactors {s : ℕ} (f : IntegerSequence) (ω : CubeVertex s) (i : ℤ) :
    ‖cubeFactors f ω i‖ = ‖f i‖ := by
  by_cases h : Even ω.card <;> simp [cubeFactors, conjugateAt, h, LocalUniformity.conjugate]

private theorem cornerProduct_eq {s : ℕ} (f : IntegerSequence) (c : CubeTuple s) :
    cornerProduct (fun _ => f) c.1 c.2 =
      f c.1 * ∏ ω ∈ Finset.univ.erase ∅, cubeFactors f ω (position c.1 c.2 ω) := by
  change (∏ ω : CubeVertex s, cubeFactors f ω (position c.1 c.2 ω)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex s))]
  simp [cubeFactors, conjugateAt, position]

private theorem block_power_eq {s L : ℕ} (hs : 0 < s) (f : IntegerSequence) :
    blockGowers s L f ^ (2 ^ s : ℕ) =
      ‖(∑ c ∈ cubes s L, f c.1 *
        ∏ ω ∈ Finset.univ.erase ∅, cubeFactors f ω (position c.1 c.2 ω)) /
        ((cubes s L).card : ℂ)‖ := by
  have hp := (AffineCubeCs.intervalCube_power (blockInterval L) f hs).2.2
  change intervalCubeMean (blockInterval L) (fun _ : CubeVertex s => f) =
    (↑(blockGowers s L f ^ (2 ^ s : ℕ)) : ℂ) at hp
  simp only [intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card,
    cornerProduct_eq] at hp
  unfold cubes
  rw [hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact pow_nonneg (Real.rpow_nonneg
    (AffineCubeCs.intervalCube_power (blockInterval L) f hs).2.1 _) _

private theorem factorial_row_length {D m d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    ∃ k : ℕ, 0 < k ∧ D.factorial * m = d * (m * k) := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hd hdD
  refine ⟨k, ?_, by rw [hk]; ac_rfl⟩
  by_contra! h
  have : k = 0 := by omega
  simp [this, (Nat.factorial_pos D).ne'] at hk

theorem open_row_le : openRowStatement := by
  intro s hs
  obtain ⟨C, hC, hblock⟩ := AffineBlockMixed.norm_blockMixed_le s hs
  refine ⟨C, hC, ?_⟩
  intro D m n d _ hm hn hd hdD b hb
  dsimp only
  obtain ⟨k, hk, hM⟩ := factorial_row_length (m := m) hd hdD
  let a := (n + (d - 1)) / d
  have ha : 0 < a := by
    change 0 < (n + (d - 1)) / d
    exact Nat.div_pos (by omega) hd
  let f : IntegerSequence := fun i => zeroExtend (oddPart b) ((a : ℤ) + i)
  have hL : (D.factorial * m) / d = m * k := by rw [hM, Nat.mul_div_cancel_left _ hd]
  have hJ : (D.factorial * m) / (m * d) = k := by
    rw [hM, show d * (m * k) = (m * d) * k by ac_rfl,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hm hd)]
  have hJ' : (m * k) / m = k := Nat.mul_div_cancel_left _ hm
  have hmL : m ≤ m * k := Nat.le_mul_of_pos_right _ hk
  have hbound := hblock m (m * k) f (cubeFactors f) hm hmL
    (fun i _ _ => word_bounded (oddPart_bounded hb) a i)
    (fun ω _ i _ _ => (norm_cubeFactors f ω i).trans_le (word_bounded (oddPart_bounded hb) a i))
  rw [hJ', Nat.sub_self, Nat.cast_zero, zero_div, add_zero] at hbound
  change A s ((D.factorial * m) / d) (oddPart b) a ^ _ ≤ _
  rw [hL, hJ]
  change blockGowers s (m * k) f ^ (2 ^ s : ℕ) ≤ _
  rw [block_power_eq (by omega)]
  have hcoeff : (m : ℝ) / ((m * k : ℕ) : ℝ) =
      (m : ℝ) * (d : ℝ) / ((D.factorial * m : ℕ) : ℝ) := by
    rw [hM]
    push_cast
    field_simp
  rw [← hcoeff]
  refine hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC.le)
  apply Finset.sum_le_sum
  intro j _
  have he : (fun i => f ((j : ℤ) * (m : ℤ) + i)) =
      (fun i => zeroExtend (oddPart b) (((a + j * m : ℕ) : ℤ) + i)) := by
    funext i
    simp [f, add_assoc]
  rw [he]
  exact oddPart_cube_le s m (a + j * m) hs hm (by omega) b hb

private theorem residue_card (d k : ℕ) (hd : 0 < d) (a : Fin d) :
    ((Finset.Ico (0 : ℤ) ((d * k : ℕ) : ℤ)).filter
      (fun i => i % (d : ℤ) = (a.val : ℤ))).card = k := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have ha : (a.val : ℤ) < d := by exact_mod_cast a.isLt
  have ha₀ : (0 : ℤ) ≤ a.val := by positivity
  have hmod := Int.emod_eq_of_lt ha₀ ha
  have hdiv := Int.ediv_eq_zero_of_lt ha₀ ha
  trans (Finset.Ico (0 : ℤ) (k : ℤ)).card
  swap
  · simp [Int.card_Ico]
  symm
  apply Finset.card_nbij (fun j : ℤ => (a.val : ℤ) + (d : ℤ) * j)
  · intro j hj
    obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by positivity, ?_⟩, by simpa⟩
    push_cast
    have h := mul_le_mul_of_nonneg_left (show j + 1 ≤ (k : ℤ) by omega) hd'.le
    rw [mul_add, mul_one] at h
    omega
  · intro j _ l _ h
    exact mul_left_cancel₀ hd'.ne' (add_left_cancel h)
  · intro i hi
    obtain ⟨hi, hmodi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ico.mp hi
    refine ⟨i / d, Finset.mem_Ico.mpr ⟨Int.ediv_nonneg hi₀ hd'.le, ?_⟩, ?_⟩
    · apply Int.ediv_lt_of_lt_mul hd'
      simpa [mul_comm] using hi₁
    · rw [← hmodi]
      exact Int.emod_add_mul_ediv _ _

private theorem ceil_row_start (n d : ℕ) (hd : 0 < d) :
    let a := (-(n : ℤ)) % (d : ℤ)
    (n : ℤ) + a = (d : ℤ) * (((n + (d - 1)) / d : ℕ) : ℤ) := by
  dsimp only
  let a := (-(n : ℤ)) % (d : ℤ)
  let q := (-(n : ℤ)) / (d : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have ha₀ : 0 ≤ a := Int.emod_nonneg _ hd'.ne'
  have ha₁ : a < d := Int.emod_lt_of_pos _ hd'
  have h₀ : (n : ℤ) + a = (d : ℤ) * (-q) := by
    rw [mul_neg]
    have h := Int.emod_add_mul_ediv (-(n : ℤ)) (d : ℤ)
    change a + (d : ℤ) * q = - (n : ℤ) at h
    omega
  have h₁ : (((n + (d - 1)) / d : ℕ) : ℤ) = -q := by
    push_cast
    rw [Int.natCast_sub (Nat.one_le_iff_ne_zero.mpr hd.ne'), Int.natCast_one]
    rw [show (n : ℤ) + ((d : ℤ) - 1) =
      ((d : ℤ) - 1 - a) + (d : ℤ) * (-q) by omega,
      Int.add_mul_ediv_left _ _ hd'.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  rw [h₁]
  exact h₀

private theorem wordRead (b : ArithmeticSequence) (n : ℕ) (hn : 0 < n)
    (i : ℤ) (hi : 0 ≤ i) :
    zeroExtend b ((n : ℤ) + i) = b (n + i.toNat) := by
  have he : ((n + i.toNat : ℕ) : ℤ) = (n : ℤ) + i := by simp [Int.toNat_of_nonneg hi]
  have hp : (0 : ℤ) < (n : ℤ) + i := by omega
  rw [zeroExtend_positive _ _ hp, ← he, Int.toNat_natCast]

private theorem unitPhase_bounded (b : ArithmeticSequence) : OneBounded (unitPhase b) := by
  apply LocalUniformity.ModelData.completeExtension_one_bounded
  intro n _
  by_cases h : b n = 0
  · simp [h]
  · simp only [h, ite_false]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]

private def otherFactors {s : ℕ} (f : IntegerSequence) (c : CubeTuple s) : ℂ :=
  ∏ ω ∈ Finset.univ.erase ∅, cubeFactors f ω (position c.1 c.2 ω)

private theorem cube_base_mem {s L : ℕ} {c : CubeTuple s} (hc : c ∈ cubes s L) :
    0 ≤ c.1 ∧ c.1 < (L : ℤ) := by
  simpa using mem_cubes.mp hc ∅

private theorem otherFactors_bounded {s : ℕ} (v : ArithmeticSequence) (hv : OneBounded v)
    (n : ℕ) (c : CubeTuple s) :
    ‖otherFactors (fun i => zeroExtend v ((n : ℤ) + i)) c‖ ≤ 1 := by
  rw [otherFactors, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun ω _ => (norm_cubeFactors _ ω _).trans_le (word_bounded hv n _))

private def smallDivisorTerm {s : ℕ} (b : ArithmeticSequence) (n d : ℕ)
    (c : CubeTuple s) : ℂ :=
  if d ∣ n + c.1.toNat then oddPart b ((n + c.1.toNat) / d) else 0

private theorem marked_divisor_bound {s : ℕ} {C : ℝ}
    (hmarked : ∀ (H q : ℕ), 0 < q → q ≤ H → ∀ a : Fin q,
      ∀ f : CubeVertex s → IntegerSequence,
        (∀ ω i, 0 ≤ i → i < (H : ℤ) → ‖f ω i‖ ≤ 1) →
        let r := ((Finset.Ico (0 : ℤ) (H : ℤ)).filter
          (fun i => i % (q : ℤ) = (a.val : ℤ))).card
        ‖(∑ c ∈ cubes s H, if c.1 % (q : ℤ) = (a.val : ℤ) then
          (q : ℂ) * ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω) else 0) /
            ((cubes s H).card : ℂ)‖ ≤
          C * blockGowers s r (fun j => f ∅ ((a.val : ℤ) + (q : ℤ) * j)))
    (hs : 0 < s) {b v : ArithmeticSequence} (hb : OneBounded b) (hv : OneBounded v)
    (n d k : ℕ) (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) :
    ‖(∑ c ∈ cubes s (d * k), smallDivisorTerm b n d c *
        otherFactors (fun i => zeroExtend v ((n : ℤ) + i)) c) /
        ((cubes s (d * k)).card : ℂ)‖ ≤
      C * A s k (oddPart b) ((n + (d - 1)) / d) / (d : ℝ) := by
  classical
  let L := d * k
  let w : IntegerSequence := fun i => zeroExtend v ((n : ℤ) + i)
  let r := (-(n : ℤ)) % (d : ℤ)
  let t := (n + (d - 1)) / d
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hd'.ne'
  have hr₁ : r < d := Int.emod_lt_of_pos _ hd'
  let a : Fin d := ⟨r.toNat, by omega⟩
  have ha : (a.val : ℤ) = r := Int.toNat_of_nonneg hr₀
  have ht : 0 < t := Nat.div_pos (by omega) hd
  let f (ω : CubeVertex s) (i : ℤ) :=
    if ω = ∅ then oddPart b ((n + i.toNat) / d) else cubeFactors w ω i
  have hf (ω : CubeVertex s) (i : ℤ) (_ : 0 ≤ i) (_ : i < (L : ℤ)) : ‖f ω i‖ ≤ 1 := by
    dsimp only [f]
    split
    · by_cases h : 0 < (n + i.toNat) / d
      · exact oddPart_bounded hb _ h
      · have hz : (n + i.toNat) / d = 0 := Nat.eq_zero_of_not_pos h
        simp [hz, oddPart, AffineConvolutionsSpec.oddPart]
    · exact (norm_cubeFactors _ _ _).trans_le (word_bounded hv _ _)
  have h := hmarked L d hd (Nat.le_mul_of_pos_right _ hk) a f hf
  dsimp only at h
  rw [residue_card d k hd a] at h
  have hword : blockGowers s k (fun j => f ∅ ((a.val : ℤ) + (d : ℤ) * j)) =
      A s k (oddPart b) t := by
    change intervalGowers s (blockInterval k) _ = intervalGowers s (blockInterval k) _
    apply (AffineCubeNorm.intervalSeminorm (blockInterval k) hs).2
    intro j hj
    have hI : blockInterval k = AffineCubeTransfer.translatedBlock 0 k := by
      simp [blockInterval, AffineCubeTransfer.translatedBlock,
        AffineCubeTransferSpec.translatedBlock]
    rw [hI, AffineCubeTransfer.translatedBlockIntegers, Finset.mem_Ico] at hj
    have hj₀ : 0 ≤ j := hj.1
    have hi₀ : 0 ≤ (a.val : ℤ) + (d : ℤ) * j := by positivity
    rw [wordRead _ _ ht _ hj₀]
    simp only [f, ite_true]
    congr 1
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hi₀, Int.toNat_of_nonneg hj₀, ha]
    have he : (n : ℤ) + (r + (d : ℤ) * j) = (d : ℤ) * ((t : ℤ) + j) := by
      rw [← add_assoc, ceil_row_start n d hd, mul_add]
    rw [he, Int.mul_ediv_cancel_left _ hd'.ne']
  rw [hword] at h
  have hsum : (∑ c ∈ cubes s L, if c.1 % (d : ℤ) = (a.val : ℤ) then
      (d : ℂ) * ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω) else 0) =
      (d : ℂ) * ∑ c ∈ cubes s L, smallDivisorTerm b n d c * otherFactors w c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    have hi := (cube_base_mem hc).1
    have he : c.1 % (d : ℤ) = (a.val : ℤ) ↔ d ∣ n + c.1.toNat := by
      rw [ha, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
        ← Int.natCast_dvd_natCast]
      push_cast
      rw [Int.toNat_of_nonneg hi]
      simp [add_comm]
    have hprod : (∏ ω : CubeVertex s, f ω (position c.1 c.2 ω)) =
        oddPart b ((n + c.1.toNat) / d) * otherFactors w c := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex s))]
      simp only [position, Finset.sum_empty, add_zero, f, ite_true, otherFactors]
      congr 1
      apply Finset.prod_congr rfl
      intro ω hω
      rw [ite_eq_right (fun hh => ((Finset.mem_erase.mp hω).1 hh).elim)]
    by_cases hdvd : d ∣ n + c.1.toNat
    · simp [he.mpr hdvd, smallDivisorTerm, hdvd, hprod]
    · simp [mt he.mp hdvd, smallDivisorTerm, hdvd]
  rw [hsum, mul_div_assoc, norm_mul, Complex.norm_natCast] at h
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < d)).mpr (by simpa [mul_comm] using h)

private def tailTerm (b g : ArithmeticSequence) (D u : ℕ) : ℂ :=
  ∑ d ∈ u.divisors.filter (D < ·), g d * oddPart b (u / d)

private theorem tailTerm_bound {b : ArithmeticSequence} (hb : OneBounded b)
    (g : ArithmeticSequence) (D u : ℕ) (hu : 0 < u) :
    ‖tailTerm b g D u‖ ≤ divisorTail g D u := by
  unfold tailTerm divisorTail AffineOpenCubeSpec.divisorTail
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hdu := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  exact (norm_mul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _)
    (oddPart_bounded hb _ (Nat.div_pos (Nat.le_of_dvd hu hdu)
      (Nat.pos_of_dvd_of_pos hdu hu))))

private theorem divisor_split {s : ℕ} (b g : ArithmeticSequence) (D n : ℕ)
    (hn : 0 < n) (c : CubeTuple s) :
    (∑ d ∈ (n + c.1.toNat).divisors, g d * oddPart b ((n + c.1.toNat) / d)) =
      (∑ d ∈ Finset.Icc 1 D, g d * smallDivisorTerm b n d c) +
        tailTerm b g D (n + c.1.toNat) := by
  let u := n + c.1.toNat
  have hu : 0 < u := Nat.add_pos_left hn _
  have he : (∑ d ∈ u.divisors.filter (· ≤ D), g d * oddPart b (u / d)) =
      ∑ d ∈ Finset.Icc 1 D, g d * smallDivisorTerm b n d c := by
    rw [show (∑ d ∈ Finset.Icc 1 D, g d * smallDivisorTerm b n d c) =
        ∑ d ∈ (Finset.Icc 1 D).filter (· ∣ u), g d * oddPart b (u / d) by
      simp only [Finset.sum_filter, smallDivisorTerm, u, mul_ite, mul_zero]]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hu, h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, hu.ne'⟩, h.1.2⟩⟩
  rw [← he]
  simpa only [tailTerm, not_le, u] using
    (Finset.sum_filter_add_sum_filter_not u.divisors (· ≤ D)
      (fun d => g d * oddPart b (u / d))).symm

private theorem tail_cube_bound {s L n D : ℕ} {b v : ArithmeticSequence}
    (hb : OneBounded b) (hv : OneBounded v) (hL : 0 < L) (hn : 0 < n)
    (g : ArithmeticSequence) :
    ‖(∑ c ∈ cubes s L, tailTerm b g D (n + c.1.toNat) *
        otherFactors (fun i => zeroExtend v ((n : ℤ) + i)) c) /
          ((cubes s L).card : ℂ)‖ ≤
      ((s + 1 : ℕ) : ℝ) ^ (s + 1) *
        (1 / (L : ℝ) * ∑ i ∈ Finset.range L, divisorTail g D (n + i)) := by
  let F (i : ℕ) := divisorTail g D (n + i)
  let B : ℝ := (cubes s L).card
  let R : ℝ := ((s + 1 : ℕ) : ℝ) ^ (s + 1)
  have hcount : (L : ℝ) ^ (s + 1) ≤ R * B := by
    dsimp [R, B]
    exact_mod_cast (AffineCubeCounts.cube_count s L hL).1
  have hB : 0 < B := pos_of_mul_pos_right
    ((show 0 < (L : ℝ) ^ (s + 1) by positivity).trans_le hcount) (by positivity)
  have hF (i : ℕ) : 0 ≤ F i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hmaps (c : CubeTuple s) (hc : c ∈ cubes s L) : c.1.toNat ∈ Finset.range L :=
    Finset.mem_range.mpr ((Int.toNat_lt (cube_base_mem hc).1).mpr (cube_base_mem hc).2)
  have hsum : (∑ c ∈ cubes s L, F c.1.toNat) ≤ (L : ℝ) ^ s * ∑ i ∈ Finset.range L, F i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun c => F c.1.toNat), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he : (cubes s L).filter (fun c => c.1.toNat = i) =
        AffineCubeCounts.cubesAtBase s L (i : ℤ) := by
      ext c
      simp only [AffineCubeCounts.cubesAtBase, Finset.mem_filter]
      apply and_congr_right
      intro hc
      rw [← Int.ofNat_inj, Int.toNat_of_nonneg (cube_base_mem hc).1]
    calc
      (∑ c ∈ (cubes s L).filter (fun c => c.1.toNat = i), F c.1.toNat) =
          ∑ _c ∈ (cubes s L).filter (fun c => c.1.toNat = i), F i :=
        Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
      _ ≤ (L : ℝ) ^ s * F i := by
        rw [Finset.sum_const, nsmul_eq_mul, he]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast AffineCubeCounts.cubes_at_base_count s L (i : ℤ)) (hF i)
  rw [norm_div, Complex.norm_natCast]
  change _ / B ≤ R * (1 / (L : ℝ) * ∑ i ∈ Finset.range L, F i)
  apply (div_le_iff₀ hB).mpr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => ?_).trans (hsum.trans ?_))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (otherFactors_bounded v hv n c)).trans
      (tailTerm_bound hb g D _ (Nat.add_pos_left hn _))
  · let S := ∑ i ∈ Finset.range L, F i
    change (L : ℝ) ^ s * S ≤ R * (1 / (L : ℝ) * S) * B
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hF i
    calc
      (L : ℝ) ^ s * S = (L : ℝ) ^ (s + 1) * (1 / (L : ℝ) * S) := by
        rw [pow_succ]
        field_simp
      _ ≤ (R * B) * (1 / (L : ℝ) * S) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring

theorem open_cube_le : openCubeStatement := by
  intro s hs
  obtain ⟨C, hC, hmarked⟩ := AffineMarked.norm_markedCornerMean_le s hs
  let R : ℝ := ((s + 1 : ℕ) : ℝ) ^ (s + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨C + R, add_pos hC hR, ?_⟩
  intro D m n _ hm hn b hb hmul
  dsimp only
  let L := D.factorial * m
  let g := reverseCoefficient b
  let v := unitPhase b
  let w : IntegerSequence := fun i => zeroExtend v ((n : ℤ) + i)
  let P := otherFactors (s := s) w
  let Q := (cubes s L).card
  let low (d : ℕ) := (∑ c ∈ cubes s L, smallDivisorTerm b n d c * P c) / (Q : ℂ)
  let tail := (∑ c ∈ cubes s L, tailTerm b g D (n + c.1.toNat) * P c) / (Q : ℂ)
  let small : ℝ := ∑ d ∈ Finset.Icc 1 D, ‖g d‖ / (d : ℝ) *
    A s (L / d) (oddPart b) ((n + (d - 1)) / d)
  let large : ℝ := 1 / (L : ℝ) * ∑ i ∈ Finset.range L, divisorTail g D (n + i)
  have hL : 0 < L := Nat.mul_pos (Nat.factorial_pos _) hm
  have hv := unitPhase_bounded b
  have hs' : 0 < s := by omega
  have hsplit : (∑ c ∈ cubes s L, w c.1 * P c) / (Q : ℂ) =
      (∑ d ∈ Finset.Icc 1 D, g d * low d) + tail := by
    have he : (∑ c ∈ cubes s L, w c.1 * P c) =
        (∑ c ∈ cubes s L, ∑ d ∈ Finset.Icc 1 D, g d * (smallDivisorTerm b n d c * P c)) +
          ∑ c ∈ cubes s L, tailTerm b g D (n + c.1.toNat) * P c := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      have hpos : 0 < n + c.1.toNat := Nat.add_pos_left hn _
      have hvu : v (n + c.1.toNat) =
          ∑ d ∈ (n + c.1.toNat).divisors, g d * oddPart b ((n + c.1.toNat) / d) :=
        (AffineConvolutions.convolution_identities b hmul _ hpos).2.trans
          (AffineConvolutions.convolution_divisors _ _ _ hpos)
      rw [show w c.1 = _ from wordRead v n hn _ (cube_base_mem hc).1,
        hvu, divisor_split b g D n hn c, add_mul, Finset.sum_mul]
      simp only [mul_assoc]
    rw [he, Finset.sum_comm, add_div]
    simp only [low, tail, ← Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have hlow : ‖∑ d ∈ Finset.Icc 1 D, g d * low d‖ ≤ C * small := by
    refine (norm_sum_le _ _).trans ?_
    rw [show C * small = ∑ d ∈ Finset.Icc 1 D, C * (‖g d‖ / (d : ℝ) *
        A s (L / d) (oddPart b) ((n + (d - 1)) / d)) by simp [small, Finset.mul_sum]]
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨hd₀, hdD⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k, hk, hLk⟩ := factorial_row_length (m := m) hd₀ hdD
    have hLd : L / d = m * k := by simp [L, hLk, Nat.mul_div_cancel_left _ hd₀]
    have hbound : ‖low d‖ ≤
        C * A s (L / d) (oddPart b) ((n + (d - 1)) / d) / (d : ℝ) := by
      have he : L = d * (m * k) := hLk
      rw [hLd]
      simp only [low, Q, P, w, he]
      exact marked_divisor_bound hmarked hs' hb hv n d (m * k) hn hd₀ (Nat.mul_pos hm hk)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq ?_
    ring
  have htail : ‖tail‖ ≤ R * large := tail_cube_bound hb hv hL hn g
  have hsmall : 0 ≤ small := by
    apply Finset.sum_nonneg
    intro d _
    exact mul_nonneg (by positivity)
      ((AffineCubeNorm.intervalSeminorm (blockInterval (L / d)) hs').1.1 _)
  have hlarge : 0 ≤ large := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _)
  change blockGowers s L w ^ (2 ^ s : ℕ) ≤ (C + R) * (small + large)
  rw [block_power_eq hs']
  change ‖(∑ c ∈ cubes s L, w c.1 * P c) / (Q : ℂ)‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hlow htail).trans (by nlinarith))

end
end OrdinaryV89.AffineOpenCube
