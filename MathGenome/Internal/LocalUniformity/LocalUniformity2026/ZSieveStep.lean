import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStep
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStepErrorSum
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepBandEstimate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepErrorSum
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepExpansion
namespace LocalUniformity.Eisenstein.ZSieveStep

noncomputable section

open scoped BigOperators ContDiff
open Classical SieveKernelSpec SieveNormSpec SieveStepExpansionSpec
open SieveStepErrorSumSpec

private theorem cutoff_power {M N β : ℝ} (hM : 0 < M) (hN : 0 < N) :
    Real.sqrt M * (squarefreeCutoff M N) ^ (β - 1 / 2) =
      (4 : ℝ) ^ (-(β - 1 / 2)) * (N ^ (2 * β - 1) * M ^ (1 - β)) := by
  unfold squarefreeCutoff
  rw [Real.div_rpow (sq_nonneg N) (by positivity), Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hM.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hN.le, Real.sqrt_eq_rpow,
    Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ))]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (β - 1 / 2) = 2 * β - 1 by ring,
    show (1 - β : ℝ) = 1 / 2 - (β - 1 / 2) by ring, Real.rpow_sub hM (1 / 2) (β - 1 / 2)]
  ring

private theorem exists_weight : ∃ W, IsWeight W := by
  obtain ⟨W, hd, hr, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 3))
    (isClosed_Icc (a := (1 : ℝ)) (b := 2)) (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨W, hd, hs ▸ Set.Ioo_subset_Icc_self, fun x => (hr ⟨x, rfl⟩).1,
    fun x hx => ((he x).mp hx).ge⟩

private theorem weighted_retained_majorant (hRows : mem_retainedRowsStatement)
    (S : Set (Ideal Integer)) {M N : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {W : ℝ → ℝ} (hW : IsWeight W) (z : Band S N → ℂ) :
    outputMass (M := M) z ≤
      ∑ m ∈ retainedRows M N, W (q m.val / M) *
        ‖∑ᶠ n, z n * quadraticSymbol n.val (normalizedGenerator m)‖ ^ 2 := by
  classical
  let : Finite (Band S M) := ZSieveNorm.finite_band S M
  let := Fintype.ofFinite (Band S M)
  have hM : 0 < M := by linarith
  let F := fun m : NonzeroIdeal =>
    W (q m.val / M) * ‖∑ᶠ n, z n * quadraticSymbol n.val (normalizedGenerator m)‖ ^ 2
  have hmap : (Finset.univ.image (fun m : Band S M => m.val)) ⊆ retainedRows M N := by
    intro m hm
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
    have hnorm : q a.val.val < 2 * M := a.property.2.2.2
    exact (hRows M N a.val).2 ⟨by linarith, ZSieveKernel.retainsBand S M N hN hNM a⟩
  calc
    _ ≤ ∑ m : Band S M, F m.val := by
      rw [outputMass, finsum_eq_sum_of_fintype]
      apply Finset.sum_le_sum
      intro m _
      have hb : M ≤ q m.val.val ∧ q m.val.val < 2 * M := m.property.2.2
      have h1 : 1 ≤ W (q m.val.val / M) := hW.2.2.2 _ ⟨(le_div_iff₀ hM).2 (by linarith [hb.1]),
        (div_le_iff₀ hM).2 hb.2.le⟩
      exact le_mul_of_one_le_left (sq_nonneg _) h1
    _ = ∑ m ∈ Finset.univ.image (fun m : Band S M => m.val), F m :=
      (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmap
      (fun m _ _ => mul_nonneg (hW.2.2.1 _) (sq_nonneg _))

open private idealFinset mem_idealFinset idealFinset_linear_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem diagonal_bound (hRows : mem_retainedRowsStatement) (W : ℝ → ℝ)
    (hW : IsWeight W) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)},
        ValidExclusions moduli S → ∀ M N : ℝ, 1 ≤ M → ∀ n : Band S N,
        ‖retainedPairKernel W M N n n‖ ≤ C * M := by
  obtain ⟨L, hL, hl⟩ := idealFinset_linear_bound
  have hcont : Continuous W := hW.1.continuous
  obtain ⟨U, hu⟩ := isCompact_Icc.bddAbove_image
    (K := Set.Icc (1 / 2 : ℝ) 3) hcont.continuousOn
  let U₀ := max 1 U
  have hU₀ : 0 < U₀ := zero_lt_one.trans_le (le_max_left ..)
  have hbound : ∀ r : ℝ, W r ≤ U₀ := by
    intro r
    by_cases hr : W r = 0
    · simpa [hr] using hU₀.le
    · exact (hu (show W r ∈ W '' Set.Icc (1 / 2 : ℝ) 3 from ⟨r, hW.2.1 hr, rfl⟩)).trans
        (le_max_right ..)
  refine ⟨3 * L * U₀, by positivity, ?_⟩
  intro S moduli hs M N hM n
  have hcard : ((retainedRows M N).card : ℝ) ≤ L * (3 * M) := by
    apply le_trans _ (hl (3 * M) (by linarith))
    have hsub : retainedRows M N ⊆ idealFinset (3 * M) := fun m hm =>
      mem_idealFinset.mpr ((hRows M N m).mp hm).1
    exact_mod_cast Finset.card_le_card hsub
  have hm (m : NonzeroIdeal) : ‖quadraticSymbol n.val (normalizedGenerator m)‖ ≤ 1 :=
    ZSieveStepBandEstimate.norm_quadratic_le_one hs n.property.1
  unfold retainedPairKernel
  calc
    _ ≤ ∑ m ∈ retainedRows M N, ‖(W (q m.val / M) : ℂ) *
      (quadraticSymbol n.val (normalizedGenerator m) *
        star (quadraticSymbol n.val (normalizedGenerator m)))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ retainedRows M N, U₀ := by
      apply Finset.sum_le_sum
      intro m _
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hW.2.2.1 _)]
      calc
        _ ≤ W (q m.val / M) * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hm m) (hm m) (norm_nonneg _) zero_le_one) (hW.2.2.1 _)
        _ ≤ U₀ := by simpa using hbound (q m.val / M)
    _ = ((retainedRows M N).card : ℝ) * U₀ := by simp
    _ ≤ _ := by
      calc
        _ ≤ L * (3 * M) * U₀ := mul_le_mul_of_nonneg_right hcard hU₀.le
        _ = _ := by ring

private theorem weighted_expansion {S : Set (Ideal Integer)} (W : ℝ → ℝ) (M N : ℝ)
    (cols : Finset (Band S N)) (z : Band S N → ℂ) :
    (↑(∑ m ∈ retainedRows M N, W (q m.val / M) *
      ‖∑ n ∈ cols, z n * quadraticSymbol n.val (normalizedGenerator m)‖ ^ 2) : ℂ) =
      (∑ i ∈ cols, z i * star (z i) * retainedPairKernel W M N i i) +
        offDiagonal W M N cols z := by
  classical
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, starRingEnd_apply]
  calc
    _ = ∑ m ∈ retainedRows M N, ∑ i ∈ cols, ∑ j ∈ cols,
        z i * star (z j) * ((W (q m.val / M) : ℂ) *
          (quadraticSymbol i.val (normalizedGenerator m) *
            star (quadraticSymbol j.val (normalizedGenerator m)))) := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i ∈ cols, ∑ j ∈ cols, z i * star (z j) * retainedPairKernel W M N i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [retainedPairKernel, Finset.mul_sum]
    _ = _ := by
      unfold offDiagonal
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.add_sum_erase _ _ hi).symm


/-- A bound on the off-diagonal quadratic form suffices for the smoothed
sum over one class of columns. -/
private theorem weighted_bound_of_offDiagonal {S : Set (Ideal Integer)} (W : ℝ → ℝ)
    {M N L : ℝ} (cols : Finset (Band S N)) (z : Band S N → ℂ)
    (hd : ∀ i ∈ cols, ‖retainedPairKernel W M N i i‖ ≤ L) :
    (∑ m ∈ retainedRows M N, W (q m.val / M) *
      ‖∑ n ∈ cols, z n * quadraticSymbol n.val (normalizedGenerator m)‖ ^ 2) ≤
      L * (∑ i ∈ cols, ‖z i‖ ^ 2) + ‖offDiagonal W M N cols z‖ := by
  have he := congrArg Complex.re (weighted_expansion W M N cols z)
  simp only [Complex.ofReal_re, Complex.add_re] at he
  rw [he]
  apply add_le_add _ (Complex.re_le_norm _)
  calc
    _ ≤ ‖∑ i ∈ cols, z i * star (z i) * retainedPairKernel W M N i i‖ :=
      Complex.re_le_norm _
    _ ≤ ∑ i ∈ cols, ‖z i * star (z i) * retainedPairKernel W M N i i‖ :=
      norm_sum_le _ _
    _ ≤ L * (∑ i ∈ cols, ‖z i‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_mul, norm_star, ← sq, mul_comm L]
      exact mul_le_mul_of_nonneg_left (hd i hi) (sq_nonneg _)

open private principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

/-- Splitting the columns by their four-residue costs a fixed factor.
The analytic estimate needed by this reduction is only for the combined
off-diagonal sum on each individual class. -/
private theorem bound_of_class_offDiagonal (hRows : mem_retainedRowsStatement)
    (W : ℝ → ℝ) (hW : IsWeight W) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)},
        ValidExclusions moduli S → ∀ {M N L : ℝ}, 1 ≤ N → N ≤ M → 0 ≤ L →
        (∀ (cols : Finset (Band S N)) (z : Band S N → ℂ),
          (∀ i ∈ cols, ∀ j ∈ cols, QuadraticSpec.residue 4 (normalizedGenerator i.val) =
            QuadraticSpec.residue 4 (normalizedGenerator j.val)) →
          ‖offDiagonal W M N cols z‖ ≤ L * ∑ n ∈ cols, ‖z n‖ ^ 2) →
        sieveBoundValue S M N ≤ H * (C * M + L) := by
  let J : NonzeroIdeal := ⟨principal 4, (principal_nonzero _).2 (by decide)⟩
  let : Finite (Integer ⧸ J.val) := Symbols.finite_residue J
  let := Fintype.ofFinite (Integer ⧸ J.val)
  obtain ⟨C, hC, hd⟩ := diagonal_bound hRows W hW
  refine ⟨C, (Fintype.card (Integer ⧸ J.val) : ℝ) + 1, hC, by positivity, ?_⟩
  intro S moduli hs M N L hN hNM hL hOff
  let : Finite (Band S N) := ZSieveNorm.finite_band S N
  let := Fintype.ofFinite (Band S N)
  let c (n : Band S N) : Integer ⧸ J.val := QuadraticSpec.residue 4 (normalizedGenerator n.val)
  let cols (g : Integer ⧸ J.val) := Finset.univ.filter (fun i : Band S N => c i = g)
  have hM : 1 ≤ M := hN.trans hNM
  apply (ZSieveNorm.least_bound S M N hM hN).2
  refine ⟨by positivity, fun z => ?_⟩
  apply (weighted_retained_majorant hRows S hN hNM hW z).trans
  simp only [mass, finsum_eq_sum_of_fintype]
  let T (m : NonzeroIdeal) (g : Integer ⧸ J.val) :=
    ∑ n ∈ cols g, z n * quadraticSymbol n.val (normalizedGenerator m)
  have hsplit (m : NonzeroIdeal) :
      ∑ n, z n * quadraticSymbol n.val (normalizedGenerator m) = ∑ g, T m g := by
    symm
    simpa [T, cols] using (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Band S N))) (t := (Finset.univ : Finset (Integer ⧸ J.val)))
      (fun i _ => Finset.mem_univ (c i)) (fun n => z n * quadraticSymbol n.val
      (normalizedGenerator m)))
  have hm (m : NonzeroIdeal) : ‖∑ g, T m g‖ ^ 2 ≤
      (Fintype.card (Integer ⧸ J.val) : ℝ) * ∑ g, ‖T m g‖ ^ 2 := by
    calc
      _ ≤ (∑ g, ‖T m g‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ _ := by
        simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Integer ⧸ J.val => (1 : ℝ)) (fun g => ‖T m g‖))
  have hf (g : Integer ⧸ J.val) : ∑ m ∈ retainedRows M N, W (q m.val / M) * ‖T m g‖ ^ 2 ≤
      (C * M + L) * ∑ n ∈ cols g, ‖z n‖ ^ 2 := by
    rw [add_mul]
    apply (weighted_bound_of_offDiagonal W (cols g) z (fun i _ => hd hs M N hM i)).trans
    refine add_le_add (le_refl _) (hOff (cols g) z ?_)
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have hmass : (∑ g, ∑ n ∈ cols g, ‖z n‖ ^ 2) = ∑ n, ‖z n‖ ^ 2 := by
    simpa [cols] using (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Band S N))) (t := (Finset.univ : Finset (Integer ⧸ J.val)))
      (fun i _ => Finset.mem_univ (c i)) (fun n => ‖z n‖ ^ 2))
  let R : ℝ := Fintype.card (Integer ⧸ J.val)
  calc
    _ ≤ ∑ m ∈ retainedRows M N, W (q m.val / M) * (R * ∑ g, ‖T m g‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro m _
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (hm m) (hW.2.2.1 _)
    _ = R * ∑ g, ∑ m ∈ retainedRows M N, W (q m.val / M) * ‖T m g‖ ^ 2 := by
      simp_rw [← mul_assoc, mul_comm (W _) R, mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ R * ∑ g, (C * M + L) * ∑ n ∈ cols g, ‖z n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hf g) (by dsimp [R]; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, hmass, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)

/-- When the small-squarefree cutoff is below the unit norm, the induction
comparison already gives the desired power bound. -/
private theorem induction_comparison_of_cutoff_lt_one {M N β : ℝ}
    (hM : 0 < M) (hN : 1 ≤ N) (hβ : β ≤ 2) (hK : squarefreeCutoff M N < 1) :
    M + N ^ β ≤ 5 * (M + N ^ (2 * β - 1) * M ^ (1 - β)) := by
  have hN2 : N ^ β ≤ N ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num; exact hβ)
  have hNM : N ^ 2 < 4 * M := by
    unfold squarefreeCutoff at hK
    simpa using (div_lt_iff₀ (by positivity : 0 < 4 * M)).1 hK
  have hnonneg : 0 ≤ N ^ (2 * β - 1) * M ^ (1 - β) := by positivity
  linarith


/-- Assemble the induction step from retained-row membership and the summed
off-diagonal bound on a single residue class. -/

theorem improvement_conditional (hRows : mem_retainedRowsStatement)
    (hOff : offDiagonalBoundStatement) : SieveStepSpec.improvementStatement := by
  obtain ⟨W, hW⟩ := exists_weight
  intro moduli S hs β hβ₁ hβ₂ hInd
  obtain ⟨C, H, hC, hH, hClass⟩ := bound_of_class_offDiagonal hRows W hW
  refine ⟨?_, fun ε hε => ?_⟩
  · intro X _
    have hM := X.val.1.property
    have hN := X.val.2.property
    have hM0 : 0 ≤ X.val.1.val := zero_le_one.trans hM
    have hN0 : 0 ≤ X.val.2.val := zero_le_one.trans hN
    refine ⟨(ZSieveNorm.least_bound S _ _ hM hN).1.1, ?_⟩
    positivity
  obtain ⟨C₁, hC₁, h₁⟩ := hInd.2 ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := hOff W hW moduli S hs β hβ₁ hβ₂ hInd ε hε
  refine ⟨5 * C₁ + H * (C + C₂), by positivity, ?_⟩
  intro X hD
  let M := X.val.1.val
  let N := X.val.2.val
  have hN : 1 ≤ N := X.val.2.property
  have hNM : N ≤ M := X.property
  have hM : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  let G := M + N ^ (2 * β - 1) * M ^ (1 - β)
  let D := 2 * M * N
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hDs : 1 ≤ D ^ ε := Real.one_le_rpow (by change 2 ≤ D at hD; linarith) hε.le
  change sieveBoundValue S M N ≤ (5 * C₁ + H * (C + C₂)) * D ^ ε * G
  by_cases hK : 1 ≤ squarefreeCutoff M N
  · let L := C₂ * D ^ ε * (M + Real.sqrt M * (squarefreeCutoff M N) ^ (β - 1 / 2))
    have hL : 0 ≤ L := by dsimp [L, D]; positivity
    have hL' : L ≤ C₂ * D ^ ε * G := by
      dsimp only [L, G]
      rw [cutoff_power hM hN0]
      have h4 : (4 : ℝ) ^ (-(β - 1 / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add (le_refl M)
      exact mul_le_of_le_one_left (by positivity) h4
    have hMG : C * M ≤ C * D ^ ε * G := by
      calc
        _ ≤ (C * D ^ ε) * M := by
          gcongr
          exact le_mul_of_one_le_right hC.le hDs
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [G]
          exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ H * (C * M + L) := hClass hs hN hNM hL (h₂ hN hNM hK)
      _ ≤ H * (C * D ^ ε * G + C₂ * D ^ ε * G) :=
        mul_le_mul_of_nonneg_left (add_le_add hMG hL') hH.le
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC₁.le (show 0 ≤ D ^ ε from by positivity)) hG]
  · have hi := h₁ X.val hD
    change sieveBoundValue S M N ≤ C₁ * D ^ ε * (M + N ^ β) at hi
    calc
      _ ≤ C₁ * D ^ ε * (M + N ^ β) := hi
      _ ≤ C₁ * D ^ ε * (5 * G) := mul_le_mul_of_nonneg_left
        (induction_comparison_of_cutoff_lt_one hM hN hβ₂ (lt_of_not_ge hK)) (by positivity)
      _ ≤ _ := by
        rw [show C₁ * D ^ ε * (5 * G) = 5 * C₁ * D ^ ε * G by ring]
        gcongr
        exact le_add_of_nonneg_right (by positivity)

end

end LocalUniformity.Eisenstein.ZSieveStep

theorem _root_.«LocalUniformity».«Eisenstein».«ZSieveStep».«improvement» : _root_.«LocalUniformity».«Eisenstein».«SieveStepSpec».«improvementStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSieveStep».«improvement_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZSieveStepExpansion».«mem_retainedRows») (@_root_.«LocalUniformity».«Eisenstein».«ZSieveStepErrorSum».«offDiagonal_bound»)
