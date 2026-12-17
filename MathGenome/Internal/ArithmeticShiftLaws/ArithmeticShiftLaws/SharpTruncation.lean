import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AbsoluteTruncation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SignedObstruction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SharpTruncation
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

open SharpTruncationSpec

noncomputable section

private theorem prefix_limsup_mono {E F : Set ℕ} (h : E ⊆ F) :
    limsup (fun N => prefixEventProbability N E) atTop ≤
      limsup (fun N => prefixEventProbability N F) atTop :=
  limsup_le_limsup (Eventually.of_forall fun N => prefixEventProbability_mono N h)
    (isCoboundedUnder_le_of_le atTop fun N => prefixEventProbability_nonneg N E)
    ⟨1, eventually_map.mpr (Eventually.of_forall fun N => prefixEventProbability_le_one N F)⟩

private theorem prefix_limsup_nonneg (E : Set ℕ) :
    0 ≤ limsup (fun N => prefixEventProbability N E) atTop :=
  le_limsup_of_le
    ⟨1, eventually_map.mpr (Eventually.of_forall fun N => prefixEventProbability_le_one N E)⟩
    fun _ hb =>
      let ⟨N, hN⟩ := hb.exists
      (prefixEventProbability_nonneg N E).trans hN

private theorem prefix_liminf_le_limsup (E : Set ℕ) :
    liminf (fun N => prefixEventProbability N E) atTop ≤
      limsup (fun N => prefixEventProbability N E) atTop :=
  liminf_le_limsup
    ⟨1, eventually_map.mpr (Eventually.of_forall fun N => prefixEventProbability_le_one N E)⟩
    ⟨0, eventually_map.mpr (Eventually.of_forall fun N => prefixEventProbability_nonneg N E)⟩

private theorem fixedPhaseTruncation_of_absolute {J : ℕ → ℂ}
    (h : AbsoluteTailNegligible id J) : FixedPhaseTruncation J := by
  intro f _ ε hε
  have habs := Metric.tendsto_nhds.mp (h ε hε)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [habs δ hδ] with D hD
  change dist (limsup (fun N => prefixEventProbability N
    {n | ε < absoluteDivisorTail J D n}) atTop) 0 < δ at hD
  change dist (limsup (fun N => prefixEventProbability N
    {n | ε < ‖truncationError J (fun m => (f m : ℂ)) D n‖}) atTop) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prefix_limsup_nonneg _)] at hD ⊢
  refine lt_of_le_of_lt (prefix_limsup_mono ?_) hD
  intro n hn
  exact (show ε < ‖truncationError J (fun m => (f m : ℂ)) D n‖ from hn).trans_le
    (norm_truncationError_le_absoluteDivisorTail J _ D n (fun m _ => by simp))

private theorem primeTailCriterion_of_fixedPhaseTruncation {J : ℕ → ℂ}
    (hJ : IsMultiplicative J) (h : FixedPhaseTruncation J) : PrimeTailCriterion J := by
  by_contra hn
  obtain ⟨f, hf, _, c, hc, hlower⟩ := signedObstruction J hJ hn
  have hsmall := Metric.tendsto_nhds.mp (h f hf 1 zero_lt_one) c hc
  obtain ⟨D, hD⟩ := hsmall.exists
  let E : Set ℕ := {n | 1 < ‖truncationError J (fun m => (f m : ℂ)) D n‖}
  change dist (limsup (fun N => prefixEventProbability N E) atTop) 0 < c at hD
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prefix_limsup_nonneg E)] at hD
  exact (not_lt_of_ge ((hlower D).trans (prefix_liminf_le_limsup E))) hD

theorem sharpTruncation : sharpTruncationStatement := by
  intro J hJ
  have forward := absolute_tail_negligible J hJ
  have reverse := primeTailCriterion_of_fixedPhaseTruncation hJ
  exact ⟨⟨forward, fun h => reverse (fixedPhaseTruncation_of_absolute h)⟩,
    ⟨fixedPhaseTruncation_of_absolute, fun h => forward (reverse h)⟩⟩

private theorem affine_error_eq (default : ℂ) (a c d : ℕ+) (b : ℤ)
    (J f : ℕ → ℂ) (D n : ℕ) :
    let z : ℤ := (a : ℤ) * n + b
    affineTruncationError default a c d b J f D n =
      if 0 < z ∧ (d : ℕ) ∣ z.toNat then
        truncationError J f D ((c : ℕ) * (z.toNat / (d : ℕ))) else 0 := by
  let z : ℤ := (a : ℤ) * n + b
  change signedScaleReading default c d (dirichletConvolution J f) z -
    signedScaleReading default c d (truncatedConvolution J f D) z =
      if 0 < z ∧ (d : ℕ) ∣ z.toNat then
        truncationError J f D ((c : ℕ) * (z.toNat / (d : ℕ))) else 0
  by_cases hz : 0 < z
  · by_cases hd : (d : ℕ) ∣ z.toNat
    · simp [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hz, hd,
        scaleReading_eq, Nat.mul_div_assoc _ hd, truncationError, TailCriteriaSpec.truncationError]
    · simp [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hz, hd, scaleReading_eq]
  · simp [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hz]

private theorem prefixEventProbability_eq_card (N : ℕ) (hN : 0 < N) (E : Set ℕ) :
    letI := Classical.propDecidable
    prefixEventProbability N E = ((Finset.Icc 1 N).filter (· ∈ E)).card / (N : ℝ) := by
  classical
  rw [prefixEventProbability_eq_prefixAverage N hN]
  simp only [prefixAverage, CoreSpec.prefixAverage, Set.indicator, Pi.one_apply,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- An affine reading on its divisibility gate injects into a fixed enlarged prefix. -/
private theorem affine_prefix_bound (J : ℕ → ℂ) (D N A : ℕ) (hN : 0 < N)
    (default : ℂ) (a c d : ℕ+) (b : ℤ) (hA : (c : ℕ) * ((a : ℕ) + b.natAbs) ≤ A)
    (hApos : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    prefixEventProbability N
        {n | ∃ f : ℕ → ℂ, (∀ m : ℕ, 0 < m → ‖f m‖ ≤ 1) ∧
          ε < ‖affineTruncationError default a c d b J f D n‖} ≤
      (A : ℝ) * prefixEventProbability (A * N) {m | ε < absoluteDivisorTail J D m} := by
  classical
  let E : Set ℕ := {n | ∃ f : ℕ → ℂ, (∀ m : ℕ, 0 < m → ‖f m‖ ≤ 1) ∧
    ε < ‖affineTruncationError default a c d b J f D n‖}
  let B : Set ℕ := {m | ε < absoluteDivisorTail J D m}
  let z (n : ℕ) : ℤ := (a : ℤ) * n + b
  let F (n : ℕ) : ℕ := (c : ℕ) * ((z n).toNat / (d : ℕ))
  have bad (n : ℕ) (hn : n ∈ E) :
      0 < z n ∧ (d : ℕ) ∣ (z n).toNat ∧ F n ∈ B := by
    obtain ⟨f, hf, herr⟩ := hn
    rw [affine_error_eq] at herr
    change ε < ‖if 0 < z n ∧ (d : ℕ) ∣ (z n).toNat then
      truncationError J f D (F n) else 0‖ at herr
    split at herr
    · rename_i hg
      exact ⟨hg.1, hg.2, herr.trans_le (norm_truncationError_le_absoluteDivisorTail J f D _ hf)⟩
    · exact ((by simpa using herr : ε < 0).not_gt hε).elim
  have hcard : ((Finset.Icc 1 N).filter (· ∈ E)).card ≤
      ((Finset.Icc 1 (A * N)).filter (· ∈ B)).card := by
    apply Finset.card_le_card_of_injOn F
    · intro n hn
      obtain ⟨hn, hE⟩ := Finset.mem_filter.mp hn
      obtain ⟨hz, hd, hB⟩ := bad n hE
      have hzn : 0 < (z n).toNat := by omega
      have hquot := Nat.div_pos (Nat.le_of_dvd hzn hd) d.pos
      have htoNat : (z n).toNat ≤ (a : ℕ) * N + b.natAbs := by
        rw [Int.toNat_le, Nat.cast_add, Nat.cast_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (by positivity)) Int.le_natAbs
      have hle : F n ≤ A * N := calc
        F n ≤ (c : ℕ) * ((a : ℕ) * N + b.natAbs) :=
          Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans htoNat)
        _ ≤ (c : ℕ) * (((a : ℕ) + b.natAbs) * N) := by
          rw [add_mul]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (by simpa only [mul_one] using Nat.mul_le_mul_left b.natAbs (show 1 ≤ N from hN)) _)
        _ ≤ A * N := by rw [← mul_assoc]; exact Nat.mul_le_mul_right N hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos c.pos hquot, hle⟩, hB⟩
    · intro n hn m hm heq
      have hg₁ := bad n (Finset.mem_filter.mp hn).2
      have hg₂ := bad m (Finset.mem_filter.mp hm).2
      have hquot := Nat.eq_of_mul_eq_mul_left c.pos heq
      have hzNat := congrArg (· * (d : ℕ)) hquot
      rw [Nat.div_mul_cancel hg₁.2.1, Nat.div_mul_cancel hg₂.2.1] at hzNat
      have hz : z n = z m := by omega
      have hmul : (a : ℤ) * (n : ℤ) = (a : ℤ) * (m : ℤ) := by
        simpa only [z, add_right_cancel_iff] using hz
      exact_mod_cast Int.eq_of_mul_eq_mul_left (by positivity : (a : ℤ) ≠ 0) hmul
  change prefixEventProbability N E ≤ (A : ℝ) * prefixEventProbability (A * N) B
  rw [prefixEventProbability_eq_card N hN, prefixEventProbability_eq_card _ (Nat.mul_pos hApos hN),
    Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (A : ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

private theorem uniformAffineTruncation_of_primeTailCriterion {J : ℕ → ℂ}
    (hJ : IsMultiplicative J) (h : PrimeTailCriterion J) : UniformAffineTruncation J := by
  intro k a c d b default ε hε δ hδ
  let A : ℕ := 1 + ∑ i : Fin k, (c i : ℕ) * ((a i : ℕ) + (b i).natAbs)
  have hA : 0 < A := by dsimp [A]; omega
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  let η : ℝ := δ / ((k : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D₀, hD₀⟩ := absolute_divisor_tail_uniform J hJ h ε hε (η / A) (by positivity)
  refine ⟨D₀, fun D hD N hN => ?_⟩
  let E (i : Fin k) : Set ℕ := {n | ∃ f : ℕ → ℂ, (∀ m : ℕ, 0 < m → ‖f m‖ ≤ 1) ∧
    ε < ‖affineTruncationError (default i) (a i) (c i) (d i) (b i) J f D n‖}
  have hp (i : Fin k) : prefixEventProbability N (E i) ≤ η := by
    have hAi : (c i : ℕ) * ((a i : ℕ) + (b i).natAbs) ≤ A :=
      (Finset.single_le_sum (f := fun j : Fin k => (c j : ℕ) * ((a j : ℕ) + (b j).natAbs))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    refine (affine_prefix_bound J D N A hN (default i) (a i) (c i) (d i) (b i) hAi hA hε).trans ?_
    have hbound := hD₀ D hD (A * N) (Nat.mul_pos hA hN)
    exact le_of_lt ((lt_div_iff₀' hAr).mp hbound)
  have hUnion : {n | ∃ i, n ∈ E i} = ⋃ i, E i := by ext n; simp
  change prefixEventProbability N {n | ∃ i, n ∈ E i} < δ
  rw [hUnion]
  calc
    prefixEventProbability N (⋃ i, E i) ≤ ∑ i, prefixEventProbability N (E i) := by
      simp only [prefixEventProbability, TailCriteriaSpec.prefixEventProbability, dite_eq_left hN]
      exact measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : Fin k, η := Finset.sum_le_sum fun i _ => hp i
    _ = (k : ℝ) * η := by simp
    _ < δ := by
      have hηeq : η * ((k : ℝ) + 1) = δ :=
        div_mul_cancel₀ _ (by positivity)
      linarith [hηeq]

theorem sharpUniformAffineTruncation : sharpUniformAffineTruncationStatement := by
  intro J hJ
  refine ⟨uniformAffineTruncation_of_primeTailCriterion hJ, ?_⟩
  intro h
  by_contra hn
  obtain ⟨f, _, _, γ, hγ, hlower⟩ := signedObstruction J hJ hn
  obtain ⟨D, hD⟩ := h 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) 1 zero_lt_one (γ / 2) (by positivity)
  let E : Set ℕ := {n | 1 < ‖truncationError J (fun m => (f m : ℂ)) D n‖}
  have hprob : ∀ N : ℕ, 0 < N → prefixEventProbability N E < γ / 2 := by
    intro N hN
    refine lt_of_le_of_lt (prefixEventProbability_mono N ?_) (hD D le_rfl N hN)
    intro n hn
    refine ⟨0, fun m => (f m : ℂ), fun m _ => by simp, ?_⟩
    rw [affine_error_eq]
    have hnpos : 0 < n := by
      by_contra! hz
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hz
      subst n
      have : (1 : ℝ) < 0 := by simpa [E, truncationError_eq_sum] using hn
      norm_num at this
    simpa [hnpos, E] using hn
  have hlim : limsup (fun N => prefixEventProbability N E) atTop ≤ γ / 2 := by
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop
      (fun N => prefixEventProbability_nonneg N E))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (hprob N hN).le
  have hγle := (hlower D).trans ((prefix_liminf_le_limsup E).trans hlim)
  linarith

theorem primeSquareExample : primeSquareExampleStatement := by
  let label (p k : ℕ) : ℂ := if k = 1 then 0 else (Real.exp ((p ^ k : ℕ) : ℝ) : ℂ)
  let J : ℕ → ℂ := primePowerProduct ∅ label
  obtain ⟨hmul, hpower⟩ := primePowerProduct_spec ∅ label
  have hp (p : ℕ) (h : p.Prime) : J p = 0 := by
    simpa [J, label] using hpower p 1 h (Finset.notMem_empty _) zero_lt_one
  have hpk (p k : ℕ) (h : p.Prime) (hk : 2 ≤ k) :
      J (p ^ k) = (Real.exp ((p ^ k : ℕ) : ℝ) : ℂ) := by
    change primePowerProduct ∅ label (p ^ k) = _
    rw [hpower p k h (Finset.notMem_empty _) (by omega : 0 < k)]
    exact ite_eq_right (by omega)
  have hc : PrimeTailCriterion J := by
    change Summable (fun p : Nat.Primes => min (1 : ℝ) ‖J (p : ℕ)‖ / (p : ℝ))
    have hzero : (fun p : Nat.Primes => min (1 : ℝ) ‖J (p : ℕ)‖ / (p : ℝ)) = 0 := by
      funext p
      simp [hp p p.prop]
    rw [hzero]
    exact summable_zero
  have hSquares : ¬ Summable (fun p : Nat.Primes => ‖J ((p : ℕ) ^ 2)‖ / ((p : ℝ) ^ 2)) := by
    intro hs
    apply Nat.Primes.not_summable_one_div
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hs
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
    rw [hpk _ 2 p.prop le_rfl, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Nat.cast_pow]
    apply (le_div_iff₀ (pow_pos hp0 2)).mpr
    calc
      1 / (p : ℝ) * (p : ℝ) ^ 2 ≤ 1 * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right ((div_le_one hp0).mpr hp1) (sq_nonneg _)
      _ ≤ Real.exp ((p : ℝ) ^ 2) := by
        have := Real.add_one_le_exp ((p : ℝ) ^ 2)
        linarith
  refine ⟨J, hmul, hp, hpk, hSquares, ?_, hc, uniformAffineTruncation_of_primeTailCriterion hmul hc⟩
  intro hs
  apply hSquares
  have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ) ^ 2) :=
    (Nat.pow_left_injective (by decide : 2 ≠ 0)).comp Subtype.val_injective
  have hsub := hs.comp_injective hinj
  change Summable (fun p : Nat.Primes => ‖J ((p : ℕ) ^ 2)‖ / (((p : ℕ) ^ 2 : ℕ) : ℝ))
    at hsub
  simpa only [Nat.cast_pow] using hsub

end

end ArithmeticShiftLaws
