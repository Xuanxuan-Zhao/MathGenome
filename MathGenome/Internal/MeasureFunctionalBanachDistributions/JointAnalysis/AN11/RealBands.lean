import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RealBands
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RealCouple
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Arrays
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.TestedBlockSums
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.RealBands
namespace JointAnalysis.AN11.RealBands

open private weighted_block_le_besov weighted_block_le_triebelLizorkin from
  MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.TestedBlockSums

private theorem component {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {r : InhomogeneousResolution d} {s : ℝ} {p q : ℝ≥0∞} {i : X →ₗ[ℂ] Tempered.Distribution d}
    (h : endpoint r s p q i) (hq : 1 ≤ q) (x : X) (j : ℕ) :
    dyadicWeight s j * eLpNorm (inhomogeneousBlockFun r j (i x)) p volume ≤ ‖x‖ₑ := by
  have hn := (zero_lt_one.trans_le hq).ne'
  rcases h with h | ⟨_,h⟩
  · rw [← h x]
    exact weighted_block_le_besov (fun n : ℕ => (n : ℤ)) s p q hn
      (fun n => inhomogeneousBlockFun r n (i x)) j
  · rw [← h x]
    exact weighted_block_le_triebelLizorkin (fun n : ℕ => (n : ℤ)) s p q hn
      (fun n => inhomogeneousBlockFun r n (i x)) j
      (FourierAN06.Scales.blockFun_temperate (r.symbol j) (i x)).1.continuous.aestronglyMeasurable

private theorem restrictSeq (v : ℕ → ℝ≥0∞) (u : ℤ → ℝ≥0∞) (q : ℝ≥0∞)
    (hq : 1 ≤ q) (h : ∀ j : ℕ, v j ≤ u j) :
    eLpNorm v q Measure.count ≤ eLpNorm u q Measure.count := by
  by_cases ht : q = ∞
  · subst q
    simp only [eLpNorm_exponent_top AEStronglyMeasurable.of_discrete,
      eLpNormEssSup_count, enorm_eq_self]
    exact iSup_le fun j => (h j).trans (le_iSup u j)
  have hn := (zero_lt_one.trans_le hq).ne'
  simp only [eLpNorm_eq_eLpNorm' hn ht AEStronglyMeasurable.of_discrete,
    eLpNorm'_eq_lintegral_enorm, enorm_eq_self, lintegral_count]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact (ENNReal.tsum_le_tsum fun j => ENNReal.rpow_le_rpow (h j) ENNReal.toReal_nonneg).trans
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.cast_injective (fun k : ℤ => u k ^ q.toReal))

theorem lower : lowerType := by
  intro d r a b θ p q₀ q₁ q _ _ _ hp h₀ h₁ hq X Y _ _ _ _ C hl hr f s u
  suffices h : ∀ j : ℕ, dyadicWeight s j * eLpNorm (inhomogeneousBlockFun r j f) p volume ≤ u j from
    ⟨h, restrictSeq _ u q hq h⟩
  intro j
  let t := grid (b-a) j
  have ht : 0 < t := by unfold t grid; positivity
  have w : dyadicWeight s j = ENNReal.ofReal t ^ (-θ) * dyadicWeight a j := by
    unfold dyadicWeight
    rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity)]
    unfold t grid s
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 2
    ring
  have z : dyadicWeight a j = ENNReal.ofReal t * dyadicWeight b j := by
    unfold dyadicWeight t grid
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 2
    ring
  rw [w, mul_assoc]
  apply mul_le_mul_right
  apply le_sInf
  rintro _ ⟨x,y,rfl,rfl⟩
  have e : inhomogeneousBlockFun r j (C.left x + C.right y) =
      inhomogeneousBlockFun r j (C.left x) + inhomogeneousBlockFun r j (C.right y) := by
    ext v
    simp [inhomogeneousBlockFun, blockFun, map_add]
  rw [e]
  refine (mul_le_mul_right (eLpNorm_add_le hp) _).trans ?_
  rw [mul_add]
  refine add_le_add (component hl h₀ x j) ?_
  rw [z, mul_assoc]
  exact mul_le_mul_right (component hr h₁ y j) _

open RealCouple Function

private theorem mass {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    ENNReal.ofReal ((b-1)/b) ≤ parameterMeasure (Ico x (b*x)) ∧
    parameterMeasure (Ico x (b*x)) ≤ ENNReal.ofReal (b-1) := by
  have bp : 0 < b := by linarith
  have sub : Ico x (b*x) ⊆ Ioi 0 := fun _ h => hx.trans_le h.1
  rw [parameterMeasure, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict_of_subset sub]
  have ev (y : ℝ) (hy : 0 < y) :
      (∫⁻ _ in Ico x (b*x), ENNReal.ofReal y⁻¹) = ENNReal.ofReal (y⁻¹ * (b*x-x)) := by
    rw [setLIntegral_const, Real.volume_Ico, ENNReal.ofReal_mul (by positivity)]
  constructor
  · rw [show (b-1)/b = (b*x)⁻¹ * (b*x-x) by field_simp, ← ev _ (by positivity)]
    exact setLIntegral_mono' measurableSet_Ico fun t ht =>
      ENNReal.ofReal_le_ofReal (inv_anti₀ (hx.trans_le ht.1) ht.2.le)
  · rw [show b-1 = x⁻¹ * (b*x-x) by field_simp, ← ev _ hx]
    exact setLIntegral_mono' measurableSet_Ico fun t ht =>
      ENNReal.ofReal_le_ofReal (inv_anti₀ hx ht.1)

private def band (b : ℝ) (n : ℤ) := Ico (b ^ n) (b * b ^ n)

private theorem cover {b : ℝ} (hb : 1 < b) : (⋃ n, band b n) = Ioi 0 := by
  have bp : 0 < b := by linarith
  ext t
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le (by positivity : 0 < b ^ n) hn.1
  · intro ht
    obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (show 0 < t from ht) hb
    rw [zpow_add₀ bp.ne', zpow_one, mul_comm] at hn
    exact ⟨n,hn⟩

private theorem splitIntegral {b : ℝ} (hb : 1 < b) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t, g t ∂parameterMeasure) =
      ∑' n : ℤ, ∫⁻ t in band b n, g t ∂parameterMeasure := by
  have bp : 0 < b := by linarith
  have hd : Pairwise (Disjoint on band b) := by
    have aux : ∀ m n : ℤ, m < n → Disjoint (band b m) (band b n) := by
      intro m n h
      apply Set.disjoint_left.mpr
      intro t ht hu
      have le := zpow_le_zpow_right₀ hb.le (show m+1 ≤ n by omega)
      rw [zpow_add₀ bp.ne', zpow_one, mul_comm] at le
      exact ht.2.not_ge (le.trans hu.1)
    intro m n h
    exact (lt_or_gt_of_ne h).elim (aux m n) fun he => (aux n m he).symm
  rw [← lintegral_iUnion (fun n => show MeasurableSet (band b n) from measurableSet_Ico) hd,
    cover hb, parameterMeasure, restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict
      measurableSet_Ioi, inter_self]

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem between (C : RealCouple ℂ V X Y) (f : V) {b x t θ : ℝ}
    (hb : 0 < b) (hx : 0 < x) (hθ : 0 < θ) (h : t ∈ Ico x (b*x)) :
    ENNReal.ofReal (b ^ (-θ)) * C.profile θ f x ≤ C.profile θ f t ∧
    C.profile θ f t ≤ ENNReal.ofReal (b ^ θ) * C.profile θ f (b*x) := by
  have ht := hx.trans_le h.1
  unfold profile
  simp only [ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_rpow_of_pos ht,
    ENNReal.ofReal_rpow_of_pos (mul_pos hb hx), ← mul_assoc]
  constructor
  · apply mul_le_mul' _ (C.monotone_K f h.1)
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hb.le hx.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht h.2.le (by linarith))
  · apply mul_le_mul' _ (C.monotone_K f h.2.le)
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hb.le hx.le, ← mul_assoc,
      ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero, one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx h.1 (by linarith))

private theorem bandEstimate (C : RealCouple ℂ V X Y) (f : V) {b θ r : ℝ}
    (hb : 1 < b) (hθ : 0 < θ) (hr : 0 < r) (n : ℤ) :
    let A := ENNReal.ofReal (b ^ (-θ)) ^ r * ENNReal.ofReal ((b-1)/b)
    let B := ENNReal.ofReal (b ^ θ) ^ r * ENNReal.ofReal (b-1)
    let I := ∫⁻ t in band b n, C.profile θ f t ^ r ∂parameterMeasure
    A * C.profile θ f (b^n) ^ r ≤ I ∧ I ≤ B * C.profile θ f (b^(n+1)) ^ r := by
  intro A B I
  have bp : 0 < b := by linarith
  have hx : 0 < b^n := by positivity
  have hm := mass hb hx
  have h (t) (ht : t ∈ band b n) := between C f bp hx hθ ht
  constructor
  · refine le_trans ?_ (setLIntegral_mono' (μ := parameterMeasure) (s := band b n)
      measurableSet_Ico (fun t ht => ENNReal.rpow_le_rpow (h t ht).1 hr.le))
    rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_right_comm]
    exact mul_le_mul_right hm.1 _
  · refine le_trans (setLIntegral_mono' (μ := parameterMeasure) (s := band b n)
      measurableSet_Ico (fun t ht => ENNReal.rpow_le_rpow (h t ht).2 hr.le)) ?_
    rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_right_comm,
      zpow_add₀ bp.ne', zpow_one, mul_comm (b^n)]
    exact mul_le_mul_left (mul_le_mul_right hm.2 _) _

private theorem grid_eq (D : ℝ) (n : ℤ) : grid D (-n) = ((2 : ℝ)^D)^n := by
  unfold grid
  rw [Int.cast_neg, neg_neg, mul_comm, Real.rpow_mul_intCast (by norm_num)]

private theorem summed (C : RealCouple ℂ V X Y) (f : V) {D θ r : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hr : 0 < r) :
    let b := (2 : ℝ)^D
    let A := ENNReal.ofReal (b ^ (-θ)) ^ r * ENNReal.ofReal ((b-1)/b)
    let B := ENNReal.ofReal (b ^ θ) ^ r * ENNReal.ofReal (b-1)
    let S := ∑' k : ℤ, C.profile θ f (grid D k) ^ r
    let I := ∫⁻ t, C.profile θ f t ^ r ∂parameterMeasure
    A * S ≤ I ∧ I ≤ B * S := by
  intro b A B S I
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hD
  have e : S = ∑' n : ℤ, C.profile θ f (b^n) ^ r := by
    unfold S
    rw [← (Equiv.neg ℤ).tsum_eq (fun k => C.profile θ f (grid D k) ^ r)]
    simp only [Equiv.neg_apply, grid_eq, b]
  have e' : S = ∑' n : ℤ, C.profile θ f (b^(n+1)) ^ r :=
    e.trans ((Equiv.addRight (1 : ℤ)).tsum_eq (fun n => C.profile θ f (b^n) ^ r)).symm
  unfold I
  rw [splitIntegral hb]
  constructor
  · rw [e, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => (bandEstimate C f hb hθ hr n).1
  · rw [e', ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => (bandEstimate C f hb hθ hr n).2

theorem comparison : comparisonType := by
  intro D θ q hD hθ _ hq
  let b := (2 : ℝ)^D
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hD
  have bp : 0 < b := by linarith
  by_cases ht : q = ∞
  · subst q
    refine ⟨1, ENNReal.ofReal (b^θ), zero_lt_one, ENNReal.one_lt_top,
      ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top, ?_⟩
    intro V X Y _ _ _ _ _ _ C f
    simp only [size, ite_true, eLpNorm_exponent_top AEStronglyMeasurable.of_discrete,
      eLpNormEssSup_count, enorm_eq_self, one_mul]
    constructor
    · exact iSup_le fun k => le_iSup₂_of_le (grid D k)
        (show grid D k ∈ Ioi 0 by change 0 < grid D k; unfold grid; positivity) le_rfl
    · refine iSup₂_le fun t ht => ?_
      rw [← cover hb, mem_iUnion] at ht
      obtain ⟨n,hn⟩ := ht
      refine (between C f bp (by positivity : 0 < b^n) hθ hn).2.trans ?_
      apply mul_le_mul_right
      apply le_iSup_of_le (-(n+1))
      rw [grid_eq, zpow_add₀ bp.ne', zpow_one, mul_comm (b^n)]
  have hn := (zero_lt_one.trans_le hq).ne'
  have hr := ENNReal.toReal_pos hn ht
  have hs : 0 ≤ 1 / q.toReal := by positivity
  let A := ENNReal.ofReal (b ^ (-θ)) ^ q.toReal * ENNReal.ofReal ((b-1)/b)
  let B := ENNReal.ofReal (b ^ θ) ^ q.toReal * ENNReal.ofReal (b-1)
  have hd : 0 < b-1 := sub_pos.mpr hb
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hA' : A < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr.le ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top
  have hB' : B < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr.le ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top
  refine ⟨A ^ (1/q.toReal), B ^ (1/q.toReal), ENNReal.rpow_pos hA hA'.ne,
    ENNReal.rpow_lt_top_of_nonneg hs hA'.ne, ENNReal.rpow_pos hB hB'.ne,
    ENNReal.rpow_lt_top_of_nonneg hs hB'.ne, ?_⟩
  intro V X Y _ _ _ _ _ _ C f
  simp only [size, ht, ite_false, eLpNorm_eq_eLpNorm' hn ht AEStronglyMeasurable.of_discrete,
    eLpNorm'_eq_lintegral_enorm, enorm_eq_self, lintegral_count,
    ← ENNReal.mul_rpow_of_nonneg _ _ hs]
  have h := summed C f hD hθ hr
  exact ⟨ENNReal.rpow_le_rpow h.1 hs, ENNReal.rpow_le_rpow h.2 hs⟩

end JointAnalysis.AN11.RealBands
