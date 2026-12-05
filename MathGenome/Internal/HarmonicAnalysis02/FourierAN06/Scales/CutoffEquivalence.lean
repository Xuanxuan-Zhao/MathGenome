import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.CutoffEquivalence
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open Specs.FourierAN06.Scales (cutoffKernel extendScales CutoffAssembly EquivalentDyadicNorms)
open Specs.FourierAN06.Scales.PeetreMaximal (scaledKernel frequencySupportIn)

noncomputable section

variable {d : ℕ}

local notation "dilate" => Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate

open private dilate_support from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction
open private annular_dilate_eventually_zero from MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms

private theorem cutoffKernel_dilate (a : CompactSymbol d) (j : ℤ) (x : Euclidean d) :
    cutoffKernel (dilate a j) x = scaledKernel j (cutoffKernel a) x := by
  let t : ℝ := (2 : ℝ) ^ j
  have ht : 0 < t := by dsimp [t]; positivity
  simp only [scaledKernel, cutoffKernel, AN06.Fourier.schwartzFourierInv_apply,
    AN06.Fourier.integralFourierInv_apply]
  change (∫ ξ, dilate a j ξ *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) ∂volume) =
    (t ^ d : ℝ) • ∫ ξ, a ξ *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot (t • x) ξ : ℝ)) ∂volume
  let f := fun ξ : Euclidean d => dilate a j ξ *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ))
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclidean d)) f t
    (hR := ht.le)
  have hf (ξ : Euclidean d) : f (t • ξ) =
      a ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot (t • x) ξ : ℝ)) := by
    change a (((2 : ℝ) ^ (-j)) • (t • ξ)) * _ = _
    rw [smul_smul, show (2 : ℝ) ^ (-j) = t⁻¹ from zpow_neg _ _,
      inv_mul_cancel₀ ht.ne', one_smul]
    congr 3
    simp [dot, real_inner_smul_left, real_inner_smul_right]
  simp only [Euclidean, finrank_euclideanSpace_fin, hf] at h
  change (∫ ξ, f ξ ∂volume) = _
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

private theorem symbol_dilate_add (a : CompactSymbol d) (j k : ℤ) :
    dilate (dilate a j) k = dilate a (j + k) := by
  have ht : (dilate (dilate a j) k).toFun = (dilate a (j + k)).toFun := by
    funext x
    change a (((2 : ℝ) ^ (-j)) • (((2 : ℝ) ^ (-k)) • x)) = _
    rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← neg_add]
    rfl
  generalize h₁ : dilate (dilate a j) k = A at ht ⊢
  generalize h₂ : dilate a (j + k) = B at ht ⊢
  cases A
  cases B
  cases ht
  rfl

private theorem fourier_frequencyTest (a : CompactSymbol d) (x y : Euclidean d) :
    schwartzFourier d (frequencyTest a x) y = cutoffKernel a (x - y) := by
  simp only [cutoffKernel, AN06.Fourier.schwartzFourier_apply, AN06.Fourier.schwartzFourierInv_apply,
    AN06.Fourier.integralFourier_apply, AN06.Fourier.integralFourierInv_apply]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [frequencyTest_apply, mul_comm (Complex.exp _) (a ξ), mul_assoc, ← Complex.exp_add]
  congr 2
  rw [show AN06.Fourier.dot ξ y = AN06.Fourier.dot y ξ from real_inner_comm _ _]
  simp only [AN06.Fourier.dot, dot, inner_sub_left, Complex.ofReal_sub]
  ring

private theorem tested_block_eq_convolution (a b : CompactSymbol d) (T : Tempered.Distribution d)
    (x : Euclidean d) :
    blockFun b (block a T) x =
      Specs.AN06.Convolution.convolution (cutoffKernel b : Euclidean d → ℂ) (blockFun a T) x := by
  let h := blockFun_temperate a T
  have ha := regularFunction_blockFun a T h
  change Tempered.fourier d (block a T) (frequencyTest b x) =
    ∫ y, cutoffKernel b y * blockFun a T (x - y) ∂volume
  rw [← ha, AN06.Fourier.Tempered.fourier_apply, AN06.Fourier.Tempered.regularFunction_apply]
  simp_rw [fourier_frequencyTest]
  simpa only [Function.comp_apply, sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => cutoffKernel b (x - y) * blockFun a T y) volume x).symm

private theorem tested_block_eq_zero (a b : CompactSymbol d) (T : Tempered.Distribution d)
    (x : Euclidean d)
    (h : Disjoint (tsupport (a : Euclidean d → ℂ)) (tsupport (b : Euclidean d → ℂ))) :
    blockFun b (block a T) x = 0 := by
  apply block_frequencySupported a T (frequencyTest b x)
  apply h.symm.mono_left
  apply closure_mono
  intro ξ hξ
  simp only [Function.mem_support] at hξ ⊢
  exact (mul_ne_zero_iff.mp hξ).2

/-- Uniform radial bounds give a single overlap band, including the low symbol
when its index is the least index of the system. -/
private theorem exists_overlap_band (I : Set ℤ) (a b : ℤ → CompactSymbol d)
    {c C : ℝ} (hc : 0 < c)
    (ha : ∀ j ∈ I, ∀ ξ ∈ tsupport (a j : Euclidean d → ℂ), ‖ξ‖ ≤ C * (2 : ℝ) ^ j)
    (hb : ∀ k ∈ I, ∀ ξ ∈ tsupport (b k : Euclidean d → ℂ), ‖ξ‖ ≤ C * (2 : ℝ) ^ k)
    (hla : ∀ j ∈ I, ∀ k ∈ I, k < j →
      ∀ ξ ∈ tsupport (a j : Euclidean d → ℂ), c * (2 : ℝ) ^ j ≤ ‖ξ‖)
    (hlb : ∀ k ∈ I, ∀ j ∈ I, j < k →
      ∀ ξ ∈ tsupport (b k : Euclidean d → ℂ), c * (2 : ℝ) ^ k ≤ ‖ξ‖) :
    ∃ N : ℕ, ∀ j k, j ∈ I → k ∈ I → j - k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
      Disjoint (tsupport (a j : Euclidean d → ℂ)) (tsupport (b k : Euclidean d → ℂ)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / c) (by norm_num : (1 : ℝ) < 2)
  have hsep (j k : ℤ) (h : (N : ℤ) ≤ j - k) : C * (2 : ℝ) ^ k < c * (2 : ℝ) ^ j := by
    have hz : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ (j - k) :=
      zpow_right_mono₀ (by norm_num) h
    rw [zpow_natCast] at hz
    have h' := (div_lt_iff₀ hc).1 (hN.trans_le hz)
    have hh := mul_lt_mul_of_pos_right h' (show 0 < (2 : ℝ) ^ k by positivity)
    rwa [mul_comm ((2 : ℝ) ^ (j - k)) c, mul_assoc, ← zpow_add₀ (by norm_num), sub_add_cancel] at hh
  refine ⟨N, fun j k hj hk h => Set.disjoint_left.mpr fun ξ hξa hξb => ?_⟩
  simp only [Finset.mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · exact (not_lt_of_ge ((hlb k hk j hj (by omega) ξ hξb).trans (ha j hj ξ hξa)))
      (hsep k j (by omega))
  · exact (not_lt_of_ge ((hla j hj k hk (by omega) ξ hξa).trans (hb k hk ξ hξb)))
      (hsep j k h.le)

private theorem bounded_profiles (base : Bool → CompactSymbol d) (pick : ℤ → Bool) (N : ℕ) :
    ∃ L : ℤ → ℤ → Schwartz d, ∃ B : ℕ → ℕ → ℝ≥0,
      MixedKernelBounds.profilesBoundedBy L B ∧
      ∀ k : ℤ, ∀ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        scaledKernel (k + r) (L k r) =
          (cutoffKernel (dilate (base (pick k)) k) : Euclidean d → ℂ) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let P (i : Bool) (r : ℤ) := cutoffKernel (dilate (base i) (-r))
  let L (k r : ℤ) : Schwartz d := if r ∈ S then P (pick k) r else 0
  let B (m n : ℕ) : ℝ≥0 := ∑ i : Bool, ∑ r ∈ S, (SchwartzMap.seminorm ℝ m n (P i r)).toNNReal
  refine ⟨L, B, ?_, ?_⟩
  · intro m n k r
    by_cases hr : r ∈ S
    · rw [show L k r = P (pick k) r from ite_eq_left hr]
      have h : (SchwartzMap.seminorm ℝ m n (P (pick k) r)).toNNReal ≤ B m n :=
        calc
          _ ≤ ∑ l ∈ S, (SchwartzMap.seminorm ℝ m n (P (pick k) l)).toNNReal :=
            Finset.single_le_sum (fun _ _ => zero_le) hr
          _ ≤ B m n :=
            Finset.single_le_sum (f := fun i : Bool =>
              ∑ l ∈ S, (SchwartzMap.seminorm ℝ m n (P i l)).toNNReal)
              (fun _ _ => zero_le) (Finset.mem_univ (pick k))
      exact (Real.le_coe_toNNReal _).trans (show _ ≤ ((B m n : ℝ≥0) : ℝ) by exact_mod_cast h)
    · rw [show L k r = 0 from ite_eq_right hr, map_zero]
      exact NNReal.coe_nonneg _
  · intro k r hr
    rw [show L k r = P (pick k) r from ite_eq_left hr]
    funext x
    change scaledKernel (k + r) (cutoffKernel (dilate (base (pick k)) (-r))) x = _
    rw [← cutoffKernel_dilate, symbol_dilate_add, show -r + (k + r) = k by omega]

open scoped Classical in
private theorem assemble_cutoff {X : Type*} (I : Set ℤ) (a b : ℤ → CompactSymbol d)
    (g u : X → ℤ → Euclidean d → ℂ) (base : Bool → CompactSymbol d) (pick : ℤ → Bool)
    (hbase : ∀ k ∈ I, b k = dilate (base (pick k)) k)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ha : ∀ j ∈ I, ∀ ξ ∈ tsupport (a j : Euclidean d → ℂ), ‖ξ‖ ≤ C * (2 : ℝ) ^ j)
    (hb : ∀ k ∈ I, ∀ ξ ∈ tsupport (b k : Euclidean d → ℂ), ‖ξ‖ ≤ C * (2 : ℝ) ^ k)
    (hla : ∀ j ∈ I, ∀ k ∈ I, k < j →
      ∀ ξ ∈ tsupport (a j : Euclidean d → ℂ), c * (2 : ℝ) ^ j ≤ ‖ξ‖)
    (hlb : ∀ k ∈ I, ∀ j ∈ I, j < k →
      ∀ ξ ∈ tsupport (b k : Euclidean d → ℂ), c * (2 : ℝ) ^ k ≤ ‖ξ‖)
    (hu : ∀ T k, k ∉ I → u T k = 0)
    (hsum : ∀ T, ∃ F : Tempered.Distribution d,
      (∀ j, g T j = if j ∈ I then blockFun (a j) F else 0) ∧
      ∀ k ∈ I, ∀ x, HasSum (fun j : ℤ =>
        if j ∈ I then blockFun (b k) (block (a j) F) x else 0) (u T k x)) :
    CutoffAssembly I a b g u := by
  classical
  obtain ⟨N, hN⟩ := exists_overlap_band I a b hc ha hb hla hlb
  obtain ⟨L, B, hB, hL⟩ := bounded_profiles base pick N
  have hkernel k (hk : k ∈ I) r (hr : r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
      scaledKernel (k + r) (L k r) = (cutoffKernel (b k) : Euclidean d → ℂ) := by
    rw [hbase k hk]
    exact hL k r hr
  refine ⟨N, C, L, B, hC, hB, ?_, hN, hkernel, ?_⟩
  · intro j hj ξ hξ
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha j hj ξ hξ
  · intro T
    obtain ⟨F, hF, hsum⟩ := hsum T
    funext k x
    simp only [Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution]
    by_cases hk : k ∈ I
    · rw [ite_eq_left hk]
      let f := fun j : ℤ => if j ∈ I then blockFun (b k) (block (a j) F) x else 0
      have hs : HasSum f (u T k x) :=
        hsum k hk x
      have hz (r : ℤ) (hr : r ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
          f (k + r) = 0 := by
        dsimp only [f]
        split_ifs with hj
        · exact tested_block_eq_zero _ _ _ _
            (hN (k + r) k hj hk (by rwa [show k + r - k = r by omega]))
        · rfl
      refine (((Equiv.addLeft k).hasSum_iff.mpr hs).unique
        (hasSum_sum_of_ne_finset_zero hz)).trans ?_
      apply Finset.sum_congr rfl
      intro r hr
      rw [hkernel k hk r hr, hF]
      change f (k + r) = _
      dsimp only [f]
      split_ifs with hj
      · exact tested_block_eq_convolution _ _ _ _
      · simp [Specs.AN06.Convolution.convolution]
    · rw [ite_eq_right hk, hu T k hk]

private theorem test_inhomogeneous_reconstruction (a : InhomogeneousResolution d)
    (b : CompactSymbol d) (T : Tempered.Distribution d) (x : Euclidean d) :
    HasSum (fun j : ℤ => if 0 ≤ j then blockFun b (block (InhomogeneousResolution.symbol a j.toNat) T) x else 0)
      (blockFun b T x) := by
  let v := schwartzFourier d (frequencyTest b x)
  let e := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ v
  have h := (inhomogeneous_reconstruction a T).map e e.continuous
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := fun _ _ h => Int.ofNat_inj.mp h
  have heq : (fun j : ℤ => if 0 ≤ j then blockFun b (block (InhomogeneousResolution.symbol a j.toNat) T) x else 0) =
      Function.extend (fun n : ℕ => (n : ℤ)) (fun n => e (inhomogeneousBlock a n T)) 0 := by
    funext j
    by_cases hj : 0 ≤ j
    · rw [ite_eq_left hj, ← Int.toNat_of_nonneg hj,
        hi.extend_apply]
      simp only [Int.toNat_natCast]
      rfl
    · rw [ite_eq_right hj, Function.extend_apply']
      · rfl
      · exact fun ⟨n, hn⟩ => hj (hn ▸ Int.natCast_nonneg n)
  rw [heq, hasSum_extend_zero hi]
  exact h

private theorem test_homogeneous_reconstruction (a : HomogeneousResolution d)
    (b : AnnularSymbol d) (k : ℤ) (T : Tempered.Distribution d) (x : Euclidean d) :
    HasSum (fun j : ℤ => blockFun (dilate b.toCompactSymbol k)
        (block (dilate a.annular.toCompactSymbol j) T) x)
      (blockFun (dilate b.toCompactSymbol k) T x) := by
  let Q : PolynomialQuotient d := (polynomials d).mkQ T
  let v := frequencyTest (dilate b.toCompactSymbol k) x
  have hv : (v : Euclidean d → ℂ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [annular_dilate_eventually_zero b k] with ξ hξ
    change frequencyTest (dilate b.toCompactSymbol k) x ξ = 0
    rw [frequencyTest_apply, show dilate b.toCompactSymbol k ξ = 0 from hξ, mul_zero]
  let w : momentTests d :=
    ⟨schwartzFourier d v, Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero v hv⟩
  obtain ⟨e, he, _⟩ := polynomialQuotient_identification.{0} d
  let ev := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ w
  have h := ((homogeneous_reconstruction a Q).map e e.continuous).map ev ev.continuous
  change HasSum (fun j => e ((polynomials d).mkQ (homogeneousBlock a j Q)) w)
    (e ((polynomials d).mkQ T) w) at h
  simp only [he, homogeneousBlock, Q] at h
  exact h

private theorem inhomogeneous_symbol_dilate (a : InhomogeneousResolution d) {j : ℤ} (hj : 0 < j) :
    InhomogeneousResolution.symbol a j.toNat = dilate a.annular.toCompactSymbol j := by
  cases hn : j.toNat with
  | zero => omega
  | succ n =>
    change dilate a.annular.toCompactSymbol ((n : ℤ) + 1) = _
    congr 1
    omega

private theorem dilate_zero (a : CompactSymbol d) : dilate a 0 = a := by
  have h : (dilate a 0).toFun = a.toFun := by
    funext x
    change a (((2 : ℝ) ^ (-(0 : ℤ))) • x) = a x
    simp
  generalize hb : dilate a 0 = b at h ⊢
  cases a
  cases b
  cases h
  rfl

private theorem inhomogeneous_radial_bounds (a : InhomogeneousResolution d) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j : ℤ, 0 ≤ j → ∀ ξ ∈ tsupport (InhomogeneousResolution.symbol a j.toNat : Euclidean d → ℂ),
        ‖ξ‖ ≤ C * (2 : ℝ) ^ j) ∧
      ∀ j : ℤ, 0 < j → ∀ ξ ∈ tsupport (InhomogeneousResolution.symbol a j.toNat : Euclidean d → ℂ),
        a.annular.innerRadius * (2 : ℝ) ^ j ≤ ‖ξ‖ := by
  obtain ⟨R, hR⟩ := a.low.compactSupport.isCompact.isBounded.subset_closedBall (0 : Euclidean d)
  let C := max R a.annular.outerRadius
  refine ⟨C, a.annular.innerRadius_pos.trans_le (a.annular.innerRadius_le_outerRadius.trans
      (le_max_right _ _)), ?_, ?_⟩
  · intro j hj ξ hξ
    rcases eq_or_lt_of_le hj with he | hj
    · subst j
      simp only [zpow_zero, mul_one]
      have hh := hR hξ
      exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using hh : ‖ξ‖ ≤ R).trans
        (le_max_left _ _)
    · rw [inhomogeneous_symbol_dilate a hj] at hξ
      exact (dilate_support a.annular j hξ).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro j hj ξ hξ
    rw [inhomogeneous_symbol_dilate a hj] at hξ
    exact (dilate_support a.annular j hξ).1

theorem inhomogeneousCutoffAssembly : Specs.FourierAN06.Scales.inhomogeneousCutoffAssemblyType := by
  intro d a b
  obtain ⟨Ca, hCa, ha, hla⟩ := inhomogeneous_radial_bounds a
  obtain ⟨Cb, hCb, hb, hlb⟩ := inhomogeneous_radial_bounds b
  let base : Bool → CompactSymbol d := fun low => if low then b.low else b.annular.toCompactSymbol
  let pick : ℤ → Bool := fun k => decide (k = 0)
  refine assemble_cutoff _ _ _ _ _ base pick ?_
    (c := min a.annular.innerRadius b.annular.innerRadius) (C := max Ca Cb)
    (lt_min a.annular.innerRadius_pos b.annular.innerRadius_pos)
    (hCa.trans_le (le_max_left _ _)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    change 0 ≤ k at hk
    rcases eq_or_lt_of_le hk with h | h
    · subst k
      exact (dilate_zero b.low).symm
    · simpa [base, pick, h.ne'] using inhomogeneous_symbol_dilate b h
  · intro j hj ξ hξ
    exact (ha j hj ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro k hk ξ hξ
    exact (hb k hk ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro j hj k hk hkj ξ hξ
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hla j (lt_of_le_of_lt hk hkj) ξ hξ)
  · intro k hk j hj hjk ξ hξ
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (hlb k (lt_of_le_of_lt hj hjk) ξ hξ)
  · intro T k hk
    exact ite_eq_right hk
  · intro T
    refine ⟨T, ?_, ?_⟩
    · intro j
      simp only [extendScales, mem_Ici]
      rfl
    · intro k hk x
      change 0 ≤ k at hk
      simpa only [extendScales, mem_Ici, ite_eq_left hk,
        Specs.FourierAN06.Scales.inhomogeneousBlockFun] using
        test_inhomogeneous_reconstruction a (InhomogeneousResolution.symbol b k.toNat) T x

theorem homogeneousCutoffAssembly : Specs.FourierAN06.Scales.homogeneousCutoffAssemblyType := by
  intro d a b
  let C := max a.annular.outerRadius b.annular.outerRadius
  refine assemble_cutoff _ _ _ _ _ (fun _ => b.annular.toCompactSymbol) (fun _ => false)
    (fun _ _ => rfl) (c := min a.annular.innerRadius b.annular.innerRadius) (C := C)
    (lt_min a.annular.innerRadius_pos b.annular.innerRadius_pos)
    (a.annular.innerRadius_pos.trans_le
      (a.annular.innerRadius_le_outerRadius.trans (le_max_left _ _))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j _ ξ hξ
    exact (dilate_support a.annular j hξ).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro k _ ξ hξ
    exact (dilate_support b.annular k hξ).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro j _ k _ _ ξ hξ
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (dilate_support a.annular j hξ).1
  · intro k _ j _ _ ξ hξ
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (dilate_support b.annular k hξ).1
  · simp
  · intro Q
    obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
    refine ⟨T, ?_, ?_⟩
    · intro j
      simp only [mem_univ, ite_true]
      exact annularBlockFun_mk a.annular j T
    · intro k _ x
      simpa only [mem_univ, ite_true, Specs.FourierAN06.Scales.homogeneousBlockFun,
        show (Specs.FourierAN06.Scales.annularBlockFun b.annular k) (Submodule.Quotient.mk T) =
          blockFun (dilate b.annular.toCompactSymbol k) T from annularBlockFun_mk b.annular k T]
        using test_homogeneous_reconstruction a b.annular k T x

private def natScaleEquiv : ℕ ≃ (Ici (0 : ℤ) : Set ℤ) where
  toFun j := ⟨(j : ℤ), Int.natCast_nonneg j⟩
  invFun j := (j : ℤ).toNat
  left_inv := Int.toNat_natCast
  right_inv j := Subtype.ext (Int.toNat_of_nonneg j.property)

private theorem natScaleEquiv_preserves_count :
    MeasurePreserving natScaleEquiv Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, ← Measure.count_injective_image natScaleEquiv.injective]
  rw [natScaleEquiv.image_preimage s]

private theorem count_extendScales (f : ℤ → ℝ≥0∞) (hf : ∀ j < 0, f j = 0)
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm f q Measure.count = eLpNorm (fun j : ℕ => f j) q Measure.count := by
  rw [MixedKernelBounds.eLpNorm_count_eq_subtype (I := Ici 0)
    (fun j hj => hf j (lt_of_not_ge hj)) hq]
  let g : (Ici (0 : ℤ) : Set ℤ) → ℝ≥0∞ := fun j => f j
  change eLpNorm g q Measure.count = eLpNorm (g ∘ natScaleEquiv) q Measure.count
  exact (eLpNorm_comp_measurePreserving (p := q) (g := g)
    (measurable_of_countable g).aestronglyMeasurable natScaleEquiv_preserves_count).symm

private theorem inhomogeneous_besov_eq_array (a : InhomogeneousResolution d) (s : ℝ)
    (p q : ℝ≥0∞) (hq : q ≠ 0) (T : Tempered.Distribution d) :
    inhomogeneousBesovNorm a s p q T = MixedKernelBounds.besovNorm p q s
      (extendScales (fun j => inhomogeneousBlockFun a j T)) := by
  unfold MixedKernelBounds.besovNorm Specs.FourierAN06.Scales.MixedKernelBounds.besovNorm
  rw [count_extendScales _ (fun j hj => by simp [extendScales, hj.not_ge]) hq]
  rfl

private theorem inhomogeneous_triebelLizorkin_eq_array (a : InhomogeneousResolution d) (s : ℝ)
    (p q : ℝ≥0∞) (hq : q ≠ 0) (T : Tempered.Distribution d) :
    inhomogeneousTriebelLizorkinNorm a s p q T = MixedKernelBounds.triebelLizorkinNorm p q s
      (extendScales (fun j => inhomogeneousBlockFun a j T)) := by
  unfold inhomogeneousTriebelLizorkinNorm Specs.FourierAN06.Scales.inhomogeneousTriebelLizorkinNorm
    Specs.FourierAN06.Scales.triebelLizorkinExpression MixedKernelBounds.triebelLizorkinNorm
    Specs.FourierAN06.Scales.MixedKernelBounds.triebelLizorkinNorm
  congr 1
  funext x
  rw [count_extendScales _ (fun j hj => by simp [extendScales, hj.not_ge]) hq]
  rfl

private theorem lp_distribution_eq_regular {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Euclidean d → ℂ}
    (hf : MemLp f p volume) (hg : f.HasTemperateGrowth) :
    Tempered.regularLp (hf.toLp f) = Tempered.regularFunction hg := by
  apply (AN06.Fourier.Tempered.regularLp_eq_iff _ _).mpr
  intro v
  rw [AN06.Fourier.Tempered.regularFunction_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private theorem cutoff_array_smooth {X : Type*} {I : Set ℤ} {a : ℤ → CompactSymbol d}
    {g : X → ℤ → Euclidean d → ℂ}
    (hoff : ∀ T, ∀ j ∉ I, g T j = 0)
    (hrep : ∀ T, ∃ U : Tempered.Distribution d, ∀ j ∈ I, g T j = blockFun (a j) U)
    (T : X) (j : ℤ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (g T j) := by
  by_cases hj : j ∈ I
  · obtain ⟨U, hU⟩ := hrep T
    rw [hU j hj]
    exact (blockFun_temperate (a j) U).1
  · rw [hoff T j hj]
    exact contDiff_const

private theorem cutoff_array_frequency {X : Type*} {I : Set ℤ} {a : ℤ → CompactSymbol d}
    {g : X → ℤ → Euclidean d → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hoff : ∀ T, ∀ j ∉ I, g T j = 0)
    (hrep : ∀ T, ∃ U : Tempered.Distribution d, ∀ j ∈ I, g T j = blockFun (a j) U)
    {C : ℝ} (hsupport : ∀ j ∈ I, tsupport (a j : Euclidean d → ℂ) ⊆
      Metric.closedBall 0 (C * (2 : ℝ) ^ j))
    (T : X) (j : ℤ) (hg : MemLp (g T j) p volume) :
    frequencySupportIn (hg.toLp (g T j)) (C * (2 : ℝ) ^ j) := by
  by_cases hj : j ∈ I
  · obtain ⟨U, hU⟩ := hrep T
    have htemp : (g T j).HasTemperateGrowth := (hU j hj) ▸ blockFun_temperate (a j) U
    have hreg : Tempered.regularFunction htemp = block (a j) U := by
      simpa only [hU j hj] using regularFunction_blockFun (a j) U (blockFun_temperate (a j) U)
    intro v hv
    change Tempered.fourier d (Tempered.regularLp (hg.toLp (g T j))) v = 0
    rw [lp_distribution_eq_regular hg htemp, hreg]
    apply block_frequencySupported (a j) U v
    exact Set.disjoint_left.mpr fun ξ hξv hξa => hv hξv (hsupport j hj hξa)
  · have hzero : Tempered.regularLp (hg.toLp (g T j)) = 0 := by
      apply (AN06.Fourier.Tempered.regularLp_eq_iff _ _).mpr
      intro v
      have htemp : (g T j).HasTemperateGrowth := by
        rw [hoff T j hj]
        exact Function.HasTemperateGrowth.const 0
      calc
        _ = Tempered.regularLp (hg.toLp (g T j)) v :=
          (AN06.Fourier.Tempered.regularLp_apply _ _).symm
        _ = (0 : Tempered.Distribution d) v := by
          rw [lp_distribution_eq_regular hg htemp, AN06.Fourier.Tempered.regularFunction_apply]
          simp [hoff T j hj]
    intro v _
    change Tempered.fourier d (Tempered.regularLp (hg.toLp (g T j))) v = 0
    rw [hzero, map_zero]
    rfl

private theorem besov_cutoff_le {X : Type*} {I : Set ℤ} {a b : ℤ → CompactSymbol d}
    {g u : X → ℤ → Euclidean d → ℂ} (hd : 0 < d) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (h : CutoffAssembly I a b g u)
    (hoff : ∀ T, ∀ j ∉ I, g T j = 0) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ T, MixedKernelBounds.besovNorm p q s (u T) ≤
      (A : ℝ≥0∞) * MixedKernelBounds.besovNorm p q s (g T) := by
  obtain ⟨N, C, L, B, hC, hB, _, _, _, hband⟩ := h
  obtain ⟨A, hA, hest⟩ := MixedKernelBounds.besovEstimate d hd s N p q hp hq B
  refine ⟨A, hA, fun T => ?_⟩
  by_cases hfin : MixedKernelBounds.besovNorm p q s (g T) < ⊤
  · rw [hband T]
    exact hest I L (g T) hB (hoff T)
      (MixedKernelBounds.memLp_of_besovNorm_lt_top (zero_lt_one.trans_le hq).ne' hfin)
  · rw [le_antisymm le_top (not_lt.mp hfin), ENNReal.mul_top (by exact_mod_cast hA.ne')]
    exact le_top

private theorem triebelLizorkin_cutoff_le {X : Type*} {I : Set ℤ} {a b : ℤ → CompactSymbol d}
    {g u : X → ℤ → Euclidean d → ℂ} (hd : 0 < d) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p < ⊤) (hq : 1 ≤ q) (h : CutoffAssembly I a b g u)
    (hoff : ∀ T, ∀ j ∉ I, g T j = 0)
    (hrep : ∀ T, ∃ U : Tempered.Distribution d, ∀ j ∈ I, g T j = blockFun (a j) U) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ T, MixedKernelBounds.triebelLizorkinNorm p q s (u T) ≤
      (A : ℝ≥0∞) * MixedKernelBounds.triebelLizorkinNorm p q s (g T) := by
  obtain ⟨N, C, L, B, hC, hB, hsupport, _, _, hband⟩ := h
  obtain ⟨A, hA, hest⟩ := MixedKernelBounds.triebelLizorkinEstimate d hd s C hC N p q hpt hq B
  refine ⟨A, hA, fun T => ?_⟩
  by_cases hfin : MixedKernelBounds.triebelLizorkinNorm p q s (g T) < ⊤
  · have hsmooth := cutoff_array_smooth hoff hrep T
    have hg (j : ℤ) : MemLp (g T j) p volume :=
      MixedKernelBounds.memLp_of_triebelLizorkinNorm_lt_top (zero_lt_one.trans_le hq).ne'
        hfin j (hsmooth j).continuous.aestronglyMeasurable
    rw [hband T]
    exact hest I L (g T) hB (hoff T) hsmooth hg
      (fun j => cutoff_array_frequency hoff hrep hsupport T j (hg j))
  · rw [le_antisymm le_top (not_lt.mp hfin), ENNReal.mul_top (by exact_mod_cast hA.ne')]
    exact le_top

private theorem equivalent_of_cutoff_bounds {X : Type*} {f g : X → ℝ≥0∞}
    (hfg : ∃ A : ℝ≥0, 0 < A ∧ ∀ T, g T ≤ (A : ℝ≥0∞) * f T)
    (hgf : ∃ B : ℝ≥0, 0 < B ∧ ∀ T, f T ≤ (B : ℝ≥0∞) * g T) : EquivalentDyadicNorms f g := by
  obtain ⟨A, hA, h₁⟩ := hfg
  obtain ⟨B, hB, h₂⟩ := hgf
  exact ⟨A, B, hA, hB, fun T => ⟨h₁ T, h₂ T⟩⟩

private theorem extension_off_nonnegative {X : Type*} (g : X → ℕ → Euclidean d → ℂ)
    (T : X) (j : ℤ) (hj : j ∉ Ici (0 : ℤ)) : extendScales (g T) j = 0 := ite_eq_right hj

private theorem inhomogeneous_array_rep (a : InhomogeneousResolution d) (T : Tempered.Distribution d) :
    ∃ U : Tempered.Distribution d, ∀ j ∈ Ici (0 : ℤ),
      extendScales (fun n => inhomogeneousBlockFun a n T) j =
        blockFun (InhomogeneousResolution.symbol a j.toNat) U := by
  exact ⟨T, fun _ hj => ite_eq_left hj⟩

private theorem homogeneous_array_rep (a : HomogeneousResolution d) (Q : PolynomialQuotient d) :
    ∃ U : Tempered.Distribution d, ∀ j ∈ (univ : Set ℤ),
      homogeneousBlockFun a j Q = blockFun (dilate a.annular.toCompactSymbol j) U := by
  obtain ⟨U, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
  exact ⟨U, fun j _ => annularBlockFun_mk a.annular j U⟩

theorem inhomogeneousBesovCutoffEquivalence :
    Specs.FourierAN06.Scales.inhomogeneousBesovCutoffEquivalenceType := by
  intro d hd a b s p q hp hq
  have eqnorm (r : InhomogeneousResolution d) :=
    inhomogeneous_besov_eq_array r s p q (zero_lt_one.trans_le hq).ne'
  have hle (r t : InhomogeneousResolution d) :
      ∃ A : ℝ≥0, 0 < A ∧ ∀ T, inhomogeneousBesovNorm t s p q T ≤
        (A : ℝ≥0∞) * inhomogeneousBesovNorm r s p q T := by
    obtain ⟨A, hA, h⟩ := besov_cutoff_le hd s hp hq (inhomogeneousCutoffAssembly r t)
      (extension_off_nonnegative (fun T j => inhomogeneousBlockFun r j T))
    exact ⟨A, hA, fun T => by rw [eqnorm t T, eqnorm r T]; exact h T⟩
  exact equivalent_of_cutoff_bounds (hle a b) (hle b a)

theorem homogeneousBesovCutoffEquivalence :
    Specs.FourierAN06.Scales.homogeneousBesovCutoffEquivalenceType := by
  intro d hd a b s p q hp hq
  have hle (r t : HomogeneousResolution d) :
      ∃ A : ℝ≥0, 0 < A ∧ ∀ T, homogeneousBesovNorm t s p q T ≤
        (A : ℝ≥0∞) * homogeneousBesovNorm r s p q T :=
    besov_cutoff_le hd s hp hq (homogeneousCutoffAssembly r t) (by simp)
  exact equivalent_of_cutoff_bounds (hle a b) (hle b a)

theorem inhomogeneousTriebelLizorkinCutoffEquivalence :
    Specs.FourierAN06.Scales.inhomogeneousTriebelLizorkinCutoffEquivalenceType := by
  intro d hd a b s p q hp hpt hq
  let : Fact (1 ≤ p) := ⟨hp⟩
  have eqnorm (r : InhomogeneousResolution d) :=
    inhomogeneous_triebelLizorkin_eq_array r s p q (zero_lt_one.trans_le hq).ne'
  have hle (r t : InhomogeneousResolution d) :
      ∃ A : ℝ≥0, 0 < A ∧ ∀ T, inhomogeneousTriebelLizorkinNorm t s p q T ≤
        (A : ℝ≥0∞) * inhomogeneousTriebelLizorkinNorm r s p q T := by
    obtain ⟨A, hA, h⟩ := triebelLizorkin_cutoff_le hd s hpt hq (inhomogeneousCutoffAssembly r t)
      (extension_off_nonnegative (fun T j => inhomogeneousBlockFun r j T))
      (inhomogeneous_array_rep r)
    exact ⟨A, hA, fun T => by rw [eqnorm t T, eqnorm r T]; exact h T⟩
  exact equivalent_of_cutoff_bounds (hle a b) (hle b a)

theorem homogeneousTriebelLizorkinCutoffEquivalence :
    Specs.FourierAN06.Scales.homogeneousTriebelLizorkinCutoffEquivalenceType := by
  intro d hd a b s p q hp hpt hq
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hle (r t : HomogeneousResolution d) :
      ∃ A : ℝ≥0, 0 < A ∧ ∀ T, homogeneousTriebelLizorkinNorm t s p q T ≤
        (A : ℝ≥0∞) * homogeneousTriebelLizorkinNorm r s p q T :=
    triebelLizorkin_cutoff_le hd s hpt hq (homogeneousCutoffAssembly r t) (by simp)
      (homogeneous_array_rep r)
  exact equivalent_of_cutoff_bounds (hle a b) (hle b a)

/-- The finite-norm subsets in the common ambient vector space coincide. -/
theorem equivalentDyadicNorms_finite_sets {X : Type*} {f g : X → ℝ≥0∞}
    (h : EquivalentDyadicNorms f g) : {T | f T < ⊤} = {T | g T < ⊤} := by
  obtain ⟨A, B, _, _, h⟩ := h
  ext T
  exact ⟨fun hT => (h T).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hT),
    fun hT => (h T).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hT)⟩

end

end FourierAN06.Scales
