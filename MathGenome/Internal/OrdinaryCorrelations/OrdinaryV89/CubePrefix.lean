import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubePrefix
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm
import Mathlib.Algebra.BigOperators.Intervals

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

open LocalUniformity (finiteAverage)
open LocalUniformity.CubeSpec
open AffineCubeCounts

noncomputable section

private theorem prefixIndices_nat (N : ℕ) :
    prefixIndices (N : ℝ) = Finset.Icc 1 N := by
  simp [prefixIndices, LocalUniformity.initialSegment]

private theorem sum_prefix_shift (f : ArithmeticSequence) (N k : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f (n + k) =
      (∑ n ∈ Finset.Icc 1 (N + k), f n) - ∑ n ∈ Finset.Icc 1 k, f n := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_add', add_right_comm,
    eq_sub_iff_add_eq, add_comm]
  simpa only [← Finset.Ico_add_one_right_eq_Icc, add_comm 1 k] using
    (Finset.sum_Ico_consecutive f (m := 1) (n := k + 1) (k := N + k + 1)
      (by omega) (by omega))

-- The shifted sum is the longer prefix with a fixed initial sum removed.
private theorem tendsto_prefix_shift (f : ArithmeticSequence) (k : ℕ)
    (hf : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) f) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => f (n + k))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).ofReal
  have hratio : Tendsto (fun N : ℕ => 1 + (k : ℂ) * (N : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul (k : ℂ))
  have hlimit := ((hf.comp (tendsto_add_atTop_nat k)).mul hratio).sub
    (hinv.const_mul (∑ n ∈ Finset.Icc 1 k, f n))
  simp only [zero_mul, mul_zero, sub_zero] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNk0 : (N : ℂ) + k ≠ 0 := by
    exact_mod_cast (by omega : N + k ≠ 0)
  simp only [Function.comp_apply, prefixAverage, prefixIndices_nat, Complex.ofReal_natCast,
    sum_prefix_shift, Nat.cast_add]
  field_simp

-- The numerator uses the same terms at a real cutoff and at its floor.
private theorem tendsto_prefix_real (f : ArithmeticSequence)
    (hf : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) f) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => prefixAverage X f) atTop (𝓝 0) := by
  have hfloor := hf.comp (tendsto_nat_floor_atTop (α := ℝ))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hfloor ε hε, eventually_ge_atTop (1 : ℝ)]
    with X hX hge
  have hpos : 0 < (⌊X⌋₊ : ℝ) := by
    exact_mod_cast (Nat.floor_pos.mpr hge)
  have hcut : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  simp only [Function.comp_apply, dist_zero_right, prefixAverage, prefixIndices_nat, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos.le,
    abs_of_nonneg (show 0 ≤ X by linarith)] at hX ⊢
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hpos hcut).trans_lt hX

private def translatedCorner {s : ℕ} (b : ArithmeticSequence) (c : CubeTuple s) :
    ArithmeticSequence :=
  fun n => cornerProduct (fun _ => zeroExtend b) ((n : ℤ) + c.1) c.2

private theorem tendsto_translatedCorner {s m : ℕ} {b : ArithmeticSequence} (hs : 2 ≤ s)
    (hb : B b) {c : CubeTuple s} (hc : c ∈ cubes s m)
    (hgood : c ∉ integerCollisions s m) :
    Tendsto (fun X : ℝ => prefixAverage X (translatedCorner b c)) atTop (𝓝 0) := by
  have hbase := (mem_cubes.mp hc ∅).1
  simp only [Finset.sum_empty, add_zero] at hbase
  have hinj : Function.Injective (position c.1 c.2) := by
    by_contra h
    exact hgood (Finset.mem_filter.mpr ⟨hc, h⟩)
  have hdistinct : DistinctCubeShifts c.2 := by
    intro v w h
    apply hinj
    simpa only [position, zero_add] using congrArg (c.1 + ·) h
  have hshift : translatedCorner b c = fun n => cubeCorrelation b c.2 (n + c.1.toNat) := by
    funext n
    simp only [translatedCorner, cubeCorrelation, Nat.cast_add, Int.toNat_of_nonneg hbase]
  rw [hshift]
  exact tendsto_prefix_real _ (tendsto_prefix_shift _ _ (hb s hs c.2 hdistinct))

open private norm_cornerProduct_le_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs

private theorem re_prefix_corner_le {s : ℕ} {b : ArithmeticSequence} (hb : OneBounded b)
    (c : CubeTuple s) {X : ℝ} (hX : 0 < X) :
    (prefixAverage X (translatedCorner b c)).re ≤ 1 := by
  have hterm (n : ℕ) : (translatedCorner b c n).re ≤ 1 :=
    (Complex.re_le_norm _).trans
      (norm_cornerProduct_le_one _ _ _ (fun _ => zeroExtend_mem_K b hb _))
  have hcard : ((prefixIndices X).card : ℝ) ≤ X := by
    simpa [prefixIndices, LocalUniformity.initialSegment, Nat.card_Icc] using Nat.floor_le hX.le
  simp only [prefixAverage, Complex.div_ofReal_re, Complex.re_sum]
  apply (div_le_iff₀ hX).mpr
  calc
    ∑ n ∈ prefixIndices X, (translatedCorner b c n).re ≤
        ∑ _ ∈ prefixIndices X, (1 : ℝ) := Finset.sum_le_sum fun n _ => hterm n
    _ ≤ 1 * X := by simpa using hcard

private theorem cubePrefixAverage_eq {s m : ℕ} {b : ArithmeticSequence}
    (hs : 0 < s) (X : ℝ) :
    cubePrefixAverage s m b X =
      (∑ c ∈ cubes s m, (prefixAverage X (translatedCorner b c)).re) /
        ((cubes s m).card : ℝ) := by
  have hpow (n : ℕ) :
      A s m b n ^ (2 ^ s : ℕ) =
        (∑ c ∈ cubes s m, (translatedCorner b c n).re) / ((cubes s m).card : ℝ) := by
    have h := congrArg Complex.re
      (AffineCubeCs.intervalCube_power (blockInterval m)
        (fun i => zeroExtend b ((n : ℤ) + i)) hs).2.2
    have hcorner (c : CubeTuple s) :
        cornerProduct (fun _ i => zeroExtend b ((n : ℤ) + i)) c.1 c.2 =
          translatedCorner b c n := by
      simp only [cornerProduct, position, translatedCorner, add_assoc]
    simpa only [intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card,
      cubes, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum,
      Complex.ofReal_re, hcorner, blockGowers, A] using h.symm
  simp only [cubePrefixAverage, hpow, prefixAverage, Complex.div_ofReal_re, Complex.re_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem cube_prefix_bound : CubePrefixSpec.cubePrefixBoundStatement := by
  classical
  intro s hs
  obtain ⟨C, hC, hcount⟩ := integer_collision_bound s
  refine ⟨C, hC, fun b hb hB m hm => ?_⟩
  let good := (cubes s m).filter fun c => c ∉ integerCollisions s m
  let bad := integerCollisions s m
  let D := ((cubes s m).card : ℝ)
  let g (X : ℝ) := (∑ c ∈ good, (prefixAverage X (translatedCorner b c)).re) / D
  have hD : 0 ≤ D := by positivity
  -- At fixed length the finite sum over cubes with distinct vertices tends to zero.
  have hgood : Tendsto g atTop (𝓝 0) := by
    have hsum : Tendsto (fun X : ℝ =>
        ∑ c ∈ good, (prefixAverage X (translatedCorner b c)).re) atTop (𝓝 0) := by
      have hterm (c : CubeTuple s) (hc : c ∈ good) :
          Tendsto (fun X : ℝ => (prefixAverage X (translatedCorner b c)).re) atTop (𝓝 0) := by
        obtain ⟨hcube, hdistinct⟩ := Finset.mem_filter.mp hc
        simpa only [Function.comp_def, Complex.zero_re] using
          (Complex.continuous_re.tendsto 0).comp
            (tendsto_translatedCorner hs hB hcube hdistinct)
      simpa using tendsto_finsetSum good hterm
    simpa [g] using hsum.div_const D
  have hsplit (X : ℝ) : cubePrefixAverage s m b X =
      g X + (∑ c ∈ bad, (prefixAverage X (translatedCorner b c)).re) / D := by
    rw [cubePrefixAverage_eq (by omega : 0 < s)]
    have hfilter : (cubes s m).filter (fun c => c ∈ bad) = bad := by
      ext c
      exact Finset.mem_filter.trans
        ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    have hpart := Finset.sum_filter_add_sum_filter_not (cubes s m) (fun c => c ∈ bad)
      (fun c => (prefixAverage X (translatedCorner b c)).re)
    rw [hfilter] at hpart
    unfold g
    rw [← add_div, add_comm]
    exact congrArg (· / D) hpart.symm
  have hbound : ∀ᶠ X : ℝ in atTop, cubePrefixAverage s m b X ≤ g X + C / (m : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [hsplit]
    apply add_le_add_right
    apply le_trans _ (hcount m hm)
    apply div_le_div_of_nonneg_right _ hD
    simpa using Finset.sum_le_sum (s := bad) (g := fun _ => (1 : ℝ))
      (fun c _ => re_prefix_corner_le hb c hX)
  have hnonneg : ∀ᶠ X : ℝ in atTop, 0 ≤ cubePrefixAverage s m b X := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    apply div_nonneg (Finset.sum_nonneg fun n _ => ?_) hX
    have h := AffineCubeCs.intervalGowers_bounds (blockInterval m)
      (fun i => zeroExtend b ((n : ℤ) + i)) (s := s) (by omega)
      (fun i _ => zeroExtend_mem_K b hb _)
    exact pow_nonneg h.1 _
  have hlim : Tendsto (fun X => g X + C / (m : ℝ)) atTop (𝓝 (C / (m : ℝ))) := by
    simpa using hgood.add_const (C / (m : ℝ))
  exact (limsup_le_limsup hbound (isCoboundedUnder_le_of_eventually_le _ hnonneg)
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

end
end OrdinaryV89
