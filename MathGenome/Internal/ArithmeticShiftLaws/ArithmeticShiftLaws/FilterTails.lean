import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FilterTails
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

noncomputable section

abbrev AbsolutePrefixMeanBound := FilterTailsSpec.AbsolutePrefixMeanBound
abbrev reciprocalKernelTail := FilterTailsSpec.reciprocalKernelTail

theorem truncationAsLifts : FilterTailsSpec.truncationAsLiftsStatement := by
  intro H f D n hn
  change (∑ d ∈ n.divisors.filter (· ≤ D), H d * f (n / d)) =
    ∑ k ∈ Finset.range D, H (k + 1) * divisibilityLift ⟨k + 1, Nat.succ_pos k⟩ f n
  have heq : (Finset.range D).filter (fun k => k + 1 ∣ n) =
      (n.divisors.filter (· ≤ D)).image (· - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hk, hdiv⟩
      exact ⟨k + 1, ⟨⟨hdiv, hn.ne'⟩, by omega⟩, by omega⟩
    · rintro ⟨d, ⟨⟨hdiv, _⟩, hd⟩, rfl⟩
      have hdpos := Nat.pos_of_dvd_of_pos hdiv hn
      have he : d - 1 + 1 = d := by omega
      exact ⟨by omega, he ▸ hdiv⟩
  simp only [divisibilityLift, ShiftLawSpec.divisibilityLift, mul_ite, mul_zero]
  change _ = ∑ k ∈ Finset.range D, if k + 1 ∣ n then H (k + 1) * f (n / (k + 1)) else 0
  rw [← Finset.sum_filter, heq, Finset.sum_image]
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdpos := Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hn
    rw [show d - 1 + 1 = d by omega]
  · intro d hd e he h
    have hdpos := Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hn
    have hepos := Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1 hn
    change d - 1 = e - 1 at h
    omega

private theorem sum_prefix_multiples {A : Type*} [AddCommMonoid A]
    (g : ℕ → A) (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), g (n / d)) =
      ∑ v ∈ Finset.Icc 1 (N / d), g v := by
  symm
  refine Finset.sum_nbij' (· * d) (· / d) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvpos, hvle⟩ := Finset.mem_Icc.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hvpos hd, (Nat.le_div_iff_mul_le hd).mp hvle⟩, dvd_mul_left d v⟩
  · intro n hn
    obtain ⟨hn, hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hnle⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnpos hdiv) hd,
      Nat.div_le_div_right hnle⟩
  · intro v _
    exact Nat.mul_div_left v hd
  · intro n hn
    exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  · intro v _
    rw [Nat.mul_div_left v hd]

theorem prefixTruncationBound : FilterTailsSpec.prefixTruncationBoundStatement := by
  intro H f N D _
  change (∑ n ∈ Finset.Icc 1 N, ‖truncationError H f D n‖) / (N : ℝ) ≤ _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors.filter (D < ·),
        ‖H d‖ * ‖f (n / d)‖ := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      rw [truncationError_eq_sum]
      simpa only [norm_mul] using
        (norm_sum_le (n.divisors.filter (D < ·)) (fun d => H d * f (n / d)))
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Ioc D N,
        if d ∣ n then ‖H d‖ * ‖f (n / d)‖ else 0 := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      obtain ⟨hnpos, hnle⟩ := Finset.mem_Icc.mp hn
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨hdiv, _⟩, hD⟩ => ⟨⟨hD, (Nat.le_of_dvd hnpos hdiv).trans hnle⟩, hdiv⟩,
        fun ⟨⟨hD, _⟩, hdiv⟩ => ⟨⟨hdiv, Nat.ne_of_gt hnpos⟩, hD⟩⟩
    _ = ∑ d ∈ Finset.Ioc D N, ‖H d‖ *
        ∑ v ∈ Finset.Icc 1 (N / d), ‖f v‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hdpos := lt_of_le_of_lt (Nat.zero_le D) (Finset.mem_Ioc.mp hd).1
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        sum_prefix_multiples (fun v => ‖f v‖) N d hdpos]

private theorem reciprocalKernelTail_summable (H : ℕ → ℂ)
    (hH : Summable (fun d : ℕ => ‖H d‖ / (d : ℝ))) (D : ℕ) :
    Summable (fun d : ℕ => if D < d then ‖H d‖ / (d : ℝ) else 0) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hH
  · split <;> positivity
  · split
    · exact le_rfl
    · positivity

theorem filterTailBound : FilterTailsSpec.filterTailBoundStatement := by
  intro H f C hf hH D N hN
  have hC : 0 ≤ C := le_trans (by
    simp [CoreSpec.prefixAverage]) (hf 1 Nat.one_pos)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine (prefixTruncationBound H f N D hN).trans ?_
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D N, C * (‖H d‖ / (d : ℝ)) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      obtain ⟨hD, hdN⟩ := Finset.mem_Ioc.mp hd
      have hdpos := lt_of_le_of_lt (Nat.zero_le D) hD
      have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hv := Nat.div_pos hdN hdpos
      have hv' : (0 : ℝ) < (N / d : ℕ) := by exact_mod_cast hv
      have hsum := (div_le_iff₀ hv').mp (hf (N / d) hv)
      have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        apply (le_div_iff₀ hdr).mpr
        exact_mod_cast Nat.div_mul_le_self N d
      calc
        _ ≤ (‖H d‖ * (C * ((N / d : ℕ) : ℝ))) / (N : ℝ) := by gcongr
        _ ≤ (‖H d‖ * (C * ((N : ℝ) / (d : ℝ)))) / (N : ℝ) := by gcongr
        _ = C * (‖H d‖ / (d : ℝ)) := by field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      have hs := (reciprocalKernelTail_summable H hH D).sum_le_tsum (Finset.Ioc D N)
        (fun d _ => by split <;> positivity)
      refine le_trans ?_ hs
      refine le_of_eq (Finset.sum_congr rfl (fun d hd => ?_))
      rw [ite_eq_left (Finset.mem_Ioc.mp hd).1]

theorem liftedFilterTailBound : FilterTailsSpec.liftedFilterTailBoundStatement := by
  intro H f C hf hH m D N hN
  let g : ℕ → ℝ := fun n => ‖truncationError H f D n‖
  change (∑ n ∈ Finset.Icc 1 N, ‖divisibilityLift m (truncationError H f D) n‖) /
    (N : ℝ) ≤ C * reciprocalKernelTail H D / (m : ℕ)
  simp only [divisibilityLift, ShiftLawSpec.divisibilityLift, apply_ite norm, norm_zero]
  rw [← Finset.sum_filter, sum_prefix_multiples g N (m : ℕ) m.prop]
  have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.prop
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbound : 0 ≤ C * reciprocalKernelTail H D := le_trans (by
    change 0 ≤ (∑ n ∈ Finset.Icc 1 N, g n) / (N : ℝ)
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hNr.le)
    (filterTailBound H f C hf hH D N hN)
  by_cases hq : N / (m : ℕ) = 0
  · rw [hq]
    simp [div_nonneg hbound hm.le]
  · have hqr : (0 : ℝ) < (N / (m : ℕ) : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hsum := (div_le_iff₀ hqr).mp (filterTailBound H f C hf hH D _
      (Nat.pos_of_ne_zero hq))
    have hfloor : ((N / (m : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℕ) := by
      apply (le_div_iff₀ hm).mpr
      exact_mod_cast Nat.div_mul_le_self N (m : ℕ)
    calc
      _ ≤ (C * reciprocalKernelTail H D * ((N / (m : ℕ) : ℕ) : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hsum hNr.le
      _ ≤ (C * reciprocalKernelTail H D * ((N : ℝ) / (m : ℕ))) / (N : ℝ) := by gcongr
      _ = _ := by field_simp

theorem affineFilterTailBound : FilterTailsSpec.affineFilterTailBoundStatement := by
  intro H f C hf hH ab m j default D N hN
  let a : ℕ := ab.1
  let b : ℕ := ab.2
  let M : ℕ := a * (N + j.natAbs) + b
  let z (n : ℕ) : ℤ := (a : ℤ) * ((n : ℤ) + j) + b
  let g (v : ℕ) : ℝ := ‖divisibilityLift m (truncationError H f D) v‖
  have ha : 0 < a := ab.1.prop
  have hM : 0 < M := by dsimp [M]; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hz_le (n : ℕ) (hn : n ≤ N) : z n ≤ (M : ℤ) := by
    simp only [z, M, Nat.cast_add, Nat.cast_mul]
    gcongr
    exact Int.le_natAbs
  have hread (n : ℕ) :
      ‖affineReading default (dirichletConvolution H f) ab m ((n : ℤ) + j) -
        affineReading default (truncatedConvolution H f D) ab m ((n : ℤ) + j)‖ =
      if 0 < z n then g (z n).toNat else 0 := by
    unfold affineReading ShiftLawSpec.affineReading CoreSpec.signedExtension
    change ‖(if 0 < z n then divisibilityLift m (dirichletConvolution H f) (z n).toNat
        else default) -
      (if 0 < z n then divisibilityLift m (truncatedConvolution H f D) (z n).toNat
        else default)‖ = _
    split_ifs with hpos
    · dsimp [g, divisibilityLift, ShiftLawSpec.divisibilityLift]
      split_ifs <;> simp [truncationError, TailCriteriaSpec.truncationError, dirichletConvolution]
    · simp
  have hinj : Set.InjOn (fun n : ℕ => (z n).toNat)
      (((Finset.Icc 1 N).filter (fun n => 0 < z n)) : Set ℕ) := by
    intro n hn v hv he
    have hnpos := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
    have hvpos := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    change (z n).toNat = (z v).toNat at he
    have hz : z n = z v := by
      rw [← Int.toNat_of_nonneg hnpos.le, ← Int.toNat_of_nonneg hvpos.le, he]
    have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have hprod : (a : ℤ) * ((n : ℤ) + j) = (a : ℤ) * ((v : ℤ) + j) :=
      add_right_cancel hz
    have hcast := mul_left_cancel₀ ha' hprod
    omega
  have hsub : ((Finset.Icc 1 N).filter (fun n => 0 < z n)).image (fun n => (z n).toNat)
      ⊆ Finset.Icc 1 M := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hn, hpos⟩ := Finset.mem_filter.mp hn
    have hle := hz_le n (Finset.mem_Icc.mp hn).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ v ∈ Finset.Icc 1 M, g v) ≤
      (C * reciprocalKernelTail H D / (m : ℕ)) * (M : ℝ) :=
    (div_le_iff₀ hMr).mp (liftedFilterTailBound H f C hf hH m D M hM)
  have hbound : 0 ≤ C * reciprocalKernelTail H D / (m : ℕ) :=
    le_trans (div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hMr.le)
      (liftedFilterTailBound H f C hf hH m D M hM)
  have hcost : (M : ℝ) / (N : ℝ) ≤ (a : ℝ) * (1 + (j.natAbs : ℝ)) + (b : ℝ) := by
    apply (div_le_iff₀ hNr).mpr
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hbase : 0 ≤ (a : ℝ) * (j.natAbs : ℝ) + (b : ℝ) := by positivity
    have hextra := mul_le_mul_of_nonneg_left h1 hbase
    push_cast [M]
    nlinarith only [hextra]
  unfold CoreSpec.prefixAverage
  simp_rw [hread]
  rw [← Finset.sum_filter, ← Finset.sum_image hinj]
  calc
    _ ≤ (∑ v ∈ Finset.Icc 1 M, g v) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => norm_nonneg _)) hNr.le
    _ ≤ (C * reciprocalKernelTail H D / (m : ℕ)) * ((M : ℝ) / (N : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum hNr.le
    _ ≤ _ := by
      rw [mul_comm (C * reciprocalKernelTail H D / (m : ℕ))]
      exact mul_le_mul_of_nonneg_right hcost hbound

theorem reciprocalKernelTail_tendsto_zero :
    FilterTailsSpec.reciprocalKernelTail_tendsto_zeroStatement := by
  intro H hH
  let w (d : ℕ) : ℝ := ‖H d‖ / (d : ℝ)
  have hw : Summable w := hH
  have hparts (D : ℕ) :
      (∑ d ∈ Finset.range (D + 1), w d) + reciprocalKernelTail H D = ∑' d, w d := by
    rw [← hH.sum_add_tsum_subtype_compl (Finset.range (D + 1))]
    congr 1
    change reciprocalKernelTail H D =
      ∑' d : ({x : ℕ | x ∉ Finset.range (D + 1)} : Set ℕ), w d
    rw [tsum_subtype]
    apply tsum_congr
    intro d
    change (if D < d then w d else 0) =
      ({d : ℕ | d ∉ Finset.range (D + 1)} : Set ℕ).indicator w d
    simp [Set.indicator, not_le]
  have hdiff (D : ℕ) :
      reciprocalKernelTail H D = (∑' d, w d) - ∑ d ∈ Finset.range (D + 1), w d := by
    linarith only [hparts D]
  change Tendsto (reciprocalKernelTail H) atTop (𝓝 0)
  have hs := hw.tendsto_sum_tsum_nat.comp
    (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  have ht : Tendsto (fun D : ℕ => (∑' d, w d) - ∑ d ∈ Finset.range (D + 1), w d)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (tendsto_const_nhds (x := ∑' d, w d)).sub hs
  exact ht.congr (fun D => (hdiff D).symm)

end
end ArithmeticShiftLaws
