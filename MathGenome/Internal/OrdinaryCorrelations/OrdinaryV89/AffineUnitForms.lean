import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineUnitForms
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineShifts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShifts
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.AffineUnitForms

/-- Complete multiplicativity commutes with a positive dilation, including at
nonpositive arguments under the paper's zero convention. -/
private theorem zeroExtend_mul_nat {f : ArithmeticSequence} (hf : CompletelyMultiplicative f)
    {q : ℕ} (hq : 0 < q) (x : ℤ) :
    zeroExtend f ((q : ℤ) * x) = f q * zeroExtend f x := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  by_cases hx : 0 < x
  · rw [zeroExtend_positive _ _ (mul_pos hq' hx), zeroExtend_positive _ _ hx,
      Int.toNat_mul hq'.le hx.le, Int.toNat_natCast]
    exact hf.2 q x.toNat hq (by omega)
  · rw [zeroExtend_nonpositive _ _ (mul_nonpos_of_nonneg_of_nonpos hq'.le (le_of_not_gt hx)),
      zeroExtend_nonpositive _ _ (le_of_not_gt hx), mul_zero]

private theorem sum_dilated_prefix {D : ℕ} (hD : 0 < D) (N : ℕ) (g : ℕ → ℂ) :
    (∑ m ∈ (prefixIndices ((D * N : ℕ) : ℝ)).filter (fun m => D ∣ m), g m) =
      ∑ n ∈ prefixIndices (N : ℝ), g (D * n) := by
  symm
  refine Finset.sum_bij (fun n _ => D * n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    have hn₁ := (mem_prefixIndices _ _).mp hn
    have hn₂ : n ≤ N := by exact_mod_cast hn₁.2
    exact Finset.mem_filter.mpr ⟨(mem_prefixIndices _ _).mpr
      ⟨Nat.mul_pos hD hn₁.1, by exact_mod_cast Nat.mul_le_mul_left D hn₂⟩, dvd_mul_right D n⟩
  · intro n _ n' _ heq
    exact Nat.eq_of_mul_eq_mul_left hD heq
  · intro m hm
    obtain ⟨hm, n, rfl⟩ := Finset.mem_filter.mp hm
    have hm₁ := (mem_prefixIndices _ _).mp hm
    have hm₂ : D * n ≤ D * N := by exact_mod_cast hm₁.2
    refine ⟨n, (mem_prefixIndices _ _).mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.pos_of_mul_pos_left hm₁.1
    · exact_mod_cast Nat.le_of_mul_le_mul_left hm₂ hD

/-- The reduction of fixed affine forms to the shift statement by a common
dilation and a periodic weight supported on its multiples. -/
theorem unitForms_conditional (shifts : AffineShiftsSpec.shiftsStatement) :
    AffineUnitFormsSpec.unitFormsStatement := by
  classical
  intro k v hv L hL ψ hψ
  obtain ⟨⟨C, hC, hbound⟩, d, hd, hperiod⟩ := hψ
  let D : ℕ := ∏ j, (L j).a
  have hD : 0 < D := Finset.prod_pos fun j _ => (L j).a_pos
  let q : Fin k → ℕ := fun j => D / (L j).a
  have hqeq (j : Fin k) : (L j).a * q j = D :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun j => (L j).a) (Finset.mem_univ j))
  have hq (j : Fin k) : 0 < q j := by
    have h := hD
    rw [← hqeq j] at h
    exact Nat.pos_of_mul_pos_left h
  let h : Fin k → ℤ := fun j => (q j : ℤ) * (L j).c
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hratio (j : Fin k) : (L j).ratio = (h j : ℚ) / (D : ℚ) := by
    have ha : ((L j).a : ℚ) ≠ 0 := by exact_mod_cast (L j).a_pos.ne'
    have hD' : ((L j).a : ℚ) * (q j : ℚ) = (D : ℚ) := by exact_mod_cast hqeq j
    unfold AffineForm.ratio h
    rw [Int.cast_mul, Int.cast_natCast]
    apply (div_eq_div_iff ha hDq).mpr
    rw [← hD']
    ring
  have hh : Function.Injective h := by
    intro i j hij
    apply hL
    change (L i).ratio = (L j).ratio
    rw [hratio, hratio, hij]
  let P : ℝ := C + 1
  have hP : 0 < P := by dsimp [P]; positivity
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  let w : ArithmeticSequence := fun m => if D ∣ m then ψ (m / D) / (P : ℂ) else 0
  have hquot (m : ℕ) (hm : 0 < m) (hdm : D ∣ m) : 0 < m / D :=
    Nat.pos_of_mul_pos_left ((Nat.mul_div_cancel' hdm).symm ▸ hm : 0 < D * (m / D))
  have hw : OneBounded w := by
    intro m hm
    by_cases hdm : D ∣ m
    · dsimp only [w]
      rw [ite_eq_left hdm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
      exact (div_le_one hP).mpr ((hbound _ (hquot m hm hdm)).trans (by dsimp [P]; linarith))
    · simp [w, hdm]
  let period : ℕ+ := ⟨D * d, Nat.mul_pos hD hd⟩
  have hwper (m : ℕ) (hm : 0 < m) : w (m + period) = w m := by
    change w (m + D * d) = w m
    have hdiv := Nat.dvd_add_iff_left (m := m) (dvd_mul_right D d)
    by_cases hdm : D ∣ m
    · dsimp only [w]
      rw [ite_eq_left (hdiv.mp hdm), Nat.add_mul_div_left _ _ hD,
        hperiod _ (hquot m hm hdm), ite_eq_left hdm]
    · have hdm' : ¬ D ∣ m + D * d := fun hm' => hdm (hdiv.mpr hm')
      simp [w, hdm', hdm]
  let g : ArithmeticSequence := fun m =>
    w m * ∏ j, zeroExtend (v.seq j) ((m : ℤ) + h j)
  have hlim : Tendsto (fun M : ℕ => prefixAverage (M : ℝ) g) atTop (𝓝 0) :=
    shifts v hv h hh w hw period hwper
  let u : ArithmeticSequence := fun n => ψ n * affineProduct L v.seq n
  let B : ℂ := ∏ j, v.seq j (q j)
  have hB : B ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hj := v.unit j (q j) (hq j)
    intro hz
    rw [hz, norm_zero] at hj
    exact zero_ne_one hj
  have hsample (n : ℕ) : g (D * n) = (B / (P : ℂ)) * u n := by
    have hprod :
        (∏ j, zeroExtend (v.seq j) (((D * n : ℕ) : ℤ) + h j)) =
          B * affineProduct L v.seq n := by
      unfold B affineProduct
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hD' : ((L j).a : ℤ) * (q j : ℤ) = (D : ℤ) := by exact_mod_cast hqeq j
      rw [Nat.cast_mul, ← hD']
      change zeroExtend (v.seq j)
          (((L j).a : ℤ) * (q j : ℤ) * (n : ℤ) + (q j : ℤ) * (L j).c) =
        v.seq j (q j) * zeroExtend (v.seq j) ((L j).eval (n : ℤ))
      rw [← zeroExtend_mul_nat (v.completelyMultiplicative j) (hq j)]
      congr 1
      unfold AffineForm.eval
      ring
    change w (D * n) * _ = _
    rw [hprod]
    dsimp only [w, u]
    rw [ite_eq_left (dvd_mul_right D n), Nat.mul_div_cancel_left n hD]
    ring
  have hsub : Tendsto (fun N : ℕ => D * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by
      change N ≤ D * N
      simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ D from hD)) tendsto_id
  have hscaled := (hlim.comp hsub).const_mul ((D : ℂ) * (P : ℂ) / B)
  rw [mul_zero] at hscaled
  have hnat : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) u) atTop (𝓝 0) := by
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    change (D : ℂ) * (P : ℂ) / B * prefixAverage ((D * N : ℕ) : ℝ) g =
      prefixAverage (N : ℝ) u
    have hsum :
        (∑ m ∈ prefixIndices ((D * N : ℕ) : ℝ), g m) =
          ∑ m ∈ (prefixIndices ((D * N : ℕ) : ℝ)).filter (fun m => D ∣ m), g m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : D ∣ m
      · rw [ite_eq_left hm]
      · simp [g, w, hm]
    unfold prefixAverage
    rw [hsum, sum_dilated_prefix hD]
    simp_rw [hsample]
    rw [← Finset.mul_sum]
    push_cast
    field_simp
  have hreal := (prefixAverage_tendsto_iff_nat u).mpr hnat
  refine hreal.congr (fun X => ?_)
  exact (positiveAffinePrefixAverage_eq X L v.seq ψ).symm

end OrdinaryV89.AffineUnitForms

theorem _root_.«OrdinaryV89».«AffineUnitForms».«unitForms» : _root_.«OrdinaryV89».«AffineUnitFormsSpec».«unitFormsStatement» :=
  @_root_.«OrdinaryV89».«AffineUnitForms».«unitForms_conditional» (@_root_.«OrdinaryV89».«AffineShifts».«shifts»)
