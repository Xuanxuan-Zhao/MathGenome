import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DerivativeOne
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ComplexShiftLimits

open Finset Set
open scoped BigOperators

private noncomputable def phaseExp (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem phaseExp_add (x y : ℝ) :
    phaseExp (x + y) = phaseExp x * phaseExp y := by
  simp [phaseExp, add_mul, Complex.exp_add]

private theorem norm_phaseExp (x : ℝ) : ‖phaseExp x‖ = 1 := by
  simp [phaseExp, Complex.norm_exp_ofReal_mul_I]

private theorem phaseExp_chord_lower {x : ℝ} (hx : |x| ≤ 1) :
    |x| / 2 ≤ ‖phaseExp x - 1‖ := by
  have hp : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have ha : |x / 2| ≤ Real.pi / 2 := by rw [abs_div]; norm_num; linarith
  have hs := Real.mul_le_sin (abs_nonneg (x / 2)) ha
  have hk : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_four]
  have h := (mul_le_mul_of_nonneg_right hk (abs_nonneg (x / 2))).trans hs
  rw [phaseExp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith), abs_div] at *
  norm_num at h ⊢
  linarith

private theorem phaseExp_chord_upper (x y : ℝ) :
    ‖phaseExp x - phaseExp y‖ ≤ |x - y| := by
  have he : phaseExp x - phaseExp y = (phaseExp (x - y) - 1) * phaseExp y := by
    rw [sub_mul, one_mul, ← phaseExp_add, sub_add_cancel]
  rw [he, norm_mul, norm_phaseExp, mul_one, phaseExp, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private noncomputable def reciprocalIncrement (x : ℝ) : ℂ := (phaseExp x - 1)⁻¹

private theorem norm_reciprocalIncrement_le {x : ℝ} (hx : |x| ≤ 1) (hpos : 0 < |x|) :
    ‖reciprocalIncrement x‖ ≤ 2 / |x| := by
  rw [reciprocalIncrement, norm_inv, ← inv_div]
  have hl := phaseExp_chord_lower hx
  have hp : 0 < |x| / 2 := by positivity
  exact (inv_le_inv₀ (hp.trans_le hl) hp).2 hl

private theorem norm_reciprocalIncrement_sub_le {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxpos : 0 < |x|) (hypos : 0 < |y|)
    (hsame : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    ‖reciprocalIncrement x - reciprocalIncrement y‖ ≤ 4 * |(|x|)⁻¹ - (|y|)⁻¹| := by
  have hxnorm := phaseExp_chord_lower hx
  have hynorm := phaseExp_chord_lower hy
  have hxp : 0 < ‖phaseExp x - 1‖ := by linarith
  have hyp : 0 < ‖phaseExp y - 1‖ := by linarith
  have hd : |x - y| = |(|y|) - (|x|)| := by
    rcases hsame with ⟨hx₀, hy₀⟩ | ⟨hx₀, hy₀⟩
    · rw [abs_of_nonneg hx₀, abs_of_nonneg hy₀, abs_sub_comm]
    · rw [abs_of_nonpos hx₀, abs_of_nonpos hy₀, neg_sub_neg]
  rw [reciprocalIncrement, reciprocalIncrement, inv_sub_inv (norm_pos_iff.mp hxp)
    (norm_pos_iff.mp hyp), norm_div, norm_mul, sub_sub_sub_cancel_right,
    inv_sub_inv hxpos.ne' hypos.ne', abs_div, abs_mul, abs_of_pos hxpos, abs_of_pos hypos]
  calc
    ‖phaseExp y - phaseExp x‖ / (‖phaseExp x - 1‖ * ‖phaseExp y - 1‖)
        ≤ |y - x| / ((|x| / 2) * (|y| / 2)) :=
      div_le_div₀ (abs_nonneg _) (phaseExp_chord_upper y x) (by positivity)
        (mul_le_mul hxnorm hynorm (by positivity) hxp.le)
    _ = 4 * |(|y|) - (|x|)| / (|x| * |y|) := by
      rw [abs_sub_comm y x, hd]
      ring
    _ = 4 * (|(|y|) - (|x|)| / (|x| * |y|)) := by ring

private theorem sum_abs_adjacent {r : ℕ → ℝ} {m : ℕ}
    (hr : MonotoneOn r (Set.Iic m) ∨ AntitoneOn r (Set.Iic m)) :
    ∑ i ∈ range m, |r (i + 1) - r i| = |r m - r 0| := by
  rcases hr with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (h (Nat.zero_le m) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)))]
    calc
      _ = ∑ i ∈ range m, (r (i + 1) - r i) := by
        apply sum_congr rfl
        intro i hi
        have hm := Nat.succ_le_of_lt (mem_range.mp hi)
        exact abs_of_nonneg (sub_nonneg.mpr (h ((Nat.le_succ i).trans hm) hm (Nat.le_succ i)))
      _ = _ := sum_range_sub r m
  · rw [abs_of_nonpos (sub_nonpos.mpr (h (Nat.zero_le m) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)))]
    calc
      _ = ∑ i ∈ range m, -(r (i + 1) - r i) := by
        apply sum_congr rfl
        intro i hi
        have hm := Nat.succ_le_of_lt (mem_range.mp hi)
        exact abs_of_nonpos (sub_nonpos.mpr (h ((Nat.le_succ i).trans hm) hm (Nat.le_succ i)))
      _ = _ := by rw [sum_neg_distrib, sum_range_sub]

private theorem sum_mul_adjacent (z b : ℕ → ℂ) (m : ℕ) :
    ∑ i ∈ range (m + 1), b i * (z (i + 1) - z i) =
      b m * z (m + 1) - b 0 * z 0 -
        ∑ i ∈ range m, (b (i + 1) - b i) * z (i + 1) := by
  induction m with
  | zero => simp [mul_sub]
  | succ m ih =>
    rw [sum_range_succ (n := m + 1), ih, sum_range_succ]
    ring

private theorem sum_phaseExp_range_bound (f : ℕ → ℝ) (m : ℕ) {lower : ℝ}
    (hpos : 0 < lower)
    (hb : ∀ i ≤ m, lower ≤ |f (i + 1) - f i| ∧ |f (i + 1) - f i| ≤ 1)
    (hs : (∀ i ≤ m, 0 ≤ f (i + 1) - f i) ∨ (∀ i ≤ m, f (i + 1) - f i ≤ 0))
    (hm : MonotoneOn (fun i => |f (i + 1) - f i|) (Set.Iic m) ∨
      AntitoneOn (fun i => |f (i + 1) - f i|) (Set.Iic m)) :
    ‖∑ i ∈ range (m + 2), phaseExp (f i)‖ ≤ 9 / lower := by
  let d i := f (i + 1) - f i
  let r i := (|d i|)⁻¹
  let b i := reciprocalIncrement (d i)
  let z i := phaseExp (f i)
  have hr : ∀ i ≤ m, 0 ≤ r i ∧ r i ≤ lower⁻¹ := by
    intro i hi
    exact ⟨inv_nonneg.mpr (abs_nonneg _),
      (inv_le_inv₀ (hpos.trans_le (hb i hi).1) hpos).2 (hb i hi).1⟩
  have hbnd : ∀ i ≤ m, ‖b i‖ ≤ 2 / lower := by
    intro i hi
    exact (norm_reciprocalIncrement_le (hb i hi).2 (hpos.trans_le (hb i hi).1)).trans
      (div_le_div_of_nonneg_left (by norm_num) hpos (hb i hi).1)
  -- The real reciprocals are monotone, so their adjacent differences telescope.
  have hvar : ∑ i ∈ range m, ‖b (i + 1) - b i‖ ≤ 4 / lower := by
    have hrmono : MonotoneOn r (Set.Iic m) ∨ AntitoneOn r (Set.Iic m) := by
      rcases hm with hm | hm
      · right
        intro i hi j hj hij
        exact (inv_le_inv₀ (hpos.trans_le (hb j hj).1) (hpos.trans_le (hb i hi).1)).2
          (hm hi hj hij)
      · left
        intro i hi j hj hij
        exact (inv_le_inv₀ (hpos.trans_le (hb i hi).1) (hpos.trans_le (hb j hj).1)).2
          (hm hi hj hij)
    calc
      _ ≤ ∑ i ∈ range m, 4 * |r (i + 1) - r i| := by
        apply sum_le_sum
        intro i hi
        have hnext := Nat.succ_le_of_lt (mem_range.mp hi)
        have hcurr := (Nat.le_succ i).trans hnext
        apply norm_reciprocalIncrement_sub_le (hb _ hnext).2 (hb _ hcurr).2
          (hpos.trans_le (hb _ hnext).1) (hpos.trans_le (hb _ hcurr).1)
        exact hs.elim (fun h => Or.inl ⟨h _ hnext, h _ hcurr⟩)
          (fun h => Or.inr ⟨h _ hnext, h _ hcurr⟩)
      _ = 4 * |r m - r 0| := by rw [← mul_sum, sum_abs_adjacent hrmono]
      _ ≤ 4 / lower := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hm := hr m le_rfl
        have hzero := hr 0 (Nat.zero_le m)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm : ∀ i ≤ m, b i * (z (i + 1) - z i) = z i := by
    intro i hi
    have hne : phaseExp (d i) - 1 ≠ 0 := by
      apply norm_pos_iff.mp
      have hlo := (div_le_div_of_nonneg_right (hb i hi).1 (by norm_num : (0 : ℝ) ≤ 2)).trans
        (phaseExp_chord_lower (hb i hi).2)
      linarith
    change (phaseExp (d i) - 1)⁻¹ * (phaseExp (f (i + 1)) - phaseExp (f i)) = phaseExp (f i)
    have he : f (i + 1) = d i + f i := by simp [d]
    conv_lhs => arg 2; arg 1; rw [he, phaseExp_add]
    rw [← sub_one_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hsum : ∑ i ∈ range (m + 1), z i =
      b m * z (m + 1) - b 0 * z 0 -
        ∑ i ∈ range m, (b (i + 1) - b i) * z (i + 1) := by
    rw [← sum_mul_adjacent]
    exact sum_congr rfl fun i hi => (hterm i (Nat.le_of_lt_succ (mem_range.mp hi))).symm
  have hz : ∀ i, ‖z i‖ = 1 := fun i => norm_phaseExp (f i)
  have hlast : lower ≤ 1 := (hb 0 (Nat.zero_le m)).1.trans (hb 0 (Nat.zero_le m)).2
  change ‖∑ i ∈ range (m + 2), z i‖ ≤ _
  rw [sum_range_succ (n := m + 1), hsum]
  calc
    _ ≤ (‖b m * z (m + 1)‖ + ‖b 0 * z 0‖ +
            ∑ i ∈ range m, ‖(b (i + 1) - b i) * z (i + 1)‖) + ‖z (m + 1)‖ :=
      norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le _ _) (norm_sum_le _ _)) le_rfl
    _ ≤ 9 / lower := by
      simp only [norm_mul, hz, mul_one]
      have hunit : 1 ≤ 1 / lower := (le_div_iff₀ hpos).2 (by simpa using hlast)
      simp only [div_eq_mul_inv] at hbnd hvar hunit ⊢
      linarith only [hbnd m le_rfl, hbnd 0 (Nat.zero_le m), hvar, hunit]

private theorem sum_phaseExp_integer_range_bound
    {F D : ℝ → ℝ} {I : Set ℝ} {lower upper : ℝ} (hpos : 0 < lower) (hu : upper ≤ 1)
    (hphase : DerivativeOneSpec.MonotonePhase F D I lower upper) (a : ℤ) (m : ℕ)
    (hmem : ∀ i : ℕ, i ≤ m + 1 → (a : ℝ) + (i : ℝ) ∈ I) :
    ‖∑ i ∈ range (m + 2), phaseExp (F ((a : ℝ) + (i : ℝ)))‖ ≤ 9 / lower := by
  obtain ⟨hI, hcont, hderiv, hmono, hsign, hbounds⟩ := hphase
  let p (i : ℕ) : ℝ := (a : ℝ) + (i : ℝ)
  have hseg (i : ℕ) (hi : i ≤ m) :
      Set.Icc (p i) (p (i + 1)) ⊆ I :=
    hI.out (hmem i (Nat.le_succ_of_le hi)) (hmem (i + 1) (Nat.succ_le_succ hi))
  have hint (i : ℕ) (hi : i ≤ m) :
      Set.Ioo (p i) (p (i + 1)) ⊆ interior I :=
    isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans (hseg i hi))
  -- Each increment is a derivative value in a separate open unit interval.
  have hslope (i : ℕ) (hi : i ≤ m) :
      ∃ t ∈ Set.Ioo (p i) (p (i + 1)), D t = F (p (i + 1)) - F (p i) := by
    have hdiff : p (i + 1) - p i = 1 := by simp [p, Nat.cast_add]
    have hlt : p i < p (i + 1) := by linarith
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F D hlt (hcont.mono (hseg i hi))
      (fun x hx => hderiv x (hint i hi hx))
    exact ⟨t, ht, by simpa only [hdiff, div_one] using he⟩
  have hord {i j : ℕ} (hij : i < j) {x y : ℝ}
      (hx : x ∈ Set.Ioo (p i) (p (i + 1))) (hy : y ∈ Set.Ioo (p j) (p (j + 1))) :
      x ≤ y := by
    have hp : p (i + 1) ≤ p j := by
      have hj : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hij
      exact add_le_add_right hj _
    exact (hx.2.trans_le hp).le.trans hy.1.le
  have hincabs :
      MonotoneOn (fun x => |D x|) (interior I) ∨
        AntitoneOn (fun x => |D x|) (interior I) := by
    rcases hsign with hs | hs
    · have he : Set.EqOn (fun x => |D x|) D (interior I) :=
        fun x hx => abs_of_nonneg (hs x hx)
      exact hmono.elim (fun h => Or.inl (h.congr he.symm)) (fun h => Or.inr (h.congr he.symm))
    · have he : Set.EqOn (fun x => |D x|) (fun x => -D x) (interior I) :=
        fun x hx => abs_of_nonpos (hs x hx)
      rcases hmono with hm | hm
      · right
        intro x hx y hy hxy
        simpa only [he hx, he hy, neg_le_neg_iff] using hm hx hy hxy
      · left
        intro x hx y hy hxy
        simpa only [he hx, he hy, neg_le_neg_iff] using hm hx hy hxy
  apply sum_phaseExp_range_bound (fun i => F (p i)) m hpos
  · intro i hi
    obtain ⟨t, ht, he⟩ := hslope i hi
    rw [← he]
    exact ⟨(hbounds t (hint i hi ht)).1, (hbounds t (hint i hi ht)).2.trans hu⟩
  · rcases hsign with hs | hs
    · left
      intro i hi
      obtain ⟨t, ht, he⟩ := hslope i hi
      rw [← he]
      exact hs t (hint i hi ht)
    · right
      intro i hi
      obtain ⟨t, ht, he⟩ := hslope i hi
      rw [← he]
      exact hs t (hint i hi ht)
  · rcases hincabs with hm | hm
    · left
      intro i hi j hj hij
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      obtain ⟨x, hx, hex⟩ := hslope i hi
      obtain ⟨y, hy, hey⟩ := hslope j hj
      simpa only [← hex, ← hey] using hm (hint i hi hx) (hint j hj hy) (hord hlt hx hy)
    · right
      intro i hi j hj hij
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      obtain ⟨x, hx, hex⟩ := hslope i hi
      obtain ⟨y, hy, hey⟩ := hslope j hj
      simpa only [← hex, ← hey] using hm (hint i hi hx) (hint j hj hy) (hord hlt hx hy)

/-- First derivative estimate for an exponential sum on consecutive integers. -/
theorem firstDerivativeSumBound : DerivativeOneSpec.sumBound := by
  intro F D I lower C hpos hu hphase s hconnected hmem
  change ‖∑ n ∈ s, phaseExp (F (n : ℝ))‖ ≤ _
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := min'_mem _ _
    have hb : b ∈ s := max'_mem _ _
    have hab : a ≤ b := min'_le _ _ hb
    have he : s = Finset.Icc a b := by
      ext n
      rw [Finset.mem_Icc]
      exact ⟨fun hn => ⟨min'_le _ _ hn, le_max' _ _ hn⟩,
        fun hn => hconnected.out ha hb hn⟩
    rcases hab.eq_or_lt with heq | hlt
    · rw [he, heq, Finset.Icc_self, sum_singleton, norm_phaseExp]
      exact le_max_left _ _
    · let m := (b - a - 1).toNat
      have hm : (m : ℤ) = b - a - 1 := Int.toNat_of_nonneg (by omega)
      have hn : (b + 1 - a).toNat = m + 2 := by omega
      rw [he, Int.Icc_eq_finset_map, hn, Finset.sum_map]
      simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
        Int.cast_add, Int.cast_natCast]
      apply le_trans (sum_phaseExp_integer_range_bound hpos hu hphase a m _)
        (le_max_right _ _)
      intro i hi
      have hmem' : a + (i : ℤ) ∈ s := by
        rw [he, Finset.mem_Icc]
        omega
      simpa only [Int.cast_add, Int.cast_natCast] using hmem _ hmem'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sum_empty, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- The same estimate for all the integers of a real subinterval. -/
theorem firstDerivativeSumBoundOn
    {F D : ℝ → ℝ} {I J : Set ℝ} {lower C : ℝ}
    (hpos : 0 < lower) (hu : C * lower ≤ 1)
    (hphase : DerivativeOneSpec.MonotonePhase F D I lower (C * lower))
    (hJ : Set.OrdConnected J) (hJI : J ⊆ I)
    (hfin : Set.Finite ((fun n : ℤ => (n : ℝ)) ⁻¹' J)) :
    ‖∑ n ∈ hfin.toFinset, Complex.exp ((F (n : ℝ) : ℂ) * Complex.I)‖ ≤
      max 1 (9 / lower) := by
  apply firstDerivativeSumBound F D I lower C hpos hu hphase hfin.toFinset
  · rw [Set.Finite.coe_toFinset]
    exact hJ.preimage_mono (fun _ _ h => by exact_mod_cast h)
  · intro n hn
    exact hJI (by simpa using hn)

/-- The normalized small-frequency estimate at derivative scale (T/N). -/
theorem firstDerivativeScaledSumBound : DerivativeOneSpec.scaledSumBound := by
  intro F D I N T c C hN hT hTs hc hcC hCs hphase s hs hmem
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hN₀ : 0 ≤ N := hN.le
  have hprod : C * T ≤ N := calc
    C * T ≤ Real.sqrt N * Real.sqrt N :=
      mul_le_mul hCs hTs hTpos.le (Real.sqrt_nonneg _)
    _ = N := Real.mul_self_sqrt hN₀
  have hupper : C * (T / N) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one hN).2 hprod
  have hlower : 0 < c * (T / N) := mul_pos hc (div_pos hTpos hN)
  have hratio : (C / c) * (c * (T / N)) = C * (T / N) := by
    field_simp
  have hbound := firstDerivativeSumBound F D I (c * (T / N)) (C / c) hlower
    (by simpa only [hratio] using hupper) (by simpa only [hratio] using hphase) s hs hmem
  have hlower_le : c * (T / N) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hcC (div_nonneg hTpos.le hN₀)).trans hupper
  have hone : 1 ≤ 9 / (c * (T / N)) := (le_div_iff₀ hlower).2 (by linarith)
  rw [max_eq_right hone] at hbound
  calc
    _ ≤ (9 / (c * (T / N))) / N := div_le_div_of_nonneg_right hbound hN₀
    _ = 9 / (c * T) := by field_simp

end ComplexShiftLimits
