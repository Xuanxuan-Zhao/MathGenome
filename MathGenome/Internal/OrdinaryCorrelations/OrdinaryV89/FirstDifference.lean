import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FirstDifference
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPhase
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Analysis.Real.Pi.Bounds

open scoped BigOperators
open Finset Set
open Specs.OrdinaryV89.FirstDifference

namespace OrdinaryV89.FirstDifference

noncomputable section

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem chord_lower (t : ℝ) (ht : |t| ≤ 1) : |t| / 2 ≤ ‖phase t - 1‖ := by
  have ht' : |t / 2| ≤ 1 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have ha : |t / 2| ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hs := ApPhase.sineBounds |t / 2| ⟨abs_nonneg _, ha⟩
  change |t / 2| / (Real.pi / 2) ≤ Real.sin |t / 2| ∧ _ at hs
  have hb : |t / 2| ≤ Real.sin |t / 2| * (Real.pi / 2) :=
    (div_le_iff₀ Real.pi_div_two_pos).mp hs.1
  have hn : 0 ≤ Real.sin |t / 2| := (by positivity : 0 ≤ |t / 2| / (Real.pi / 2)).trans hs.1
  rw [phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (ha.trans (by linarith [Real.pi_pos]))]
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb hn ⊢
  linarith [mul_le_mul_of_nonneg_right (show Real.pi / 2 ≤ 2 by linarith [Real.pi_lt_four]) hn]

private theorem chord_sub_le (u v : ℝ) : ‖phase u - phase v‖ ≤ |u - v| := by
  have he : phase u - phase v = phase v * (phase (u - v) - 1) := by
    rw [mul_sub, mul_one, ← phase_add, add_sub_cancel]
  rw [he, norm_mul, norm_phase, one_mul, phase, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem sum_step_sub {R : Type*} [AddCommGroup R] (f : ℤ → R)
    {p q : ℤ} (hpq : p ≤ q) :
    (∑ n ∈ Finset.Ico p q, (f (n + 1) - f n)) = f q - f p := by
  have h (k : ℕ) :
      (∑ n ∈ Finset.Ico p (p + (k : ℤ)), (f (n + 1) - f n)) = f (p + k) - f p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, ← sum_Ico_add_eq_sum_Ico_add_one (by omega), ih]
      abel
  simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hpq)] using h (q - p).toNat

private theorem exists_increment_derivative {I : Set ℝ} {g d : ℝ → ℝ}
    (hI : Convex ℝ I) (hd : ∀ x ∈ I, HasDerivWithinAt g (d x) I x)
    {p q : ℤ} (hp : (p : ℝ) ∈ I) (hq : (q : ℝ) ∈ I)
    {n : ℤ} (hn : n ∈ Finset.Ico p q) :
    ∃ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ), x ∈ I ∧
      d x = g (n + 1 : ℤ) - g n := by
  have hn' := Finset.mem_Ico.mp hn
  have hseg : Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) ⊆ I := by
    intro x hx
    exact hI.ordConnected.out hp hq
      ⟨(by exact_mod_cast hn'.1 : (p : ℝ) ≤ n).trans hx.1,
       hx.2.trans (by exact_mod_cast (show n + 1 ≤ q by omega))⟩
  have hc : ContinuousOn g (Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) :=
    fun x hx => (hd x (hseg hx)).continuousWithinAt.mono hseg
  have hdiff (x : ℝ) (hx : x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ)) :
      HasDerivAt g (d x) x :=
    ((hd x (hseg (Set.Ioo_subset_Icc_self hx))).mono
      (Set.Ioo_subset_Icc_self.trans hseg)).hasDerivAt (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g d
    (by exact_mod_cast (show n < n + 1 by omega)) hc hdiff
  refine ⟨x, hx, hseg (Set.Ioo_subset_Icc_self hx), ?_⟩
  simpa using he

theorem reciprocalVariation : ReciprocalVariation := by
  intro I g d l C p q hI hd hmon hl hsmall hb hp hq
  let u (n : ℤ) := g (n + 1 : ℤ) - g n
  let A (n : ℤ) := phase (u n) - 1
  have hu (n) (hn : n ∈ Finset.Ico p q) : l ≤ |u n| ∧ |u n| ≤ C * l := by
    obtain ⟨x, _, hx, he⟩ := exists_increment_derivative hI hd hp hq hn
    simpa only [he] using hb x hx
  have hA (n) (hn : n ∈ Finset.Ico p q) : l / 2 ≤ ‖A n‖ :=
    (div_le_div_of_nonneg_right (hu n hn).1 (by norm_num)).trans
      (chord_lower (u n) ((hu n hn).2.trans hsmall.le))
  have hAz (n) (hn : n ∈ Finset.Ico p q) : A n ≠ 0 := by
    intro he
    have h := hA n hn
    rw [he, norm_zero] at h
    linarith
  constructor
  · intro n hn
    change ‖(A n)⁻¹‖ ≤ 2 / l
    rw [norm_inv, ← one_div]
    have ht : 1 / ‖A n‖ ≤ 1 / (l / 2) :=
      one_div_le_one_div_of_le (by positivity) (hA n hn)
    convert ht using 1
    ring
  · by_cases hends : p ≤ q - 1
    · have hU (n) (hn : n ∈ Finset.Ico p (q - 1)) :
          n ∈ Finset.Ico p q ∧ n + 1 ∈ Finset.Ico p q := by
        simp only [Finset.mem_Ico] at hn ⊢
        omega
      have hsteps :
          (∀ n ∈ Finset.Ico p (q - 1), u n ≤ u (n + 1)) ∨
          (∀ n ∈ Finset.Ico p (q - 1), u (n + 1) ≤ u n) := by
        have ordered (n) (hn : n ∈ Finset.Ico p (q - 1)) :
            (∃ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ), x ∈ I ∧ d x = u n) ∧
            (∃ y ∈ Set.Ioo ((n + 1 : ℤ) : ℝ) ((n + 1 + 1 : ℤ) : ℝ),
              y ∈ I ∧ d y = u (n + 1)) :=
          ⟨exists_increment_derivative hI hd hp hq (hU n hn).1,
           exists_increment_derivative hI hd hp hq (hU n hn).2⟩
        rcases hmon with hm | hm
        · left
          intro n hn
          obtain ⟨⟨x, hx, hxI, ex⟩, ⟨y, hy, hyI, ey⟩⟩ := ordered n hn
          exact ex ▸ ey ▸ hm hxI hyI (hx.2.le.trans hy.1.le)
        · right
          intro n hn
          obtain ⟨⟨x, hx, hxI, ex⟩, ⟨y, hy, hyI, ey⟩⟩ := ordered n hn
          exact ex ▸ ey ▸ hm hxI hyI (hx.2.le.trans hy.1.le)
      have hlen : (∑ n ∈ Finset.Ico p (q - 1), |u (n + 1) - u n|) ≤ 2 * (|C| * l) := by
        have hbound (n) (hn : n ∈ Finset.Ico p q) : |u n| ≤ |C| * l :=
          (hu n hn).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hl.le)
        have h₁ := hbound p (by simp [show p < q by omega])
        have h₂ := hbound (q - 1) (by simp [hends])
        rcases hsteps with hm | hm
        · rw [sum_congr rfl (fun n hn => abs_of_nonneg (sub_nonneg.mpr (hm n hn))),
            sum_step_sub u hends]
          linarith [le_abs_self (u (q - 1)), neg_le_abs (u p)]
        · rw [sum_congr rfl (fun n hn => abs_of_nonpos (sub_nonpos.mpr (hm n hn))), sum_neg_distrib,
            sum_step_sub u hends]
          linarith [le_abs_self (u p), neg_le_abs (u (q - 1))]
      calc
        _ ≤ ∑ n ∈ Finset.Ico p (q - 1), (4 / l ^ 2) * |u (n + 1) - u n| := by
          apply sum_le_sum
          intro n hn
          have hb₁ := hA n (hU n hn).1
          have hb₂ := hA (n + 1) (hU n hn).2
          have hden : (l / 2) * (l / 2) ≤ ‖A (n + 1)‖ * ‖A n‖ :=
            mul_le_mul hb₂ hb₁ (by positivity) (norm_nonneg _)
          change ‖(A (n + 1))⁻¹ - (A n)⁻¹‖ ≤ _
          rw [inv_sub_inv (hAz _ (hU n hn).2) (hAz _ (hU n hn).1), norm_div, norm_mul]
          have hnum : ‖A n - A (n + 1)‖ ≤ |u (n + 1) - u n| := by
            rw [norm_sub_rev]
            simpa [A, sub_sub_sub_cancel_right] using chord_sub_le (u (n + 1)) (u n)
          calc
            _ ≤ |u (n + 1) - u n| / ((l / 2) * (l / 2)) :=
              div_le_div₀ (abs_nonneg _) hnum (by positivity) hden
            _ = _ := by field_simp; ring
        _ = (4 / l ^ 2) * ∑ n ∈ Finset.Ico p (q - 1), |u (n + 1) - u n| := by rw [mul_sum]
        _ ≤ (4 / l ^ 2) * (2 * (|C| * l)) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = _ := by field_simp; ring
    · simp [Finset.Ico_eq_empty (by omega : ¬ p < q - 1), show 0 ≤ 8 * |C| / l by positivity]

private theorem interval_sum_bound (I : Set ℝ) (g d : ℝ → ℝ) (l C : ℝ) (p q : ℤ)
    (hI : Convex ℝ I) (hd : ∀ x ∈ I, HasDerivWithinAt g (d x) I x)
    (hm : MonotoneOn d I ∨ AntitoneOn d I) (hl : 0 < l) (hsmall : C * l < 1)
    (hb : ∀ x ∈ I, l ≤ |d x| ∧ |d x| ≤ C * l)
    (hp : (p : ℝ) ∈ I) (hq : (q : ℝ) ∈ I) (hpq : p ≤ q) :
    ‖∑ n ∈ Finset.Icc p q, phase (g n)‖ ≤ (5 + 8 * |C|) / l := by
  let z (n : ℤ) := phase (g n)
  let r := reciprocal g
  have hz (n : ℤ) : ‖z n‖ = 1 := norm_phase _
  have hlone : l ≤ 1 := (hb _ hp).1.trans ((hb _ hp).2.trans hsmall.le)
  have hconst : 1 ≤ (5 + 8 * |C|) / l := (le_div_iff₀ hl).mpr (by
    linarith [abs_nonneg C])
  rcases eq_or_lt_of_le hpq with rfl | hpq'
  · simpa [z, norm_phase] using hconst
  have hends : p ≤ q - 1 := by omega
  obtain ⟨hr, hv⟩ := reciprocalVariation I g d l C p q hI hd hm hl hsmall hb hp hq
  have hform (n) (hn : n ∈ Finset.Ico p q) : z n = r n * (z (n + 1) - z n) := by
    obtain ⟨x, _, hx, he⟩ := exists_increment_derivative hI hd hp hq hn
    let u := g (n + 1 : ℤ) - g n
    have hu : l ≤ |u| ∧ |u| ≤ C * l := by simpa only [he] using hb x hx
    have hne : phase u - 1 ≠ 0 := by
      intro heq
      have hh := chord_lower u (hu.2.trans hsmall.le)
      rw [heq, norm_zero] at hh
      linarith [hu.1]
    have hadd : z (n + 1) = phase u * z n := by
      change phase (g (n + 1 : ℤ)) = phase u * phase (g n)
      rw [← phase_add]
      congr 1
      dsimp [u]
      ring
    change z n = (phase u - 1)⁻¹ * (z (n + 1) - z n)
    rw [hadd, ← sub_one_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  let D (n : ℤ) := (r (n + 1) - r n) * z (n + 1)
  have heq : (∑ n ∈ Finset.Icc p q, z n) =
      (r (q - 1) * z q - r p * z p) - (∑ n ∈ Finset.Ico p (q - 1), D n) + z q := by
    have hsplit₁ := sum_Ico_add_eq_sum_Ico_add_one hpq z
    rw [Ico_add_one_right_eq_Icc] at hsplit₁
    have hsplit₂ := sum_Ico_add_eq_sum_Ico_add_one hends z
    rw [sub_add_cancel] at hsplit₂
    rw [← hsplit₁, ← hsplit₂, hform (q - 1) (Finset.mem_Ico.mpr ⟨hends, by omega⟩)]
    have ht :
        (∑ n ∈ Finset.Ico p (q - 1), z n) =
          (r (q - 1) * z (q - 1) - r p * z p) -
          (∑ n ∈ Finset.Ico p (q - 1), D n) := by
      rw [← sum_step_sub (fun n => r n * z n) hends, ← sum_sub_distrib]
      apply sum_congr rfl
      intro n hn
      calc
        z n = r n * (z (n + 1) - z n) :=
          hform n (Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp hn).1, by have := (Finset.mem_Ico.mp hn).2; omega⟩)
        _ = _ := by dsimp [D]; ring
    rw [ht, sub_add_cancel]
    ring
  have hnormD : ‖∑ n ∈ Finset.Ico p (q - 1), D n‖ ≤ 8 * |C| / l := by
    apply (norm_sum_le _ _).trans
    simpa only [D, norm_mul, hz, mul_one] using hv
  have hnorm₁ : ‖r (q - 1) * z q‖ ≤ 2 / l := by
    simpa [hz] using hr (q - 1) (Finset.mem_Ico.mpr ⟨hends, by omega⟩)
  have hnorm₂ : ‖r p * z p‖ ≤ 2 / l := by
    simpa [hz] using hr p (Finset.mem_Ico.mpr ⟨le_rfl, hpq'⟩)
  rw [heq]
  calc
    _ ≤ ‖r (q - 1) * z q‖ + ‖r p * z p‖ +
        ‖∑ n ∈ Finset.Ico p (q - 1), D n‖ + ‖z q‖ :=
      (norm_add_le _ _).trans
        (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ _ := by
      rw [hz]
      have h1 : 1 ≤ 1 / l := (le_div_iff₀ hl).mpr (by simpa using hlone)
      calc
        _ ≤ 2 / l + 2 / l + 8 * |C| / l + 1 / l := by linarith
        _ = _ := by ring

/-- Real endpoint bounds imply finiteness of the integer points, regardless of
which endpoints belong to the interval. -/
theorem finite_integer_trace {J : Set ℝ} (hlo : BddBelow J) (hhi : BddAbove J) :
    {n : ℤ | (n : ℝ) ∈ J}.Finite := by
  obtain ⟨a, ha⟩ := hlo
  obtain ⟨b, hb⟩ := hhi
  refine (Finset.Icc ⌈a⌉ ⌊b⌋).finite_toSet.subset ?_
  intro n hn
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (ha hn), Int.le_floor.mpr (hb hn)⟩

theorem firstDerivativeBound : FirstDerivativeBound := by
  classical
  intro I J g d l C hI hJ hJI hd hm hl hs hb hfinite
  let S := hfinite.toFinset
  have hmem (n : ℤ) : n ∈ S ↔ (n : ℝ) ∈ J := Set.Finite.mem_toFinset _
  have hsum : (∑ᶠ n : ℤ, if (n : ℝ) ∈ J then phase (g n) else 0) =
      ∑ n ∈ S, phase (g n) := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact sum_congr rfl fun n hn => ite_eq_left ((hmem n).mp hn)
    · intro n hn
      by_contra hnot
      have hnJ := mt (hmem n).mpr hnot
      simp [Function.mem_support, hnJ] at hn
  rw [hsum]
  by_cases hS : S.Nonempty
  · let p := S.min' hS
    let q := S.max' hS
    have hp := (hmem p).mp (S.min'_mem hS)
    have hq := (hmem q).mp (S.max'_mem hS)
    have hinterval : S = Finset.Icc p q := by
      ext n
      rw [Finset.mem_Icc]
      constructor
      · intro hn
        exact ⟨S.min'_le _ hn, S.le_max' _ hn⟩
      · intro hn
        exact (hmem n).mpr (hJ.ordConnected.out hp hq
          ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩)
    rw [hinterval]
    exact interval_sum_bound I g d l C p q hI hd hm hl hs hb (hJI hp) (hJI hq)
      (S.min'_le_max' hS)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS,
      show 0 ≤ (5 + 8 * |C|) / l by positivity]

open LocalUniformity (OneBoundedOnIntegers conjugate)
open LocalUniformity.ScalarLeadingSpec (SupportedOnSegment correlation)
open private correlation_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading

private theorem shift_sum_bound (N H : ℕ) (a : ℤ → ℂ) (hH : 0 < H)
    (ha : OneBoundedOnIntegers a) (hs : SupportedOnSegment N a) :
    ‖∑ n ∈ Finset.Icc 1 (N : ℤ), a n‖ ^ 2 ≤
      ((N : ℝ) + H) / H * ((N : ℝ) +
        2 * ∑ h ∈ Finset.Ioo 0 (H : ℤ), ‖correlation a N h‖) := by
  classical
  let T := Finset.Ioo (0 : ℤ) (H : ℤ)
  let U := Finset.Ioo (-(H : ℤ)) (H : ℤ)
  have hH' : 0 < (H : ℤ) := by exact_mod_cast hH
  have hdiag : ‖correlation a N 0‖ ≤ (N : ℝ) := by
    unfold correlation
    calc
      _ ≤ ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
        apply norm_sum_le_of_le
        intro n hn
        simp only [add_zero, norm_mul, conjugate, norm_star]
        exact (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)).trans
          (by simpa using ha n)
      _ = _ := by simp [Int.card_Icc]
  have hsplit : U = insert 0 (T ∪ T.image Neg.neg) := by
    ext t
    simp only [U, T, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ht
      by_cases hn : t < 0
      · exact Or.inr (Or.inr ⟨-t, by omega, by omega⟩)
      · by_cases hz : t = 0
        · exact Or.inl hz
        · exact Or.inr (Or.inl (by omega))
    · rintro (rfl | ht | ⟨k, hk, rfl⟩)
      · omega
      · omega
      · change -(H : ℤ) < -k ∧ -k < (H : ℤ)
        omega
  have hdisj : Disjoint T (T.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    simp only [T, Finset.mem_Ioo, Finset.mem_image]
    rintro t ht ⟨k, hk, rfl⟩
    change 0 < -k ∧ -k < (H : ℤ) at ht
    omega
  have hz : (0 : ℤ) ∉ T ∪ T.image Neg.neg := by simp [T]
  have hsym : (∑ h ∈ T.image Neg.neg, ‖correlation a N h‖) =
      ∑ h ∈ T, ‖correlation a N h‖ := by
    rw [sum_image (fun x _ y _ h => neg_injective h)]
    apply sum_congr rfl
    intro h hh
    rw [show Neg.neg h = -h from rfl, correlation_neg N a hs, conjugate, norm_star]
  have htotal : (∑ h ∈ U, ‖correlation a N h‖) ≤
      (N : ℝ) + 2 * ∑ h ∈ T, ‖correlation a N h‖ := by
    rw [hsplit, sum_insert hz, sum_union hdisj, hsym]
    linarith
  have hweighted :
      (∑ h ∈ U, Complex.ofReal ((H : ℝ) - |(h : ℝ)|) * correlation a N h).re ≤
      (H : ℝ) * ((N : ℝ) + 2 * ∑ h ∈ T, ‖correlation a N h‖) := by
    rw [Complex.re_sum]
    calc
      _ ≤ ∑ h ∈ U, (H : ℝ) * ‖correlation a N h‖ := by
        apply sum_le_sum
        intro h hh
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hh
        have habs : |(h : ℝ)| ≤ H := abs_le.mpr
          ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
        rw [Complex.re_ofReal_mul]
        calc
          _ ≤ ((H : ℝ) - |(h : ℝ)|) * ‖correlation a N h‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sub_nonneg.mpr habs)
          _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left htotal (by positivity)
  have hsharp := LocalUniformity.ScalarLeading.shiftInequality N H a hH ha hs
  have hw := mul_le_mul_of_nonneg_left hweighted
    (show 0 ≤ ((N : ℝ) + H) / (H : ℝ) ^ 2 by positivity)
  simp only [Complex.ofReal_sub, Complex.ofReal_natCast] at hw
  refine hsharp.trans (hw.trans_eq ?_)
  have hH0 : (H : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem translate_interval_sum (p q : ℤ) (hpq : p ≤ q) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc 1 ((q - p + 1).toNat : ℤ), f (p + n - 1)) =
      ∑ n ∈ Finset.Icc p q, f n := by
  have hh : ((q - p + 1).toNat : ℤ) = q - p + 1 := Int.toNat_of_nonneg (by omega)
  rw [hh]
  apply sum_bij (fun n _ => p + n - 1)
  · simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ e
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact ⟨n - p + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intros
    rfl

theorem translateCauchy : TranslateCauchy := by
  intro z p q M H hH hHM hlen hz hs
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hM : 0 < M := hHr.trans_le hHM
  have hM₁ : 1 ≤ M := (by exact_mod_cast hH : (1 : ℝ) ≤ H).trans hHM
  by_cases hpq : p ≤ q
  · let N := (q - p + 1).toNat
    let a (n : ℤ) := z (p + n - 1)
    have hN : (N : ℤ) = q - p + 1 := Int.toNat_of_nonneg (by omega)
    have hNr : (N : ℝ) = (q : ℝ) - p + 1 := by exact_mod_cast hN
    have hNM : (N : ℝ) ≤ 2 * M := by linarith
    have ha : SupportedOnSegment N a := by
      intro n hn
      apply hs
      simp only [Finset.mem_Icc, hN] at hn ⊢
      omega
    have hshift := shift_sum_bound N H a hH (fun n => hz _) ha
    have hcorr (h : ℤ) : correlation a N h =
        ∑ n ∈ Finset.Icc p q, z (n + h) * star (z n) := by
      unfold correlation
      have ht := translate_interval_sum p q hpq (fun n => z (n + h) * star (z n))
      change (∑ n ∈ Finset.Icc 1 (N : ℤ), z (p + n - 1 + h) * star (z (p + n - 1))) = _ at ht
      simpa only [a, conjugate, add_sub_right_comm _ h 1, ← add_assoc] using ht
    change ‖∑ n ∈ Finset.Icc 1 (N : ℤ), z (p + n - 1)‖ ^ 2 ≤ _ at hshift
    rw [show (∑ n ∈ Finset.Icc 1 (N : ℤ), z (p + n - 1)) =
         ∑ n ∈ Finset.Icc p q, z n from translate_interval_sum p q hpq z] at hshift
    simp only [hcorr] at hshift
    let R := ∑ h ∈ Finset.Ioo 0 (H : ℤ), ‖∑ n ∈ Finset.Icc p q, z (n + h) * star (z n)‖
    have hR : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
    have hb : ((N : ℝ) + H) / H * ((N : ℝ) + 2 * R) ≤
        (3 * M / H) * (2 * M + 2 * R) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (by linarith) hHr.le
      · linarith
      · positivity
      · positivity
    calc
      _ ≤ (3 * M / H) * (2 * M + 2 * R) / M ^ 2 :=
        div_le_div_of_nonneg_right (hshift.trans hb) (by positivity)
      _ = _ := by
        have hRdiv :
            (∑ h ∈ Finset.Ioo 0 (H : ℤ), ‖∑ n ∈ Finset.Icc p q,
              z (n + h) * star (z n)‖ / M) = R / M := by
          simp only [div_eq_mul_inv, R, sum_mul]
        rw [hRdiv]
        field_simp
        ring
  · simp [Finset.Icc_eq_empty hpq]

end

end OrdinaryV89.FirstDifference
