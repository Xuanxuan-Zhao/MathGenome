import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IndependentSigns
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SignedTwists
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LiouvilleComparison
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianPoissonLaw
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal
open Finset

namespace ArithmeticShiftLaws

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IndependentSignsSpec

abbrev primitiveSign := IndependentSignsSpec.primitiveSign
abbrev markedSignedCounts := IndependentSignsSpec.markedSignedCounts
abbrev markedSignedCountsTarget := IndependentSignsSpec.markedSignedCountsTarget

private def bundledCountTwist (θ : ℝ) (N : ℕ) (e : Bool) (v w : ℝ) :
    CoreSpec.CompletePhase :=
  ShiftLimits.Phase.ofFun (signedCountTwist θ N e v w)
    (by simp [signedCountTwist, SignedTwistsSpec.signedCountTwist,
      SignedTwistsSpec.countTwist, SignedTwistsSpec.bandMultiplicity,
      CountRowsSpec.liouvillePhase, CountingFunctionsSpec.bigOmega, CoreSpec.primeExponent])
    (countTwistsMultiplicative θ N e v w).2.1
    (countTwistsMultiplicative θ N e v w).2.2

private theorem countTwist_uniform_bound {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 0 < q)
    (v w : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      primeDistance (q * N) (countTwist θ N v w) (fun _ => 1) ≤ B := by
  obtain ⟨err, he, hb⟩ := countTwistDistance θ hθ q hq v w
  refine ⟨v ^ 2 * 2 + 4 * θ + 1, by positivity, ?_⟩
  filter_upwards [hb, (countPrimeReciprocalRatio q hq).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num), he.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
    with N hN hr heN
  rw [mul_div_assoc] at hN
  exact hN.trans (by gcongr)

private theorem removeCountTwist (θ : ℝ) (N M L : ℕ) (hML : M ≤ L)
    (v w : ℝ) (g : CoreSpec.Phase) :
    primeDistance M liouvillePhase g ≤
      2 * (primeDistance M (signedCountTwist θ N true v w) g +
        primeDistance L (countTwist θ N v w) (fun _ => 1)) := by
  let P (K : ℕ) := (Finset.Icc 1 K).filter Nat.Prime
  let A (p : ℕ) := ‖(signedCountTwist θ N true v w p : ℂ) - (g p : ℂ)‖
  let B (p : ℕ) := ‖(countTwist θ N v w p : ℂ) - 1‖
  have hp (p : ℕ) : ‖(liouvillePhase p : ℂ) - (g p : ℂ)‖ ≤ A p + B p := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (signedCountTwist θ N true v w p : ℂ) _).trans
    have he : ‖(liouvillePhase p : ℂ) - (signedCountTwist θ N true v w p : ℂ)‖ = B p := by
      have ht : signedCountTwist θ N true v w p = liouvillePhase p * countTwist θ N v w p := by
        change liouvillePhase p ^ 1 * countTwist θ N v w p = _
        rw [pow_one]
      rw [ht, Circle.coe_mul]
      calc
        _ = ‖(liouvillePhase p : ℂ) * (1 - (countTwist θ N v w p : ℂ))‖ := by congr 1; ring
        _ = _ := by simp [B, norm_sub_rev]
    rw [he, add_comm]
  change (∑ p ∈ P M, ‖(liouvillePhase p : ℂ) - (g p : ℂ)‖ ^ 2 / (p : ℝ)) ≤ _
  calc
    _ ≤ ∑ p ∈ P M, 2 * (A p ^ 2 / (p : ℝ) + B p ^ 2 / (p : ℝ)) := by
      apply sum_le_sum
      intro p _
      rw [← add_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hp p) 2).trans (by nlinarith [sq_nonneg (A p - B p)])
    _ = 2 * (primeDistance M (signedCountTwist θ N true v w) g +
        ∑ p ∈ P M, B p ^ 2 / (p : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rfl
    _ ≤ _ := by
      gcongr
      exact sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (Icc_subset_Icc_right hML)) (fun _ _ _ => by positivity)

private theorem extendPrimeDistance (M L : ℕ) (hML : M ≤ L) (hM : 0 < M)
    (f g : CoreSpec.Phase) :
    primeDistance L f g ≤ primeDistance M f g + 4 * ((L : ℝ) / M) := by
  let P (K : ℕ) := (Finset.Icc 1 K).filter Nat.Prime
  let W (p : ℕ) := ‖(f p : ℂ) - (g p : ℂ)‖ ^ 2 / (p : ℝ)
  have hs : P M ⊆ P L := filter_subset_filter _ (Icc_subset_Icc_right hML)
  change ∑ p ∈ P L, W p ≤ (∑ p ∈ P M, W p) + _
  rw [← sum_sdiff hs]
  rw [add_comm (∑ p ∈ P L \ P M, W p)]
  apply add_le_add_right
  calc
    _ ≤ ∑ _p ∈ P L \ P M, (4 : ℝ) / M := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpL, hpM⟩ := mem_sdiff.mp hp
      have hmp : M ≤ p := by
        by_contra! h
        exact hpM (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hpL).1).1,
          h.le⟩, (mem_filter.mp hpL).2⟩)
      have hn : ‖(f p : ℂ) - (g p : ℂ)‖ ≤ 2 := by
        simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (f p : ℂ) (g p : ℂ)
      have hsq : ‖(f p : ℂ) - (g p : ℂ)‖ ^ 2 ≤ (4 : ℝ) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hn 2
        norm_num at this
        exact this
      exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hM)
          (show (M : ℝ) ≤ (p : ℝ) by exact_mod_cast hmp))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : (P L \ P M).card ≤ L := by
        simpa using (card_le_card ((sdiff_subset (s := P L) (t := P M)).trans (filter_subset _ _)))
      calc
        _ ≤ (L : ℝ) * (4 / M) := by gcongr
        _ = _ := by ring

private def residueWeight (d r : ℕ) (n : ℤ) : ℂ :=
  if n % (d : ℤ) = (r : ℤ) then 1 else 0

private theorem residueWeight_periodic (d r : ℕ) :
    Function.Periodic (residueWeight d r) (d : ℤ) := by
  intro n
  simp [residueWeight]

private theorem residueWeight_norm (d r : ℕ) (n : ℤ) :
    ‖residueWeight d r n‖ ≤ 1 := by unfold residueWeight; split <;> simp

private theorem bounded_sum_norm (M : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 M, f n‖ ≤ (M : ℝ) := by
  exact (norm_sum_le _ _).trans (by simpa using
    (sum_le_sum fun n (_ : n ∈ Finset.Icc 1 M) => hf n))

private theorem normalizedPrefixes
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    {θ : ℝ} (hθ : 0 < θ) {k q : ℕ} (hq : 0 < q) (h : Fin k → ℤ)
    (hh : Function.Injective h) (e : Fin k → Bool) (v w : Fin k → ℝ)
    (i : Fin k) (hi : e i = true) (d : ℕ+) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ q * N →
      ‖(∑ n ∈ Finset.Icc 1 M, residueWeight d r n *
        ∏ j, ((bundledCountTwist θ N (e j) (v j) (w j)).circleExtend
          ((n : ℤ) + h j) : ℂ)) / (q * N : ℕ)‖ < ε := by
  obtain ⟨C, M₀, hC, hinv⟩ := hI k h d (ε / 2) (Nat.succ_le_of_lt (Fin.pos i)) hh (half_pos hε)
  obtain ⟨B, hB, hbound⟩ := countTwist_uniform_bound hθ hq (v i) (w i)
  let D : ℝ := C + 2 * (C + B) + 4 * (2 / ε) + (max 2 k : ℕ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hqN : Tendsto (fun N : ℕ => q * N) atTop atTop :=
    tendsto_atTop_mono (fun n => by simpa using Nat.mul_le_mul_right n hq) tendsto_id
  have hlarge : ∀ᶠ N : ℕ in atTop, (M₀ : ℝ) < (ε / 2) * (q * N : ℕ) :=
    ((tendsto_natCast_atTop_atTop.comp hqN).const_mul_atTop (half_pos hε)).eventually_gt_atTop _
  filter_upwards [hbound, hqN.eventually (LiouvilleComparison.noComparison hsep D hD), hlarge,
    hqN.eventually_ge_atTop 1] with N hboundN hno hlargeN hL M hML
  let L := q * N
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  let f : Fin k → CoreSpec.CompletePhase := fun j => bundledCountTwist θ N (e j) (v j) (w j)
  let F : ℕ → ℂ := fun n => residueWeight d r n *
    ∏ j, (f j |>.circleExtend ((n : ℤ) + h j) : ℂ)
  have hF n : ‖F n‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    have hhprod : (∏ j, ((f j).circleExtend ((n : ℤ) + h j) : ℂ)) =
        ((∏ j, (f j).circleExtend ((n : ℤ) + h j) : Circle) : ℂ) :=
      (map_prod Circle.coeHom (fun j => (f j).circleExtend ((n : ℤ) + h j)) Finset.univ).symm
    rw [hhprod, Circle.norm_coe, mul_one]
    exact residueWeight_norm _ _ _
  change ‖(∑ n ∈ Finset.Icc 1 M, F n) / (L : ℂ)‖ < ε
  rw [norm_div, Complex.norm_natCast]
  by_cases hsmall : (M : ℝ) < (ε / 2) * L
  · exact ((div_lt_iff₀ hLpos).mpr
      ((bounded_sum_norm M F hF).trans_lt hsmall)).trans (half_lt_self hε)
  have hM : 0 < M := by
    have : (0 : ℝ) < M := (mul_pos (half_pos hε) hLpos).trans_le (le_of_not_gt hsmall)
    exact_mod_cast this
  have hM₀ : M₀ ≤ M := by
    exact_mod_cast (hlargeN.trans_le (le_of_not_gt hsmall)).le
  have hcorr : ‖APhaseEstimatesSpec.weightedPhaseCorrelation M (residueWeight d r) h f‖ < ε / 2 := by
    by_contra! hsurvive
    obtain ⟨a, χ, t, ha, ht, hd⟩ := hinv ⟨M, hM⟩ (residueWeight d r) f
      hM₀ (residueWeight_periodic _ _) (residueWeight_norm _ _) hsurvive i
    let g : CoreSpec.Phase := fun n => (characterStar χ * twist t) n
    have hd' : primeDistance M (signedCountTwist θ N true (v i) (w i)) g ≤ C := by
      change primeDistance M (signedCountTwist θ N (e i) (v i) (w i)) g ≤ C at hd
      simpa only [hi] using hd
    have hLm : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have ht' : |t| ≤ D * (L : ℝ) ^ D := by
      have hp : (M : ℝ) ^ max 2 k ≤ (L : ℝ) ^ max 2 k :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hML) _
      have hp' : (L : ℝ) ^ max 2 k ≤ (L : ℝ) ^ D := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hLm
        dsimp [D]
        linarith [show 0 ≤ 4 * (2 / ε) by positivity]
      exact ht.trans ((mul_le_mul_of_nonneg_left (hp.trans hp') hC.le).trans
        (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [show 0 ≤ 4 * (2 / ε) by positivity]) (by positivity)))
    have hr : (L : ℝ) / M ≤ 2 / ε := by
      rw [div_le_div_iff₀ (by exact_mod_cast hM) hε]
      linarith [le_of_not_gt hsmall]
    have hb := removeCountTwist θ N M L hML (v i) (w i) g
    have hext := extendPrimeDistance M L hML hM liouvillePhase g
    have hdist : primeDistance L liouvillePhase g ≤ D := by
      dsimp [D]
      linarith
    exact (not_lt_of_ge hdist) (hno (ha.trans (by dsimp [D]; linarith [show 0 ≤ 4 * (2 / ε) by positivity])) χ t ht')
  change ‖(∑ n ∈ Finset.Icc 1 M, F n) / (M : ℂ)‖ < ε / 2 at hcorr
  rw [norm_div, Complex.norm_natCast] at hcorr
  have hhc := (div_lt_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM)).mp hcorr
  exact (div_lt_iff₀ hLpos).mpr (hhc.trans
    ((mul_le_mul_of_nonneg_left (show (M : ℝ) ≤ L by exact_mod_cast hML) (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hLpos)))

private theorem intervalPrefix (L : ℕ) (hL : 0 < L) (u : ℝ) (F : ℕ → ℂ) :
    (∑ n ∈ Icc 1 L, if (n : ℝ) / L ≤ u then F n else 0) =
      ∑ n ∈ Icc 1 (min L ⌊u * (L : ℝ)⌋₊), F n := by
  classical
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, le_min_iff]
  rw [div_le_iff₀ (show (0 : ℝ) < L by exact_mod_cast hL)]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hn⟩
    exact ⟨h₁, h₂, (Nat.le_floor_iff (by linarith [show (0 : ℝ) ≤ n by positivity])).mpr hn⟩
  · rintro ⟨h₁, h₂, hn⟩
    have hp : 0 ≤ u * (L : ℝ) := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at hn
      omega
    exact ⟨⟨h₁, h₂⟩, (Nat.le_floor_iff hp).mp hn⟩

private theorem intervalDifference (L : ℕ) (hL : 0 < L) {a b : ℝ} (hab : a ≤ b)
    (F : ℕ → ℂ) :
    CoreSpec.prefixAverage L (fun n => if (n : ℝ) / L ∈ Set.Ioc a b then F n else 0) =
      (∑ n ∈ Icc 1 (min L ⌊b * (L : ℝ)⌋₊), F n) / (L : ℂ) -
      (∑ n ∈ Icc 1 (min L ⌊a * (L : ℝ)⌋₊), F n) / (L : ℂ) := by
  classical
  rw [← intervalPrefix L hL b, ← intervalPrefix L hL a, ← sub_div, ← sum_sub_distrib]
  unfold CoreSpec.prefixAverage
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [Set.mem_Ioc]
  by_cases ha : (n : ℝ) / L ≤ a
  · simp [ha, ha.trans hab, not_lt_of_ge ha]
  · simp [ha, lt_of_not_ge ha]

private theorem prefixAverage_norm_sub_le (N : ℕ) (f g : ℕ → ℂ) (D : ℕ → ℝ)
    (h : ∀ n, ‖f n - g n‖ ≤ D n) :
    ‖CoreSpec.prefixAverage N f - CoreSpec.prefixAverage N g‖ ≤ CoreSpec.prefixAverage N D := by
  unfold CoreSpec.prefixAverage
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun n _ => h n))
    (by positivity)

private theorem weightedGridVanishing
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    {θ : ℝ} (hθ : 0 < θ) (S : Finset ℚ) (q : ℕ) (hq : CommonGrid q S)
    (e : ℚ → Bool) (v w : ℚ → ℝ) (he : ∃ s ∈ S, e s = true)
    (d : ℕ+) (r : ℕ) (a b : ℝ) :
    Tendsto (fun N : ℕ => CoreSpec.prefixAverage (q * N) fun n =>
      if n % (q * (d : ℕ)) = q * (r % (d : ℕ)) ∧
          (n : ℝ) / (q * N : ℕ) ∈ Set.Ioc a b then
        ((∏ s ∈ S, signedCountTwist θ N (e s) (v s) (w s)
          ((n : ℤ) + gridSite q s).toNat : Circle) : ℂ)
      else 0) atTop (𝓝 0) := by
  classical
  obtain ⟨s, hs, hse⟩ := he
  let E : Fin S.card ≃ S := by simpa using (Fintype.equivFin S).symm
  let h (i : Fin S.card) := gridSite q (E i)
  have hh : Function.Injective h := fun i j hij => E.injective (Subtype.ext
    ((gridGeometry q S hq).1 (E i).property (E j).property hij))
  let m : ℕ+ := ⟨q * (d : ℕ), Nat.mul_pos hq.1 d.pos⟩
  let t := q * (r % (d : ℕ))
  let F (N n : ℕ) : ℂ := residueWeight m t n *
    ∏ j, ((bundledCountTwist θ N (e (E j)) (v (E j)) (w (E j))).circleExtend
      ((n : ℤ) + h j) : ℂ)
  have hF (N n : ℕ) :
      F N n = if n % (q * (d : ℕ)) = t then
        ((∏ s ∈ S, signedCountTwist θ N (e s) (v s) (w s)
            ((n : ℤ) + gridSite q s).toNat : Circle) : ℂ) else 0 := by
    have hres : ((n : ℤ) % (m.val : ℤ) = (t : ℤ)) ↔ n % m.val = t := by
      rw [← Int.natCast_emod, Int.natCast_inj]
    unfold F residueWeight
    rw [if_congr hres rfl rfl]
    change (if n % (q * (d : ℕ)) = t then (1 : ℂ) else 0) * _ = _
    split_ifs with hr
    · rw [one_mul]
      refine (map_prod Circle.coeHom (fun j =>
        (bundledCountTwist θ N (e (E j)) (v (E j)) (w (E j))).circleExtend
          ((n : ℤ) + h j)) Finset.univ).symm.trans ?_
      apply congrArg Circle.coeHom
      refine (Fintype.prod_equiv E
        (fun j => signedCountTwist θ N (e (E j)) (v (E j)) (w (E j))
          ((n : ℤ) + gridSite q (E j)).toNat)
        (fun j : S => signedCountTwist θ N (e j) (v j) (w j)
          ((n : ℤ) + gridSite q j).toNat) (fun _ => rfl)).trans (Finset.prod_coe_sort S (fun s : ℚ =>
          signedCountTwist θ N (e s) (v s) (w s) ((n : ℤ) + gridSite q s).toNat))
    · exact zero_mul _
  have hsplit (N : ℕ) : (fun n : ℕ =>
      if n % (q * (d : ℕ)) = t ∧ (n : ℝ) / (q * N : ℕ) ∈ Set.Ioc a b then
        ((∏ s ∈ S, signedCountTwist θ N (e s) (v s) (w s)
            ((n : ℤ) + gridSite q s).toNat : Circle) : ℂ) else 0) =
      fun n : ℕ => if (n : ℝ) / (q * N : ℕ) ∈ Set.Ioc a b then F N n else 0 := by
    funext n
    rw [hF]
    by_cases hr : n % (q * (d : ℕ)) = t <;>
      by_cases hu : (n : ℝ) / (q * N : ℕ) ∈ Set.Ioc a b <;> simp [hr]
  simp_rw [show q * (r % (d : ℕ)) = t from rfl, hsplit]
  by_cases hab : a ≤ b
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let i := E.symm ⟨s, hs⟩
    have hi : e (E i) = true := by simpa [i] using hse
    have H := normalizedPrefixes hI hsep hθ hq.1 h hh (e ∘ Subtype.val ∘ E)
      (v ∘ Subtype.val ∘ E) (w ∘ Subtype.val ∘ E) i hi m t (half_pos hε)
    filter_upwards [H, eventually_gt_atTop 0] with N hN hNpos
    have hpos := Nat.mul_pos hq.1 hNpos
    rw [dist_zero_right, intervalDifference _ hpos hab]
    exact (norm_sub_le _ _).trans_lt (by
      have hb := hN _ (min_le_left (q * N) ⌊b * (q * N : ℕ)⌋₊)
      have ha := hN _ (min_le_left (q * N) ⌊a * (q * N : ℕ)⌋₊)
      exact (add_lt_add hb ha).trans_eq (add_halves ε))
  · have hEmpty : Set.Ioc a b = ∅ := Set.Ioc_eq_empty (fun h => hab h.le)
    simp [hEmpty, CoreSpec.prefixAverage]

theorem signedFourierVanishing : signedFourierVanishingStatement := by
  classical
  intro hI hsep θ hθ S e v w he d r a b
  obtain ⟨q, hq⟩ := commonGridExists S
  let L (N n : ℕ) : ℂ :=
    ((∏ s ∈ S, signedCountTest θ N (e s) (v s) (w s)
      (ScaleReadingsSpec.primitiveArgument s n).toNat : Circle) : ℂ)
  let R (N n : ℕ) : ℂ :=
    ((∏ s ∈ S, gridPhase q s N (e s) (v s) *
      signedCountTwist θ N (e s) (v s) (w s)
        ((q : ℤ) * n + gridSite q s).toNat : Circle) : ℂ)
  let W (N : ℕ) (f : ℕ → ℂ) : ℕ → ℂ := fun n =>
    if n % (d : ℕ) = r % (d : ℕ) ∧ (n : ℝ) / N ∈ Set.Ioc a b then f n else 0
  have herror : Tendsto (fun N : ℕ =>
      CoreSpec.prefixAverage N (W N (L N)) - CoreSpec.prefixAverage N (W N (R N)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (signedFourierReduction θ hθ S q hq e v w)
    intro N
    apply prefixAverage_norm_sub_le
    intro n
    dsimp [W]
    split_ifs
    · exact le_rfl
    · simpa only [sub_self, norm_zero] using norm_nonneg (L N n - R N n)
  have hsmall : Tendsto (fun N : ℕ => CoreSpec.prefixAverage N (W N (R N))) atTop (𝓝 0) := by
    let G (N : ℕ) : ℂ := ((∏ s ∈ S, gridPhase q s N (e s) (v s) : Circle) : ℂ)
    let F (N n : ℕ) : ℂ := ((∏ s ∈ S, signedCountTwist θ N (e s) (v s) (w s)
      ((n : ℤ) + gridSite q s).toNat : Circle) : ℂ)
    let J (N : ℕ) := CoreSpec.prefixAverage (q * N) fun n =>
      if n % (q * (d : ℕ)) = q * (r % (d : ℕ)) ∧
          (n : ℝ) / (q * N : ℕ) ∈ Set.Ioc a b then F N n else 0
    have hJ : Tendsto J atTop (𝓝 0) := weightedGridVanishing hI hsep hθ S q hq e v w he d r a b
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm : (fun N => ‖CoreSpec.prefixAverage N (W N (R N))‖) =ᶠ[atTop]
        fun N => (q : ℝ) * ‖J N‖ := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hRf (n : ℕ) : W N (R N) n = G N * W N (fun j => F N (q * j)) n := by
        simp only [W]
        split_ifs
        · simp [R, G, F, Finset.prod_mul_distrib, Circle.coe_mul]
        · simp
      simp_rw [CoreSpec.prefixAverage, hRf, ← Finset.mul_sum, mul_div_assoc]
      change ‖G N * CoreSpec.prefixAverage N (W N (fun j => F N (q * j)))‖ = _
      rw [gridTests q d N r a b hq.1 d.pos hN (F N)]
      simp [G, J]
    have hv := (tendsto_zero_iff_norm_tendsto_zero.mp hJ).const_mul (q : ℝ)
    simpa using hv.congr' hnorm.symm
  have hsum := herror.add hsmall
  simpa only [zero_add, sub_add_cancel] using hsum

open scoped RealInnerProductSpace
open Set
open GaussianPoissonLawSpec (Observation MarkedObservation)
open private finiteObservation continuous_finiteObservation primitiveCellLaw from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianPoissonLaw

local instance (q : ℕ+) : NeZero q.val := ⟨q.ne_zero⟩

private def signValue (b : Bool) : ℂ := if b then -1 else 1

private theorem signValue_primitive (n : ℕ) (s : ℚ) :
    signValue (primitiveSign n s) =
      (liouvillePhase (ScaleReadingsSpec.primitiveArgument s n).toNat : ℂ) := by
  classical
  let m := (ScaleReadingsSpec.primitiveArgument s n).toNat
  have hneg : (-1 : Circle) ≠ 1 := by
    intro h
    have hc := congrArg Circle.coeHom h
    change (-1 : ℂ) = 1 at hc
    norm_num at hc
  change signValue (decide (liouvillePhase m = -1)) = (liouvillePhase m : ℂ)
  have hpow (k : ℕ) : (-1 : Circle) ^ k = 1 ∨ (-1 : Circle) ^ k = -1 := by
    induction k with
    | zero => exact Or.inl (pow_zero _)
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h
      · right; rw [h, one_mul]
      · left; rw [h]; simp
  rcases hpow (CountingFunctionsSpec.bigOmega m) with h | h
  · change liouvillePhase m = 1 at h
    simp [h, hneg.symm, signValue]
  · change liouvillePhase m = -1 at h
    simp [h, signValue]

private theorem centeredOmega_at_signed (N : ℕ) (z : ℤ) :
    CoreSpec.signedExtension 0 (CountRowsSpec.centeredOmega N) z =
      CountRowsSpec.centeredOmega N z.toNat := by
  by_cases hz : 0 < z
  · simp [CoreSpec.signedExtension, hz]
  · simp [CoreSpec.signedExtension, hz, Int.toNat_of_nonpos (le_of_not_gt hz),
      CountRowsSpec.centeredOmega]

private theorem bandCount_at_signed (θ : ℝ) (N : ℕ) (z : ℤ) :
    CoreSpec.signedExtension 0 (CountRowsSpec.poissonPrimeCount θ N) z =
      CountRowsSpec.poissonPrimeCount θ N z.toNat := by
  by_cases hz : 0 < z
  · simp [CoreSpec.signedExtension, hz]
  · simp [CoreSpec.signedExtension, hz, Int.toNat_of_nonpos (le_of_not_gt hz),
      CountRowsSpec.poissonPrimeCount]

private def countFourier (S : Finset ℚ) (v w : ℚ → ℝ) (x : Observation) : ℂ :=
  (Circle.exp (∑ s ∈ S, (v s * x.1 s + w s * x.2 s)) : ℂ)

private def signCharacter (B : Finset ℚ) (x : ℚ → Bool) : ℂ :=
  ∏ s ∈ B, signValue (x s)

private theorem countFourier_norm (S : Finset ℚ) (v w : ℚ → ℝ) (x : Observation) :
    ‖countFourier S v w x‖ = 1 := Circle.norm_coe _

private theorem signedFourier_as_character (θ : ℝ) (S B : Finset ℚ) (hB : B ⊆ S)
    (v w : ℚ → ℝ) (N n : ℕ) :
    ((∏ s ∈ S, signedCountTest θ N (decide (s ∈ B)) (v s) (w s)
      (ScaleReadingsSpec.primitiveArgument s n).toNat : Circle) : ℂ) =
      signCharacter B (primitiveSign n) *
        countFourier S v w (primitiveGaussianPoisson θ N n) := by
  classical
  let e (s : ℚ) := liouvillePhase (ScaleReadingsSpec.primitiveArgument s n).toNat
  let E (s : ℚ) := v s * CountRowsSpec.centeredOmega N
      (ScaleReadingsSpec.primitiveArgument s n).toNat +
    w s * CountRowsSpec.poissonPrimeCount θ N (ScaleReadingsSpec.primitiveArgument s n).toNat
  have hprod' : (∏ s ∈ S, e s ^ (decide (s ∈ B)).toNat) = ∏ s ∈ B, e s := by
    calc
      _ = ∏ s ∈ S, if s ∈ B then e s else 1 := by
        apply prod_congr rfl
        intro s _
        by_cases hm : s ∈ B <;> simp [hm]
      _ = _ := by rw [← prod_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr hB]
  change ((∏ s ∈ S, e s ^ (decide (s ∈ B)).toNat * Circle.exp (E s) : Circle) : ℂ) = _
  rw [Finset.prod_mul_distrib, hprod', Circle.coe_mul]
  have hsign : signCharacter B (primitiveSign n) = ((∏ s ∈ B, e s : Circle) : ℂ) := by
    unfold signCharacter
    simp_rw [signValue_primitive]
    exact (map_prod Circle.coeHom e B).symm
  rw [hsign]
  have hexp : (∏ s ∈ S, Circle.exp (E s)) = Circle.exp (∑ s ∈ S, E s) :=
    congrArg Additive.toMul (map_sum Circle.expHom E S).symm
  rw [hexp]
  unfold countFourier primitiveGaussianPoisson GaussianPoissonLawSpec.primitiveGaussianPoisson
  simp only [centeredOmega_at_signed, bandCount_at_signed, E]

private def cellAverage (d : ℕ+) (r : ℕ) (a b : ℝ) (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  CoreSpec.prefixAverage N (fun n =>
    if n % d.val = r % d.val ∧ (n : ℝ) / N ∈ Set.Ioc a b then F n else 0)

private theorem cellAverage_character_zero
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    {θ : ℝ} (hθ : 0 < θ) {S B : Finset ℚ} (hB : B ⊆ S) (hne : B.Nonempty)
    (v w : ℚ → ℝ) (d : ℕ+) (r : ℕ) (a b : ℝ) :
    Tendsto (fun N : ℕ => cellAverage d r a b N fun n =>
      signCharacter B (primitiveSign n) *
        countFourier S v w (primitiveGaussianPoisson θ N n)) atTop (𝓝 0) := by
  classical
  obtain ⟨s, hs⟩ := hne
  have ht := signedFourierVanishing hI hsep θ hθ S (fun s => decide (s ∈ B)) v w
    ⟨s, hB hs, by simp [hs]⟩ d r a b
  simpa only [cellAverage, signedFourier_as_character θ S B hB v w] using ht

open CountModelSpec (countSampleSet countSampleLaw)
open private uniformProbability from MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel

private theorem signCharacter_norm (B : Finset ℚ) (x : ℚ → Bool) :
    ‖signCharacter B x‖ = 1 := by
  unfold signCharacter
  rw [norm_prod]
  exact prod_eq_one (fun s _ => by cases x s <;> simp [signValue])

private theorem natCast_residue_eq {q : ℕ+} (r : ZMod q.val) (n : ℕ) :
    (n : ZMod q.val) = r ↔ n % q.val = r.val % q.val := by
  rw [Nat.mod_eq_of_lt (ZMod.val_lt r), ← ZMod.val_natCast]
  exact (ZMod.val_injective (n := q.val)).eq_iff.symm

private theorem cellAverage_eq_sum (d : ℕ+) (r : ZMod d.val) (a b : ℝ)
    (N : ℕ) (F : ℕ → ℂ) :
    cellAverage d r.val a b N F = (∑ n ∈ countSampleSet N d r (Ioc a b), F n) / (N : ℂ) := by
  classical
  unfold cellAverage CoreSpec.prefixAverage
  rw [← sum_filter]
  congr 2
  ext n
  simp only [mem_filter, mem_countSampleSet, natCast_residue_eq, Finset.mem_Icc]

private theorem interval_endpoint_error (d : ℕ+) (r : ZMod d.val) (a b : ℝ)
    (N : ℕ) (hN : 0 < N) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) :
    ‖(∑ n ∈ countSampleSet N d r (Ioo a b), F n) / (N : ℂ) -
      cellAverage d r.val a b N F‖ ≤ (1 : ℝ) / N := by
  classical
  let A := countSampleSet N d r (Ioo a b)
  let B := countSampleSet N d r (Ioc a b)
  have hAB : A ⊆ B := by
    intro n hn
    obtain ⟨hn, hnr, ha, hb⟩ := mem_countSampleSet.mp hn
    exact mem_countSampleSet.mpr ⟨hn, hnr, ha, hb.le⟩
  have hpt (n : ℕ) (hn : n ∈ B \ A) : (n : ℝ) / N = b := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hn
    obtain ⟨hn, hnr, ha, hb⟩ := mem_countSampleSet.mp h₁
    exact hb.antisymm (le_of_not_gt (fun hlt => h₂ (mem_countSampleSet.mpr ⟨hn, hnr, ha, hlt⟩)))
  have hcard : (B \ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm n hn
    have he := (hpt m hm).trans (hpt n hn).symm
    have hnz : (N : ℝ) ≠ 0 := by positivity
    field_simp at he
    exact_mod_cast he
  rw [cellAverage_eq_sum, ← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ‖(∑ n ∈ A, F n) - (∑ n ∈ B, F n)‖ ≤ 1
  rw [← sum_sdiff hAB, norm_sub_rev, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hF n).trans (by simpa using hcard))

private theorem openCellCharacterZero
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    {θ : ℝ} (hθ : 0 < θ) {S B : Finset ℚ} (hB : B ⊆ S) (hne : B.Nonempty)
    (v w : ℚ → ℝ) (d : ℕ+) (r : ZMod d.val) (a b : ℝ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ countSampleSet N d r (Ioo a b), signCharacter B (primitiveSign n) *
        countFourier S v w (primitiveGaussianPoisson θ N n)) / (N : ℂ)) atTop (𝓝 0) := by
  let F (N n : ℕ) := signCharacter B (primitiveSign n) *
    countFourier S v w (primitiveGaussianPoisson θ N n)
  have ht := cellAverage_character_zero hI hsep hθ hB hne v w d r.val a b
  apply ht.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat 1)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [dist_comm, dist_eq_norm]
  apply interval_endpoint_error d r a b N hN (F N)
  intro n
  change ‖signCharacter B (primitiveSign n) * countFourier S v w _‖ ≤ 1
  rw [norm_mul, signCharacter_norm, countFourier_norm, one_mul]

private def signPattern (T : Finset ℚ) (t : ℚ → Bool) (x : ℚ → Bool) : Prop :=
  ∀ s ∈ T, x s = t s

open Classical in
private def patternSample (T : Finset ℚ) (t : ℚ → Bool) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun n => signPattern T t (primitiveSign n))

open Classical in
private theorem signPattern_indicator (T : Finset ℚ) (t x : ℚ → Bool) :
    (if signPattern T t x then (1 : ℂ) else 0) =
      ((2 : ℂ) ^ T.card)⁻¹ * ∑ B ∈ T.powerset, signCharacter B t * signCharacter B x := by
  classical
  have hpoint (s : ℚ) : (if x s = t s then (1 : ℂ) else 0) =
      (2 : ℂ)⁻¹ * (1 + signValue (t s) * signValue (x s)) := by
    cases x s <;> cases t s <;> norm_num [signValue]
  have hprod : (if signPattern T t x then (1 : ℂ) else 0) =
      ∏ s ∈ T, if x s = t s then (1 : ℂ) else 0 := by
    by_cases h : signPattern T t x
    · simp only [h, ite_true]
      symm
      exact prod_eq_one (fun s hs => ite_eq_left (h s hs))
    · rw [ite_eq_right h]
      symm
      unfold signPattern at h
      push Not at h
      obtain ⟨s, hs, hne⟩ := h
      exact prod_eq_zero hs (ite_eq_right hne)
  simp_rw [hprod, hpoint, Finset.prod_mul_distrib, prod_const,
    Finset.prod_one_add, inv_pow, signCharacter, Finset.prod_mul_distrib]

private theorem patternSample_fourier_sub
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    {θ : ℝ} (hθ : 0 < θ) {S T : Finset ℚ} (hTS : T ⊆ S) (t : ℚ → Bool)
    (v w : ℚ → ℝ) (d : ℕ+) (r : ZMod d.val) (a b : ℝ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ patternSample T t (countSampleSet N d r (Ioo a b)),
          countFourier S v w (primitiveGaussianPoisson θ N n)) / (N : ℂ) -
      ((2 : ℂ) ^ T.card)⁻¹ *
        ((∑ n ∈ countSampleSet N d r (Ioo a b),
          countFourier S v w (primitiveGaussianPoisson θ N n)) / (N : ℂ))) atTop (𝓝 0) := by
  classical
  let A (N : ℕ) := countSampleSet N d r (Ioo a b)
  let F (N n : ℕ) := countFourier S v w (primitiveGaussianPoisson θ N n)
  let H (N : ℕ) (B : Finset ℚ) := (∑ n ∈ A N, signCharacter B (primitiveSign n) * F N n) / (N : ℂ)
  have h (N : ℕ) :
      (∑ n ∈ patternSample T t (A N), F N n) / (N : ℂ) =
        ((2 : ℂ) ^ T.card)⁻¹ * ∑ B ∈ T.powerset, signCharacter B t * H N B := by
    unfold patternSample
    rw [sum_filter]
    have hite (n : ℕ) : (if signPattern T t (primitiveSign n) then F N n else 0) =
        (if signPattern T t (primitiveSign n) then (1 : ℂ) else 0) * F N n := by
      split <;> simp
    simp_rw [hite, signPattern_indicator, mul_assoc, sum_mul, ← mul_sum]
    rw [sum_comm]
    simp only [Finset.sum_div, mul_assoc, ← Finset.mul_sum, mul_div_assoc, H]
  have hz : Tendsto (fun N : ℕ =>
      ((2 : ℂ) ^ T.card)⁻¹ * ∑ B ∈ T.powerset.erase ∅, signCharacter B t * H N B)
      atTop (𝓝 0) := by
    have ht (B) (hB : B ∈ T.powerset.erase ∅) : Tendsto (fun N => H N B) atTop (𝓝 0) :=
      openCellCharacterZero hI hsep hθ ((mem_powerset.mp (mem_erase.mp hB).2).trans hTS)
        (nonempty_iff_ne_empty.mpr (mem_erase.mp hB).1) v w d r a b
    simpa using (tendsto_finsetSum (T.powerset.erase ∅) (fun B hB =>
      (ht B hB).const_mul (signCharacter B t))).const_mul (((2 : ℂ) ^ T.card)⁻¹)
  apply hz.congr'
  filter_upwards [] with N
  change _ = (∑ n ∈ patternSample T t (A N), F N n) / (N : ℂ) -
    ((2 : ℂ) ^ T.card)⁻¹ * ((∑ n ∈ A N, F N n) / (N : ℂ))
  rw [h N, ← add_sum_erase (s := T.powerset) (a := ∅) _ (empty_mem_powerset T)]
  simp [signCharacter, H]
  ring

open private countVector_inner countVector_closedEmbedding from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MomentLimit

private def sampleOn (A : Finset ℕ) : ProbabilityMeasure ℕ :=
  if h : A.Nonempty then ⟨Measure.uniformOfFinset A, uniformProbability h⟩
  else ⟨Measure.dirac 0, inferInstance⟩

private theorem sampleOn_integral (A : Finset ℕ) (h : A.Nonempty) (F : ℕ → ℂ) :
    (∫ n, F n ∂(sampleOn A).toMeasure) = (∑ n ∈ A, F n) / (A.card : ℂ) := by
  unfold sampleOn
  rw [dite_eq_left h]
  change (∫ n, F n ∂Measure.uniformOfFinset A) = _
  rw [Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp [integral_smul_measure, integral_dirac, div_eq_mul_inv, mul_comm, Finset.sum_mul]
  · exact fun n _ => (integrable_dirac (by simp)).smul_measure (by finiteness)

private theorem countSampleLaw_eq_sampleOn (N : ℕ) (q : ℕ+) (r : ZMod q.val) (I : Set ℝ) :
    countSampleLaw N q r I = sampleOn (countSampleSet N q r I) := rfl

private theorem patternDensity
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    {θ : ℝ} (hθ : 0 < θ) (T : Finset ℚ) (t : ℚ → Bool)
    (d : ℕ+) (r : ZMod d.val) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
        ((patternSample T t (countSampleSet N d r (Ioo a b))).card : ℝ) / N)
      atTop (𝓝 (((2 : ℝ) ^ T.card)⁻¹ * ((b - a) / d.val))) := by
  have hd := countCellDensity d r a b (Ioo a b) ha hab hb Subset.rfl Ioo_subset_Icc_self
  have he := patternSample_fourier_sub hI hsep hθ (Subset.rfl (s := T))
    t (fun _ => 0) (fun _ => 0) d r a b
  simp only [countFourier, zero_mul, add_zero, sum_const_zero, Circle.exp_zero, Circle.coe_one,
    sum_const, nsmul_eq_mul, mul_one] at he
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hd).const_mul
    (((2 : ℂ) ^ T.card)⁻¹)
  have hh := he.add hc
  have hg : Tendsto (fun N : ℕ =>
      ((patternSample T t (countSampleSet N d r (Ioo a b))).card : ℂ) / (N : ℂ)) atTop
      (𝓝 (((2 : ℂ) ^ T.card)⁻¹ * ((b - a : ℝ) / d.val : ℝ))) := by
    simpa only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast,
      zero_add, sub_add_cancel] using hh
  have hk := Complex.continuous_re.continuousAt.tendsto.comp hg
  simpa only [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.ofReal_re] using hk

private theorem charFun_countSample (S : Finset ℚ) (a : EuclideanSpace ℝ (S ⊕ S))
    (v w : ℚ → ℝ) (hv : ∀ s : S, v s = a (Sum.inl s)) (hw : ∀ s : S, w s = a (Sum.inr s))
    (θ : ℝ) (N : ℕ) (A : Finset ℕ) (hA : A.Nonempty) :
    charFun (((sampleOn A).map (fun n => countVectorEmbedding
      (finiteObservation S (primitiveGaussianPoisson θ N n)))) : Measure _) a =
      (∑ n ∈ A, countFourier S v w (primitiveGaussianPoisson θ N n)) / (A.card : ℂ) := by
  rw [charFun_apply, ProbabilityMeasure.toMeasure_map,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop), sampleOn_integral _ hA]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [real_inner_comm, countVector_inner]
  unfold countFourier
  rw [Circle.coe_exp, sum_add_distrib]
  congr 3
  have hp (x : Observation) :
      (∑ i : S, a (Sum.inl i) * (finiteObservation S x).1 i) +
          ∑ i : S, a (Sum.inr i) * ((finiteObservation S x).2 i : ℝ) =
        (∑ s ∈ S, v s * x.1 s) + ∑ s ∈ S, w s * (x.2 s : ℝ) := by
    congr 1
    · rw [← Finset.sum_coe_sort S (fun s : ℚ => v s * x.1 s)]
      simp only [hv, finiteObservation]
    · rw [← Finset.sum_coe_sort S (fun s : ℚ => w s * (x.2 s : ℝ))]
      simp only [hw, finiteObservation]
  exact hp _

private theorem signedCellLaw
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    (θ : ℝ≥0) (hθ : 0 < θ) (d : ℕ+) (r : ZMod d.val)
    (l u : ℝ) (hl : 0 < l) (hu : u ≤ 1) (hlu : l < u)
    (S T : Finset ℚ) (hTS : T ⊆ S) (t : ℚ → Bool) :
    Tendsto (fun N : ℕ => (sampleOn (patternSample T t (countSampleSet N d r (Ioo l u)))).map
      (fun n => finiteObservation S (primitiveGaussianPoisson θ N n))) atTop
      (𝓝 (gaussianPoissonTarget S S θ)) := by
  classical
  let A (N : ℕ) := countSampleSet N d r (Ioo l u)
  let B (N : ℕ) := patternSample T t (A N)
  let X (N : ℕ) := fun n => finiteObservation S (primitiveGaussianPoisson θ N n)
  let f : ((S → ℝ) × (S → ℕ)) → EuclideanSpace ℝ (S ⊕ S) := countVectorEmbedding
  let ν := gaussianPoissonTarget S S θ
  have hf := countVector_closedEmbedding (ι := S) (κ := S)
  have hfcomp (P : ProbabilityMeasure ℕ) (N : ℕ) :
      (P.map (X N)).map f = P.map (f ∘ X N) :=
    by
      apply Subtype.ext
      change (((P.map (X N)).map f).toMeasure) = (P.map (f ∘ X N)).toMeasure
      simp only [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map (show Measurable f from hf.continuous.measurable)
        (Measurable.of_discrete : Measurable (X N))
  have hθ' : (0 : ℝ) < θ := hθ
  have hA := countCellDensity d r l u (Ioo l u) hl.le hlu hu Subset.rfl Ioo_subset_Icc_self
  have hB := patternDensity hI hsep hθ' T t d r l u hl.le hlu hu
  let c : ℝ := (u - l) / d.val
  let p : ℝ := ((2 : ℝ) ^ T.card)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have heventual (C : ℕ → Finset ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
      (hC : Tendsto (fun N : ℕ => ((C N).card : ℝ) / N) atTop (𝓝 c₀)) :
      ∀ᶠ N : ℕ in atTop, (C N).Nonempty := by
    filter_upwards [hC.eventually_const_lt hc₀] with N hN
    by_contra! hne
    rw [hne] at hN
    simp at hN
  have hAe := heventual A hc hA
  have hBe := heventual B (mul_pos hp hc) hB
  have htrue := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (primitiveCellLaw θ hθ d r l u hl hu hlu S) hf.continuous
  have hlimit : Tendsto (fun N : ℕ => ((sampleOn (B N)).map (X N)).map f) atTop
      (𝓝 (ν.map f)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro a
    let v (s : ℚ) := if hs : s ∈ S then a (Sum.inl ⟨s, hs⟩) else 0
    let w (s : ℚ) := if hs : s ∈ S then a (Sum.inr ⟨s, hs⟩) else 0
    have hv (s : S) : v s = a (Sum.inl s) := dite_eq_left s.property
    have hw (s : S) : w s = a (Sum.inr s) := dite_eq_left s.property
    let G (N n : ℕ) := countFourier S v w (primitiveGaussianPoisson θ N n)
    let W (N : ℕ) := (∑ n ∈ A N, G N n) / (N : ℂ)
    let V (N : ℕ) := (∑ n ∈ B N, G N n) / (N : ℂ)
    have hchar (N : ℕ) (C : Finset ℕ) (hC : C.Nonempty) :
        charFun ((sampleOn C).map (f ∘ X N) : Measure _) a =
          (∑ n ∈ C, G N n) / (C.card : ℂ) := charFun_countSample S a v w hv hw θ N C hC
    have hch := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htrue a
    change Tendsto (fun N : ℕ =>
      charFun (((countSampleLaw N d r (Ioo l u)).map (X N)).map f : Measure _) a) _ _ at hch
    simp_rw [countSampleLaw_eq_sampleOn, hfcomp] at hch
    let z := charFun (ν.map f : Measure _) a
    have hW : Tendsto W atTop (𝓝 ((c : ℂ) * z)) := by
      refine (((Complex.continuous_ofReal.continuousAt.tendsto.comp hA).mul hch)).congr' ?_
      filter_upwards [hAe] with N hn
      simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [hchar N (A N) hn]
      have hx : ((A N).card : ℂ) ≠ 0 := by exact_mod_cast hn.card_ne_zero
      change ((A N).card : ℂ) / (N : ℂ) *
        ((∑ n ∈ A N, G N n) / ((A N).card : ℂ)) = W N
      dsimp only [W]
      field_simp
    have hV : Tendsto V atTop (𝓝 ((p * c : ℝ) * z)) := by
      have hdiff := patternSample_fourier_sub hI hsep hθ' hTS t v w d r l u
      have h := hdiff.add (hW.const_mul (((2 : ℂ) ^ T.card)⁻¹))
      simpa only [A, B, G, W, V, Function.comp_apply, zero_add, sub_add_cancel,
        Complex.ofReal_mul, p, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
        mul_assoc] using h
    have hBc := Complex.continuous_ofReal.continuousAt.tendsto.comp hB
    have hpc : (↑(p * c) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hp hc).ne'
    have hR := hV.div hBc hpc
    rw [mul_div_cancel_left₀ _ hpc] at hR
    refine hR.congr' ?_
    filter_upwards [hBe, eventually_gt_atTop 0] with N hbn hN
    rw [hfcomp, hchar N (B N) hbn]
    simp only [Pi.div_apply, Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast]
    change V N / (((B N).card : ℂ) / (N : ℂ)) = _
    dsimp only [V]
    rw [div_div_div_cancel_right₀ (by exact_mod_cast hN.ne')]
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  apply (FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure f hf).tendsto_nhds_iff.mpr
  exact (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto (ν.map f)).comp hlimit

open private countResidueFiber isClopen_countResidueFiber markedTarget_rectangle
  restrictObservation continuous_restrictObservation restrictObservation_comp
  target_map_restrictObservation from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianPoissonLaw
open private uniformPrefix_real_apply from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists

private def signCylinder (T : Finset ℚ) (t : ℚ → Bool) : Set (ℚ → Bool) :=
  {x | signPattern T t x}

private theorem isOpen_signCylinder (T : Finset ℚ) (t : ℚ → Bool) :
    IsOpen (signCylinder T t) := by
  have he : signCylinder T t = (fun x : ℚ → Bool => fun s : T => x s.val) ⁻¹'
      {fun s : T => t s.val} := by
    ext x
    simp [signCylinder, signPattern]
    constructor
    · intro h
      funext s
      exact h s s.property
    · intro h s hs
      exact congrFun h ⟨s, hs⟩
  rw [he]
  exact (isOpen_discrete _).preimage (continuous_pi fun s => continuous_apply s.val)

private def fairSignMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure fairSignMeasure := by
  unfold fairSignMeasure
  infer_instance

private theorem fairSignMeasure_singleton (b : Bool) :
    fairSignMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> norm_num [fairSignMeasure, bernoulliMeasure_def, Measure.add_apply,
    Measure.smul_apply, ENNReal.coe_sub]
  all_goals
    rw [← show ((↑((2 : ℝ≥0)⁻¹) : ℝ≥0∞)) = (2 : ℝ≥0∞)⁻¹ by
      norm_num [ENNReal.coe_inv]]
    congr 1
    apply NNReal.eq
    norm_num [unitInterval.coe_symm_eq]

private theorem signCylinder_mass (T : Finset ℚ) (t : ℚ → Bool) :
    (Measure.infinitePi (fun _ : ℚ => fairSignMeasure)).real (signCylinder T t) =
      ((2 : ℝ) ^ T.card)⁻¹ := by
  have he : signCylinder T t = MeasureTheory.cylinder (α := fun _ : ℚ => Bool) T {fun s : T => t s.val} := by
    ext x
    simp only [signCylinder, signPattern, Set.mem_ofPred_eq, MeasureTheory.cylinder, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      funext s
      exact h s s.property
    · intro h s hs
      exact congrFun h ⟨s, hs⟩
  rw [measureReal_def, he, Measure.infinitePi_cylinder _ (measurableSet_singleton _),
    Measure.pi_singleton]
  simp [fairSignMeasure_singleton, inv_pow]

set_option synthInstance.maxSize 512 in
private theorem signedTarget_rectangle (θ : ℝ≥0) (d : ℕ+) (r : ZMod d.val)
    (l u : ℝ) (hl : 0 < l) (hu : u ≤ 1) (hlu : l < u) (S T : Finset ℚ) (t : ℚ → Bool)
    {D : Set ((S → ℝ) × (S → ℕ))} (hD : MeasurableSet D) :
    (markedSignedCountsTarget θ).toMeasure.real
      (signCylinder T t ×ˢ ((countResidueFiber d r ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D))) =
      (((2 : ℝ) ^ T.card)⁻¹ * ((u - l) / d.val)) *
        (gaussianPoissonTarget S S θ).toMeasure.real D := by
  change ((Measure.infinitePi (fun _ : ℚ => fairSignMeasure)).prod
    (markedGaussianPoissonTarget θ).toMeasure).real _ = _
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    signCylinder_mass, markedTarget_rectangle θ d r l u hl.le hu hlu S hD, mul_assoc]

set_option synthInstance.maxSize 512 in
private theorem signedEmpirical_rectangle (θ : ℝ≥0) (N d : ℕ+) (r : ZMod d.val)
    (l u : ℝ) (S T : Finset ℚ) (t : ℚ → Bool)
    {D : Set ((S → ℝ) × (S → ℕ))} (hD : MeasurableSet D)
    (hn : (patternSample T t (countSampleSet N d r (Ioo l u))).Nonempty) :
    (markedSignedCounts θ N).toMeasure.real
      (signCylinder T t ×ˢ ((countResidueFiber d r ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D))) =
      (((patternSample T t (countSampleSet N d r (Ioo l u))).card : ℝ) / (N : ℕ)) *
        (((sampleOn (patternSample T t (countSampleSet N d r (Ioo l u)))).map
          (fun n => finiteObservation S (primitiveGaussianPoisson θ N n))).toMeasure.real D) := by
  classical
  let f (n : ℕ) := finiteObservation S (primitiveGaussianPoisson θ N n)
  let A := patternSample T t (countSampleSet N d r (Ioo l u))
  let E := signCylinder T t ×ˢ ((countResidueFiber d r ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D))
  have hE : MeasurableSet E :=
    (isOpen_signCylinder T t).measurableSet.prod
      (((isClopen_countResidueFiber d r).2.measurableSet.prod measurableSet_Ioo).prod
        ((continuous_finiteObservation S).measurable hD))
  let X : ℕ → SignedObservation := fun n =>
    (primitiveSign n, (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ)),
      primitiveGaussianPoisson θ N n))
  change ((ShiftLimits.ProcessSpec.uniformPrefix N).map X).toMeasure.real E =
    (A.card : ℝ) / (N : ℕ) * ((sampleOn A).map f).toMeasure.real D
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete hE]
  change (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ).real (X ⁻¹' E) = _
  rw [uniformPrefix_real_apply]
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete hD]
  have hfilter : ((Finset.Icc 1 (N : ℕ)).filter (· ∈ X ⁻¹' E)) =
      A.filter (· ∈ f ⁻¹' D) := by
    ext n
    simp only [mem_filter, X, E, Set.mem_prod, Set.mem_preimage]
    change (_ ∧ _ ∧ (OrdinaryV89.ProfiniteInt.residue d.val
      (n : ResidueSpecs.profiniteIntValue) = r ∧ _) ∧ _) ↔ _
    rw [map_natCast]
    simp only [A, patternSample, mem_filter, mem_countSampleSet, Finset.mem_Icc, signCylinder,
      Set.mem_ofPred_eq, f]
    tauto
  rw [hfilter]
  unfold sampleOn
  rw [dite_eq_left (show A.Nonempty from hn)]
  change _ = (A.card : ℝ) / (N : ℕ) *
    (Measure.uniformOfFinset A (f ⁻¹' D)).toReal
  rw [Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_ne_zero
  field_simp

set_option synthInstance.maxSize 512 in
private theorem signedRectangleLimit
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hsep : EDataSpec.RoughSeparation)
    (θ : ℝ≥0) (hθ : 0 < θ) (d : ℕ+) (r : ZMod d.val)
    (l u : ℝ) (hl : 0 < l) (hu : u ≤ 1) (hlu : l < u) (S T : Finset ℚ) (t : ℚ → Bool)
    {D : Set ((S → ℝ) × (S → ℕ))} (hD : MeasurableSet D)
    (hnull : (gaussianPoissonTarget S S θ).toMeasure (frontier D) = 0)
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => markedSignedCounts θ (N j)
      (signCylinder T t ×ˢ ((countResidueFiber d r ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D))))
      atTop (𝓝 (markedSignedCountsTarget θ
        (signCylinder T t ×ˢ ((countResidueFiber d r ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D))))) := by
  classical
  let V := S ∪ T
  let f := restrictObservation (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hf := continuous_restrictObservation (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hcell := (patternDensity hI hsep (show (0 : ℝ) < θ from hθ) T t d r l u hl.le hlu hu).comp hN
  have hcond := (signedCellLaw hI hsep θ hθ d r l u hl hu hlu V T
    (Finset.subset_union_right) t).comp hN
  have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hcond hf
  have hm : Tendsto (fun j => (sampleOn
      (patternSample T t (countSampleSet (N j) d r (Ioo l u)))).map
        (fun n => finiteObservation S (primitiveGaussianPoisson θ (N j) n))) atTop
      (𝓝 (gaussianPoissonTarget S S θ)) := by
    rw [show (gaussianPoissonTarget S S θ) = (gaussianPoissonTarget V V θ).map f from
      Subtype.ext
        (target_map_restrictObservation θ (Finset.subset_union_left (s₁ := S) (s₂ := T))).symm]
    refine hproj.congr' (Eventually.of_forall fun j => ?_)
    apply Subtype.ext
    let P := sampleOn (patternSample T t (countSampleSet (N j) d r (Ioo l u)))
    let X (n : ℕ) := primitiveGaussianPoisson θ (N j) n
    change ((P.map (finiteObservation V ∘ X)).map f).toMeasure =
      (P.map (finiteObservation S ∘ X)).toMeasure
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (show Measurable f from hf.measurable) Measurable.of_discrete
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hm hnull
  have href := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hprob
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun j => (markedSignedCounts θ (N j)).toMeasure.real _) atTop
    (𝓝 ((markedSignedCountsTarget θ).toMeasure.real _))
  rw [signedTarget_rectangle θ d r l u hl hu hlu S T t hD]
  refine (hcell.mul href).congr' ?_
  filter_upwards [hcell.eventually_const_lt (show
    0 < (((2 : ℝ) ^ T.card)⁻¹ * ((u - l) / d.val)) by positivity)] with j hj
  have hn : (patternSample T t (countSampleSet (N j) d r (Ioo l u))).Nonempty := by
    by_contra! hn
    change 0 < ((patternSample T t (countSampleSet (N j) d r (Ioo l u))).card : ℝ) / (N j : ℕ) at hj
    simp [hn] at hj
  exact (signedEmpirical_rectangle θ (N j) d r l u S T t hD hn).symm

private def signCells : Set (Set (ℚ → Bool)) :=
  {A | ∃ T t, A = signCylinder T t}

private theorem signCells_pi : IsPiSystem signCells := by
  classical
  rintro _ ⟨S, s, rfl⟩ _ ⟨T, t, rfl⟩ ⟨x, hx₁, hx₂⟩
  have hxS : signPattern S s x := hx₁
  have hxT : signPattern T t x := hx₂
  refine ⟨S ∪ T, x, ?_⟩
  ext y
  change (signPattern S s y ∧ signPattern T t y) ↔ signPattern (S ∪ T) x y
  constructor
  · rintro ⟨hyS, hyT⟩ i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (hyS i hi).trans (hxS i hi).symm
    · exact (hyT i hi).trans (hxT i hi).symm
  · intro hy
    exact ⟨fun i hi => (hy i (Finset.mem_union_left T hi)).trans (hxS i hi),
      fun i hi => (hy i (Finset.mem_union_right S hi)).trans (hxT i hi)⟩

private theorem signCells_nhds {G : Set (ℚ → Bool)} (hG : IsOpen G) {x} (hx : x ∈ G) :
    ∃ A ∈ signCells, x ∈ A ∧ A ⊆ G := by
  classical
  have hB := isTopologicalBasis_pi
    (fun _ : ℚ => isTopologicalBasis_singletons Bool)
  obtain ⟨_, ⟨V, T, hV, rfl⟩, hxV, hVG⟩ := hB.exists_subset_of_mem_open hx hG
  refine ⟨signCylinder T x, ⟨T, x, rfl⟩, (fun _ _ => rfl), ?_⟩
  intro y hy
  apply hVG
  intro i hi
  obtain ⟨b, hb⟩ := hV i hi
  have hxi := hxV i hi
  have hxy : y i = x i := hy i hi
  rwa [hxy]

open private interiorPosition interiorPosition_open interiorPosition_conull
  markedCountCells markedCountCells_pi markedCountCells_open markedCountCells_nhds
  tendsto_of_openCellConvergence factorialModulus from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianPoissonLaw

set_option synthInstance.maxSize 512 in
theorem signedCountsLaw : signedCountsLawStatement := by
  intro hI hsep θ hθ N hN
  have hU : IsOpen (univ ×ˢ interiorPosition : Set SignedObservation) :=
    isOpen_univ.prod interiorPosition_open
  have hnull : (markedSignedCountsTarget θ).toMeasure
      (univ ×ˢ interiorPosition : Set SignedObservation)ᶜ = 0 := by
    rw [show (univ ×ˢ interiorPosition : Set SignedObservation)ᶜ =
        univ ×ˢ interiorPositionᶜ by ext; simp]
    change ((Measure.infinitePi (fun _ : ℚ => fairSignMeasure)).prod
      (markedGaussianPoissonTarget θ).toMeasure) (univ ×ˢ interiorPositionᶜ) = 0
    rw [Measure.prod_prod, interiorPosition_conull, mul_zero]
  apply tendsto_of_openCellConvergence hU hnull (signCells_pi.prod (markedCountCells_pi θ))
  · rintro _ ⟨_, ⟨T, t, rfl⟩, B, hB, rfl⟩
    exact (isOpen_signCylinder T t).prod (markedCountCells_open hB)
  · intro G hG x hx hxU
    obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.mp hG x.1 x.2 hx
    obtain ⟨C, hC, hxC, hCA⟩ := signCells_nhds hA hxA
    obtain ⟨D, hD, hxD, hDB⟩ := markedCountCells_nhds θ hB hxB hxU.2
    exact ⟨C ×ˢ D, ⟨C, hC, D, hD, rfl⟩, ⟨hxC, hxD⟩, (prod_mono hCA hDB).trans hAB⟩
  · rintro _ ⟨_, ⟨T, t, rfl⟩, _, ⟨_, ⟨_, ⟨k, r, rfl⟩, _, ⟨l, u, hl, hu, hlu, rfl⟩, rfl⟩,
      _, ⟨S, D, hD, hfrontier, rfl⟩, rfl⟩, rfl⟩
    exact signedRectangleLimit hI hsep θ hθ (factorialModulus k) r l u hl hu hlu S T t
      hD.measurableSet hfrontier N hN

end
end ArithmeticShiftLaws
