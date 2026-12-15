import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.MomentSingleton
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.MomentBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

open scoped BigOperators Topology
open Filter

namespace OrdinaryV89

noncomputable section

private theorem card_image_le_of_no_singleton {r : ℕ} {β : Type*}
    [DecidableEq β] (t : Fin r ⊕ Fin r → β)
    (h : ¬ ∃ p, ∀ q, t q = t p → q = p) :
    (Finset.univ.image t).card ≤ r := by
  classical
  let S := Finset.univ.image t
  have hfiber (a : β) (ha : a ∈ S) :
      2 ≤ (Finset.univ.filter (fun p => t p = a)).card := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hqp, hne⟩ : ∃ q, t q = t p ∧ q ≠ p := by
      by_contra! hn
      exact h ⟨p, hn⟩
    have hpq : ({p, q} : Finset (Fin r ⊕ Fin r)) ⊆
        Finset.univ.filter (fun x => t x = t p) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp
      · simp [hqp]
    simpa [Ne.symm hne] using Finset.card_le_card hpq
  have htotal := Finset.card_eq_sum_card_image t (Finset.univ : Finset (Fin r ⊕ Fin r))
  have hsum := Finset.sum_le_sum hfiber
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin] at hsum htotal
  change r + r = ∑ i ∈ S, (Finset.univ.filter (fun p => t p = i)).card at htotal
  change S.card ≤ r
  omega

private theorem card_of_small_images {m r : ℕ} (hrm : r ≤ m) {α : Type*} [Fintype α]
    (D : Finset α) (t : α → Fin r ⊕ Fin r → Fin m)
    (ht : Set.InjOn t D)
    (hD : ∀ a ∈ D, (Finset.univ.image (t a)).card ≤ r) :
    D.card ≤ m.choose r * r ^ (2 * r) := by
  classical
  -- Pad the image to r shifts. Record the padded set and the tuple valued in it.
  let C := (Finset.univ : Finset (Fin m)).powersetCard r
  have hpad (a : D) : ∃ S : C, ∀ p, t a p ∈ S.val := by
    obtain ⟨S, hsub, hS, hcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ _) (hD a a.property) (by simpa using hrm)
    exact ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hS, hcard⟩⟩,
      fun p => hsub (Finset.mem_image_of_mem _ (Finset.mem_univ p))⟩
  choose S hS using hpad
  let encode (a : D) : Σ s : C, (Fin r ⊕ Fin r → s.val) :=
    ⟨S a, fun p => ⟨t a p, hS a p⟩⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply ht a.property b.property
    funext p
    exact congrArg (fun x : Σ s : C, (Fin r ⊕ Fin r → s.val) => (x.2 p).val) hab
  have hcount := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Fintype.card_sigma] at hcount
  have hcard (s : C) : Fintype.card (Fin r ⊕ Fin r → s.val) = r ^ (2 * r) := by
    rw [Fintype.card_fun, Fintype.card_coe, (Finset.mem_powersetCard.mp s.property).2]
    simp [two_mul]
  simpa [hcard, C, Finset.card_powersetCard] using hcount

private theorem moment_tuple_bound {m r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {D : ℕ} (hD : D ≤ m.choose r * r ^ (2 * r)) :
    (D : ℝ) / (m : ℝ) ^ (2 * r) ≤ (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast hr.trans_le hrm
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hf : 0 < (r.factorial : ℝ) := by positivity
  have hc : (m.choose r : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by
    exact_mod_cast (show m.choose r * r.factorial ≤ m ^ r by
      rw [Nat.mul_comm (m.choose r), ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m r)
  have he := Real.pow_div_factorial_le_exp (r : ℝ) hr'.le r
  have he' : Real.exp (r : ℝ) = Real.exp 1 ^ r := by simp
  rw [he'] at he
  have hp (x : ℝ) : x ^ (2 * r) = (x ^ r) ^ 2 := by rw [mul_comm 2 r, pow_mul]
  calc
    (D : ℝ) / (m : ℝ) ^ (2 * r)
        ≤ ((m.choose r : ℝ) * (r : ℝ) ^ (2 * r)) / (m : ℝ) ^ (2 * r) := by
          gcongr
          exact_mod_cast hD
    _ ≤ (((m : ℝ) ^ r / (r.factorial : ℝ)) * (r : ℝ) ^ (2 * r)) /
        (m : ℝ) ^ (2 * r) := by
          gcongr
          exact (le_div_iff₀ hf).2 hc
    _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((r : ℝ) / (m : ℝ)) ^ r := by
          rw [hp, hp, div_pow]
          field_simp
    _ ≤ Real.exp 1 ^ r * ((r : ℝ) / (m : ℝ)) ^ r := by gcongr
    _ ≤ (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r := by
          rw [← mul_pow, mul_div_assoc, mul_assoc]
          apply pow_le_pow_left₀ (by positivity)
          have hx : 0 ≤ Real.exp 1 * ((r : ℝ) / m) := by positivity
          linarith only [hx]


private theorem norm_prefixAverage_nat_le_one (N : ℕ) (f : ArithmeticSequence)
    (hf : ∀ n, ‖f n‖ ≤ 1) : ‖prefixAverage (N : ℝ) f‖ ≤ 1 := by
  have hcard : (prefixIndices (N : ℝ)).card = N := by
    simp [prefixIndices, LocalUniformity.initialSegment, Nat.card_Icc]
  by_cases hN : N = 0
  · simp [hN, prefixAverage]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [prefixAverage, norm_div, Complex.norm_real, Real.norm_of_nonneg hN'.le,
    div_le_iff₀ hN', one_mul]
  calc
    ‖∑ n ∈ prefixIndices (N : ℝ), f n‖ ≤ ∑ n ∈ prefixIndices (N : ℝ), ‖f n‖ :=
      norm_sum_le _ _
    _ ≤ (N : ℝ) := by simpa [hcard] using
      (Finset.sum_le_sum (fun n (_ : n ∈ prefixIndices (N : ℝ)) => hf n))

private theorem norm_affineProduct_le_one {b : ArithmeticSequence} {k : ℕ}
    (F : MixedAffineFamily b k) (n : ℤ) :
    ‖affineProduct F.forms F.factors n‖ ≤ 1 := by
  rw [affineProduct, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ =>
    zeroExtend_mem_K _ (F.oneBounded i) _)

theorem moment_bound : MomentBoundSpec.momentBoundStatement := by
  classical
  intro b hb k m r F hr hrm d hd hratio A hres w hw
  let shift (t : A) : ℤ := (t.val.val : ℤ)
  let B (n : ℕ) (t : A) : ℂ := affineProduct F.forms F.factors ((n : ℤ) + shift t)
  let factor (p : (Fin r ⊕ Fin r)) : ℂ → ℂ := Sum.elim (fun _ => id) (fun _ => star) p
  let coefficient (t : (Fin r ⊕ Fin r) → A) : ℂ := ∏ p, factor p (w (t p).val)
  let correlation (t : (Fin r ⊕ Fin r) → A) (n : ℕ) : ℂ := ∏ p, factor p (B n (t p))
  let term (t : (Fin r ⊕ Fin r) → A) (n : ℕ) : ℂ := coefficient t * correlation t n
  let singleton (t : (Fin r ⊕ Fin r) → A) : Prop := ∃ p, ∀ q, t q = t p → q = p
  -- The finite sum over tuples with a singleton converges to zero.
  let G : Finset ((Fin r ⊕ Fin r) → A) := Finset.univ.filter singleton
  let D : Finset ((Fin r ⊕ Fin r) → A) := Finset.univ.filter (fun t => ¬ singleton t)
  have hD : D.card ≤ m.choose r * r ^ (2 * r) := by
    refine card_of_small_images hrm D (fun t p => (t p).val) ?_ ?_
    · intro t u _ _ he
      funext p
      exact Subtype.ext (congrFun he p)
    · intro t ht
      apply card_image_le_of_no_singleton
      have h := (Finset.mem_filter.mp ht).2
      exact fun ⟨p, hp⟩ => h ⟨p, fun q hq => hp q (congrArg Subtype.val hq)⟩
  have hnorm (p : (Fin r ⊕ Fin r)) (z : ℂ) : ‖factor p z‖ = ‖z‖ := by
    cases p <;> simp [factor]
  have hterm (t : (Fin r ⊕ Fin r) → A) (n : ℕ) : ‖term t n‖ ≤ 1 := by
    simp only [term, norm_mul, coefficient, correlation, norm_prod]
    simp only [hnorm]
    exact (mul_le_of_le_one_left (by positivity)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hw (t p).val))).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_affineProduct_le_one F _))
  have hgood (t : (Fin r ⊕ Fin r) → A) (ht : t ∈ G) :
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (term t)) atTop (𝓝 0) := by
    have hs := (Finset.mem_filter.mp ht).2
    have h := moment_singleton hb F hr d hd hratio (shift ∘ t)
      (fun p q => hres (t p).val (t p).property (t q).val (t q).property) (by
        obtain ⟨p, hp⟩ := hs
        exact ⟨p, fun q hq => hp q (Subtype.ext (Fin.ext (Int.ofNat.inj hq)))⟩)
    have hc : Tendsto (fun X : ℝ => prefixAverage X (correlation t)) atTop (𝓝 0) := by
      simpa only [correlation, Fintype.prod_sum_type, factor, Sum.elim_inl, Sum.elim_inr, id,
        Function.comp_apply, B] using h
    have hcNat := hc.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hmul := tendsto_const_nhds (x := coefficient t) |>.mul hcNat
    simpa only [Function.comp_def, term, prefixAverage, Finset.mul_sum, ← mul_div_assoc,
      mul_zero] using hmul
  let goodSum (N : ℕ) := ∑ t ∈ G, prefixAverage (N : ℝ) (term t)
  have hgoodSum : Tendsto goodSum atTop (𝓝 0) := by
    simpa [goodSum] using tendsto_finsetSum G hgood
  let S (n : ℕ) : ℂ := ∑ t : A, B n t * w t.val
  have hS (n : ℕ) : S n = ∑ t ∈ A,
      affineProduct F.forms F.factors ((n : ℤ) + (t.val : ℤ)) * w t := by
    exact A.sum_coe_sort (fun t =>
      affineProduct F.forms F.factors ((n : ℤ) + (t.val : ℤ)) * w t)
  have hexpand (n : ℕ) : (↑(‖S n‖ ^ (2 * r)) : ℂ) = ∑ t : (Fin r ⊕ Fin r) → A, term t n := by
    calc
      (↑(‖S n‖ ^ (2 * r)) : ℂ) = (S n) ^ r * (star (S n)) ^ r := by
        rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow]
        rfl
      _ = ∏ p : (Fin r ⊕ Fin r), ∑ t : A, factor p (B n t * w t.val) := by
        simp [Fintype.prod_sum_type, factor, S, star_sum]
      _ = ∑ t : (Fin r ⊕ Fin r) → A, term t n := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [term, coefficient, correlation, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        cases p <;> simp [factor, mul_comm]
  have hmean (N : ℕ) :
      (↑((∑ n ∈ prefixIndices (N : ℝ), ‖S n‖ ^ (2 * r)) / (N : ℝ)) : ℂ) =
        goodSum N + ∑ t ∈ D, prefixAverage (N : ℝ) (term t) := by
    rw [show goodSum N + ∑ t ∈ D, prefixAverage (N : ℝ) (term t) =
        ∑ t, prefixAverage (N : ℝ) (term t) from
      Finset.sum_filter_add_sum_filter_not _ _ _]
    simp only [Complex.ofReal_div, Complex.ofReal_sum, hexpand, prefixAverage, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hbound (N : ℕ) :
      (∑ n ∈ prefixIndices (N : ℝ), ‖S n‖ ^ (2 * r)) / (N : ℝ) ≤
        ‖goodSum N‖ + (D.card : ℝ) := by
    have hn := norm_add_le (goodSum N) (∑ t ∈ D, prefixAverage (N : ℝ) (term t))
    have hnonneg : 0 ≤ (∑ n ∈ prefixIndices (N : ℝ), ‖S n‖ ^ (2 * r)) / (N : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _)) (by positivity)
    rw [← hmean, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hn
    refine hn.trans (add_le_add_right ?_ _)
    exact (norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum (s := D)
        (fun t _ => norm_prefixAverage_nat_le_one N (term t) (hterm t)))
  let M (N : ℕ) : ℝ :=
    (∑ n ∈ prefixIndices (N : ℝ), ‖S n / (m : ℂ)‖ ^ (2 * r)) / (N : ℝ)
  let scale : ℝ := (m : ℝ) ^ (2 * r)
  have hm : 0 < (m : ℝ) := by exact_mod_cast hr.trans_le hrm
  have hscale : 0 < scale := pow_pos hm _
  have hM (N : ℕ) : M N ≤ (‖goodSum N‖ + (D.card : ℝ)) / scale := by
    unfold M
    simp only [norm_div, Complex.norm_natCast, div_pow, ← Finset.sum_div]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (hbound N) hscale.le
  have hlim : Tendsto (fun N : ℕ => (‖goodSum N‖ + (D.card : ℝ)) / scale)
      atTop (𝓝 ((D.card : ℝ) / scale)) := by
    simpa using (hgoodSum.norm.add tendsto_const_nhds).div_const scale
  have hlimsup : limsup M atTop ≤ (D.card : ℝ) / scale := by
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun N => show 0 ≤ M N by
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _))
        (by positivity)))
      ((tendsto_order.mp hlim).2 _ hy |>.mono (fun N h => ((hM N).trans_lt h).le))
  simpa only [M, hS] using hlimsup.trans (moment_tuple_bound hr hrm hD)

end
end OrdinaryV89
