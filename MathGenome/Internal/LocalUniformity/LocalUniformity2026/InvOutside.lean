import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvOutside
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Substitute
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvOutside

open InvSizeSpec InvPolySpec InvOutsideSpec

noncomputable section

universe u v

private theorem weight_zero {r : ℕ} (q : ℕ) (offset origin : Fin r → ℤ)
    {α β : Fin r → ℕ} (h : ¬ ∀ i, β i ≤ α i) :
    reverseWeight q offset origin α β = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold reverseWeight
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [SubstituteSpec.binomialCoefficient, Nat.choose_eq_zero_of_lt hi]

private theorem degree_le {r : ℕ} {α β : Fin r → ℕ} (h : ∀ i, β i ≤ α i) :
    totalDegree β ≤ totalDegree α :=
  Finset.sum_le_sum (fun i _ => h i)

private theorem expand_monomial {r k : ℕ} (q : ℕ) (offset origin : Fin r → ℤ)
    (_hq : 0 < q) (α : MultiIndex r k) (x : Fin r → ℝ) :
    monomial α.val (reversePoint q offset origin x) =
      ∑ β : MultiIndex r k, reverseWeight q offset origin α.val β.val * monomial β.val x := by
  classical
  let a : Fin r → ℝ := fun _ => 1 / (q : ℝ)
  let b : Fin r → ℝ := fun i => ((origin i : ℝ) - (offset i : ℝ)) / (q : ℝ)
  let R : Fin r → ℝ := fun i => max 1 (max |a i| |b i|)
  have hR : ∀ i, 1 ≤ R i := fun _ => le_max_left _ _
  have ha : ∀ i, |a i| ≤ R i := fun _ => (le_max_left _ _).trans (le_max_right _ _)
  have hb : ∀ i, |b i| ≤ R i := fun _ => (le_max_right _ _).trans (le_max_right _ _)
  have eqpt (i : Fin r) : reversePoint q offset origin x i = a i * x i + b i := by
    simp [reversePoint, a, b, div_eq_inv_mul]
    ring
  simp only [monomial, eqpt, (Substitute.product_binomial r α.val a b x R hR ha hb).1]
  let box := Fintype.piFinset (fun i => Finset.range (α.val i + 1))
  let indices := Finset.univ.filter (fun β : MultiIndex r k => ∀ i, β.val i ≤ α.val i)
  change (∑ β ∈ box, ∏ i, _) = _
  calc
    _ = ∑ β ∈ indices, reverseWeight q offset origin α.val β.val * ∏ i, x i ^ β.val i := by
      have hbox (β : Fin r → ℕ) : β ∈ box ↔ ∀ i, β i ≤ α.val i := by
        simp [box, Fintype.mem_piFinset]
      apply Finset.sum_bij (fun β h => ⟨β, (degree_le ((hbox β).mp h)).trans α.property⟩)
      · intro β h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbox β).mp h⟩
      · intro β _ γ _ h
        exact congrArg Subtype.val h
      · intro β h
        have hβ : ∀ i, β.val i ≤ α.val i := by simpa [indices] using h
        exact ⟨β.val, (hbox _).mpr hβ, Subtype.ext rfl⟩
      · intro β _
        simp [reverseWeight, a, b, Finset.prod_mul_distrib]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro β _ hβ
      have hn : ¬ ∀ i, β.val i ≤ α.val i := by simpa [indices] using hβ
      rw [weight_zero q offset origin hn, zero_mul]

theorem reverseAdapted : reverseAdaptedStatement.{u,v} := by
  intro N k r F p q offset origin hq
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  let p' : AdaptedPolynomial F r :=
    { coefficient := reverseCoefficient q offset origin p.coefficient
      mem_layer := by
        intro β
        rw [← (hL _).1]
        apply Submodule.sum_mem (L.layer (totalDegree β.val)).toSubmodule
        intro α _
        by_cases h : ∀ i, β.val i ≤ α.val i
        · apply Submodule.smul_mem (L.layer (totalDegree β.val)).toSubmodule
          apply L.decreasing (degree_le h)
          change p.coefficient α ∈ (L.layer (totalDegree α.val) : Set N.Algebra)
          rw [(hL _).1]
          exact p.mem_layer α
        · rw [weight_zero q offset origin h, zero_smul]
          exact (L.layer _).zero_mem }
  refine ⟨p', fun _ => rfl, ?_⟩
  intro x
  apply congrArg N.exp
  simp only [AdaptedPolynomial.logPolynomial, p', reverseCoefficient, Finset.smul_sum,
    smul_smul, expand_monomial q offset origin hq, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem power_one_le {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ A ^ C :=
  one_le_pow₀ (by linarith)

private theorem Q_one_le {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C :=
  Real.one_le_exp (by unfold power; positivity)

private theorem absorb (F : ℝ) (C e : ℕ) :
    ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A → F * Q A C ^ e ≤ Q A D := by
  obtain ⟨l, hl⟩ := exists_nat_ge F
  refine ⟨C + l + e + 1, ?_⟩
  intro A hA
  have hpos : 0 ≤ A := by linarith
  have he : (l : ℝ) + e ≤ A ^ (l + e + 1) := by
    have aux (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast n.lt_two_pow_self.le
    rw [← Nat.cast_add]
    exact (aux (l + e)).trans ((pow_le_pow_right₀ (by norm_num) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) hA _))
  have hlog : F ≤ Real.exp (l : ℝ) := hl.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    _ ≤ Real.exp (l : ℝ) * Q A C ^ e := mul_le_mul_of_nonneg_right hlog (pow_nonneg (Real.exp_pos _).le _)
    _ = Real.exp ((l : ℝ) + A ^ C * (e : ℝ)) := by
      rw [Q, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold power
      ring
    _ ≤ _ := by
      rw [Q, Real.exp_le_exp, power, show C + l + e + 1 = C + (l + e + 1) by omega,
        pow_add]
      calc
        _ ≤ A ^ C * ((l : ℝ) + e) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr (power_one_le hA C)) (Nat.cast_nonneg (α := ℝ) l)]
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

private theorem weight_formula {r : ℕ} {q : ℕ} (hq : 0 < q)
    (offset origin : Fin r → ℤ) (α β : Fin r → ℕ) :
    reverseWeight q offset origin α β =
      ((∏ i, (α i).choose (β i) * (origin i - offset i) ^ (α i - β i) : ℤ) : ℝ) /
        (q : ℝ) ^ totalDegree α := by
  classical
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [reverseWeight, SubstituteSpec.binomialCoefficient, one_div, div_pow, inv_pow]
  rw [show (∏ i, _) = ∏ i : Fin r,
      ((α i).choose (β i) : ℝ) * ((origin i : ℝ) - (offset i : ℝ)) ^ (α i - β i) /
        (q : ℝ) ^ (α i) from by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : β i ≤ α i
      · conv_rhs => rw [show (q : ℝ) ^ α i = (q : ℝ) ^ β i * (q : ℝ) ^ (α i - β i) by
          rw [← pow_add, Nat.add_sub_of_le hi]]
        field_simp
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  push_cast
  rfl

theorem rationalReverse : rationalReverseStatement.{u,v} := by
  intro N k r M d B p q D offset origin hq hD hp
  obtain ⟨p', hcoeff, heval⟩ := reverseAdapted N k r _ p q offset origin hq
  refine ⟨p', heval, ?_⟩
  intro β j
  choose z hz using fun α => hp α j
  let a (α : MultiIndex r k) : ℤ :=
    ∏ i, (α.val i).choose (β.val i) * (origin i - offset i) ^ (α.val i - β.val i)
  refine ⟨∑ α : MultiIndex r k, a α * (q : ℤ) ^ (k - totalDegree α.val) * z α, ?_⟩
  rw [hcoeff, reverseCoefficient, map_sum]
  simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro α _
  rw [weight_formula hq, ← hz α]
  change (D : ℝ) * (q : ℝ)^k * (((a α : ℝ) / (q : ℝ)^totalDegree α.val) * _) = _
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdeg := α.property
  rw [show (q : ℝ)^k = (q : ℝ)^(k - totalDegree α.val) * (q : ℝ)^totalDegree α.val by
    rw [← pow_add, Nat.sub_add_cancel hdeg]]
  field_simp


private theorem weight_bound {r : ℕ} {q : ℕ} (hq : 0 < q)
    (offset origin : Fin r → ℤ) {α β : Fin r → ℕ} (hab : ∀ i, β i ≤ α i)
    {R : ℝ} (_hR : 0 ≤ R) (h : ∀ i, |(origin i : ℝ) - (offset i : ℝ)| ≤ R) :
    |reverseWeight q offset origin α β| ≤
      (2 : ℝ) ^ totalDegree α * R ^ (totalDegree α - totalDegree β) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [weight_formula hq, abs_div, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ totalDegree α)]
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ hq')).trans
  push_cast
  rw [Finset.abs_prod]
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_pow]
  calc
    _ ≤ ∏ i : Fin r, (2 : ℝ) ^ α i * R ^ (α i - β i) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) (h i) _) (by positivity) (by positivity)
      exact_mod_cast Nat.choose_le_two_pow (α i) (β i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      simp only [totalDegree]
      rw [Finset.sum_tsub_distrib]
      intro i _
      exact hab i

private theorem weighted_error {r k : ℕ} {q n m C : ℕ} {A : ℝ} (hA : 2 ≤ A)
    (hq : 0 < q) (hn : 0 < n) (hm : 0 < m)
    (hlen : (n : ℝ) / Q A C ≤ (m : ℝ)) (offset origin : Fin r → ℤ)
    (hoff : ∀ i, |(origin i : ℝ) - (offset i : ℝ)| ≤ Q A C * n)
    (α β : MultiIndex r k) {e : ℝ} (he : |e| ≤ Q A C / (m : ℝ) ^ totalDegree α.val) :
    |reverseWeight q offset origin α.val β.val * e| ≤
      ((2 : ℝ) ^ k * (Q A C) ^ (2 * k + 1)) / (n : ℝ) ^ totalDegree β.val := by
  have hQ : 1 ≤ Q A C := Q_one_le hA C
  have hQp : 0 < Q A C := Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hab : ∀ i, β.val i ≤ α.val i
  · let a := totalDegree α.val
    let b := totalDegree β.val
    have hba : b ≤ a := degree_le hab
    have hak : a ≤ k := α.property
    have hma : (n : ℝ) ^ a ≤ ((m : ℝ) * Q A C) ^ a :=
      pow_le_pow_left₀ hn'.le ((div_le_iff₀ hQp).mp hlen) _
    rw [mul_pow] at hma
    have he' : |e| ≤ (Q A C) ^ (a + 1) / (n : ℝ) ^ a := by
      have ht := (le_div_iff₀ (pow_pos hm' a)).mp he
      apply (le_div_iff₀ (pow_pos hn' a)).mpr
      rw [pow_succ]
      calc
        _ ≤ |e| * ((m : ℝ) ^ a * Q A C ^ a) :=
          mul_le_mul_of_nonneg_left hma (abs_nonneg _)
        _ = Q A C ^ a * (|e| * (m : ℝ) ^ a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
    rw [abs_mul]
    calc
      _ ≤ ((2 : ℝ) ^ a * (Q A C * n) ^ (a - b)) *
          ((Q A C) ^ (a + 1) / (n : ℝ) ^ a) :=
        mul_le_mul (weight_bound hq offset origin hab (by positivity) hoff) he'
          (abs_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ a * (Q A C) ^ ((a - b) + (a + 1))) / (n : ℝ) ^ b := by
        rw [mul_pow, pow_add (Q A C), show (n : ℝ) ^ a = (n : ℝ) ^ (a - b) * (n : ℝ) ^ b by
          rw [← pow_add, Nat.sub_add_cancel hba]]
        simp only [pow_add]
        field_simp
            _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hak)
          (pow_le_pow_right₀ hQ (by omega)) (by positivity) (by positivity)
  · rw [weight_zero q offset origin hab, zero_mul, abs_zero]
    positivity

theorem smoothReverse : smoothReverseStatement.{u,v} := by
  intro k r C
  obtain ⟨D, hD⟩ := absorb ((Fintype.card (MultiIndex r k) : ℝ) * 2 ^ k) C (2*k+1)
  refine ⟨D, ?_⟩
  intro N M d n m B A p q offset origin hA hn hq _ hlen hoff hp
  obtain ⟨p', hcoeff, heval⟩ := reverseAdapted N k r _ p q offset origin hq
  refine ⟨p', heval, hn, ?_⟩
  intro β j
  rw [hcoeff, reverseCoefficient, map_sum]
  simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : MultiIndex r k,
          ((2 : ℝ) ^ k * (Q A C) ^ (2 * k + 1)) / (n : ℝ) ^ totalDegree β.val :=
      Finset.sum_le_sum (fun α _ =>
        weighted_error hA hq hn hp.1 hlen offset origin hoff α β (hp.2 α j))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right (hD A hA) (by positivity)


private theorem Rj_mono {d C D n j : ℕ} {A : ℝ} {x : Fin d → ℝ} (hA : 2 ≤ A)
    (hCD : C ≤ D) (h : Rj A C n j x) : Rj A D n j x := by
  obtain ⟨hn, hj, q, a, e, hq, hqC, h⟩ := h
  have hQ := (InvSize.boundsMonotone A C D hA hCD).2
  exact ⟨hn, hj, q, a, e, hq, hqC.trans hQ, fun i =>
    ⟨(h i).1, (h i).2.trans (div_le_div_of_nonneg_right hQ (by positivity))⟩⟩

private theorem controlledSubspace_mono {d C D : ℕ} {A : ℝ}
    {W : Submodule ℝ (Fin d → ℝ)} (hA : 2 ≤ A) (hCD : C ≤ D)
    (h : ControlledSubspace A C W) : ControlledSubspace A D W := by
  obtain ⟨l, B, hd, hl, hB, hi, hs⟩ := h
  obtain ⟨hp, hq⟩ := InvSize.boundsMonotone A C D hA hCD
  exact ⟨l, B, hd.trans hp, hl.trans hp, fun i j => (hB i j).trans hq, hi, hs⟩

private theorem sum_with_denominator {ι : Type*} [Fintype ι]
    (s : Finset ι) {D : ℕ} (hD : 0 < D) (q : ι → ℕ) (z : ι → ℤ)
    (hq : ∀ t ∈ s, 0 < q t) (hdvd : ∀ t ∈ s, q t ∣ D) :
    ∃ a : ℤ, (∑ t ∈ s, (z t : ℝ) / (q t : ℝ)) = (a : ℝ) / (D : ℝ) := by
  refine ⟨∑ t ∈ s, z t * ((D / q t : ℕ) : ℤ), ?_⟩
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have hDn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hqn : (q t : ℝ) ≠ 0 := by exact_mod_cast (hq t ht).ne'
  have hmul : ((D / q t : ℕ) : ℝ) * (q t : ℝ) = D := by
    exact_mod_cast Nat.div_mul_cancel (hdvd t ht)
  simp only [Int.cast_mul, Int.cast_natCast]
  field_simp
  linear_combination -(z t : ℝ) * hmul

theorem errorReverse : errorReverseStatement := by
  classical
  intro k r C
  obtain ⟨C₁, h₁⟩ := RatN.quotientMembership C
  let C₀ := max C C₁
  let t := Fintype.card (MultiIndex r k)
  obtain ⟨C₂, h₂⟩ := absorb ((t : ℝ) * 2 ^ k) C₀ (2 * k + 1)
  obtain ⟨C₃, h₃⟩ := absorb 1 C₀ (k + t)
  let U := max C₀ (max C₂ C₃)
  obtain ⟨D, hD⟩ := RatN.quotientMembership U
  refine ⟨D, ?_⟩
  intro A n m d q offset origin W X hA hn hm hq hqC hmC hoff hW hctrl hX β hβ
  let J := Finset.univ.filter (fun α : MultiIndex r k => ∀ i, β.val i ≤ α.val i)
  have hJ (α : MultiIndex r k) (hα : α ∈ J) : totalDegree β.val ≤ totalDegree α.val :=
    degree_le (Finset.mem_filter.mp hα).2
  have hs (α : J) :
      ∃ (w : Fin d → ℝ) (D : ℕ) (a : Fin d → ℤ) (e : Fin d → ℝ),
        w ∈ W (totalDegree α.val.val) ∧ 0 < D ∧ (D : ℝ) ≤ Q A C₀ ∧
        ∀ j, X α j = w j + (a j : ℝ) / (D : ℝ) + e j ∧
          |e j| ≤ Q A C₀ / (m : ℝ) ^ totalDegree α.val.val := by
    obtain ⟨w, hw, hs⟩ := (h₁ A m (totalDegree α.val.val) d hA _ _).1
      (hX α (hβ.trans_le (hJ α α.property)))
    obtain ⟨_, _, D, a, e, hD, hqD, he⟩ :=
      Rj_mono hA (le_max_right C C₁) hs
    refine ⟨w, D, a, e, hw, hD, hqD, ?_⟩
    intro j
    have h := (he j).1
    change X α j - w j = _ at h
    exact ⟨by linarith, (he j).2⟩
  choose w den a e hw hden hdenC he using hs
  let c (α : MultiIndex r k) := reverseWeight q offset origin α.val β.val
  let v : Fin d → ℝ := ∑ α : J, c α • w α
  have hv : v ∈ W (totalDegree β.val) := by
    apply Submodule.sum_mem
    intro α _
    exact Submodule.smul_mem _ _ (hW (hJ α α.property) (hw α))
  have eqsum : reverseCoefficient q offset origin X β = ∑ α : J, c α • X α := by
    change (∑ α : MultiIndex r k, c α • X α) = ∑ α : ↥J, c α.val • X α.val
    rw [Finset.sum_coe_sort J (fun α : MultiIndex r k => c α • X α)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro α _ ha
    have hnot : ¬ ∀ i, β.val i ≤ α.val i := by simpa [J] using ha
    dsimp only [c]
    rw [weight_zero q offset origin hnot, zero_smul]
  let p (α : J) := q ^ totalDegree α.val.val * den α
  let L : ℕ := q ^ k * ∏ α : J, den α
  have hL : 0 < L :=
    Nat.mul_pos (pow_pos hq _) (Finset.prod_pos (fun α _ => hden α))
  have hp (α : J) : 0 < p α := Nat.mul_pos (pow_pos hq _) (hden α)
  have hpL (α : J) : p α ∣ L :=
    Nat.mul_dvd_mul (pow_dvd_pow q α.val.property)
      (Finset.dvd_prod_of_mem den (Finset.mem_univ α))
  have hQ := (InvSize.boundsMonotone A C C₀ hA (le_max_left C C₁)).2
  have hJC : Fintype.card J ≤ t := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hLC : (L : ℝ) ≤ Q A U := by
    have H := (InvSize.boundsMonotone A C₃ U hA
      (le_trans (le_max_right C₂ C₃) (le_max_right C₀ (max C₂ C₃)))).2
    apply le_trans _ ((by simpa only [one_mul] using h₃ A hA : Q A C₀ ^ (k+t) ≤ Q A C₃).trans H)
    simp only [L, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, pow_add]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (hqC.trans hQ) _) ?_
      (Finset.prod_nonneg (fun _ _ => by positivity)) (pow_nonneg (Real.exp_pos _).le _)
    calc
      _ ≤ ∏ _ : J, Q A C₀ := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun α _ => hdenC α)
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ]
        exact pow_le_pow_right₀ (Q_one_le hA C₀) hJC
  let E : Fin d → ℝ := fun j => ∑ α : J, c α * e α j
  let Z (α : J) (j : Fin d) : ℤ :=
    (∏ i, ((α.val.val i).choose (β.val i) : ℤ) *
      (origin i - offset i) ^ (α.val.val i - β.val i)) * a α j
  have hparts (j : Fin d) :
      reverseCoefficient q offset origin X β j - v j =
        (∑ α : J, (Z α j : ℝ) / (p α : ℝ)) + E j := by
    rw [eqsum]
    simp only [v, E, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [(he α j).1]
    dsimp only [c]
    rw [weight_formula hq]
    simp [Z, p]
    ring
  have hE (j : Fin d) : |E j| ≤ Q A U / (n : ℝ) ^ totalDegree β.val := by
    have hlen : (n : ℝ) / Q A C₀ ≤ (m : ℝ) := by
      exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hQ).trans hmC
    have hoff' i := (hoff i).trans (mul_le_mul_of_nonneg_right hQ (by positivity : (0 : ℝ) ≤ n))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : J, ((2 : ℝ) ^ k * Q A C₀ ^ (2 * k + 1)) / (n : ℝ) ^ totalDegree β.val :=
        Finset.sum_le_sum (fun α _ =>
          weighted_error hA hq hn hm hlen offset origin hoff' α β (he α j).2)
      _ ≤ _ := by
        have H := (InvSize.boundsMonotone A C₂ U hA
          (le_trans (le_max_left C₂ C₃) (le_max_right C₀ (max C₂ C₃)))).2
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_div_assoc, ← mul_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine le_trans ?_ ((h₂ A hA).trans H)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hJC) (by positivity))
          (pow_nonneg (Real.exp_pos _).le _)
  choose b hb using fun j => sum_with_denominator Finset.univ hL p (fun α => Z α j)
    (fun α _ => hp α) (fun α _ => hpL α)
  apply (hD A n (totalDegree β.val) d hA _ _).2
  · exact controlledSubspace_mono hA
      (le_trans (le_max_left C C₁) (le_max_left C₀ (max C₂ C₃))) (hctrl _ hβ β.property)
  · exact ⟨v, hv, hn, hβ, L, b, E, hL, hLC, fun j => ⟨(hparts j).trans (by rw [hb]), hE j⟩⟩


open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec
open private lowerCentral_trivial exp_zero exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

private theorem degree_add {r : ℕ} (α β : Fin r → ℕ) :
    totalDegree (α + β) = totalDegree α + totalDegree β :=
  Finset.sum_add_distrib

private theorem monomial_add {r : ℕ} (α β : Fin r → ℕ) (x : Fin r → ℝ) :
    monomial (α + β) x = monomial α x * monomial β x := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

variable {N : NilpotentLieGroup.{u,v}} {k r : ℕ}

private def bracketCoefficients
    (g h : MultiIndex r k → N.Algebra) (β : MultiIndex r k) : N.Algebra := by
  classical
  exact ∑ ij : MultiIndex r k × MultiIndex r k,
    if ij.1.val + ij.2.val = β.val then ⁅g ij.1, h ij.2⁆ else 0

private theorem bracket_mem_layer (L : BchSpec.LieFiltration N k)
    {g h : MultiIndex r k → N.Algebra}
    (hg : ∀ β, g β ∈ L.layer (totalDegree β.val))
    (hh : ∀ β, h β ∈ L.layer (totalDegree β.val)) (β : MultiIndex r k) :
    bracketCoefficients g h β ∈ L.layer (totalDegree β.val) := by
  classical
  apply Submodule.sum_mem (L.layer (totalDegree β.val)).toSubmodule
  intro ij _
  split_ifs with hij
  · rw [← hij, degree_add]
    exact L.bracket_mem _ _ (hg ij.1) (hh ij.2)
  · exact (L.layer _).zero_mem

private theorem eval_bracket (L : BchSpec.LieFiltration N k)
    {g h : MultiIndex r k → N.Algebra}
    (hg : ∀ β, g β ∈ L.layer (totalDegree β.val))
    (hh : ∀ β, h β ∈ L.layer (totalDegree β.val)) (x : Fin r → ℝ) :
    (∑ β, monomial β.val x • bracketCoefficients g h β) =
      ⁅(∑ β, monomial β.val x • g β), (∑ β, monomial β.val x • h β)⁆ := by
  classical
  simp only [bracketCoefficients, Finset.smul_sum, sum_lie, lie_sum, smul_lie, lie_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type (f := fun ij : MultiIndex r k × MultiIndex r k =>
      monomial ij.2.val x • monomial ij.1.val x • ⁅g ij.1, h ij.2⁆)]
  apply Finset.sum_congr rfl
  intro ij _
  obtain ⟨i, j⟩ := ij
  by_cases hdeg : totalDegree (i.val + j.val) ≤ k
  · let b : MultiIndex r k := ⟨i.val + j.val, hdeg⟩
    rw [Finset.sum_eq_single b]
    · simp [b, monomial_add, smul_smul, mul_comm]
    · intro β _ hβ
      have hn : i.val + j.val ≠ β.val := fun h => hβ (Subtype.ext h.symm)
      simp [hn]
    · simp
  · have hz : ⁅g i, h j⁆ = 0 := by
      have hbr := L.bracket_mem _ _ (hg i) (hh j)
      have he : k < totalDegree i.val + totalDegree j.val := by
        rw [degree_add, not_le] at hdeg
        exact hdeg
      rwa [L.trivial _ he, LieSubalgebra.mem_bot] at hbr
    simp [hz]

private def wordCoefficients {ι : Type*} (f : ι → MultiIndex r k → N.Algebra) :
    NilpotentBCH.Word ι → MultiIndex r k → N.Algebra
  | .letter i => f i
  | .bracket a b => bracketCoefficients (wordCoefficients f a) (wordCoefficients f b)

private theorem word_mem_layer {ι : Type*} (L : BchSpec.LieFiltration N k)
    {f : ι → MultiIndex r k → N.Algebra}
    (hf : ∀ i β, f i β ∈ L.layer (totalDegree β.val))
    (w : NilpotentBCH.Word ι) : ∀ β : MultiIndex r k,
    wordCoefficients f w β ∈ L.layer (totalDegree β.val) := by
  induction w with
  | letter i => exact hf i
  | bracket a b ha hb => exact bracket_mem_layer L ha hb

private theorem eval_word {ι : Type*} (L : BchSpec.LieFiltration N k)
    {f : ι → MultiIndex r k → N.Algebra}
    (hf : ∀ i β, f i β ∈ L.layer (totalDegree β.val))
    (w : NilpotentBCH.Word ι) (x : Fin r → ℝ) :
    (∑ β, monomial β.val x • wordCoefficients f w β) =
      w.eval (k := ℝ) (fun i => ∑ β, monomial β.val x • f i β) := by
  induction w with
  | letter i => rfl
  | bracket a b ha hb =>
    simp only [wordCoefficients, NilpotentBCH.Word.eval]
    rw [eval_bracket L (word_mem_layer L hf a) (word_mem_layer L hf b), ha, hb]

private def bchCoefficients (s : ℕ) (g h : MultiIndex r k → N.Algebra)
    (β : MultiIndex r k) : N.Algebra :=
  ((BchPolynomialSpec.polynomialValue s).map fun (q,w) =>
    (q : ℝ) • wordCoefficients (fun a i => NilpotentBCH.inputMap (g i) (h i) a) w β).sum


private theorem bch_adapted {F : FilteredLieGroup N k} (g h : AdaptedPolynomial F r) :
    ∃ p : AdaptedPolynomial F r,
      (∀ β, p.coefficient β = bchCoefficients k g.coefficient h.coefficient β) ∧
      ∀ x, p.eval x = g.eval x * h.eval x := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  have hg (β : MultiIndex r k) : g.coefficient β ∈ L.layer (totalDegree β.val) := by
    change g.coefficient β ∈ (L.layer _ : Set N.Algebra)
    rw [(hL _).1]
    exact g.mem_layer β
  have hh (β : MultiIndex r k) : h.coefficient β ∈ L.layer (totalDegree β.val) := by
    change h.coefficient β ∈ (L.layer _ : Set N.Algebra)
    rw [(hL _).1]
    exact h.mem_layer β
  let f (a : FormalBCH.Two ℚ) (β : MultiIndex r k) :=
    NilpotentBCH.inputMap (g.coefficient β) (h.coefficient β) a
  have hf (a : FormalBCH.Two ℚ) (β : MultiIndex r k) : f a β ∈ L.layer (totalDegree β.val) :=
    (L.layer _).add_mem ((L.layer _).smul_mem (a 0 : ℝ) (hg β))
      ((L.layer _).smul_mem (a 1 : ℝ) (hh β))
  have hm (β : MultiIndex r k) : bchCoefficients k g.coefficient h.coefficient β ∈ F.lieLayer (totalDegree β.val) := by
    rw [← (hL _).1]
    unfold bchCoefficients
    apply list_sum_mem (S := (L.layer (totalDegree β.val)).toSubmodule)
    simp only [List.mem_map]
    rintro _ ⟨⟨q,w⟩, _, rfl⟩
    exact Submodule.smul_mem (L.layer _).toSubmodule _ (word_mem_layer L hf w β)
  refine ⟨⟨_, hm⟩, fun _ => rfl, ?_⟩
  intro x
  have hsubst (a : FormalBCH.Two ℚ) :
      (∑ β, monomial β.val x • f a β) =
        NilpotentBCH.inputMap (g.logPolynomial x) (h.logPolynomial x) a := by
    simp only [f, NilpotentBCH.inputMap, LinearMap.coe_mk, AddHom.coe_mk,
      AdaptedPolynomial.logPolynomial]
    change (∑ β, monomial β.val x • ((a 0 : ℝ) • g.coefficient β + (a 1 : ℝ) • h.coefficient β)) =
      (a 0 : ℝ) • (∑ β, monomial β.val x • g.coefficient β) +
        (a 1 : ℝ) • (∑ β, monomial β.val x • h.coefficient β)
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    simp [mul_comm]
  have he (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :
      (∑ β : MultiIndex r k, monomial β.val x •
        (P.map fun (q,w) => (q : ℝ) • wordCoefficients f w β).sum) =
      P.eval (NilpotentBCH.inputMap (g.logPolynomial x) (h.logPolynomial x)) := by
    induction P with
    | nil => simp [NilpotentBCH.Polynomial.eval]
    | cons j P ih =>
      obtain ⟨q,w⟩ := j
      simp only [List.map_cons, List.sum_cons, smul_add, Finset.sum_add_distrib,
        NilpotentBCH.Polynomial.eval] at ih ⊢
      rw [ih]
      congr 1
      rw [show (q • w.eval (NilpotentBCH.inputMap (g.logPolynomial x) (h.logPolynomial x))) =
          (q : ℝ) • w.eval (k := ℝ) (NilpotentBCH.inputMap (g.logPolynomial x) (h.logPolynomial x)) by
        have hword (t : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
            t.eval (k := ℚ) (NilpotentBCH.inputMap (g.logPolynomial x) (h.logPolynomial x)) =
              t.eval (k := ℝ) (NilpotentBCH.inputMap (g.logPolynomial x) (h.logPolynomial x)) := by
          induction t with
          | letter => rfl
          | bracket _ _ ha hb => simp [NilpotentBCH.Word.eval, ha, hb]
        exact congrArg ((q : ℝ) • ·) (hword w)]
      calc
        _ = (q : ℝ) • (∑ β : MultiIndex r k, monomial β.val x • wordCoefficients f w β) := by
          simp only [Finset.smul_sum, smul_smul]
          simp [mul_comm]
        _ = _ := by rw [eval_word L hf, show (fun i => ∑ β, monomial β.val x • f i β) =
          NilpotentBCH.inputMap (g.logPolynomial x) (h.logPolynomial x) from funext hsubst]
  apply (Bch.diffeomorphism N).2.1.injective
  rw [Bch.coordinateLaw N k (lowerCentral_trivial L)]
  have hlog (z : N.Algebra) : N.log (N.exp z) = z := (Bch.diffeomorphism N).1 z
  simp only [AdaptedPolynomial.eval, hlog]
  exact he (BchPolynomialSpec.polynomialValue k)


private theorem project_lie (X Y : N.Algebra) :
    horizontalProjection N ⁅X, Y⁆ = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change ⁅X,Y⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 1
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top X) (LieSubmodule.mem_top Y)

private theorem horizontal_bracket (g h : MultiIndex r k → N.Algebra) (β : MultiIndex r k) :
    horizontalProjection N (bracketCoefficients g h β) = 0 := by
  classical
  unfold bracketCoefficients
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro ij _
  split_ifs
  · exact project_lie _ _
  · exact map_zero _

private theorem horizontal_bch (s : ℕ) (g h : MultiIndex r k → N.Algebra)
    (β : MultiIndex r k) (hs : 0 < s) :
    horizontalProjection N (bchCoefficients s g h β) =
      horizontalProjection N (g β) + horizontalProjection N (h β) := by
  let f (a : FormalBCH.Two ℚ) (β : MultiIndex r k) := NilpotentBCH.inputMap (g β) (h β) a
  have hmap (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :
      horizontalProjection N ((P.map fun (q,w) => (q : ℝ) • wordCoefficients f w β).sum) =
        horizontalProjection N (P.eval (NilpotentBCH.inputMap (g β) (h β))) := by
    induction P with
    | nil => rfl
    | cons a P ih =>
      obtain ⟨q, w⟩ := a
      simp only [List.map_cons, List.sum_cons, map_add, NilpotentBCH.Polynomial.eval] at ih ⊢
      rw [ih]
      congr 1
      change horizontalProjection N ((q : ℝ) • wordCoefficients f w β) =
        horizontalProjection N ((q : ℝ) • w.eval (k := ℚ) (NilpotentBCH.inputMap (g β) (h β)))
      rw [map_smul, map_smul]
      cases w with
      | letter => rfl
      | bracket a b => simp [wordCoefficients, NilpotentBCH.Word.eval, horizontal_bracket, project_lie]
  change horizontalProjection N
    (((BchPolynomialSpec.polynomialValue s).map fun (q,w) =>
      (q : ℝ) • wordCoefficients f w β).sum) = _
  rw [hmap]
  change horizontalProjection N (BchPolynomialSpec.lawValue s (g β) (h β)) = _
  -- The abelian projection sends all non-linear BCH terms to zero. Use the
  -- degree-one law and compare the two finite BCH expansions term by term.
  have high (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ))
      (hP : ∀ a ∈ P, 2 ≤ a.2.length) :
      horizontalProjection N (NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap (g β) (h β)) P) = 0 := by
    induction P with
    | nil => exact map_zero _
    | cons a P ih =>
      obtain ⟨q, w⟩ := a
      simp only [NilpotentBCH.Polynomial.eval, List.map_cons, List.sum_cons, map_add]
      change _ + horizontalProjection N (NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap (g β) (h β)) P) = 0
      rw [ih (fun b hb => hP b (List.mem_cons_of_mem _ hb)), add_zero]
      change horizontalProjection N ((q : ℝ) • w.eval (k := ℚ) _) = 0
      rw [map_smul]
      cases w with
      | letter i => have := hP (q, .letter i) (by simp); simp [NilpotentBCH.Word.length] at this
      | bracket a b => simp [NilpotentBCH.Word.eval, project_lie]
  induction s, hs using Nat.le_induction with
  | base => rw [law_one BchPolynomial.firstTerms, map_add]
  | succ s hs ih =>
    change horizontalProjection N (NilpotentBCH.product (k := ℚ) (s + 1) (g β) (h β)) = _
    rw [NilpotentBCH.product_succ, map_add]
    rw [show horizontalProjection N
        ((NilpotentBCH.coefficientPolynomial ℚ (s+1)).eval (NilpotentBCH.inputMap (g β) (h β))) = 0 from
      high _ (fun a ha => (NilpotentBCH.coefficient_spec ℚ (s+1)).1 a ha ▸ (by omega)),
      add_zero]
    exact ih


private def middleLieLayer (L : BchSpec.LieFiltration N k)
    (W : ℕ → Submodule ℝ (HorizontalSpace N)) (i : ℕ) : LieSubalgebra ℝ N.Algebra :=
  { (L.layer (max 1 i)).toSubmodule ⊓ (W (max 1 i)).comap (horizontalProjection N) with
    lie_mem' := by
      intro X Y hX hY
      exact ⟨(L.layer _).lie_mem hX.1 hY.1, by
        change horizontalProjection N ⁅X,Y⁆ ∈ W (max 1 i)
        rw [project_lie]
        exact (W _).zero_mem⟩ }

private theorem middle_decreasing (L : BchSpec.LieFiltration N k)
    {W : ℕ → Submodule ℝ (HorizontalSpace N)} (hW : Antitone W) :
    Antitone (middleLieLayer L W) := by
  intro i j hij X hX
  have h := max_le_max_left 1 hij
  exact ⟨L.decreasing h hX.1, hW h hX.2⟩

private theorem middle_bracket (L : BchSpec.LieFiltration N k)
    (W : ℕ → Submodule ℝ (HorizontalSpace N)) (i j : ℕ) (X Y : N.Algebra)
    (hX : X ∈ middleLieLayer L W i) (hY : Y ∈ middleLieLayer L W j) :
    ⁅X,Y⁆ ∈ middleLieLayer L W (i+j) := by
  refine ⟨L.decreasing (show max 1 (i+j) ≤ max 1 i + max 1 j by omega)
    (L.bracket_mem _ _ hX.1 hY.1), ?_⟩
  change horizontalProjection N ⁅X,Y⁆ ∈ W _
  rw [project_lie]
  exact (W _).zero_mem

private def zeroIndex (r k : ℕ) : MultiIndex r k :=
  ⟨0, by simp [totalDegree]⟩

private theorem degree_zero_iff (β : MultiIndex r k) :
    totalDegree β.val = 0 ↔ β = zeroIndex r k := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have hi := Finset.single_le_sum (f := β.val) (fun j _ => Nat.zero_le (β.val j))
      (Finset.mem_univ i)
    exact Nat.eq_zero_of_le_zero (hi.trans_eq h)
  · rintro rfl
    simp [zeroIndex, totalDegree]

private theorem eval_at_zero {F : FilteredLieGroup N k} (p : AdaptedPolynomial F r) :
    p.eval 0 = N.exp (p.coefficient (zeroIndex r k)) := by
  classical
  apply congrArg N.exp
  unfold AdaptedPolynomial.logPolynomial
  rw [Finset.sum_eq_single (zeroIndex r k)]
  · simp [zeroIndex, monomial]
  · intro β _ hβ
    have hex : ∃ i, β.val i ≠ 0 := by
      by_contra! h
      exact hβ (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := hex
    rw [show monomial β.val (0 : Fin r → ℝ) = 0 from by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact zero_pow hi, zero_smul]
  · simp

private theorem initialized_iff {F : FilteredLieGroup N k} (p : AdaptedPolynomial F r) :
    p.eval 0 = 1 ↔ p.coefficient (zeroIndex r k) = 0 := by
  rw [eval_at_zero, ← exp_zero Bch.integerPower N]
  exact (Bch.diffeomorphism N).1.injective.eq_iff

private def negateAdapted {F : FilteredLieGroup N k}
    (p : AdaptedPolynomial F r) : AdaptedPolynomial F r :=
  { coefficient := fun β => -p.coefficient β
    mem_layer := by
      obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
      intro β
      rw [← (hL _).1]
      apply (L.layer _).neg_mem
      change p.coefficient β ∈ (L.layer _ : Set N.Algebra)
      rw [(hL _).1]
      exact p.mem_layer β }

private theorem eval_negateAdapted {F : FilteredLieGroup N k}
    (p : AdaptedPolynomial F r) (x : Fin r → ℝ) :
    (negateAdapted p).eval x = (p.eval x)⁻¹ := by
  unfold AdaptedPolynomial.eval AdaptedPolynomial.logPolynomial
  simp only [negateAdapted, smul_neg, Finset.sum_neg_distrib]
  exact exp_neg Bch.diffeomorphism Bch.integerPower _

/-- Given the layerwise corrections, the group residual has the required initial
value and its logarithmic coefficients lie in the middle Lie filtration. -/
private theorem split_from_corrections {M : FilteredNilmanifold N k}
    (L : BchSpec.LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (W : ℕ → Submodule ℝ (HorizontalSpace N)) (hW : Antitone W)
    (g ε γ : AdaptedPolynomial M.toFilteredLieGroup r)
    (hg0 : g.eval 0 = 1) (he0 : ε.eval 0 = 1) (hr0 : γ.eval 0 = 1)
    (hcor : ∀ β, 0 < totalDegree β.val →
      horizontalProjection N (g.coefficient β - ε.coefficient β - γ.coefficient β) ∈
        W (totalDegree β.val)) :
    ∃ p : AdaptedPolynomial M.toFilteredLieGroup r,
      (∀ x, g.eval x = ε.eval x * p.eval x * γ.eval x) ∧ p.eval 0 = 1 ∧
      (∀ β, p.coefficient β ∈ middleLieLayer L W (totalDegree β.val)) ∧
      ∀ x, p.logPolynomial x ∈ middleLieLayer L W 1 := by
  obtain ⟨a, hac, hae⟩ := bch_adapted (negateAdapted ε) g
  obtain ⟨p, hpc, hpe⟩ := bch_adapted a (negateAdapted γ)
  have hp (x : Fin r → ℝ) : p.eval x = (ε.eval x)⁻¹ * g.eval x * (γ.eval x)⁻¹ := by
    rw [hpe, hae, eval_negateAdapted, eval_negateAdapted]
  have hp0 : p.eval 0 = 1 := by simp [hp, hg0, he0, hr0]
  have hmem (β : MultiIndex r k) : p.coefficient β ∈ middleLieLayer L W (totalDegree β.val) := by
    by_cases hβ : 0 < totalDegree β.val
    · change p.coefficient β ∈ (L.layer _ : Set N.Algebra) ∧ horizontalProjection N (p.coefficient β) ∈ W _
      rw [max_eq_right (show 1 ≤ totalDegree β.val from hβ), hL]
      refine ⟨p.mem_layer β, ?_⟩
      have hk : 0 < k := hβ.trans_le β.property
      rw [hpc, horizontal_bch _ _ _ _ hk, hac, horizontal_bch _ _ _ _ hk]
      simp only [negateAdapted, map_neg]
      have h := hcor β hβ
      simp only [map_sub] at h
      rwa [show -horizontalProjection N (ε.coefficient β) + horizontalProjection N (g.coefficient β) +
        -horizontalProjection N (γ.coefficient β) =
          horizontalProjection N (g.coefficient β) - horizontalProjection N (ε.coefficient β) -
            horizontalProjection N (γ.coefficient β) by abel]
    · have hi : β = zeroIndex r k := (degree_zero_iff β).mp (by omega)
      rw [hi, (initialized_iff p).mp hp0]
      exact (middleLieLayer L W _).zero_mem
  refine ⟨p, fun x => ?_, hp0, hmem, ?_⟩
  · simp [hp, mul_assoc]
  · intro x
    apply Submodule.sum_mem (middleLieLayer L W 1).toSubmodule
    intro β _
    apply Submodule.smul_mem (middleLieLayer L W 1).toSubmodule
    by_cases hβ : 0 < totalDegree β.val
    · exact middle_decreasing L hW hβ (hmem β)
    · have hi : β = zeroIndex r k := (degree_zero_iff β).mp (by omega)
      rw [hi, (initialized_iff p).mp hp0]
      exact (middleLieLayer L W _).zero_mem


open private realMap_mul matrix_height_mul controlled_kernel small_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem horizontal_matrix {M : FilteredNilmanifold N k} {d m C : ℕ} {A : ℝ}
    (B : AdaptedIntegralBasis M d) (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
    (hc : ControlledHorizontalCoordinates B A C c) :
    ∃ P : Matrix (Fin m) (Fin d) ℚ,
      (∀ i j, (rationalHeight (P i j) : ℝ) ≤ Q A C) ∧
      RatNSpec.realMap P =
        c.toLinearMap.comp ((horizontalProjection N).comp B.basis.equivFun.symm.toLinearMap) := by
  choose p hp hheight using hc.2.2
  refine ⟨p, hheight, ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  simp only [RatNSpec.realMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [B.basis.equivFun_symm_apply, map_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  change (p i j : ℝ) * x j = x j * _
  rw [hp, mul_comm]

private theorem controlled_layer {M : FilteredNilmanifold N k} {d C : ℕ} {A : ℝ}
    (B : AdaptedIntegralBasis M d) (L : BchSpec.LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (hA : 2 ≤ A) (hd : ControlledCount A C d) (i : ℕ) :
    ControlledSubspace A C ((L.layer i).toSubmodule.map B.basis.equivFun.toLinearMap) := by
  classical
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  let S : Type := {l : Fin d // j ≤ l.val}
  let e := Fintype.equivFin S
  let D : Matrix (Fin d) (Fin (Fintype.card S)) ℚ :=
    fun l t => if (e.symm t).val = l then 1 else 0
  refine ⟨_, D, hd, ?_, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (Fintype.card_le_of_injective
      (Subtype.val : S → Fin d) Subtype.val_injective)).trans
      (by simpa [ControlledCount] using hd)
  · intro l t
    dsimp [D]
    have h0 : InvSizeSpec.rationalHeight (0 : ℚ) = 1 := by decide
    have h1 : InvSizeSpec.rationalHeight (1 : ℚ) = 1 := by decide
    split <;> simpa only [h0, h1, Nat.cast_one] using Q_one_le hA C
  · let b := Pi.basisFun ℝ (Fin d)
    have he (t : Fin (Fintype.card S)) :
        (fun l => (D l t : ℝ)) = b (e.symm t).val := by
      ext l
      simp [D, b, Pi.basisFun_apply, Pi.single_apply, eq_comm]
      split <;> simp
    have hfun : (fun t l => (D l t : ℝ)) = fun t => b (e.symm t).val := funext he
    exact hfun.symm ▸ b.linearIndependent.comp _ (Subtype.val_injective.comp e.symm.injective)
  · have htail : (L.layer i).toSubmodule = basisTail (fun l => B.basis l) j :=
      SetLike.coe_injective ((hL i).trans hj)
    rw [htail, basisTail, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    have hentry (l : Fin d) (y : Fin d) :
        B.basis.equivFun (B.basis l) y = if l = y then 1 else 0 :=
      B.basis.equivFun_self l y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨_, ⟨(e.symm t).val, (e.symm t).property, rfl⟩, ?_⟩
      funext l
      trans (if (e.symm t).val = l then 1 else 0)
      · exact hentry _ _
      · by_cases hl : (e.symm t).val = l <;> simp [D, hl]
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      refine ⟨e ⟨l, hl⟩, ?_⟩
      funext y
      trans (if l = y then 1 else 0)
      · by_cases h : l = y <;> simp [D, h]
      · exact (hentry _ _).symm

private theorem ambient_preimage {M : FilteredNilmanifold N k} {d m t C : ℕ} {A : ℝ}
    (B : AdaptedIntegralBasis M d) (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
    {P : Matrix (Fin m) (Fin d) ℚ}
    (hP : RatNSpec.realMap P =
        c.toLinearMap.comp ((horizontalProjection N).comp B.basis.equivFun.symm.toLinearMap))
    (hPh : ∀ i j, (rationalHeight (P i j) : ℝ) ≤ Q A C)
    (hc : ControlledHorizontalCoordinates B A C c)
    (T : Matrix (Fin t) (Fin m) ℚ) (W : Submodule ℝ (HorizontalSpace N))
    (hT : IsQuotientCoordinateMap A C (W.map c.toLinearMap) T) (hA : 2 ≤ A) :
    IsQuotientCoordinateMap A ((C + 3) * 4)
      (LinearMap.ker (RatNSpec.realMap (T * P))) (T * P) ∧
      ∀ X : N.Algebra,
        B.basis.equivFun X ∈ LinearMap.ker (RatNSpec.realMap (T * P)) ↔
          horizontalProjection N X ∈ W := by
  have hC : C ≤ (C + 3) * 4 := by omega
  obtain ⟨hcount, _⟩ := InvSize.boundsMonotone A C ((C + 3) * 4) hA hC
  have hPsurj : Function.Surjective (RatNSpec.realMap P) := by
    rw [hP]
    exact c.surjective.comp
      ((Submodule.mkQ_surjective (N.lowerCentral 2).toSubmodule).comp B.basis.equivFun.symm.surjective)
  constructor
  · refine ⟨hc.1.trans hcount, hT.2.1.trans hcount, ?_, ?_, rfl⟩
    · exact matrix_height_mul hA (by simpa using hc.2.1) T P hT.2.2.1 hPh
    · have hprod : RatNSpec.realMap (T * P) = (RatNSpec.realMap T).comp (RatNSpec.realMap P) :=
        LinearMap.ext fun x => realMap_mul T P x
      change Function.Surjective (RatNSpec.realMap (T*P))
      rw [hprod]
      exact hT.2.2.2.1.comp hPsurj
  · intro X
    rw [LinearMap.mem_ker, realMap_mul, hP]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.mem_ker, show LinearMap.ker (RatNSpec.realMap T) = W.map c.toLinearMap from hT.2.2.2.2]
    constructor
    · rintro ⟨Y, hY, he⟩
      exact c.injective he ▸ hY
    · intro hx
      exact ⟨horizontalProjection N X, hx, rfl⟩


private theorem middle_height {M : FilteredNilmanifold N k} {d m C : ℕ} {A : ℝ}
    (B : AdaptedIntegralBasis M d) (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
    (W : ℕ → Submodule ℝ (HorizontalSpace N)) (L : BchSpec.LieFiltration N k)
    (hA : 2 ≤ A) (hc : ControlledHorizontalCoordinates B A C c)
    (hB : B.structureConstantsHeightAtMost (Q A C))
    {t : ℕ} (T : Matrix (Fin t) (Fin m) ℚ)
    (hT : IsQuotientCoordinateMap A C ((W 1).map c.toLinearMap) T) :
    ∃ H : Subgroup N.G, (H : Set N.G) = N.exp '' (middleLieLayer L W 1 : Set N.Algebra) ∧
      B.subgroupHeightAtMost H (Q A (((C + 3) * 4 + 3) * 7)) := by
  obtain ⟨P, hPh, hP⟩ := horizontal_matrix B c hc
  obtain ⟨hTP, hK⟩ := ambient_preimage B c hP hPh hc T (W 1) hT hA
  have hsub := controlled_kernel hA (by simpa using hTP.2.1) (by simpa using hTP.1) (T*P) hTP.2.2.1
  obtain ⟨l, D, _, _, hD, hli, hspan⟩ := hsub
  let S := middleLieLayer L W 1
  let K := LinearMap.ker (RatNSpec.realMap (T * P))
  have hS : S.toSubmodule = K.map B.basis.equivFun.symm.toLinearMap := by
    ext X
    constructor
    · intro hX
      exact ⟨B.basis.equivFun X, (hK X).mpr hX.2, B.basis.equivFun.symm_apply_apply X⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, (hK _).mp ?_⟩
      · change _ ∈ L.layer (max 1 1)
        simp only [max_self, L.layer_one, LieSubalgebra.mem_top]
      · change B.basis.equivFun (B.basis.equivFun.symm y) ∈ K
        rwa [LinearEquiv.apply_symm_apply]
  let E := ((C + 3) * 4 + 3) * 7
  let R := ⌊Q A E⌋₊
  have hR : 1 ≤ R := Nat.le_floor (by exact_mod_cast Q_one_le hA E)
  have hCR := (InvSize.boundsMonotone A C E hA (by dsimp [E]; omega)).2
  have hRB : ChartSpec.RationalBasis B.basis R := by
    intro i j z
    obtain ⟨a, ha, h⟩ := hB i j z
    exact ⟨a, ha, Nat.cast_le.mpr (Nat.le_floor (h.trans hCR))⟩
  let basisK := Module.Basis.span hli
  let basisS : Module.Basis (Fin l) ℝ S :=
    basisK.map ((LinearEquiv.ofEq _ _ hspan).trans
      ((B.basis.equivFun.symm.submoduleMap K).trans (LinearEquiv.ofEq _ _ hS.symm)))
  have hrepr (i : Fin l) (j : Fin d) :
      B.basis.repr (basisS i : N.Algebra) j = (D j i : ℝ) := by
    rw [← Module.Basis.equivFun_apply]
    change B.basis.equivFun (B.basis.equivFun.symm (basisK i : Fin d → ℝ)) j = _
    rw [LinearEquiv.apply_symm_apply]
    exact congrFun (Module.Basis.coe_span_apply hli i) j
  obtain ⟨_, hG⟩ := Grids.subgroupGrids.{u,v} k k
  obtain ⟨H, hH, hrat, _⟩ := hG N d R M B S l basisS (lowerCentral_trivial L) hR hRB
    (fun i j => ⟨D j i, (hrepr i j).symm, Nat.cast_le.mpr (Nat.le_floor (hD j i))⟩)
  refine ⟨H, hH, hrat, S.toSubmodule, l, basisS, ?_, fun i j =>
    ⟨D j i, (hrepr i j).symm, hD j i⟩⟩
  ext X
  change X ∈ S ↔ N.exp X ∈ (H : Set N.G)
  rw [hH]
  constructor
  · intro h
    exact ⟨X, h, rfl⟩
  · rintro ⟨Y, hy, he⟩
    exact (Bch.diffeomorphism N).1.injective he ▸ hy

theorem split :
    splitStatement.{u,v} := by
  classical
  intro k r C
  let C₀ := (C + 3) * 4
  obtain ⟨E, hLift⟩ := RatN.liftWithin C₀
  let E₀ := max E C₀
  obtain ⟨F, hF⟩ := absorb 1 E₀ (Fintype.card (MultiIndex r k))
  obtain ⟨J, hJ⟩ := RatN.quotient C
  let J₀ := max J C
  let K := ((J₀ + 3) * 4 + 3) * 7
  let D := max K (max E₀ F)
  refine ⟨D, ?_⟩
  intro N M d m n B A c W g hA hn hB hc hW hctrl hg0 hX
  obtain ⟨L, hL₀⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  have hL (i : ℕ) : (L.layer i : Set N.Algebra) = M.lieLayer i := (hL₀ i).1
  obtain ⟨P, hPh, hP⟩ := horizontal_matrix B c hc
  obtain ⟨t, T, hT⟩ := ((hJ A m ((W 1).map c.toLinearMap) hA (hctrl 1 (by omega) (by omega))).1)
  have hCJ : C ≤ J₀ := le_max_right _ _
  have hJJ : J ≤ J₀ := le_max_left _ _
  obtain ⟨hcJ₁,hqJ₁⟩ := InvSize.boundsMonotone A C J₀ hA hCJ
  obtain ⟨hcJ₂,hqJ₂⟩ := InvSize.boundsMonotone A J J₀ hA hJJ
  have hc' : ControlledHorizontalCoordinates B A J₀ c :=
    ⟨hc.1.trans hcJ₁, hc.2.1.trans hcJ₁, fun i j => by
      obtain ⟨a, ha, hh⟩ := hc.2.2 i j
      exact ⟨a, ha, hh.trans hqJ₁⟩⟩
  have hB' : B.structureConstantsHeightAtMost (Q A J₀) := fun i j l => by
    obtain ⟨a, ha, hh⟩ := hB i j l
    exact ⟨a, ha, hh.trans hqJ₁⟩
  have hT' : IsQuotientCoordinateMap A J₀ ((W 1).map c.toLinearMap) T :=
    ⟨hT.1.trans hcJ₂, hT.2.1.trans hcJ₂, fun i j => (hT.2.2.1 i j).trans hqJ₂,
      hT.2.2.2⟩
  obtain ⟨H, hH, hHeight⟩ := middle_height B c W L hA hc' hB' T hT'
  have hC₀ : C ≤ C₀ := by dsimp [C₀]; omega
  obtain ⟨hc₀, hq₀⟩ := InvSize.boundsMonotone A C C₀ hA hC₀
  have hE₀ := (InvSize.boundsMonotone A E E₀ hA (le_max_left E C₀)).2
  have hCorr (β : MultiIndex r k) :
      ∃ (x y : N.Algebra) (q : ℕ), x ∈ M.lieLayer (totalDegree β.val) ∧
        y ∈ M.lieLayer (totalDegree β.val) ∧ 0 < q ∧ (q : ℝ) ≤ Q A E₀ ∧
        (∀ j, |B.basis.repr x j| ≤ Q A E₀ / (n : ℝ) ^ totalDegree β.val) ∧
        (∀ j, ∃ z : ℤ, (q : ℝ) * B.basis.repr y j = (z : ℝ)) ∧
        (0 < totalDegree β.val →
          horizontalProjection N (g.coefficient β - x - y) ∈ W (totalDegree β.val)) ∧
        (totalDegree β.val = 0 → x = 0 ∧ y = 0) := by
    by_cases hi : 0 < totalDegree β.val
    · let i := totalDegree β.val
      obtain ⟨t, T, hT, hsmall⟩ := hX β hi
      obtain ⟨hTP, hK⟩ := ambient_preimage B c hP hPh hc T (W i) hT hA
      let U := (L.layer i).toSubmodule.map B.basis.equivFun.toLinearMap
      have hU : ControlledSubspace A C₀ U := controlled_layer B L hL hA (hc.1.trans hc₀) i
      let z := B.basis.equivFun (g.coefficient β)
      have hz : z ∈ U :=
        ⟨g.coefficient β, by
          change g.coefficient β ∈ (L.layer i : Set N.Algebra)
          rw [hL]
          exact g.mem_layer β, rfl⟩
      have hsmall' : RatNSpec.Small true A C₀ n i (RatNSpec.realMap (T * P) z) := by
        rw [realMap_mul, hP]
        simp only [z, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        exact small_mono hq₀ ((RatN.smallRj A C n i _).mpr hsmall)
      obtain ⟨w, q, a, e, hw, hra, he, hq, hqE, _, hsum⟩ :=
        hLift A n i d t hA U _ (T * P) z true hU hz hTP hsmall'
      let x := B.basis.equivFun.symm e
      let y := B.basis.equivFun.symm (fun j => (a j : ℝ) / (q : ℝ))
      have hU' (v : Fin d → ℝ) (hv : v ∈ U) : B.basis.equivFun.symm v ∈ M.lieLayer i := by
        obtain ⟨v', hv', rfl⟩ := hv
        simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        rw [← hL i]
        exact hv'
      refine ⟨x, y, q, hU' _ he, hU' _ hra, hq, hqE.trans hE₀, ?_, ?_, ?_, ?_⟩
      · intro j
        rw [← Module.Basis.equivFun_apply]
        dsimp only [x]
        rw [LinearEquiv.apply_symm_apply]
        exact (hsum j).2.trans (div_le_div_of_nonneg_right hE₀ (by positivity))
      · intro j
        use a j
        rw [← Module.Basis.equivFun_apply]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        dsimp only [y]
        rw [LinearEquiv.apply_symm_apply]
        field_simp
      · intro _
        apply (hK _).mp
        have hEq : B.basis.equivFun (g.coefficient β - x - y) = w := by
          funext j
          simp only [map_sub, x, y, LinearEquiv.apply_symm_apply, Pi.sub_apply]
          have heq := (hsum j).1
          change B.basis.equivFun (g.coefficient β) j = _ at heq
          linarith
        exact hEq.symm ▸ hw.2
      · omega
    · have hβ := Nat.eq_zero_of_not_pos hi
      have hzmem : (0 : N.Algebra) ∈ M.lieLayer (totalDegree β.val) := by
        rw [← hL (totalDegree β.val)]
        exact (L.layer _).zero_mem
      exact ⟨0, 0, 1, hzmem, hzmem, by norm_num, by simpa using Q_one_le hA E₀,
        fun _ => by simp; exact div_nonneg (Real.exp_pos _).le (by positivity),
        fun _ => ⟨0, by simp⟩, fun h => (hi h).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose x y q hx hy hq hqD hsm hrat hres hzero using hCorr
  let ε : AdaptedPolynomial M.toFilteredLieGroup r := ⟨x, hx⟩
  let γ : AdaptedPolynomial M.toFilteredLieGroup r := ⟨y, hy⟩
  have hzdeg : totalDegree (zeroIndex r k).val = 0 := (degree_zero_iff _).mpr rfl
  have he0 : ε.eval 0 = 1 := (initialized_iff ε).mpr (hzero _ hzdeg).1
  have hr0 : γ.eval 0 = 1 := (initialized_iff γ).mpr (hzero _ hzdeg).2
  obtain ⟨p, hp, hp0, hpm, hpe⟩ := split_from_corrections L hL W hW g ε γ hg0 he0 hr0 hres
  have hED := (InvSize.boundsMonotone A E₀ D hA (le_trans (le_max_left E₀ F) (le_max_right _ _))).2
  have hFD := (InvSize.boundsMonotone A F D hA (le_trans (le_max_right E₀ F) (le_max_right _ _))).2
  have hKD := (InvSize.boundsMonotone A K D hA (le_max_left _ _)).2
  refine ⟨ε, p, γ, middleLieLayer L W, H, fun i => ?_, rfl, middle_decreasing L hW, ?_,
    middle_bracket L W, hH, ?_, ⟨hn, fun β j => (hsm β j).trans
      (div_le_div_of_nonneg_right hED (by positivity))⟩, ?_,
    hp, hpm, ?_, he0, hp0, hr0⟩
  · ext X
    change (X ∈ (L.layer (max 1 i) : Set N.Algebra) ∧ _) ↔ _
    rw [hL]
    rfl
  · intro i hki
    apply le_antisymm _ bot_le
    intro X hX
    have hh : X ∈ L.layer (max 1 i) := hX.1
    rw [L.trivial _ (hki.trans_le (le_max_right _ _))] at hh
    exact hh
  · obtain ⟨hr, V, l, b, hb, hc⟩ := hHeight
    refine ⟨hr, V, l, b, hb, fun i j => ?_⟩
    obtain ⟨a, ha, hh⟩ := hc i j
    exact ⟨a, ha, hh.trans hKD⟩
  · let Q₀ := ∏ β : MultiIndex r k, q β
    have hQ₀ : 0 < Q₀ := Finset.prod_pos (fun β _ => hq β)
    refine ⟨Q₀, hQ₀, ?_, ?_⟩
    · apply le_trans _ ((by simpa using hF A hA : Q A E₀ ^ Fintype.card (MultiIndex r k) ≤ Q A F).trans hFD)
      simpa [Q₀] using (Finset.prod_le_prod₀ (s := Finset.univ)
        (f := fun β : MultiIndex r k => (q β : ℝ)) (g := fun _ => Q A E₀)
        (fun _ _ => by positivity) (fun β _ => hqD β))
    · intro β j
      obtain ⟨z, hz⟩ := hrat β j
      obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ β)
      refine ⟨(a : ℤ) * z, ?_⟩
      change (Q₀ : ℝ) * B.basis.repr (y β) j = _
      rw [show (Q₀ : ℝ) = (q β : ℝ) * (a : ℝ) by exact_mod_cast ha]
      push_cast
      rw [mul_comm (q β : ℝ), mul_assoc, hz]
  · intro v
    change p.eval v ∈ (H : Set N.G)
    rw [hH]
    exact ⟨p.logPolynomial v, hpe v, rfl⟩


theorem splitConstant : splitConstantStatement.{u,v} := by
  intro k r C
  obtain ⟨D, hSplit⟩ := split.{u,v} k r C
  refine ⟨D, ?_⟩
  intro N M d m n B A c W g hA hn hB hc hW hg hcoeff
  exact hSplit N M d m n B A c (fun _ => W) g hA hn hB hc
    (fun _ _ _ => le_rfl) (fun _ _ _ => hW) hg hcoeff

theorem rationalReverseControlled : rationalReverseControlledStatement.{u,v} := by
  intro k r C
  obtain ⟨D, hD⟩ := absorb 1 C (k + 1)
  refine ⟨D, ?_⟩
  intro N M d B A p q offset origin hA hq hqBound hp
  obtain ⟨b, hb, hbBound, hcoeff⟩ := hp
  obtain ⟨p', heval, hcoeff'⟩ :=
    rationalReverse.{u,v} N k r M d B p q b offset origin hq hb hcoeff
  refine ⟨p', heval, b * q ^ k, Nat.mul_pos hb (pow_pos hq _), ?_, hcoeff'⟩
  push_cast
  have hQ : 0 ≤ Q A C := (Real.exp_pos _).le
  calc
    (b : ℝ) * (q : ℝ) ^ k ≤ Q A C * Q A C ^ k :=
      mul_le_mul hbBound (pow_le_pow_left₀ (by positivity) hqBound k) (by positivity) hQ
    _ = Q A C ^ (k + 1) := by rw [pow_succ, mul_comm]
    _ ≤ Q A D := by simpa only [one_mul] using hD A hA

private theorem repr_lie {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra) (X Y : N.Algebra)
    (l : Fin d) :
    b.repr ⁅X,Y⁆ l =
      ∑ i : Fin d, ∑ j : Fin d, b.repr X i * b.repr Y j * b.repr ⁅b i,b j⁆ l := by
  conv_lhs => rw [← b.sum_repr X, ← b.sum_repr Y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum,
    Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def SmallCoefficients {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra) (n : ℕ)
    (T : ℝ) (g : MultiIndex r k → N.Algebra) : Prop :=
  ∀ β j, |b.repr (g β) j| * (n : ℝ) ^ totalDegree β.val ≤ T

private def Denominator {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra) (q : ℕ)
    (g : MultiIndex r k → N.Algebra) : Prop :=
  ∀ β j, ∃ a : ℤ, (q : ℝ) * b.repr (g β) j = (a : ℝ)

private theorem repr_bracket_coeffs {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (g h : MultiIndex r k → N.Algebra) (β : MultiIndex r k) (l : Fin d) :
    b.repr (bracketCoefficients g h β) l =
      ∑ ij : MultiIndex r k × MultiIndex r k,
        if ij.1.val + ij.2.val = β.val then
          ∑ i : Fin d, ∑ j : Fin d, b.repr (g ij.1) i * b.repr (h ij.2) j * b.repr ⁅b i,b j⁆ l
        else 0 := by
  classical
  rw [bracketCoefficients, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro ij _
  split_ifs
  · exact repr_lie b _ _ _
  · simp

private theorem bracket_small {d n : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    {S T U : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hbr : ∀ i j l, |b.repr ⁅b i,b j⁆ l| ≤ U)
    {g h : MultiIndex r k → N.Algebra} (hg : SmallCoefficients b n S g)
    (hh : SmallCoefficients b n T h) :
    SmallCoefficients b n
      ((Fintype.card (MultiIndex r k) : ℝ)^2 * (d : ℝ)^2 * (S*T*U))
      (bracketCoefficients g h) := by
  classical
  intro β l
  rw [repr_bracket_coeffs]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [Finset.sum_mul]
  have hterm (ij : MultiIndex r k × MultiIndex r k) :
      |(if ij.1.val + ij.2.val = β.val then
          ∑ i : Fin d, ∑ j : Fin d,
            b.repr (g ij.1) i * b.repr (h ij.2) j * b.repr ⁅b i,b j⁆ l else 0)| *
        (n : ℝ) ^ totalDegree β.val ≤ (d : ℝ)^2 * (S*T*U) := by
    split_ifs with hβ
    · calc
        _ ≤ ∑ i : Fin d, ∑ j : Fin d,
            |b.repr (g ij.1) i * b.repr (h ij.2) j * b.repr ⁅b i,b j⁆ l| *
              (n : ℝ) ^ totalDegree β.val := by
          simp only [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, S*T*U := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          simp only [abs_mul, ← hβ, degree_add, pow_add]
          calc
            _ = ((|b.repr (g ij.1) i| * (n : ℝ)^totalDegree ij.1.val) *
                (|b.repr (h ij.2) j| * (n : ℝ)^totalDegree ij.2.val)) *
                  |b.repr ⁅b i,b j⁆ l| := by ring
            _ ≤ _ := mul_le_mul
              (mul_le_mul (hg ij.1 i) (hh ij.2 j) (by positivity) hS) (hbr i j l)
              (abs_nonneg _) (mul_nonneg hS hT)
        _ = _ := by simp; ring
    · simp only [abs_zero, zero_mul]
      positivity
  apply (Finset.sum_le_sum fun ij _ => hterm ij).trans
  simp [Fintype.card_prod, pow_two, mul_assoc]

private theorem sum_integer {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, ∃ a : ℤ, f i = (a : ℝ)) :
    ∃ a : ℤ, (∑ i ∈ s, f i) = (a : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨a, ha⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ⟨a + b, by rw [Finset.sum_insert hi, ha, hb, Int.cast_add]⟩

private theorem bracket_denominator {d L M D : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (hbr : ∀ i j l, ∃ a : ℤ, (D : ℝ) * b.repr ⁅b i,b j⁆ l = (a : ℝ))
    {g h : MultiIndex r k → N.Algebra} (hg : Denominator b L g)
    (hh : Denominator b M h) :
    Denominator b (L*M*D) (bracketCoefficients g h) := by
  classical
  intro β l
  rw [repr_bracket_coeffs, Finset.mul_sum]
  apply sum_integer
  intro ij _
  split_ifs
  · simp only [Finset.mul_sum]
    apply sum_integer
    intro i _
    apply sum_integer
    intro j _
    obtain ⟨a, ha⟩ := hg ij.1 i
    obtain ⟨c, hc⟩ := hh ij.2 j
    obtain ⟨z, hz⟩ := hbr i j l
    refine ⟨a*c*z, ?_⟩
    push_cast
    rw [← ha, ← hc, ← hz]
    ring
  · exact ⟨0, by simp⟩


private def CoefficientBound {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra) (n : ℕ)
    (T : ℝ) (rational : Bool) (g : MultiIndex r k → N.Algebra) : Prop :=
  if rational then ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ T ∧ Denominator b q g
  else SmallCoefficients b n T g

private theorem coefficientBound_mono {d n : ℕ} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {S T : ℝ} (hST : S ≤ T) {z : Bool} {g : MultiIndex r k → N.Algebra}
    (h : CoefficientBound b n S z g) : CoefficientBound b n T z g := by
  cases z
  · intro β j
    exact (h β j).trans hST
  · obtain ⟨q, hq, hqS, hqg⟩ := (show ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ S ∧ Denominator b q g from h)
    exact ⟨q, hq, hqS.trans hST, hqg⟩

private theorem add_bound {d n : ℕ} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {S : ℝ} (hS : 1 ≤ S) {z : Bool} {g h : MultiIndex r k → N.Algebra}
    (hg : CoefficientBound b n S z g) (hh : CoefficientBound b n S z h) :
    CoefficientBound b n (2*S^2) z (fun β => g β + h β) := by
  cases z
  · intro β j
    simp only [map_add, Finsupp.add_apply]
    have hp := pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (totalDegree β.val)
    calc
      _ ≤ (|b.repr (g β) j| + |b.repr (h β) j|) * (n : ℝ)^totalDegree β.val :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hp
      _ ≤ S + S := by rw [add_mul]; exact add_le_add (hg β j) (hh β j)
      _ ≤ _ := by nlinarith
  · obtain ⟨q, hq, hqS, hqg⟩ := (show ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ S ∧ Denominator b q g from hg)
    obtain ⟨s, hs, hsS, hsh⟩ := (show ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ S ∧ Denominator b q h from hh)
    refine ⟨q*s, Nat.mul_pos hq hs, ?_, ?_⟩
    · push_cast
      calc
        _ ≤ S*S := mul_le_mul hqS hsS (by positivity) (by linarith)
        _ ≤ _ := by nlinarith
    · intro β j
      obtain ⟨x, hx⟩ := hqg β j
      obtain ⟨y, hy⟩ := hsh β j
      refine ⟨(s : ℤ)*x + (q : ℤ)*y, ?_⟩
      push_cast
      simp only [map_add, Finsupp.add_apply, ← hx, ← hy]
      ring

private theorem smul_bound {d n : ℕ} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {S : ℝ} (a : ℚ) {z : Bool} {g : MultiIndex r k → N.Algebra}
    (hg : CoefficientBound b n S z g) :
    CoefficientBound b n ((max |(a : ℝ)| (a.den : ℝ))*S) z (fun β => (a : ℝ) • g β) := by
  cases z
  · intro β j
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul (le_max_left _ _) (hg β j) (by positivity)
      ((abs_nonneg _).trans (le_max_left _ _))
  · obtain ⟨q, hq, hqS, hqg⟩ := (show ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ S ∧ Denominator b q g from hg)
    refine ⟨a.den*q, Nat.mul_pos a.den_pos hq, ?_, ?_⟩
    · push_cast
      exact mul_le_mul (le_max_right _ _) hqS (by positivity) ((Nat.cast_nonneg _).trans (le_max_right _ _))
    · intro β j
      obtain ⟨v, hv⟩ := hqg β j
      refine ⟨a.num * v, ?_⟩
      have ha := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den a)
      push_cast at ha ⊢
      have hden : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
      have heq := (div_eq_iff hden).mp ha
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hv, heq]
      ring

private inductive CoefficientExpression
  | first | second | zero
  | add : CoefficientExpression → CoefficientExpression → CoefficientExpression
  | scale : ℚ → CoefficientExpression → CoefficientExpression
  | bracket : CoefficientExpression → CoefficientExpression → CoefficientExpression

private def CoefficientExpression.eval (g h : MultiIndex r k → N.Algebra) :
    CoefficientExpression → MultiIndex r k → N.Algebra
  | .first => g
  | .second => h
  | .zero => fun _ => 0
  | .add a b => fun β => a.eval g h β + b.eval g h β
  | .scale q a => fun β => (q : ℝ) • a.eval g h β
  | .bracket a b => bracketCoefficients (a.eval g h) (b.eval g h)

open private clear from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem structure_bounds {M : FilteredNilmanifold N k} {d C : ℕ} {A : ℝ}
    (B : AdaptedIntegralBasis M d) (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (hB : B.structureConstantsHeightAtMost (Q A C)) :
    (d : ℝ) ≤ Q A C ∧ (∀ i j l, |B.basis.repr ⁅B.basis i,B.basis j⁆ l| ≤ Q A C) ∧
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A ((C+C+C+3)*4) ∧
      ∀ i j l, ∃ a : ℤ, (q : ℝ) * B.basis.repr ⁅B.basis i,B.basis j⁆ l = (a : ℝ) := by
  choose f hf hfB using hB
  have hC : C ≤ C+C+C := by omega
  have hQ := (InvSize.boundsMonotone A C (C+C+C) hA hC).2
  refine ⟨hd.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)), ?_, ?_⟩
  · intro i j l
    rw [← hf i j l]
    have he := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den (f i j l))
    push_cast at he
    rw [← he, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (f i j l).den)]
    have hden : (1 : ℝ) ≤ (f i j l).den := by exact_mod_cast (f i j l).den_pos
    apply (div_le_self (abs_nonneg _) hden).trans
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact (Nat.cast_le.mpr (le_max_left _ _)).trans (hfB i j l)
  · let V := Fin d × Fin d × Fin d
    have hv : ControlledCount A (C+C+C) (Fintype.card V) := by
      simp only [ControlledCount, V, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, power, pow_add]
      have hd' : (d : ℝ) ≤ A ^ C := hd
      rw [mul_assoc (A ^ C)]
      apply mul_le_mul hd' _ (by positivity) (by positivity)
      exact mul_le_mul hd' hd' (by positivity) (by positivity)
    obtain ⟨q, a, hq, hqD, he⟩ := clear hA hv (fun v : V => f v.1 v.2.1 v.2.2)
      (fun v => ((Nat.cast_le.mpr (le_max_right _ _)).trans (hfB v.1 v.2.1 v.2.2)).trans hQ)
    refine ⟨q, hq, hqD, fun i j l => ⟨a (i,j,l), ?_⟩⟩
    have hh := congrArg (fun x : ℚ => (x : ℝ)) (he (i,j,l))
    push_cast at hh
    rw [hf i j l] at hh
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [mul_comm]
    exact (eq_div_iff hqr).mp hh

private theorem expression_bound (k r C : ℕ) (e : CoefficientExpression) :
    ∃ E, ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ) (A : ℝ)
      (b : Module.Basis (Fin d) ℝ N.Algebra) (z : Bool)
      (g h : MultiIndex r k → N.Algebra), 2 ≤ A → (d : ℝ) ≤ Q A C →
      (∀ i j l, |b.repr ⁅b i,b j⁆ l| ≤ Q A C) →
      (∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A C ∧
        ∀ i j l, ∃ a : ℤ, (q : ℝ) * b.repr ⁅b i,b j⁆ l = (a : ℝ)) →
      CoefficientBound b n (Q A C) z g → CoefficientBound b n (Q A C) z h →
      CoefficientBound b n (Q A E) z (e.eval g h) := by
  induction e with
  | first => exact ⟨C, fun _ _ _ _ _ _ _ _ _ _ _ _ hg _ => hg⟩
  | second => exact ⟨C, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hh => hh⟩
  | zero =>
    refine ⟨C, ?_⟩
    intro N d n A b z g h hA _ _ _ _ _
    cases z
    · intro β j
      simp only [CoefficientExpression.eval, map_zero, Finsupp.zero_apply, abs_zero, zero_mul]
      exact (Real.exp_pos _).le
    · exact ⟨1, by decide, by simpa using Q_one_le hA C, fun _ _ => ⟨0, by simp [CoefficientExpression.eval]⟩⟩
  | add a b ha hb =>
    obtain ⟨Ca, ha⟩ := ha
    obtain ⟨Cb, hb⟩ := hb
    let F := max Ca Cb
    obtain ⟨E, hE⟩ := absorb 2 F 2
    refine ⟨E, ?_⟩
    intro N d n A b' z g h hA hd hbr hr hg hh
    have h1 := coefficientBound_mono (InvSize.boundsMonotone A Ca F hA (le_max_left _ _)).2
      (ha N d n A b' z g h hA hd hbr hr hg hh)
    have h2 := coefficientBound_mono (InvSize.boundsMonotone A Cb F hA (le_max_right _ _)).2
      (hb N d n A b' z g h hA hd hbr hr hg hh)
    exact coefficientBound_mono (hE A hA) (add_bound (Q_one_le hA F) h1 h2)
  | scale a t ht =>
    obtain ⟨F, hF⟩ := ht
    obtain ⟨E, hE⟩ := absorb (max |(a : ℝ)| (a.den : ℝ)) F 1
    refine ⟨E, ?_⟩
    intro N d n A b z g h hA hd hbr hr hg hh
    have hm : max |(a : ℝ)| (a.den : ℝ) * Q A F ≤ Q A E := by simpa using hE A hA
    exact coefficientBound_mono hm (smul_bound a
      (hF N d n A b z g h hA hd hbr hr hg hh))
  | bracket a b ha hb =>
    obtain ⟨Ca, ha⟩ := ha
    obtain ⟨Cb, hb⟩ := hb
    let F := max C (max Ca Cb)
    let t := Fintype.card (MultiIndex r k)
    obtain ⟨E, hE⟩ := absorb (max 1 ((t : ℝ)^2)) F 5
    refine ⟨E, ?_⟩
    intro N d n A b' z g h hA hd hbr hr hg hh
    have hq := (InvSize.boundsMonotone A C F hA (le_max_left _ _)).2
    have h1 := coefficientBound_mono (InvSize.boundsMonotone A Ca F hA
      (le_trans (le_max_left _ _) (le_max_right _ _))).2 (ha N d n A b' z g h hA hd hbr hr hg hh)
    have h2 := coefficientBound_mono (InvSize.boundsMonotone A Cb F hA
      (le_trans (le_max_right _ _) (le_max_right _ _))).2 (hb N d n A b' z g h hA hd hbr hr hg hh)
    have hpos : 0 ≤ Q A F := (Real.exp_pos _).le
    cases z
    · intro β j
      refine (bracket_small b' hpos hpos hpos (fun i j l => (hbr i j l).trans hq) h1 h2 β j).trans ?_
      apply le_trans _ (hE A hA)
      calc
        _ ≤ (t : ℝ)^2 * (Q A F)^2 * (Q A F * Q A F * Q A F) := by
          gcongr
          exact hd.trans hq
        _ = (t : ℝ)^2 * (Q A F)^5 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · obtain ⟨l, hl, hlF, hlg⟩ := (show ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A F ∧ Denominator b' q (a.eval g h) from h1)
      obtain ⟨m, hm, hmF, hmh⟩ := (show ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A F ∧ Denominator b' q (b.eval g h) from h2)
      obtain ⟨q, hp, hpC, hpbr⟩ := hr
      refine ⟨l*m*q, Nat.mul_pos (Nat.mul_pos hl hm) hp, ?_, bracket_denominator b' hpbr hlg hmh⟩
      push_cast
      apply le_trans _ (hE A hA)
      calc
        _ ≤ Q A F * Q A F * Q A F := by
          gcongr
          exact hpC.trans hq
        _ = Q A F ^ 3 := by ring
        _ ≤ Q A F ^ 5 := pow_le_pow_right₀ (Q_one_le hA F) (by omega)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)

private def wordExpression : NilpotentBCH.Word (FormalBCH.Two ℚ) → CoefficientExpression
  | .letter a => .add (.scale (a 0) .first) (.scale (a 1) .second)
  | .bracket a b => .bracket (wordExpression a) (wordExpression b)

private theorem eval_wordExpression (g h : MultiIndex r k → N.Algebra)
    (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
    (wordExpression w).eval g h =
      wordCoefficients (fun a i => NilpotentBCH.inputMap (g i) (h i) a) w := by
  induction w with
  | letter => rfl
  | bracket _ _ ha hb => simp [wordExpression, CoefficientExpression.eval, wordCoefficients, ha, hb]

private def polynomialExpression : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ) → CoefficientExpression
  | [] => .zero
  | (q,w) :: p => .add (.scale q (wordExpression w)) (polynomialExpression p)

private theorem eval_polynomialExpression (g h : MultiIndex r k → N.Algebra)
    (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) (β : MultiIndex r k) :
    (polynomialExpression P).eval g h β =
      (P.map fun (q,w) =>
        (q : ℝ) • wordCoefficients (fun a i => NilpotentBCH.inputMap (g i) (h i) a) w β).sum := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    obtain ⟨q,w⟩ := a
    simp [polynomialExpression, CoefficientExpression.eval, eval_wordExpression, ih]

theorem products : productsStatement.{u,v} := by
  intro k r C
  let C₀ := (C+C+C+3)*4
  let e := polynomialExpression (BchPolynomialSpec.polynomialValue k)
  obtain ⟨E, hE⟩ := expression_bound k r C₀ e
  refine ⟨E, ?_⟩
  intro N M d n B A g h hA hd hB
  obtain ⟨hds, hbr, q, hq, hqD, hqr⟩ := structure_bounds B hA hd hB
  have hQ := (InvSize.boundsMonotone A C C₀ hA (by dsimp [C₀]; omega)).2
  obtain ⟨p, hpc, heval⟩ := bch_adapted g h
  have heq : e.eval g.coefficient h.coefficient = p.coefficient := by
    funext β
    rw [hpc]
    exact eval_polynomialExpression _ _ _ _
  have hBnd (z : Bool) (hg : CoefficientBound B.basis n (Q A C) z g.coefficient)
      (hh : CoefficientBound B.basis n (Q A C) z h.coefficient) :
      CoefficientBound B.basis n (Q A E) z p.coefficient := by
    rw [← heq]
    exact hE N d n A B.basis z _ _ hA (hds.trans hQ)
      (fun i j l => (hbr i j l).trans hQ) ⟨q, hq, hqD, hqr⟩
      (coefficientBound_mono hQ hg) (coefficientBound_mono hQ hh)
  constructor
  · intro hg hh
    have hpw (β : MultiIndex r k) : 0 < (n : ℝ)^totalDegree β.val :=
      pow_pos (by exact_mod_cast hg.1) _
    have hs := hBnd false
      (fun β j => (le_div_iff₀ (hpw β)).mp (hg.2 β j))
      (fun β j => (le_div_iff₀ (hpw β)).mp (hh.2 β j))
    exact ⟨p, heval, hg.1, fun β j => (le_div_iff₀ (hpw β)).mpr (hs β j)⟩
  · intro hg hh
    exact ⟨p, heval, hBnd true hg hh⟩

end
end LocalUniformity.InvOutside
