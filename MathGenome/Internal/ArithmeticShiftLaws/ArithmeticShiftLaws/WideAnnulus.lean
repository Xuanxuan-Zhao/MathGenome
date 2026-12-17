import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.WideAnnulus
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DenseCube

open scoped BigOperators InnerProductSpace

namespace ArithmeticShiftLaws.WideAnnulus

open CoreSpec MaxDetScaleSpec BalancedColour.Specs BinExperimentSpec SwitchCubeSpec
  NormalizeDataSpec WideAnnulusSpec

open MvPolynomial

noncomputable section

private def bit (b : Bool) : ℂ := if b then 1 else 0

private def sign (b : Bool) : ℂ := if b then -1 else 1

private def weight {k : ℕ} (e : Fin k → Bool) : ℂ := ∏ i, sign (e i)

private theorem weight_norm {k : ℕ} (e : Fin k → Bool) : ‖weight e‖ = 1 := by
  rw [weight, Complex.norm_prod]
  have hn (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]
  simp [hn]

/-- A monomial of degree less than the number of bits omits a coordinate.
The alternating sum factors, with a zero factor from that coordinate. -/
private theorem alternating_eval {k : ℕ} (q : Polynomial k) (hq : q.totalDegree < k) :
    (∑ e : Fin k → Bool, weight e * q.eval (bit ∘ e)) = 0 := by
  classical
  conv_lhs => enter [2, e]; rw [q.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨i, hi⟩ : ∃ i, s i = 0 := by
    by_contra! hn
    have hsupp : s.support = Finset.univ := by
      ext i
      simp [Finsupp.mem_support_iff, hn i]
    have hk : k ≤ s.sum (fun _ n => n) := by
      unfold Finsupp.sum
      rw [hsupp]
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        (f := fun _ => 1) (g := s) (fun i _ => Nat.pos_of_ne_zero (hn i)))
    exact (not_le_of_gt hq) (hk.trans (le_totalDegree hs))
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Function.comp_apply]
  simp_rw [weight, mul_left_comm _ (q.coeff s), ← Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hfactor := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun j : Fin k => fun b => sign b * bit b ^ s j)
  rw [show Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset Bool)) = Finset.univ by
    ext e; simp] at hfactor
  rw [hfactor, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [hi, sign, hb]

private theorem degree_eval_affine {d k : ℕ} (p : Polynomial d) (t : Fin d → Polynomial k)
    (ht : ∀ i, (t i).totalDegree ≤ 1) :
    (p.eval₂ C t).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => enter [1, 3]; rw [p.as_sum]
  rw [eval₂_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (?_ : _ ≤ _)
  refine le_trans ?_ (le_totalDegree hs)
  unfold Finsupp.sum
  have heq : (∑ i : Fin d, s i) = ∑ i ∈ s.support, s i :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simpa only [Finsupp.mem_support_iff, not_not] using hi).symm
  rw [← heq]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (ht i))

private theorem alternating_cube {d k : ℕ} (p : Polynomial d) (hp : p.totalDegree < k)
    (x : Row d) (v : Fin k → Row d) :
    (∑ e : Fin k → Bool, weight e * evaluate p (x + ∑ j, if e j then v j else 0)) = 0 := by
  let t : Fin d → Polynomial k := fun i =>
    C (x i : ℂ) + ∑ j, C (v j i : ℂ) * X j
  have ht (i : Fin d) : (t i).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  have h := alternating_eval (p.eval₂ C t) ((degree_eval_affine p t ht).trans_lt hp)
  rw [← h]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  change _ = eval (bit ∘ e) (eval₂ C t p)
  rw [show eval (bit ∘ e) (eval₂ C t p) = eval₂ ((eval (bit ∘ e)).comp C)
      (fun i => eval (bit ∘ e) (t i)) p from map_eval₂Hom _ _ _ _]
  have hid : (eval (bit ∘ e)).comp (C : ℂ →+* Polynomial k) = RingHom.id ℂ := by
    ext z
    simp
  rw [hid]
  change eval₂ (RingHom.id ℂ) _ p = _
  congr 1
  funext i
  have hs : ((∑ j, if e j then v j else 0) : Row d) i =
      ∑ j, if e j then v j i else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    cases e j <;> simp
  simp only [PiLp.add_apply, hs, Complex.ofReal_add, Complex.ofReal_sum,
    t, map_add, map_sum, map_mul, eval_C, eval_X, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases e j <;> simp [bit]

private theorem cube_annulus {d k : ℕ} (p : Polynomial d) (hp : p.totalDegree < k)
    (x direction : Row d) (v : Fin k → Row d) {a l L : ℝ}
    (ha : 0 ≤ a) (hl : 0 < l) (hedge : ∀ j, a ≤ ⟪direction, v j⟫_ℝ)
    (h : ∀ e : Fin k → Bool,
      let y := x + ∑ j, if e j then v j else 0
      l ≤ Real.exp ⟪direction, y⟫_ℝ * ‖evaluate p y‖ ∧
        Real.exp ⟪direction, y⟫_ℝ * ‖evaluate p y‖ ≤ L) :
    1 ≤ ((2 : ℝ) ^ k - 1) * (L / l) * Real.exp (-a) := by
  classical
  let base : Fin k → Bool := fun _ => false
  let f := fun e : Fin k → Bool => evaluate p (x + ∑ j, if e j then v j else 0)
  let t := ⟪direction, x⟫_ℝ
  have hbase : Real.exp t * ‖f base‖ ≥ l := by simpa [t, f, base] using (h base).1
  let other := (Finset.univ : Finset (Fin k → Bool)).erase base
  have halt := alternating_cube p hp x v
  change (∑ e, weight e * f e) = 0 at halt
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin k → Bool))
    (fun e => weight e * f e) (Finset.mem_univ base)
  have hf : f base = -(∑ e ∈ other, weight e * f e) := by
    change (∑ e ∈ other, weight e * f e) + weight base * f base = _ at hsplit
    simp only [halt, show weight base = 1 by simp [weight, base, sign], one_mul] at hsplit
    linear_combination hsplit
  have hbound (e : Fin k → Bool) (he : e ∈ other) :
      ‖weight e * f e‖ ≤ L * Real.exp (-t - a) := by
    have hne := (Finset.mem_erase.mp he).1
    obtain ⟨i, hi⟩ : ∃ i, e i = true := by
      by_contra! he'
      apply hne
      funext i
      simpa [base] using he' i
    let y := x + ∑ j, if e j then v j else 0
    have hgap : t + a ≤ ⟪direction, y⟫_ℝ := by
      change t + a ≤ ⟪direction, x + ∑ j, if e j then v j else 0⟫_ℝ
      rw [inner_add_right, inner_sum]
      apply add_le_add_right
      refine (hedge i).trans ?_
      have hpos (j : Fin k) :
          0 ≤ ⟪direction, if e j then v j else 0⟫_ℝ := by
        split
        · exact ha.trans (hedge j)
        · simp
      exact (le_of_eq (by simp [hi])).trans
        (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
    have hL : 0 ≤ L := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (h e).2
    rw [norm_mul, weight_norm, one_mul]
    calc
      ‖f e‖ ≤ L * Real.exp (-⟪direction, y⟫_ℝ) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact (h e).2
      _ ≤ L * Real.exp (-t - a) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hL
  have hsum : ‖f base‖ ≤ (other.card : ℝ) * (L * Real.exp (-t - a)) := by
    rw [hf, norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbound).trans_eq ?_)
    simp
  have hcard : (other.card : ℝ) = (2 : ℝ) ^ k - 1 := by
    have h := Finset.card_erase_add_one (s := (Finset.univ : Finset (Fin k → Bool)))
      (Finset.mem_univ base)
    have h' : other.card + 1 = 2 ^ k := by simpa [other, Fintype.card_fun] using h
    exact eq_sub_of_add_eq (by exact_mod_cast h')
  have hle := hbase.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos t).le)
  have hdiv : 1 ≤ (((2 : ℝ) ^ k - 1) * L * Real.exp (-a)) / l := by
    apply (le_div_iff₀ hl).2
    calc
      1 * l = l := one_mul _
      _ ≤ Real.exp t * ((other.card : ℝ) * (L * Real.exp (-t - a))) := hle
      _ = ((2 : ℝ) ^ k - 1) * L * Real.exp (-a) := by
        rw [hcard, show -t - a = -t + -a by ring, Real.exp_add, Real.exp_neg]
        field_simp [(Real.exp_pos t).ne']
  convert hdiv using 1
  ring

/-- Keep the first `j` switches and reverse each edge with negative projection. -/
private theorem oriented_face {d k j : ℕ} (hjk : j ≤ k)
    (x direction : Row d) (Δ : Fin k → Row d) {a : ℝ}
    (hedge : ∀ i, a ≤ |⟪direction, Δ i⟫_ℝ|) :
    ∃ (u : Row d) (v : Fin j → Row d) (face : (Fin j → Bool) → (Fin k → Bool)),
      (∀ e, x + ∑ i, (if face e i then Δ i else 0) =
        u + ∑ i, if e i then v i else 0) ∧
      (∀ i, a ≤ ⟪direction, v i⟫_ℝ) := by
  classical
  let ι : Fin j ↪ Fin k := Fin.castLEEmb hjk
  let v : Fin j → Row d := fun i =>
    if ⟪direction, Δ (ι i)⟫_ℝ < 0 then -Δ (ι i) else Δ (ι i)
  let face : (Fin j → Bool) → (Fin k → Bool) := fun e i =>
    if h : i.val < j then
      if ⟪direction, Δ i⟫_ℝ < 0 then !e ⟨i.val, h⟩ else e ⟨i.val, h⟩
    else false
  have hsum (e : Fin j → Bool) : (∑ i, if face e i then Δ i else 0) =
      ∑ i : Fin j, if face e (ι i) then Δ (ι i) else 0 := by
    let g := fun i => if face e i then Δ i else 0
    change ∑ i, g i = ∑ i, g (ι i)
    rw [← Finset.sum_map Finset.univ ι g]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hj : ¬ i.val < j := by
      intro h
      exact hi (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [g, face, hj]
  refine ⟨x + ∑ i, (if face (fun _ => false) i then Δ i else 0), v, face, ?_, ?_⟩
  · intro e
    rw [hsum e, hsum (fun _ => false), add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hval : (ι i).val = i.val := rfl
    simp only [face, hval, i.isLt, dite_true, Fin.eta, v]
    split <;> cases e i <;> simp_all
  · intro i
    specialize hedge (ι i)
    by_cases hi : ⟪direction, Δ (ι i)⟫_ℝ < 0
    · simpa [v, hi, abs_of_neg hi, inner_neg_right] using hedge
    · simpa [v, hi, abs_of_nonneg (le_of_not_gt hi)] using hedge

theorem quantitative : quantitativeStatement := by
  classical
  intro D ηmin N m ε α β M V w initial labels data hN hD hε hαβ hβ hηmin hw
    hsmooth hd P scale p hp direction l L hl _ hdense
  let r := primePart data.exceptions
  let F := primeContribution P data.coordinates.labels
  let Y := fun n => matrixMul data.B (F n)
  let E := (Finset.Icc 1 N).filter fun n =>
    l ≤ Real.exp ⟪direction, Y n⟫_ℝ * ‖evaluate (p (r n)) (Y n)‖ ∧
    Real.exp ⟪direction, Y n⟫_ℝ * ‖evaluate (p (r n)) (Y n)‖ ≤ L
  have hcard : ε * N ≤ (E.card : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hN)).1 hdense
  obtain ⟨sample, second, hvertex, _, hedge⟩ := DenseCube.denseCube data hN hD hε hαβ hβ hηmin hw
    hsmooth hd scale E (Finset.filter_subset _ _) hcard direction
  let n := cubeVertex sample second
  let Δ := fun i => matrixMul data.B (F (second i) - F (sample.2.2 i))
  let x := Y (n (fun _ => false))
  have hk : D + 1 ≤ scale.k := by
    rw [scale.k_eq]
    exact Nat.le_mul_of_pos_left _ hd
  obtain ⟨u, v, face, hface, hsteps⟩ :=
    oriented_face hk x direction Δ hedge
  rw [neg_mul scale.η ‖direction‖]
  apply cube_annulus (p sample.1) (Nat.lt_succ_of_le (hp _)) u direction v
    (mul_nonneg (hηmin.le.trans scale.η_ge) (norm_nonneg _)) hl hsteps
  intro e
  have hv := hvertex (face e)
  have hm := (Finset.mem_filter.mp hv.1).2
  have hr : r (n (face e)) = sample.1 := hv.2.1
  have hy : Y (n (face e)) = u + ∑ i, if e i then v i else 0 :=
    (show Y (n (face e)) = x + ∑ i, if face e i then Δ i else 0 from hv.2.2).trans
      (hface e)
  change l ≤ Real.exp ⟪direction, Y (n (face e))⟫_ℝ *
      ‖evaluate (p (r (n (face e)))) (Y (n (face e)))‖ ∧
    Real.exp ⟪direction, Y (n (face e))⟫_ℝ *
      ‖evaluate (p (r (n (face e)))) (Y (n (face e)))‖ ≤ L at hm
  simpa only [hr, hy] using hm

private theorem count_pos (D : ℕ) : 0 < (2 : ℝ) ^ (D + 1) - 1 := by
  have h : (1 : ℝ) < 2 ^ (D + 1) :=
    one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  linarith

private theorem exp_mul_neg_lt_one {A t : ℝ} (h : A < t) : A * Real.exp (-t) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp t]

theorem fixedAnnulus : fixedAnnulusStatement := by
  intro D ηmin l L hη hl hlL
  let A := ((2 : ℝ) ^ (D + 1) - 1) * (L / l)
  have hA : 0 < A := mul_pos (count_pos D) (div_pos (hl.trans hlL) hl)
  refine ⟨A / ηmin, div_pos hA hη, ?_⟩
  intro N m ε α β M V w initial labels data hN hD hε hαβ hβ hηmin hw
    hsmooth hd P scale p hp direction hlarge
  by_contra! hdense
  have hq := quantitative D ηmin data hN hD hε hαβ hβ hηmin hw
    hsmooth hd scale p hp direction l L hl hlL hdense
  have hlt : A < scale.η * ‖direction‖ :=
    ((div_lt_iff₀ hη).1 hlarge).trans_le (by
      rw [mul_comm ‖direction‖]
      exact mul_le_mul_of_nonneg_right scale.η_ge (norm_nonneg _))
  exact (not_lt_of_ge hq) (by simpa only [neg_mul] using exp_mul_neg_lt_one hlt)

theorem growingAnnulus : growingAnnulusStatement := by
  intro D ηmin hη
  let A := (2 : ℝ) ^ (D + 1) - 1
  refine ⟨A / (ηmin / 2), div_pos (count_pos D) (by positivity), ?_⟩
  intro N m ε α β M V w initial labels data hN hD hε hαβ hβ hηmin hw
    hsmooth hd P scale p hp direction hlarge γ hγ hγle
  have hnorm : 0 < ‖direction‖ :=
    (div_pos (count_pos D) (by positivity : 0 < ηmin / 2)).trans hlarge
  have hlL : Real.exp (-γ * ‖direction‖) < Real.exp (γ * ‖direction‖) := by
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hγ hnorm]
  by_contra! hdense
  have hq := quantitative D ηmin data hN hD hε hαβ hβ hηmin hw
    hsmooth hd scale p hp direction _ _ (Real.exp_pos _) hlL hdense
  have hlt : A < (scale.η - 2 * γ) * ‖direction‖ :=
    ((div_lt_iff₀ (by positivity : 0 < ηmin / 2)).1 hlarge).trans_le (by
      rw [mul_comm ‖direction‖]
      exact mul_le_mul_of_nonneg_right (by linarith [scale.η_ge]) hnorm.le)
  have heq : Real.exp (γ * ‖direction‖) / Real.exp (-γ * ‖direction‖) *
      Real.exp (-scale.η * ‖direction‖) =
        Real.exp (-((scale.η - 2 * γ) * ‖direction‖)) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc, heq] at hq
  exact (not_lt_of_ge hq) (exp_mul_neg_lt_one hlt)

end
end ArithmeticShiftLaws.WideAnnulus
